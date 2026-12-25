"""Certified phase expansions for arbitrary complex trinomials.

For each of one or two root groups we solve the scalar equation
    x + t x^lambda = 1
on a specified principal sheet. The residue of an integer product
determines the phase of t. One verified local Taylor expansion serves
many residues. All n dyadic answers are written explicitly.

"""
from __future__ import annotations

import ctypes as ct
from collections.abc import Sequence
from dataclasses import dataclass
from functools import lru_cache
import math
import operator

import numpy as np
from flint import acb, arb, ctx

from five_stage import FiveStageResult

from . import energy, blocks
from .charts import fixed, lift
from .local import exponent, precision_lock, Retry, two


@dataclass(frozen=True)
class PhaseReport:
    powers: tuple[int, int]
    sizes: tuple[int, ...]
    shifted: bool
    precision: int
    kernel: str
    boxes: int
    coefficients: int
    order: int
    center_bits: int


class PhasePoints(Sequence):
    """Packed explicit points with a binary exponent for each pair."""

    def __init__(self, offset, coords, scales, p):
        self.offset = offset
        self.coords = coords
        self.scales = scales
        self.p = p

    def __len__(self):
        return self.offset + len(self.coords)

    def __getitem__(self, i):
        if isinstance(i, slice):
            return [self[t] for t in range(*i.indices(len(self)))]
        i = operator.index(i)
        if i < 0:
            i += len(self)
        if not 0 <= i < len(self):
            raise IndexError("point index out of range")
        if i < self.offset:
            return acb(0)
        j = i - self.offset
        v = self.coords[j]
        if len(v) == 4:
            a, b, c, d = map(int, v)
            v = (a << 50) + b, (c << 50) + d
        return lift(v, self.p - int(self.scales[j]))


@lru_cache(maxsize=1)
def _native():
    lib = blocks._native()
    if not lib:
        return None
    try:
        phase = blocks._library().certified_roots_phase100
        integrate = blocks._library().certified_roots_integrate100
    except AttributeError:
        return None
    phase.argtypes = (ct.c_void_p,) * 5 + (ct.c_size_t,) * 4
    phase.restype = ct.c_int
    integrate.argtypes = (ct.c_void_p,) * 3 + (ct.c_size_t,) * 2
    integrate.restype = ct.c_int
    return phase, integrate


def _real_seed(logabs, lam, sign):
    # Positive t gives x < 1. Negative t gives x > 1 up to the fold.
    low, high = (-1024.0, 0.0) if sign > 0 else (0.0, 1024.0)
    if lam > 1:
        if sign < 0:
            high = math.log1p(1 / (lam - 1))
        else:
            low = -2 / lam
    for _ in range(65):
        u = (low + high) * 0.5
        score = math.log(abs(math.expm1(u))) - lam * u if u < 700 else (1 - lam) * u
        if (score < logabs) == (sign < 0):
            low = u
        else:
            high = u
    return (low + high) * 0.5


def _seed(logabs, angle, lam):
    """A triangle solve in binary64. No guarantees rely on its accuracy."""
    if logabs < -20.0 - math.log(max(1, lam)):
        return 0j
    theta = abs(angle)
    if theta < 1e-12:
        return _real_seed(logabs, lam, 1)
    if math.pi - theta < 1e-12:
        return _real_seed(logabs, lam, -1)
    low, high = 0.0, theta / lam
    if lam < 1.0:
        high = min(high, (math.pi - theta) / (1 - lam))
    # x = r exp(-i phi), 1-x = v exp(i psi) for a positive angle.
    for _ in range(46):
        phi = (low + high) * 0.5
        psi = theta - lam * phi
        a = math.sin(phi)
        b = math.sin(psi)
        c = math.sin(phi + psi)
        if min(a, b, c) <= 0:
            high = phi
            continue
        ell = math.log(b / c)
        if math.log(a / c) - lam * ell < logabs:
            low = phi
        else:
            high = phi
    phi = (low + high) * 0.5
    psi = theta - lam * phi
    r = math.sin(psi) / math.sin(phi + psi)
    if not r > 0:
        return 0j
    return complex(math.log(r), -math.copysign(phi, angle))


def _root(logt, lam, upper, pi, radius, steps, depth):
    """Enclose the principal u=log(x) by linear dominance on a circle."""
    sine, cosine = logt.imag.sin_cos()
    angle = math.atan2(float(sine), float(cosine))
    try:
        guess = _seed(float(logt.real), angle, float(lam))
    except (ValueError, OverflowError, ZeroDivisionError):
        guess = 0j

    def correct(value, s):
        return _correct(value, logt, lam, upper, pi, radius, steps, s)

    try:
        return correct(acb(guess), 1)
    except Retry:
        if not depth:
            raise
    # A fixed-precision guess is optional. Continue from t=0, bisecting
    # the radial segment wherever the certified corrector fails.
    stack = [(arb(1), 0)]
    left, u = arb(0), acb(0)
    while stack:
        right, level = stack.pop()
        try:
            value = correct(u, right)
        except Retry:
            if level >= depth:
                raise
            stack.extend(((right, level + 1), ((left + right) / 2, level + 1)))
            continue
        left, u = right, value.mid()
    return value


def _correct(u, logt, lam, upper, pi, radius, steps, s):
    for i in range(steps + 1):
        x = u.exp()
        v = (logt + lam * u).exp() * s
        f = x - 1 + v
        slope = x + lam * v
        if i >= 1 and f.abs_upper() < radius * slope.abs_lower():
            rem = x.abs_upper() + lam**2 * v.abs_upper()
            if (
                f.abs_upper() + rem * radius**2 < radius * slope.abs_lower()
                and abs(u.imag) + radius < pi
                and (upper is None or u.real + radius < upper)
            ):
                err = arb(0, radius)
                return u + acb(err, err)
        if i == steps or not slope.abs_lower() > 0:
            break
        u = (u - f / slope).mid()
        if not u.is_finite() or not abs(u.real) < 2048 or not abs(u.imag) < 4:
            break
    raise Retry("center could not be certified")


def _snap(z, p):
    if not z.is_finite():
        raise Retry("indeterminate Taylor coefficient")
    pair = fixed(z, p)
    if not (z - lift(pair, p)).abs_upper() <= two(1 - p):
        raise Retry("insufficient phase coefficient precision")
    return pair


def _integrate(seeds, order, p):
    """Same floor rules as the optional native polynomial recurrence."""
    w, y, constant, first, second, slope = seeds
    u, v, z = [w], [], [y]

    def product(t, j):
        a = b = 0
        for k in range(j + 1):
            x, y = blocks._step(u[k], t[j - k], p, operator.mul)
            a += x
            b += y
        return a, b

    for j in range(order):
        x, y = product(z, j)
        z.append(((slope[0] * y >> p) // (j + 1), -(slope[0] * x >> p) // (j + 1)))
        if j + 1 == order:
            break
        a, b = product(u, j)
        x, y = u[j]
        v.append(
            (
                (first[0] * x >> p) + (second[0] * a >> p) + (constant[0] if not j else 0),
                (first[0] * y >> p) + (second[0] * b >> p),
            )
        )
        x, y = product(v, j)
        u.append((-y // (j + 1), x // (j + 1)))
    return z


def _order(q, nu, accuracy):
    """Find d with nu*q^d <= 2^-accuracy, always enforced with balls."""
    d = 0
    try:
        score = accuracy + math.log2(float(nu))
        d = max(0, math.ceil(score / -math.log2(float(q))))
    except (ValueError, OverflowError, ZeroDivisionError):
        pass
    d = min(d, accuracy // 2)
    while not nu * q**d <= two(-accuracy):
        if d >= accuracy // 2:
            raise Retry("phase remainder budget")
        d += 1
    return d


@dataclass(frozen=True)
class Group:
    n: int
    m: int
    sign: int
    anchor: acb
    logt: acb


def _log(z):
    # A rotated cut is useful for coefficients already enclosed in balls.
    if not z.is_exact() and z.real < 0:
        return (-z).log() + acb(0, arb.pi())
    return z.log()


def _groups(a, b, c, n, m, bits, *, strict=None):
    # Original coefficient order here is a X^n + b X^m + c.
    la, lb, lc = _log(a), _log(b), _log(c)
    r = arb(m) / n
    gap = lb.real - r * la.real - (1 - r) * lc.real + r * r.log() + (1 - r) * (1 - r).log()
    margin = two(-bits - 59) if strict is None else two(-strict)
    changed = False
    if not (gap > margin or gap < -margin):
        if strict is not None:
            raise Retry("strict trinomial gap not established")
        changed = True
        correction = (-two(-bits - 56)).log1p()
        gap += correction
        lb += correction
    if gap < -margin:
        y = (_log(-c) - la) / n
        return (Group(n, m, 1, y, lb - _log(-c) + m * y),), changed
    if not gap > margin:
        raise Retry("could not place middle coefficient strictly on one side")
    first = (_log(-c) - lb) / m
    # For reversed coordinates the seed must include the shift of b.
    last = (_log(-a) - lb) / (n - m)
    return (
        Group(m, n, 1, first, la - _log(-c) + n * first),
        Group(n - m, n, -1, -last, lc - _log(-a) + n * last),
    ), changed


def _boxes(group, p, accuracy, depth):
    """Cover the integer phase grid by disjoint dyadic intervals."""
    n, m, sign = group.n, group.m, group.sign
    pi = arb.pi()
    step = (2 * pi) / n
    lam = arb(m) / n
    alpha = lam if m > n else arb(1)
    upper = (arb(m) / (m - n)).log() if m > n else None
    radius = two(-p - (ctx.prec - p) // 2) / alpha
    steps = 8 + p + ctx.prec.bit_length()
    # For fixed tolerance, analyticity makes even this growing maximum
    # width safe for all sufficiently large groups. Tiny boxes near a
    # critical phase are refined until a single center suffices.
    start_shift = max(0, (3 * n.bit_length()) // 4 - 4)
    slots = np.empty(n, dtype=np.uint32 if n < 2**32 else np.uint64)
    meta, seeds, count = [], [], 0
    start = 0
    while start < n:
        power = min(start_shift, (n - start).bit_length() - 1)
        while True:
            half = (1 << power) // 2
            center = start + half
            logt = group.logt + acb(0, step * center)
            u = _root(logt, lam, upper, pi, radius, steps, depth)
            x = u.exp()
            w = (1 - x) / (lam + (1 - lam) * x)
            if not w.is_finite():
                raise Retry("ill-conditioned phase anchor")
            scale = max(w.abs_upper(), (1 / alpha).upper())
            delta = step * half
            constants = (
                delta,
                delta * (1 - 2 * lam) * scale,
                delta * lam * (lam - 1) * scale**2,
                sign * delta * scale / n,
            )
            if not power:
                order = 0
                break
            # The majorant applies to U = w / scale. Requiring q <= 1/4
            # also keeps the roundoff amplification small.
            gamma = sum(abs(c) for c in constants[:3]).upper()
            nu = abs(constants[3]).upper()
            q = 2 * max(gamma, nu)
            if q <= two(-2):
                order = _order(q, nu, accuracy)
                break
            power -= 1
        value = (group.anchor + sign * u / n).exp()
        if not value.is_finite():
            raise Retry("unbounded phase anchor")
        e = exponent(value.abs_upper()) + 1
        value *= two(-e)
        if not (value.abs_lower() >= arb("0.24") and value.abs_upper() <= arb("0.5")):
            raise Retry("phase normalization failed")
        end = start + (1 << power)
        slots[start:end] = len(meta)
        meta.append((count, order, center, max(0, power - 1), e))
        count += order + 1
        seeds.append((_snap(w / scale, p), _snap(value, p), *(_snap(acb(c), p) for c in constants)))
        start = end
    return slots, meta, seeds, count


def _emit(group, cover, p, phase, mul, dest, scales):
    n = group.n
    step = (group.sign * group.m) % n
    slots, meta, seeds, count = cover
    rotations = []
    for i in range((n - 1).bit_length()):
        sine, cosine = (two(1 + i) / n).sin_cos_pi()
        rotations.append(_snap(acb(cosine, sine), p))
    if phase:
        v = dest.ctypes.data
        if n > 1:
            start = blocks._digits([(1 << p, 0)])
            angles = blocks._digits(rotations)
            if not blocks._native()[1](start.ctypes.data, angles.ctypes.data, v, 1, n):
                raise Retry("fixed-point rotation range")
        else:
            dest[0] = [1 << 50, 0, 0, 0]
        rows = np.asarray(meta, dtype=np.int64)
        inputs = blocks._digits(z for group in seeds for z in group)
        data = np.empty((count, 4), dtype=np.int64)
        if not phase[1](inputs.ctypes.data, rows.ctypes.data, data.ctypes.data, len(rows), count):
            raise Retry("fixed-point integration range")
        if not phase[0](
            v,
            scales.ctypes.data,
            slots.ctypes.data,
            rows.ctypes.data,
            data.ctypes.data,
            n,
            step,
            len(rows),
            len(data),
        ):
            raise Retry("fixed-point phase range")
        return
    # No C fixed-size restrictions in the integer reference.
    values = []
    for seed, entry in zip(seeds, meta):
        values.extend(_integrate(seed, entry[1], p))
    angles = [(1 << p, 0)]
    for z in rotations:
        angles.extend([blocks._step(x, z, p, mul) for x in angles[: n - len(angles)]])
    j = 0
    for z in angles:
        off, d, center, shift, e = meta[int(slots[j])]
        u = j - center
        x, y = values[off + d]
        for k in range(d - 1, -1, -1):
            a, b = values[off + k]
            x, y = a + (mul(x, u) >> shift), b + (mul(y, u) >> shift)
        dest.append(blocks._step(z, (x, y), p, mul))
        scales.append(e)
        j += step
        if j >= n:
            j -= n


def _solve(formed, n, m, offset, bits, table, native, depth):
    t = n.bit_length()
    target = bits + energy.reserve(n) + 2
    accuracy = target + 5
    # An accepted interval saves at least two bits per order. Account
    # for every coefficient floor, Horner step, rotation and final product.
    d = accuracy // 2
    p = max(100, target + (16 * (8 * t + 10 + 34 * d)).bit_length())
    table = table or t > 32
    phase = _native() if native and p == 100 and not table else None
    mul = blocks._table_mult(t) if table else operator.mul
    if phase:
        coords = np.empty((n, 4), dtype=np.int64)
        scales = np.empty(n, dtype=np.int32)
    else:
        coords, scales = [], []
    groups, changed = formed
    count, total, order, cursor = 0, 0, 0, 0
    for group in groups:
        cover = _boxes(group, p, accuracy, depth)
        count += len(cover[1])
        total += cover[3]
        order = max(order, max(row[1] for row in cover[1]))
        end = cursor + group.n
        _emit(
            group,
            cover,
            p,
            phase,
            mul,
            coords[cursor:end] if phase else coords,
            scales[cursor:end] if phase else scales,
        )
        cursor = end
        del cover
    if cursor != n or len(coords) != n or len(scales) != n or order > d:
        raise Retry("incomplete phase cover")
    kind = "native100" if phase else "table" if table else "integer"
    report = PhaseReport(
        (n, m), tuple(g.n for g in groups), changed, p, kind, count, total, order, ctx.prec
    )
    points = PhasePoints(offset, coords, scales, p)
    eps = math.ldexp(1.0, -bits)
    return FiveStageResult(points, eps, eps, "local", "roots-phase", report)


def attempt(c, bits, *, table=False, native=True):
    if len(c) < 3 or (len(c) > 3 and c[0] and c[1] and c[2]):
        return None
    nonzero = np.flatnonzero(c)
    if len(nonzero) != 3:
        return None
    start, middle, last = map(int, nonzero)
    n, m = last - start, middle - start
    with precision_lock:
        coeffs = tuple(acb(complex(c[i])) for i in (last, middle, start))
        for k in (1, 2, 4, 8):
            try:
                with ctx.workprec((184 + bits + 4 * n.bit_length()) * k):
                    return _solve(
                        _groups(*coeffs, n, m, bits),
                        n,
                        m,
                        start,
                        bits,
                        table,
                        native,
                        bits + 76 if k >= 4 else 0,
                    )
            except Retry:
                if k == 8:
                    raise
