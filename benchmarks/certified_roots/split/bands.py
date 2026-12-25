"""A certified circle of roots between two short coefficient bands.

For p = H + X**m G, the band factors inside and outside the unit
circle specify an analytic logarithm L and an integer N. The middle
roots are z = exp(t + L(z)/N) at N equally spaced imaginary arguments.
Only the centers of Taylor intervals need a solve.
"""

from __future__ import annotations

import ctypes as ct
from dataclasses import dataclass, replace
from functools import lru_cache
import math
import operator

from flint import acb, acb_poly, acb_series, arb, ctx
import numpy as np

from five_stage import FiveStageResult
from . import energy, blocks, band_factors, side
from .local import Retry, exponent, mass, precision_lock, two
from .trinomial import PhasePoints, _log, _snap


@dataclass(frozen=True)
class BandReport:
    degrees: tuple[int, int]
    period: int
    sizes: tuple[int, int, int]
    common: int
    precision: int
    kernel: str
    boxes: int
    coefficients: int
    order: int
    center_bits: int
    clearance: float
    transfer_bits: int | None
    local: bool


@dataclass(frozen=True)
class Bands:
    low: acb_poly
    high: acb_poly
    shift: int
    period: int
    degree: int
    offset: int
    height: arb
    base: arb
    common: tuple = ()
    cancelled: acb_poly | None = None


def _recognize(row, width):
    """Test the middle span before forming any differences.

    A zero span already separates two bands. Otherwise try a period of
    at most width using the shortest return in a prefix of this span.
    """
    middle = row[width:-width]
    if not middle[len(middle) // 2] and not np.count_nonzero(middle):
        return 0
    # A sample forces a unique extension up to a shorter period. The
    # full comparison is the acceptance test, regardless of this guess.
    head = middle[: 3 * width]
    for d in range(1, width + 1):
        if head[d] == head[0] and np.array_equal(head[d:], head[:-d]):
            if np.array_equal(middle[d:], middle[:-d]):
                return d
            return None
    return None


def _bands(c, limit):
    if len(c) < 48:
        return None
    offset = 0 if c[0] else int(np.argmax(c != 0))
    a = c[offset:]
    width = min(limit, len(a) // 6)
    if width < 2:
        return None
    period = _recognize(a, width)
    if period is None:
        return None
    length = len(a) + period
    edge = width + period

    def coefficient(i):
        z = acb(complex(a[i])) if i < len(a) else acb(0)
        if period and i >= period:
            z -= acb(complex(a[i - period]))
        if not z.is_exact():
            raise Retry("band difference is not exact")
        return z

    # Even a difference of widely separated finite binary64 numbers
    # must be exact, including a possible subnormal smaller operand.
    with ctx.workprec(2200):
        low = acb_poly([coefficient(i) for i in range(edge)])
        start = length - edge
        high = acb_poly([coefficient(i) for i in range(start, length)])
        while high.degree() >= 0 and high[0].is_zero():
            high = high.right_shift(1)
            start += 1
    if low.degree() < 0 or high.degree() < 0 or low[0].is_zero():
        return None
    if high.degree() + start != length - 1:
        raise Retry("lost leading coefficient")
    height = mass(low) + mass(high)
    base = min(low[0].abs_lower(), high[high.degree()].abs_lower())
    return Bands(low, high, start, period, len(a) - 1, offset, height.upper(), base)


def _disk(f, z, bits):
    """One-root disk from linear dominance with an outward Taylor shift."""
    if not z.is_finite() or z.is_zero():
        return None
    r = two(exponent(z.abs_upper()) - bits)
    t = f(acb_poly([z, r]))
    if t[0].abs_upper() + mass(t.right_shift(2)) < t[1].abs_lower():
        return z + acb(arb(0, r), arb(0, r))
    return None


def _subdivide(f, bits):
    """Deterministic backup for a square-free short polynomial.

    Keep only boxes where the constant term fails to dominate. For
    fixed coefficients the active set has bounded size, independent of
    requested precision. Exhaustion of either guard declines the trial.
    """
    d = f.degree()
    if d < 1:
        return []
    upper = (mass(f) / f[d].abs_lower()).upper()
    if not upper.is_finite():
        raise Retry("indeterminate root bound in a band")
    e = max(0, exponent(upper)) + 1
    half = two(e)
    live = [acb(0)]
    roots = []
    for depth in range(e + 2 * bits + 16):
        next_cells = []
        for z in live:
            t = f(acb_poly([z, 2 * half]))
            if t[0].abs_lower() > mass(t.right_shift(1)):
                continue
            if depth >= bits:
                x = _disk(f, z, bits)
                if x is not None and half * 4 < two(exponent(z.abs_upper()) - bits):
                    if not any(x.overlaps(y) for y in roots):
                        roots.append(x)
                        if len(roots) == d:
                            return roots
                    continue
            for a in (-half, half):
                for b in (-half, half):
                    next_cells.append(z + acb(a / 2, b / 2))
        if not next_cells or len(next_cells) > d * (32 * d + 8) ** 2:
            break
        live = next_cells
        half *= two(-1)
    raise Retry("unresolved short-band subdivision")


def _isolate(f, bits):
    """Require d disjoint disks. Large-precision work has an explicit cap."""
    d = f.degree()
    if d == 0:
        return []
    if bits <= 240:
        try:
            seeds = f.roots(two(-bits - 10), maxprec=2 * ctx.prec)
        except (ValueError, OverflowError, ZeroDivisionError):
            seeds = ()
        roots = []
        for seed in seeds:
            x = _disk(f, seed.mid(), bits)
            if x is None or any(x.overlaps(y) for y in roots):
                break
            roots.append(x)
        if len(roots) == d:
            return roots
    return _subdivide(f, bits)


@dataclass(frozen=True)
class Circle:
    bands: Bands
    inner: tuple
    outer: tuple
    terms: tuple
    constant: acb
    n: int
    bound: arb | None
    sigma: arb
    transfer: arb | None
    derivative_limit: arb | None = None

    def log(self, z):
        total = self.constant
        inv = 1 / z
        for a, inside, sign in self.terms:
            total += sign * (1 - a * (inv if inside else z)).log()
        return total

    def distance(self, z):
        ans = arb(1)
        inv = 1 / z
        for a, inside, _ in self.terms:
            d = (1 - a * (inv if inside else z)).abs_lower()
            if d < ans:
                ans = d
        return ans


def _reduce(bands, precision):
    if band_factors.separate(bands.low, bands.high):
        return bands, (_isolate(bands.low, precision), _isolate(bands.high, precision))
    h, g, extra, cancel = band_factors.split(bands.low, bands.high, bands.period)

    def roots(f):
        xs = tuple(
            x for row, k in f.components() for x in _isolate(row, precision) for _ in range(k)
        )
        if len(xs) != f.degree:
            raise Retry("wrong degree after exact square-free factorization")
        return xs

    reduced = replace(
        bands, low=h.balls(), high=g.balls(), common=roots(extra), cancelled=cancel.balls()
    )
    return reduced, (roots(h), roots(g))


def _classify(bands, bits, factors, sigma=None, *, direct_bits=None):
    roots, terms, constants, counts, lower = [], [], [], [], []
    gap = arb(1)
    loss = arb(0)
    for sign, f, xs in ((1, bands.low, factors[0]), (-1, bands.high, factors[1])):
        constant = f[f.degree()]
        minimum = constant.abs_lower()
        radius = arb(1) if sigma is None else (-sign * sigma).exp()
        count = 0
        keep = []
        for x in xs:
            if x.abs_upper() < radius:
                inside, u = True, x
                minimum *= radius - x.abs_upper()
                count += 1
            elif x.abs_lower() > radius:
                inside, u = False, 1 / x
                minimum *= x.abs_lower() - radius
                constant *= -x
            else:
                raise Retry("band root touches the test circle")
            if inside == (sign == 1):
                keep.append(x)
            if sigma is None:
                clearance = (1 - u.abs_upper()).lower()
                if not clearance > 0:
                    raise Retry("band root too close to the circle")
                gap = min(gap, clearance)
                loss -= clearance.log()
            terms.append((u, inside, sign))
        constants.append(constant)
        counts.append(count)
        lower.append(minimum.lower())
        roots.append(tuple(keep))
    constant = _log(-constants[0] / constants[1])
    n = bands.shift + counts[1] - counts[0]
    if n < 2 or not constant.is_finite():
        raise Retry("degenerate middle group")
    if direct_bits is not None:
        # The side disks prove their own counts. No dominance test
        # at the classification radius is needed. The wider annulus
        # limits only the magnitudes used in the Taylor tail estimate.
        points, threshold = side.isolate(bands, factors, roots, n, direct_bits)
        return Circle(bands, *points, tuple(terms), constant, n, None, two(-2), None, threshold)
    lo, hi = mass(bands.low), mass(bands.high)
    if sigma is None:
        bound = (constant.abs_upper() + loss + len(terms) + 1).upper()
        if not 10 * bound < n * gap:
            raise Retry("insufficient annular clearance")
        sigma = gap / 3
        eta = (bound - n * sigma).exp()
    else:
        bound = None
        if not min(lower) > 0:
            raise Retry("unresolved annular dominance")
        inside_error = (-sigma * bands.shift).exp() * hi / lower[0]
        outside_error = (-sigma * (bands.shift - bands.low.degree())).exp() * lo / lower[1]
        eta = max(inside_error.upper(), outside_error.upper())
    transfer = (
        16 * eta * (bands.degree + 1) * bands.height / (-(-sigma).expm1() * bands.base)
    ).upper()
    if not (eta < two(-4) and transfer < two(-bits - 3)):
        raise Retry("uncertified inner or outer replacement")
    return Circle(bands, *roots, tuple(terms), constant, n, bound, sigma, transfer)


def _prepare(bands, bits, precision, p, accuracy):
    bands, factors = _reduce(bands, precision)

    def trial(sigma=None, direct=False):
        circle = _classify(
            bands, bits, factors, sigma, direct_bits=precision - 48 if direct else None
        )
        return circle, _deleted(circle), _cover(circle, p, accuracy)

    try:
        return trial()
    except Retry:
        pass
    # A simple or multiple zero on the circle can be kept in the middle
    # group. Test two separate radii for the low and high bands.
    width = two(-3)
    for sign, roots in zip((-1, 1), factors):
        for x in roots:
            gap = (sign * abs(x).log()).lower()
            if gap * bands.degree > 2:
                width = min(width, gap)
    for step in (0.75, 0.984375):
        try:
            return trial(width * step)
        except Retry:
            pass
    cutoff = arb(bands.degree).log() / bands.degree
    # A pole within O(log(n)/n) of the unit circle may be either a
    # middle or an end root. Try a fixed number of different assignments.
    seen = set()
    for weight in (1, 0.5, 1.5, 0.25, 2):
        sigma = cutoff * weight
        counts = tuple(
            sum(x.abs_upper() < (-sign * sigma).exp() for x in xs)
            for sign, xs in zip((1, -1), factors)
        )
        if counts in seen:
            continue
        seen.add(counts)
        try:
            return trial(sigma, direct=True)
        except Retry as exc:
            reason = exc
    raise reason


def _deleted(circle):
    """Locate the exact auxiliary factors of (1 - X**d) p."""
    d = circle.bands.period
    slots = set()
    for j in range(d):
        sine, cosine = (arb(2 * j) / d).sin_cos_pi()
        unit = acb(cosine, sine)
        if circle.bands.cancelled is not None and circle.bands.cancelled(unit).contains(0):
            # We count these below. Their count must be exactly the
            # degree of the known divisor of X**d - 1.
            continue
        w = circle.log(unit)
        k = (arb(j * circle.n) / d - w.imag / (2 * arb.pi())).unique_fmpz()
        if k is None or not w.real.contains(0):
            raise Retry("uncertified auxiliary slot")
        slots.add(int(k) % circle.n)
    cancel = circle.bands.cancelled
    if len(slots) != d - (cancel.degree() if cancel is not None else 0):
        raise Retry("coincident or unresolved auxiliary slots")
    return slots


def _local_radius(circle, w, z, target):
    """Certify a disk in the logarithmic coordinate including all cuts.

    For v in this disk the derivative of L(z exp(v)) is bounded by lip,
    the chosen principal logarithms are analytic, and all resulting roots
    stay inside the chosen annulus.
    """
    danger = arb(1)
    rate = arb(0)
    inv = 1 / z
    for a, inside, _ in circle.terms:
        u = a * (inv if inside else z)
        f = 1 - u
        distance = f.abs_lower() if f.real > 0 else abs(f.imag).lower()
        if not distance > 0:
            raise Retry("logarithm cut at a band seed")
        danger = max(danger, (u.abs_upper() / distance).upper())
        rate += u.abs_upper() / f.abs_lower()
    room = circle.n * circle.sigma - abs(w.real) - 2 * target
    if not room > 0:
        raise Retry("seed outside the middle annulus")
    for factor, mult in ((0.5, 5), (0.25, 2), (0.0625, 1.25)):
        lip = (rate * mult).upper()
        if not 2 * lip < circle.n:
            continue
        disk = min((factor / danger).lower(), (room / (lip + 1)).lower())
        if disk * circle.n > 8 * target:
            return (disk * (1 - lip / circle.n) - 2 * target / circle.n).lower(), 2 * target
    # In a narrow gap the unmodified map may even have derivative
    # close to -1. Invert its linearization first. For |v| <= a/danger
    # the variation of J'(v) from J'(0) is at most 2*a*rate.
    n = circle.n
    slope = _log_slope(circle, z)
    linear = (n - slope).abs_lower()
    if not (linear > 0 and rate > 0):
        raise Retry("singular logarithmic derivative")
    a = min(two(-3), (linear / (8 * rate)).lower())
    limit = circle.derivative_limit
    if limit is not None:
        a = min(a, ((limit - slope.abs_upper()) / (4 * rate)).lower())
    disk = min((a / danger).lower(), (room / (2 * rate + 1)).lower())
    if not disk * linear > 8 * target:
        raise Retry("middle-branch contraction")
    return (disk * linear / (2 * n)).lower(), (2 * n * target / linear).upper()


def _log_slope(circle, z):
    inv = 1 / z
    derivative = acb(0)
    for a, inside, sign in circle.terms:
        u = a * (inv if inside else z)
        derivative += (sign if inside else -sign) * u / (1 - u)
    return derivative


def _seed(circle, direction):
    if circle.bound is not None:
        return circle.log(direction).mid()
    # A vanishing factor in H pushes a root inward. A zero of G pushes
    # it outward. The corresponding logs are always the outer and inner
    # forms respectively, so damping their arguments gives both signs.
    total = circle.constant
    damping = 1 - arb(circle.n).log() / circle.n
    for a, inside, sign in circle.terms:
        total += sign * (1 - damping * a * (1 / direction if inside else direction)).log()
    if not total.is_finite():
        raise Retry("singular damped seed")
    return total.mid()


def _anchor(circle, direction, p):
    """Enclose w = L(z) at one phase via the disk contraction."""
    n = circle.n
    f, g = circle.bands.low, circle.bands.high
    df, dg = f.derivative(), g.derivative()
    w = _seed(circle, direction)
    target_bits = (p + 8) ** 2 // 2 if circle.bands.degree.bit_length() > 32 else p + 32
    target = two(-target_bits)
    for _ in range(12 + target_bits.bit_length()):
        z = direction * (w / n).exp()
        residual = w - circle.log(z)
        if residual.abs_upper() < target:
            if circle.bound is None:
                bound, error = _local_radius(circle, w, z, target)
            elif w.abs_upper() < circle.bound:
                bound, error = None, 2 * target
            else:
                break
            radius = arb(0, error)
            return direction * ((w + acb(radius, radius)) / n).exp(), bound
        if circle.bound is not None:
            slope = (circle.bands.shift + z * (dg(z) / g(z) - df(z) / f(z))) / n
        else:
            slope = 1 - _log_slope(circle, z) / n
        if not slope.abs_lower() > 0:
            break
        w = (w - residual / slope).mid()
        if not w.is_finite():
            break
    raise Retry("middle branch center")


def _coefficients(circle, z, delta, order, p):
    """Use the local variable z / z0 = 1 + delta*x, then revert t(x)."""
    if not order:
        return [_snap(z, p)]
    old = ctx.cap
    try:
        ctx.cap = order + 1
        x = acb_series([0, 1], order + 1)
        u = 1 + x * delta

        def log_increment(f):
            if not f.degree():
                return acb_series([], order + 1)
            h = f(acb_poly([z, z * delta]))
            a = acb_series(h.coeffs(), order + 1) / h[0]
            # This is the exact ratio evaluated at zero.
            a[0] = 1
            return a.log()

        y = log_increment(circle.bands.high) - log_increment(circle.bands.low)
        y = (u.log() * circle.bands.shift + y) / (circle.n * delta)
        y[0] = 0
        values = (1 + y.reversion() * delta) * z
        if values.prec < order + 1:
            raise Retry("short reverted series")
        return [_snap(values[k], p) for k in range(order + 1)]
    finally:
        ctx.cap = old


def _cover(circle, p, accuracy):
    """Dyadic intervals adapt to distance from the nearest short-band pole."""
    n = circle.n
    start = 0
    meta, data = [], []
    step = 2 * arb.pi() / n
    # A sublinear block length is needed for the constant asymptotic
    # Taylor order on every fixed pair of bands with positive clearance.
    maximum = 3 * n.bit_length() // 4 + 2
    previous = maximum
    guide = (6 * arb(n).log() / n).upper()
    while start < n:
        power = min(maximum, previous + 1, (n - start).bit_length() - 1)
        while True:
            half = (1 << power) // 2
            center = start + half
            sine, cosine = (arb(2 * center) / n).sin_cos_pi()
            direction = acb(cosine, sine)
            delta = step * half
            z = None
            if not half:
                order = 0
                break
            d = circle.distance(direction)
            # Analytically continue each logarithm locally. The larger
            # disk is justified by the logarithmic distance bound.
            if circle.bound is None:
                if 5 * delta > d + guide:
                    power -= 1
                    continue
                z, radius = _anchor(circle, direction, p)
            elif 20 * (circle.bound + 5 * len(circle.terms)) < n * d:
                radius = 9 * d / 10
            else:
                radius = 3 * d / 10
            q = (delta / radius).upper()
            if not 20 * q <= 7:
                power -= 1
                continue
            if not (q > 0 and q <= two(-1)):
                raise Retry("invalid analytic phase radius")
            order = max(0, int((accuracy + 2) / -math.log2(float(q))))
            while not 4 * q ** (order + 1) <= two(-accuracy):
                if order >= accuracy + 2:
                    raise Retry("unbounded phase order")
                order += 1
            break
        if z is None:
            z, _ = _anchor(circle, direction, p)
        end = start + (1 << power)
        meta.append((len(data), order, center, max(0, power - 1), end - start))
        with ctx.workprec(ctx.prec if circle.bands.degree.bit_length() > 32 else p + 76):
            data.extend(_coefficients(circle, z, acb(0, delta), order, p))
        previous = power
        start = end
    return n, meta, data


@lru_cache(maxsize=1)
def _evaluator():
    try:
        helper = blocks._library().certified_roots_band100
    except AttributeError:
        return None
    helper.argtypes = (ct.c_void_p,) * 3 + (ct.c_size_t,) * 3 + (ct.c_int,) * 2 + (ct.c_size_t,)
    helper.restype = ct.c_int
    return helper


def _evaluate(cover, p, table, native, accuracy, levels=8, minimum=192):
    n, meta, data = cover
    helper = _evaluator() if native and not table and p == 100 and accuracy <= 86 else None
    if helper and max(row[3] for row in meta) <= 22:
        values = np.empty((n, 4), dtype=np.int64)
        scales = np.zeros(n, dtype=np.int32)
        rows = np.asarray(meta, dtype=np.int64)
        coeffs = blocks._digits(data)
        if not helper(
            values.ctypes.data,
            rows.ctypes.data,
            coeffs.ctypes.data,
            n,
            len(rows),
            len(data),
            accuracy,
            levels,
            minimum,
        ):
            raise Retry("fixed-point band evaluation")
        return values, scales, "native100"
    mul = blocks._table_mult(n.bit_length()) if table else operator.mul
    values = []
    for off, d, center, shift, length in meta:
        for j in range(len(values), len(values) + length):
            t = j - center
            x, y = data[off + d]
            for k in range(d - 1, -1, -1):
                a, b = data[off + k]
                x, y = a + (mul(x, t) >> shift), b + (mul(y, t) >> shift)
            values.append((x, y))
    return values, [0] * n, "table" if table else "integer"


def _pack(circle, deleted, values, scales, p):
    outside = circle.inner + circle.outer + circle.bands.common
    extras = []
    exponents = []
    for z in outside:
        e = exponent(z.abs_upper()) + 1
        unit = z * two(-e)
        if not (unit.abs_lower() > two(-3) and unit.abs_upper() <= two(-1)):
            raise Retry("small-band normalization")
        extras.append(_snap(unit, p))
        exponents.append(e)
    if type(values) is np.ndarray:
        if deleted:
            keep = np.ones(len(values), dtype=bool)
            keep[list(deleted)] = False
            values, scales = values[keep], scales[keep]
        if outside:
            values = np.vstack((values, blocks._digits(extras)))
            scales = np.concatenate((scales, np.asarray(exponents, dtype=np.int32)))
    else:
        if deleted:
            values = [z for i, z in enumerate(values) if i not in deleted]
            scales = [0] * len(values)
        values.extend(extras)
        scales.extend(exponents)
    if len(values) != circle.bands.degree or len(scales) != len(values):
        raise Retry("incomplete band list")
    return PhasePoints(circle.bands.offset, values, scales, p)


def attempt(c, bits, *, table=False, native=True, limit=128):
    with precision_lock:
        bands = _bands(c, limit)
        if bands is None:
            return None
        t = bands.degree.bit_length()
        accuracy = bits + energy.reserve(bands.degree) + 7
        p = max(100, accuracy + (16 * (accuracy + 4)).bit_length())
        # For increasing degrees, allow polynomial guard precision on
        # the sublinear number of expansion centers and short polynomials.
        wide = t > 32
        work = (p + 32) ** 3 if wide else 2 * p + 96
        with ctx.workprec(work):
            circle, deleted, cover = _prepare(
                bands, bits, (p + 8) ** 2 if wide else p + 80, p, accuracy
            )
            meta = cover[1]
            values, scales, kernel = _evaluate(cover, p, table or t > 32, native, accuracy)
            roots = _pack(circle, deleted, values, scales, p)
            report = BandReport(
                (bands.low.degree(), bands.high.degree()),
                bands.period,
                (len(circle.inner), circle.n - len(deleted), len(circle.outer)),
                len(circle.bands.common),
                p,
                kernel,
                len(meta),
                len(cover[2]),
                max(row[1] for row in meta),
                ctx.prec,
                float(circle.sigma),
                None if circle.transfer is None else -exponent(circle.transfer),
                circle.bound is None,
            )
            eps = math.ldexp(1, -bits)
            return FiveStageResult(roots, eps, eps, "local", "roots-bands", report)
