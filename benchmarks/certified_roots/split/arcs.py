"""Certified continuation along angular progressions.

One analytic model supplies all slots in an arc. For a row with short
differences this may include many thousands of points. Dropped roots
of unity are identified by their exact slot numbers.
"""
from __future__ import annotations

import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
import math
from operator import index

import numpy as np
from flint import acb, acb_series, arb, ctx

from five_stage import FiveStageResult
from . import blocks, energy, ring
from .local import Retry, exponent, precision_lock, two
from .stride import differences
from .trinomial import PhasePoints, _snap


@dataclass(frozen=True)
class ArcReport:
    lag: int
    terms: int
    step: int
    max_residue: int
    height: float
    half_width: int
    radius: int
    order: int
    boxes: int
    precision: int
    kernel: str
    streamed: int
    vectorized: int


@lru_cache(maxsize=1)
def _native():
    try:
        f = blocks._library().certified_roots_arc100
    except (AttributeError, OSError):
        return None
    f.argtypes = (ct.c_void_p,) * 3 + (ct.c_size_t,) * 4 + (ct.c_int, ct.c_int, ct.c_void_p)
    f.restype = ct.c_int
    return f


@lru_cache(maxsize=1)
def _native_series():
    try:
        f = blocks._library().certified_roots_arc_models100
    except (AttributeError, OSError):
        return None
    f.argtypes = (ct.c_void_p,) * 5 + (ct.c_size_t,) * 4
    f.restype = ct.c_int
    return f


def _residue(k, q, m):
    return (q * k + m // 2) % m - m // 2


def shortest(m, powers, limit=None):
    """Minimize max(q, max_k |k q|_m) with exact integer comparisons.

    A running bound on q can terminate a search very early. In batches
    the loop works well also with two or more unrelated frequencies.
    """
    m = index(m)
    stop = min(m - 1, index(limit)) if limit is not None else m - 1
    if not 1 <= stop or m < 2:
        raise ValueError("expected a valid positive search range")
    ks = tuple(map(index, powers))
    if any(k < 0 or k > m for k in ks):
        raise ValueError("invalid exponent")
    best, which = m, 0
    if m > 1 << 31:
        # The general schedule can use a bounded number of short-table
        # products at each q. Avoid machine overflow at long indices.
        for q in range(1, stop + 1):
            if q >= best:
                break
            score = max(q, max((abs(_residue(k, q, m)) for k in ks), default=0))
            if score < best:
                best, which = score, q
        return which, best
    start = 1
    while start < best and start <= stop:
        end = min(best, stop + 1, start + 4096)
        q = np.arange(start, end, dtype=np.int64)
        score = q.copy()
        for k in ks:
            z = (k * q) % m
            np.maximum(score, np.minimum(z, m - z), out=score)
        j = int(np.argmin(score))
        if score[j] < best:
            best, which = int(score[j]), start + j
        start = end
    return which, best


def _normalized(row, lag, powers):
    """Build 1-X^m + sum c_k X^k at a known scale."""
    m = len(row) - 1 + lag
    c0 = acb(complex(row[0]))
    if lag:
        # D=1-X^lag. The high correction is allowed at k=m itself.
        lead = acb(complex(row[-1]))
        terms = []
        for k in powers:
            a = acb(complex(row[k])) if k < len(row) else acb(0)
            b = acb(complex(row[k - lag])) if k >= lag else acb(0)
            terms.append((k, (a - b) / c0))
        if row[0] != row[-1]:
            terms.append((m, (c0 - lead) / c0))
        return acb(1), 0, terms

    # Use an arbitrary polygon radius for the original sparse row.
    # Exact endpoint ratios avoid choosing a branch across a cut.
    z = -ring._ratio(row[0], row[-1])
    if z.imag.is_zero() and z.real < 0:
        sn, cs = (arb(1) / m).sin_cos_pi()
        W = acb(cs, sn) * (-z.real).root(m)
    else:
        W = z.root(m)
    if not W.is_finite() or not W.abs_lower() > 0:
        raise Retry("unresolved angular anchor")
    shift = exponent(W.abs_upper())
    norm = W * two(-shift)
    if not norm.abs_lower() >= arb("0.25") or not norm.abs_upper() <= 1:
        raise Retry("bad angular scale")
    return norm, shift, [(k, acb(complex(row[k])) * W**k / c0) for k in powers]


def _plan(m, q, terms, need, radius_bits):
    """Choose a dyadic half width. Authorize it only with ball arithmetic."""
    if not 1 <= q < m:
        raise ValueError("angular step must lie in [1,m)")
    turns = [(k, c, _residue(k, q, m)) for k, c in terms]
    peak = max(q, max((abs(r) for _, _, r in turns), default=0))
    height = sum((c.abs_upper() for _, c, _ in turns), arb(0))
    if not height < arb("0.5"):
        return None
    # Choose a product R*H with R a disk radius and H a half width.
    # The step angle must grow by at most one radian on the disk.
    angle = (2 * arb.pi()) / m
    r = max(0, (m // (6 * q)).bit_length() - 1)
    while r >= 1:
        unit = angle * (1 << r)
        if unit * q <= 1 and sum(
            (c.abs_upper() * (abs(s) * unit).exp() for _, c, s in turns), arb(0)
        ) <= arb("0.5"):
            break
        r -= 1
    if r < 1:
        raise Retry("step too large for continuation")
    if radius_bits is None:
        # Increasing this fraction shortens the final Horner loop.
        radius_bits = min(r, max(1, (need + 68) // 65, r // 6, r - 21 if r <= 26 else 1))
    if not 1 <= radius_bits <= r:
        raise ValueError("the requested radius exceeds the angular budget")
    width = r - radius_bits
    order = (need + 4 + radius_bits - 1) // radius_bits - 1
    return turns, peak, height, width, radius_bits, order


def _centers(m, q, width):
    """Enumerate the slots j=start+q*i, i=0,...,count-1 once."""
    H = 1 << width
    for a in range(q):
        for start in range(a, m, 2 * H * q):
            count = min(2 * H, (m - 1 - start) // q + 1)
            yield start, count


def _center_root(data, precision):
    # f(0,x)=exp(-x/2)-exp(x/2)+sum c_k exp(t_k*x).
    # Newton is a short proposal only. The contraction supplies both a
    # guaranteed retry and the enclosure of the true center value.
    unit = two(min(-precision - 20, 32 - ctx.prec))

    def evaluate(x):
        p = (x / 2).exp()
        f, d = 1 / p - p, -(1 / p + p) / 2
        for c, t, _ in data:
            u = c * (t * x).exp()
            f += u
            d += t * u
        return f, d

    for newton in (True, False):
        x = acb(0)
        for _ in range(12 if newton else 2 * (precision + 32)):
            if not x.abs_upper() <= 1:
                break
            f, d = evaluate(x)
            if f.abs_upper() <= unit:
                # |x-x*| <= |f|/(1-9/16) < 3 |f|.
                ball = arb(0, 3 * unit)
                return x + acb(ball, ball)
            x = (x - f / d if newton else x + f).mid()
    raise Retry("angular center enclosure")


def _series(m, q, turns, width, degree, center, anchor, precision):
    """Enclose the Taylor coefficients by formal Newton doubling.

    At each step the old prefix already encloses the exact solution
    through its last order. Overwrite only the new coefficients.
    """
    H = 1 << width
    unit = acb(0, 2 * arb.pi() / m)
    data = [
        (c * (unit * ((k * center) % m)).exp(), (arb(k) / m) - arb("0.5"), unit * (s * H))
        for k, c, s in turns
    ]
    coeffs = [_center_root(data, precision)]
    while len(coeffs) < degree + 1:
        size = min(2 * len(coeffs), degree + 1)
        x = acb_series(coeffs, prec=size)
        p = (x / 2).exp()
        a = 1 / p
        f, d = a - p, -(a + p) / 2
        for c, t, speed in data:
            h = (x * t + acb_series([0, speed], prec=size)).exp() * c
            f += h
            d += h * t
        diff = f / d
        coeffs.extend(-diff[j] for j in range(len(coeffs), size))
    phase = acb_series([unit * center, unit * (q * H)], prec=degree + 1)
    z = (acb_series(coeffs, prec=degree + 1) / m + phase).exp() * anchor
    return [_snap(z[j], precision) for j in range(degree + 1)]


def _fast_models(m, q, turns, width, order, anchor, rows, need):
    """Use only the angular base and the term descriptors from Arb."""
    if ((m << 22) + (1 << 37)) << need > m << 100:
        return None
    f = _native_series()
    if not f or len(turns) + 2 > 64 or order > 64:
        return None
    scale = (2 * arb.pi() * (1 << width)) / m
    if not all(abs(r) * scale <= 1 for _, _, r in turns):
        return None
    terms = [(0, acb(1), 0), (m, acb(-1), 0), *turns, (1, anchor, q)]
    powers = blocks._digits(
        _snap((acb(0, 2 * arb.pi() * (1 << j) / m)).exp(), 100) for j in range((m - 1).bit_length())
    )
    spec = []
    for i, (k, c, r) in enumerate(terms):
        t = arb(k) / m - (arb("0.5") if i < len(terms) - 1 else 0)
        spec.extend((_snap(c, 100), _snap(acb(t, r * scale), 100)))
    params = blocks._digits(spec)
    exps = np.asarray([k for k, _, _ in terms], np.uint32)
    centers = np.asarray([start + q * (count // 2) for start, count in rows], np.uint32)
    values = np.empty((len(rows), order + 1, 4), np.int64)
    args = (values, centers, powers, params, exps)
    if f(*(a.ctypes.data for a in args), m, len(terms) - 1, len(rows), order):
        return values
    return None


def _portable(rows, models, width, table, m):
    from operator import mul as product

    mul = blocks._table_mult(m.bit_length()) if table else product
    points = []
    for (_, count), poly in zip(rows, models):
        for i in range(count):
            u = i - count // 2
            x, y = poly[-1]
            for a, b in reversed(poly[:-1]):
                x = a + (mul(u, x) >> width)
                y = b + (mul(u, y) >> width)
            points.append((x, y))
    return points


def _emit(rows, models, width, p, m, lag, q, table, native, need, stream):
    stats = np.zeros(3, np.uint64)
    count = len(rows)
    degree = len(models[0]) - 1
    f = _native() if native and not table and p == 100 and width <= 21 and degree <= 96 else None
    if f:
        coords = np.empty((m, 4), np.int64)
        sizes = np.asarray([n for _, n in rows], np.uint32)
        fast = isinstance(models, np.ndarray)
        values = models if fast else blocks._digits(v for poly in models for v in poly)
        if not f(
            coords.ctypes.data,
            sizes.ctypes.data,
            values.ctypes.data,
            m,
            count,
            degree,
            width,
            need,
            stream,
            stats.ctypes.data,
        ):
            raise Retry("angular interpolation range")
        kind = "series100" if fast else "native100"
    else:
        coords = _portable(rows, models, width, table, m)
        kind = "table" if table else "integer"
    if lag:
        # A root of D is exactly slot j whenever j is divisible by m/lag.
        # Compute the positions using the same progression layout as rows.
        jump = m // lag
        erase = []
        # Return each sequence j = a + q*i, in order of a, then i.
        complete, extra = divmod(m, q)
        for j in range(0, m, jump):
            i, a = divmod(j, q)
            erase.append(complete * a + min(a, extra) + i)
        # Move valid members of the suffix to any holes before the suffix.
        end = m - lag
        suffix = {i for i in erase if i >= end}
        total = end
        for i in erase:
            if i < end:
                while total in suffix:
                    total += 1
                coords[i] = coords[total]
                total += 1
        coords = coords[:end]
    return coords, kind, int(stats[1] + stats[2]), int(stats[2])


def _models(row, lag, powers, m, q, bits, radius_bits, limit, fast):
    anchor, shift, terms = _normalized(row, lag, powers)
    need = bits + energy.reserve(m - lag) + 8
    plan = _plan(m, q, terms, need, radius_bits)
    if plan is None:
        return None
    turns, peak, height, width, radius_bits, order = plan
    p = max(100, need + (order + 1).bit_length() + 3)
    if p > ctx.prec - 48:
        raise Retry("angular working precision")
    if limit is not None and (m // (2 << width) + q) * (len(terms) + 2) > limit:
        return None
    rows = list(_centers(m, q, width))
    if fast and p == 100 and width <= 21 and _native():
        models = _fast_models(m, q, turns, width, order, anchor, rows, need)
        if models is not None:
            return (
                rows,
                models,
                p,
                shift,
                width,
                radius_bits,
                order,
                peak,
                float(height),
                len(turns),
            )
        if limit is not None:
            return None
    oldcap = ctx.cap
    try:
        ctx.cap = order + 1
        models = [
            _series(m, q, turns, width, order, start + q * (count // 2), anchor, p)
            for start, count in rows
        ]
    finally:
        ctx.cap = oldcap
    return rows, models, p, shift, width, radius_bits, order, peak, float(height), len(turns)


def attempt(
    c, bits, *, lag=1, step=None, table=False, native=True, radius_bits=None, limit=None, stream=2
):
    """Try a small variation after multiplication by 1-X^lag.

    Use lag=0 for a sparse polygon with arbitrary endpoint magnitudes.
    A positive lag requires (degree+lag) divisible by lag. The phase
    search can use a caller-supplied step. Precision checks and the
    analytic continuation budget are independent of the search method.
    """
    lag = index(lag)
    if lag < 0:
        raise ValueError("lag must be nonnegative")
    if radius_bits is not None:
        radius_bits = index(radius_bits)
    if len(c) < 3:
        return None
    offset = 0 if c[0] else int(np.argmax(c != 0))
    row = c[offset:]
    n = len(row) - 1
    m = n + lag
    if n < 2 or (lag and n % lag):
        return None
    if limit is not None and len(row) >= lag + 100:
        if np.count_nonzero(row[lag : lag + 100] != row[:100] if lag else row[:100]) > 64:
            return None
    if lag == 1:
        ids = np.flatnonzero(row[1:] != row[:-1]) + 1
    elif lag:
        ids = differences(row, (lag,))[1:-1]
    else:
        ids = np.flatnonzero(row)[1:-1]
    if limit is not None and not 2 <= len(ids) <= 60:
        return None
    powers = tuple(map(int, ids))
    native = native and m <= 1 << 31
    table = table or m > 1 << 31
    if step is None:
        q, _ = shortest(m, powers, 4096 if limit is not None else None)
    else:
        q = index(step)
        if not 1 <= q < m:
            raise ValueError("step must be positive and smaller than the auxiliary degree")
    with precision_lock:
        for guard in (96, 256, 1024):
            try:
                with ctx.workprec(max(100, bits + energy.reserve(n) + 32) + guard):
                    data = _models(
                        row, lag, powers, m, q, bits, radius_bits, limit, native and not table
                    )
                break
            except Retry:
                if guard == 1024:
                    raise
    if data is None:
        return None
    rows, models, p, shift, width, rb, order, peak, height, k = data
    coords, kind, streamed, vectorized = _emit(
        rows, models, width, p, m, lag, q, table, native, bits + energy.reserve(n) + 8, stream
    )
    scales = np.full(n, shift, np.int32) if isinstance(coords, np.ndarray) else [shift] * n
    result = PhasePoints(offset, coords, scales, p)
    report = ArcReport(
        lag,
        k,
        q,
        peak,
        height,
        1 << width,
        1 << rb,
        order,
        len(rows),
        p,
        kind,
        streamed,
        vectorized,
    )
    eps = math.ldexp(1.0, -bits)
    return FiveStageResult(result, eps, eps, "local", "roots-continuation", report)
