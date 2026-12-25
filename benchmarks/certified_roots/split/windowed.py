"""Independent finite solver using only endpoint strips and transformed packets.

The certificate follows from the forward error of the integer transform,
Rouche disks for this one polynomial, and a bound on moving all its roots.
It never forms a product of the output factors. The default transform
avoids the inverse. The optional balanced, Fold and Schur paths audit the
inverse error of its shorter grid.
Cyclic convolutions construct each ring of Taylor models. Numerical proposals
and the search order are expendable. An incomplete cover raises Retry.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from functools import lru_cache
from math import frexp, lcm
from operator import index

from flint import acb, acb_poly, arb, ctx
import numpy as np

from five_stage import FiveStageResult
from select_roots import _inputs

from . import packets
from .balance import Stats as AngularStats
from .charts import fixed, lift
from .energy import reserve
from .local import Retry, exponent, precision_lock, two
from .recovery import _merge


@dataclass(frozen=True)
class Budget:
    precision: int
    mesh_bits: int
    root_bits: int
    radius_bits: int
    height: arb
    error: arb
    floor: arb
    shift: acb
    norm_bound: arb
    envelope_bound: arb
    angular: AngularStats | None = None


@dataclass
class Profile:
    charts: int = 0
    rows: int = 0
    convolutions: int = 0
    mask_entries: int = 0
    skipped: int = 0
    witnesses: int = 0
    candidates: int = 0
    attempts: int = 0
    phases: int = 0
    max_degree: int = 0


@dataclass(frozen=True)
class Certificate:
    budget: Budget
    profile: Profile
    sample_count: int
    transform_precision: int


@lru_cache(maxsize=64)
def _checked_phases(length: int, width: int, bits: int):
    """Check every constant of this butterfly level or short axis once."""
    with precision_lock, ctx.workprec(bits + 64):
        factor = arb(width).sqrt()
        for k, xy in enumerate(packets._phases(length, width, bits)):
            ref = packets._phase(k, length) / factor
            if not abs(lift(xy, bits) - ref) <= two(2 - bits):
                raise Retry("uncertain transform phase")
    return True


def forward_error(s, total_norm, profile):
    """Physical coefficient 2-norm bound. Use within the working precision.

    This applies to a surrogate just computed by packets.encode with the
    standard grid rounds. It is not an authenticator for supplied samples.
    """
    bound = arb(0)
    bits = s.precision - 32
    for band in s.bands:
        m = len(band.samples)
        w = band.window
        if not (0 < w.left and w.right < s.n and w.right - w.left < m):
            raise Retry("window overlap or endpoint guard")
        eta = two(1 - band.mesh_exponent) * arb(m).sqrt()
        error = eta
        for size in band.axes:
            levels = (
                [(size, size)]
                if size & (size - 1)
                else [(1 << j, 2) for j in range(1, size.bit_length())]
            )
            for length, width in levels:
                _checked_phases(length, width, bits)
                profile.phases += length
                error += two(2 - bits) * width * (total_norm + error) + eta
        # The taper followed by restriction to a single unaliased copy
        # has operator norm <= 1. Sum over windows for the possible overlaps.
        bound += error
    return bound.upper()


def _ceil(v):
    """Integer k with 2**k strictly larger than v > 0."""
    return exponent(v.upper())


def _bound(
    row,
    bits,
    level,
    shifted,
    profile,
    *,
    balanced=False,
    folded=False,
    schur=False,
    characters=False,
):
    n = len(row) - 1
    # Work in the original absolute scale. No floating-point norm,
    # exponent or endpoint ratio is used to certify the row.
    x = [acb(complex(z)) for z in row]
    norm = sum((abs(a) ** 2 for a in x), arb(0)).sqrt()
    floor = abs(x[0]).min(abs(x[-1])).lower()
    if not (floor > 0 and norm.is_finite()):
        raise Retry("endpoints not bounded away from zero")
    size = max(1, _ceil(norm / floor))
    mesh_bits = bits + level + size + (n.bit_length() + 1) // 2 + 10
    root_bits = bits + reserve(n) + size + 6
    radius_bits = root_bits + 6
    precision = max(160, 2 * size + radius_bits + level + n.bit_length() + 72)
    # The shared low-end shift breaks many exact multiplicities. A proof
    # needs no simplicity assumption. Inconclusive disks cause a decline.
    shift = acb(0)
    if shifted:
        t = two(_ceil(floor) - bits - 7)
        shift = acb(t, t / 2)
    with ctx.workprec(precision):
        stats = None
        if balanced or folded or schur or characters:
            from .balance import encode

            scale = exponent(floor.min(norm / arb(n + 1).sqrt()).lower()) - 1
            s, peak, stats = encode(
                row, bits, scale, precision, folded=folded, schur=schur, characters=characters
            )
            mesh_bits = stats.mesh
            maximum = (peak + abs(shift)).upper()
            diff = (peak * arb(n + 1).sqrt() + abs(shift)).upper()
        else:
            s = packets.encode(
                row,
                bits=mesh_bits,
                q=1 << min(6, max(0, ((n + 1) // 32).bit_length() - 1)),
                extra=0,
                compact=True,
                odd=(),
                precision=precision,
                rnd=packets.Rounding(mode="nearest"),
            )
            diff = (forward_error(s, norm.upper(), profile) + abs(shift)).upper()
            maximum = diff
        height = (norm + diff).upper()
        if not (maximum <= two(-bits - 2) * floor and diff <= two(-bits - 2) * norm):
            raise Retry("sample perturbation too large")
        # Cauchy's estimate bounds the ideal root moduli from below.
        inv = (1 + height / (floor - maximum)).upper()
        delta = (2 * n * arb(n + 1).sqrt() * inv * two(-root_bits)).upper()
        if not delta < 1:
            raise Retry("root precision insufficient")

        def combine(amount, scale):
            return ((1 + delta) * (amount / scale) + delta).upper()

        cn = combine(diff, norm.lower())
        ce = combine(maximum, floor)
        if not (cn <= two(-bits) and ce <= two(-bits)):
            raise Retry("combined coefficient estimate too large")
        work = Budget(
            precision, mesh_bits, root_bits, radius_bits, height, diff, floor, shift, cn, ce, stats
        )
        return s, work


@dataclass(frozen=True)
class Ring:
    rho: arb
    sigma: int
    count: int
    degree: int
    error: arb
    reverse: bool


def _ring(s, work, reverse, sigma, last, margin):
    rho = 1 - arb((1 if last else 3, -1)) / sigma
    # On |v| <= 7/10 the Cauchy tail is bounded by the first term
    # of a geometric series divided by one minus its ratio.
    n = s.n
    radius = arb(3) / 2 if not last else arb(max(3, 48 * sigma // n))
    budget = two(_ceil(work.floor) - work.radius_bits - 16 - margin)
    r = arb(7) / (10 * radius)
    sup = work.height * arb(n + 1).sqrt() * (rho + radius / sigma).max(arb(1)) ** n
    bound = sup / (1 - r) * r
    d = 0
    while d < n and not bound < budget / 4:
        d += 1
        bound *= r
    return Ring(rho, sigma, 8 * sigma, d, budget, reverse)


def _mask(w, peak, m, size, ring, bands):
    """Keep differences at distance < cut from the center of the grid.

    Bound all dropped individual values on |v| <= 3/4. The sum of their
    Taylor terms through any degree on |v| <= 7/10 costs at most 15 times
    this uniform bound. The 1/sqrt(m) normalization is included here.
    """
    outer = ring.rho + arb(3) / (4 * ring.sigma)
    radius = outer.max(arb(1))
    factor = peak * arb(m).sqrt() * outer**w.left * radius ** (w.right - w.left)
    target = ring.error / (32 * bands)

    def negligible(d):
        gap = arb(4 * d) / size - (1 - ring.rho) - arb(3) / (4 * ring.sigma)
        bound = arb(w.length + w.h)
        if gap > 0:
            t = (1 + radius) / gap
            bound = bound.min(t) * (t / w.b).min(arb(1)) ** w.q
            if w.extra:
                bound *= (t / w.a).min(arb(1)) ** w.extra
        return bound * factor <= target

    lo, hi = -1, size // 2 + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if negligible(mid):
            hi = mid
        else:
            lo = mid
    return hi


def _sweep(taps, first, width, ring):
    """Stream the angular Fourier rows of sum_k taps[k] Z**(first+k).

    Fold only at the common grid. Its value at j is the Taylor coefficient
    about omega_j * rho in the coordinate omega_j*(rho+v/sigma).
    """
    rho = ring.rho
    row = [t * rho ** (i + first) for i, t in enumerate(taps)]
    high = first + len(row)
    for j in range(ring.degree + 1):
        folded = [acb(0)] * width
        start = max(j, first)
        for i in range(start, high):
            folded[i % width] += row[i - first]
        yield acb.dft(folded, inverse=True)
        if j != ring.degree:
            factor = 1 / ((j + 1) * ring.sigma * rho)
            for i in range(max(j + 1, first), high):
                row[i - first] *= (i - j) * factor


def _direct(s, work, ring):
    left, right = [acb(x) for x in s.low], [acb(x) for x in s.high]
    left[0] += work.shift
    if ring.reverse:
        left, right = right[::-1], left[::-1]
    m = ring.count
    u = _sweep(left, 0, m, ring)
    v = _sweep(right, s.n + 1 - len(right), m, ring)
    for x, y in zip(u, v, strict=True):
        yield [(p + q) * m for p, q in zip(x, y, strict=True)]


def _window(s, band, ring, profile):
    """Cyclic convolution of samples with one fixed geometric kernel per order.

    The positive FFTs are applied to the window's predetermined Taylor
    weights. No call applies a transform to the band of samples here.
    """
    w = band.window.reflected(s.n) if ring.reverse else band.window
    m = len(band.samples)
    # For a ternary CRT axis the common angular grid can be three times
    # the ring size. The dyadic case still takes max(count,m).
    h = lcm(ring.count, m)
    if h > 3 * max(ring.count, m):
        raise Retry("incompatible angular grids")
    cut = _mask(w, arb((band.height_squared, -2 * band.exponent)).sqrt(), m, h, ring, len(s.bands))
    profile.mask_entries += h
    profile.skipped += h - min(h, max(0, 2 * cut - 1))
    if not cut:
        return None
    samples = [acb(0)] * h
    factor = h / arb(m).sqrt()
    for j, data in enumerate(band.samples):
        value = factor * lift(data, band.exponent)
        if ring.reverse:
            value *= packets._phase(-j * s.n, m)
            j = (-j) % m
        samples[j * (h // m)] = value
    a = acb_poly(samples)
    weights, shift = w.coefficients()
    taps = [arb((x, -shift)) for x in weights]

    def rows():
        stop = h - cut + 1
        for y in _sweep(taps, w.left, h, ring):
            if cut < stop:
                y[cut:stop] = [acb(0)] * (stop - cut)
            q = a * acb_poly(y)
            profile.convolutions += 1
            yield [q[j] + q[j + h] for j in range(0, h, h // ring.count)]

    return rows()


def _models(s, work, ring, profile):
    streams = [_direct(s, work, ring)]
    for band in s.bands:
        field = _window(s, band, ring, profile)
        if field is not None:
            streams.append(field)
    profile.rows += 1
    profile.charts += ring.count
    profile.max_degree = max(profile.max_degree, ring.degree)
    table = [[] for _ in range(ring.count)]
    for batch in zip(*streams, strict=True):
        for row, terms in zip(table, zip(*batch, strict=True), strict=True):
            row.append(sum(terms))
    for i, row in enumerate(table):
        yield packets._phase(i, ring.count), acb_poly(row)


def _proposals(values, order):
    """Small companion solves are hints only. Keep the whole chart for proof."""
    c = np.asarray([complex(a) for a in values], dtype=np.complex128)
    with np.errstate(all="ignore"):
        scale = np.max(np.abs(c))
        if not np.isfinite(scale) or scale <= 0:
            return ()
        c /= scale
        t = np.abs(c) * 0.70 ** np.arange(len(c))
        if t[0] > t[1:].sum():
            return ()
        relevant = np.flatnonzero(t > 2.0**-52 * np.max(t))
        if not relevant.size:
            return ()
        j = min(order, int(relevant[-1]))
        if j == 0:
            return ()
        try:
            raw = np.polynomial.polynomial.polyroots(c[: j + 1])
        except (np.linalg.LinAlgError, FloatingPointError):
            return ()
        return raw[np.abs(raw) < 0.81]


def _witness(f, df, seed, omega, curvature, work, ring):
    v = acb(complex(seed))
    # Bounded Newton iteration on this local chart. Use exact centers
    # between iterations, so that poor contractions cannot widen a disk.
    for _ in range(12):
        slope = df(v)
        if not slope.is_finite() or slope.contains(0):
            return None
        step = (f(v) / slope).mid()
        v = (v - step).mid()
        if not v.is_finite() or not abs(v) < 1:
            return None
        if abs(step) < two(-work.radius_bits - 10):
            break
    z = omega * (ring.rho + v / ring.sigma)
    radius = two(-work.radius_bits) * ring.sigma
    if ring.reverse:
        # Recovery of a root outside the unit circle magnifies this
        # uncertainty. The final inclusion below checks the actual effect.
        radius *= abs(z).lower().min(arb(1)) ** 2
        radius = radius.lower()
    if not (radius > 0 and abs(v) + radius < arb(7) / 10):
        return None
    # On this circle the linear term strictly dominates the intercept,
    # every higher order term, and the error between this Taylor model
    # and the common polynomial represented by the samples.
    if not (abs(f(v)) + radius**2 * curvature + ring.error < radius * abs(df(v))):
        return None
    square = acb(arb(0, radius), arb(0, radius))
    box = z + omega * square / ring.sigma
    if ring.reverse:
        if box.contains(0):
            return None
        box = 1 / box
    if not box.is_finite():
        return None
    point = fixed(box, work.root_bits + 4)
    if abs(box - lift(point, work.root_bits + 4)) <= two(-work.root_bits):
        return point
    return None


def _discover(s, work, ring, profile, order):
    for omega, f in _models(s, work, ring, profile):
        if f.degree() < 1:
            continue
        values = f.coeffs()
        seeds = _proposals(values, order)
        if not len(seeds):
            continue
        df = f.derivative()
        curvature = arb(0)
        for j in range(len(values) - 1, 1, -1):
            curvature = curvature * arb(7) / 10 + (j * (j - 1) // 2) * abs(values[j])
        for u in seeds:
            profile.candidates += 1
            point = _witness(f, df, u, omega, curvature, work, ring)
            if point is not None:
                profile.witnesses += 1
                yield point


def _cover(s, work, profile, order, margin, *, align_to=1):
    # Ordinary annuli in both orientations. Processing the largest scales
    # first permits a safe early exit as soon as there is a complete cover.
    last = 1 << max(1, ((s.n - 1) // max(6, s.n.bit_length())).bit_length())
    found = []
    stages = [(last, True)]
    j = last
    while j >= 2:
        stages.append((j, False))
        j //= 2
    for sigma, final in stages:
        for reverse in (False, True):
            ring = _ring(s, work, reverse, sigma, final, margin)
            if align_to > 1:
                # A single CRT grid may have a large odd part. Round the
                # chart count up to a multiple of its length, so that the
                # common convolution grid stays small. All radii are unchanged.
                count = -(-ring.count // align_to) * align_to
                ring = replace(ring, count=count)
            found.extend(_discover(s, work, ring, profile, order))
            if len(found) < s.n:
                continue
            # A cell edge has length 16 times the proven root error,
            # including conversion to the dyadic coordinates. Returned
            # cells have Chebyshev distance at least two.
            unique = _merge(found, s.n, 8)
            if len(unique) == s.n:
                return unique
            if len(unique) > s.n:
                raise ArithmeticError("inconsistent disk count")
    raise Retry(f"covered {len(_merge(found, s.n, 8))} of {s.n} roots")


def _float_bound(x):
    from verify_roots import _upper

    return _upper(x)


def solve(
    a,
    tolerance=1e-10,
    *,
    shift=None,
    order=26,
    profile=None,
    balanced=False,
    folded=False,
    schur=False,
    characters=False,
):
    """Attempt a complete packet solve with a deterministic certificate.

    Use balanced=True for iterative search, folded=True for the dyadic rule,
    or schur=True for causal Schur rounding. All three audit the inverse.
    With characters=True the phase table has a uniform analytic bound.
    With shift=None start at zero shift, retry once with a small constant
    shift. Force either choice via a bool. If no complete set of separated
    witnesses is found, raise Retry. This experimental path has no calls to
    the ordinary solver, the product verifier, or a global companion solve.
    """
    if sum(map(bool, (balanced, folded, schur, characters))) > 1:
        raise ValueError("choose only one quantizer")
    a, tol = _inputs(a, tolerance)
    bits = 1 - frexp(tol)[1]
    if not 1 <= bits <= 1074 or not (shift is None or isinstance(shift, bool)):
        raise ValueError("expected a positive accuracy in bits and a Boolean shift")
    order = index(order)
    if not 1 <= order <= 64:
        raise ValueError("the local proposal order must be in [1,64]")
    start = int(np.flatnonzero(a)[0])
    row = a[start:]
    if len(row) < 4:
        raise ValueError("packet solver requires degree >= 3 after removing origin factors")
    profile = Profile() if profile is None else profile
    with precision_lock, ctx.workprec(160):
        for moved in (False, True) if shift is None else (bool(shift),):
            profile.attempts += 1
            try:
                s, work = _bound(
                    row,
                    bits,
                    int(moved) * 12,
                    moved,
                    profile,
                    balanced=balanced,
                    folded=folded,
                    schur=schur,
                    characters=characters,
                )
                with ctx.workprec(work.precision):
                    coords = _cover(
                        s, work, profile, min(64, order + int(moved) * 12), (bits + 16) * int(moved)
                    )
                    roots = [acb(0)] * start + [lift(p, work.root_bits + 4) for p in coords]
                    if not all(z.is_exact() and z.is_finite() for z in roots):
                        raise Retry("non-dyadic root")
                    samples = sum(len(b.samples) for b in s.bands)
                    report = Certificate(
                        work,
                        profile,
                        samples,
                        s.precision
                        if (balanced or folded or schur or characters)
                        else s.precision - 32,
                    )
                    n_bound = _float_bound(work.norm_bound)
                    e_bound = _float_bound(work.envelope_bound)
                    if not (n_bound <= tol and e_bound <= tol):
                        raise Retry("binary64 report cannot express the error bound")
                    name = (
                        "roots-characters"
                        if characters
                        else "roots-schur"
                        if schur
                        else "roots-fold"
                        if folded
                        else "roots-balanced"
                        if balanced
                        else "roots-window"
                    )
                    return FiveStageResult(roots, n_bound, e_bound, "local", name, report)
            except Retry as exc:
                failure = exc
        raise failure
