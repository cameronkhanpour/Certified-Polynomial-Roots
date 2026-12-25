"""Deterministic, checked quantization for the angular readout experiment.

All grid decisions use fast floating point proposals. audit() independently
encloses the inverse images of the actual grid integers with Arb. No claim
that the finite iteration cap finds a witness on arbitrary rows.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import frexp, inf, nextafter
from operator import index

import numpy as np
from flint import acb, arb, ctx

from .local import Retry, precision_lock


@dataclass(frozen=True)
class Angular:
    real: np.ndarray
    imag: np.ndarray
    fraction_bits: int
    iteration: int
    estimated: float | None

    def dyadic(self):
        """Binary64 diagnostic for the small-integer proposal path."""
        if self.real.dtype == np.dtype(object):
            raise OverflowError("use symbols() to retain the full integer parts")
        return (self.real.astype(float) + 1j * self.imag.astype(float)) * (
            2.0**-self.fraction_bits
        )

    def symbols(self):
        return zip(self.real, self.imag)


def _offsets(n):
    """Fixed permutation of grid addresses by a SplitMix64 finalizer."""
    u = np.arange(2 * n, dtype=np.uint64) + np.uint64(0x9E3779B97F4A7C15)
    u = (u ^ (u >> 30)) * np.uint64(0xBF58476D1CE4E5B9)
    u = (u ^ (u >> 27)) * np.uint64(0x94D049BB133111EB)
    u ^= u >> 31
    a = ((u >> 12).astype(float) + 0.5) * 2.0**-52 - 0.5
    return a[:n] + 1j * a[n:]


def _row(x):
    x = np.asarray(x, dtype=np.complex128)
    if x.ndim != 1 or not x.size or not np.all(np.isfinite(x)):
        raise ValueError("expected a finite nonempty coefficient vector")
    return x


def _order(n):
    """Permutation of an interval by restricting a quadratic permutation.

    i(2i+1)-j(2j+1) = (i-j)(2i+2j+1) has the valuation of i-j.
    """
    k = 1 << (int(n) - 1).bit_length()
    u = np.arange(k, dtype=np.uint64)
    u = ((2 * u + 1) * u) & (k - 1)
    return u[u < n].astype(np.intp, copy=False)


def _steer(z, tone):
    """Choose the rounding phase to cancel one Fourier coefficient.

    In exact arithmetic the error in that one coefficient after rounding
    is <= 1/sqrt(2*n). Every other error is checked separately. Subsequent
    corrections can move the steered coefficient, so never reuse its bound.
    """
    n = len(z)
    tone = index(tone)
    if not 0 <= tone < n:
        raise ValueError("invalid frequency")
    order = _order(n)
    shift = np.empty_like(z)
    if (4 * tone) % n == 0:
        phase = np.array([1.0, 1j, -1.0, -1j])[(order * (4 * tone // n)) & 3]
        # Remove large integers before the prefix sum for accuracy.
        tail = (z[order] - np.rint(z[order])) * phase.conj()
        walk = np.cumsum(tail)
        shift[order[0]] = 0
        shift[order[1:]] = (walk[:-1] - np.rint(walk[:-1])) * phase[1:]
    else:
        phase = np.exp((2j * np.pi / n) * ((tone * order) % n))
        carry = 0j
        for i, u in zip(order, phase):
            shift[i] = u * carry
            w = z[i] + shift[i]
            carry = u.conjugate() * (w - np.rint(w))
    return shift


def propose(x, bits, *, limit=2.0, rounds=12):
    """Reduce large errors after inversion in units of one grid step.

    Iteration 0 is nearest rounding. Other attempts use deterministic
    offsets and input-dependent corrections. The returned estimate
    is used for ranking proposals only.
    """
    return _search(x, bits, limit, rounds, steer=True)


def _search(x, bits, limit, rounds, *, steer):
    bits, rounds = index(bits), index(rounds)
    if not 0 <= bits <= 50 or not 0 < limit < inf or rounds < 0:
        raise ValueError("invalid balancing parameter")
    x = _row(x)
    scaled = x * (1 << bits)
    z = np.fft.ifft(scaled, norm="ortho")
    best = None
    shift = 0
    updates = 0
    last_tone = None
    for t in range(rounds + 1):
        w = z + shift
        if not np.max(np.abs(w)) < (1 << 52):
            raise Retry("angular grid exceeds binary64 integer range")
        q = np.rint(w.real) + 1j * np.rint(w.imag)
        error = np.fft.fft(q, norm="ortho") - scaled
        mags = np.abs(error)
        score = float(mags.max())
        if best is None or score < best.estimated:
            best = Angular(q.real.astype(np.int64), q.imag.astype(np.int64), bits, t, score)
        if score <= 0.97 * limit or t == rounds:
            break
        if t == 0:
            shift = _offsets(len(x))
        elif score > 2 * limit and (t <= 4 or steer):
            tone = int(mags.argmax())
            if steer and tone != last_tone:
                shift = _steer(z, tone)
                last_tone = tone
            else:
                shift = 1j * np.roll(shift, tone | 1)
                last_tone = None
            updates = 0
        else:
            # Relax the inner target as the active set shrinks. Keeping
            # too many rows active at the end can lead to a two-cycle.
            target = limit * (0.75 + 0.20 * min(updates / 6.0, 1.0))
            deficit = error * (1 - target / np.maximum(mags, target))
            shift -= np.fft.ifft(deficit, norm="ortho")
            updates += 1
    return best


def audit(x, data, *, precision=160):
    """Return an outward bound for max |F* y-x| / step, using exact inputs."""
    return interval(x, data, precision=precision)[1]


def interval(x, data, *, precision=160):
    """Enclose the actual inverse error from both sides with Arb."""
    x = _row(x)
    if len(x) != len(data.real) or len(x) != len(data.imag):
        raise ValueError("mismatched grid and coefficient lengths")
    with precision_lock, ctx.workprec(index(precision)):
        spectrum = acb.dft([acb(index(a), index(b)) for a, b in data.symbols()])
        scale = 1 / arb(len(x)).sqrt()
        step = arb((1, index(data.fraction_bits)))
        low, high = arb(0), arb(0)
        for z, value in zip(spectrum, x):
            err = abs(z * scale - acb(float(value.real), float(value.imag)) * step)
            if not err.is_finite():
                raise Retry("indeterminate inverse transform")
            high = high.max(err.upper())
            low = low.max(err.lower())
        return max(0.0, nextafter(float(low.lower()), -inf)), nextafter(float(high.upper()), inf)


def separate(x, bits, precision):
    """Preserve wide integer parts outside the floating point search.

    Only the fractional parts are passed through binary64 transforms.
    Even an ambiguous midpoint at a grid boundary cannot invalidate the
    result because the final audit uses the unsplit exact input.
    """
    with precision_lock, ctx.workprec(precision):
        w = acb.dft([acb(float(z.real), float(z.imag)) for z in x], inverse=True)
        scale = arb(len(x)).sqrt() * arb((1, bits))
        whole = np.empty((2, len(x)), dtype=object)
        frac = np.empty((2, len(x)), dtype=float)
        for i, z in enumerate(w):
            v = z * scale
            for j, a in enumerate((v.real, v.imag)):
                if not a.is_finite():
                    raise Retry("no finite angular center")
                h = int((a + 0.5).mid().floor().unique_fmpz())
                b = a - h
                if not abs(b) <= 1:
                    raise Retry("precision insufficient to isolate angular residuals")
                whole[j, i] = h
                frac[j, i] = float(b.mid())
    target = np.fft.fft(frac[0] + 1j * frac[1], norm="ortho")
    return whole, target


def _separate(x, bits, precision, limit, rounds):
    whole, target = separate(x, bits, precision)
    part = propose(target, 0, limit=limit, rounds=rounds)
    return Angular(whole[0] + part.real, whole[1] + part.imag, bits, part.iteration, part.estimated)


def checked(x, bits, *, limit=2.0, rounds=12, precision=160):
    """Accept only a deterministically verified inverse coefficient bound.

    bits specifies the grid 2**(-bits) in the *input* units, including
    negative exponents. Use an exact integer part when scaling the data in
    binary64 would leave insufficient room for fractional decisions.
    """
    x = _row(x)
    bits, precision = index(bits), index(precision)
    if not -4096 <= bits <= 4096 or precision < 32:
        raise ValueError("invalid audit precision or exponent")
    peak = max(float(abs(x.real).max()), float(abs(x.imag).max()))
    size = frexp(peak)[1] + bits + (len(x).bit_length() + 1) // 2
    if 0 <= bits <= 50 and size <= 44:
        result = propose(x, bits, limit=limit, rounds=rounds)
    else:
        result = _separate(x, bits, precision, limit, rounds)
    bound = audit(x, result, precision=precision)
    if not bound <= limit:
        raise Retry("inverse discrepancy budget exceeded")
    return result, bound


@dataclass(frozen=True)
class Stats:
    mesh: int
    scale: int
    windows: int
    overlap: int
    iterations: int
    bits: int
    samples: int
    largest: float
    wide: int


def encode(row, bits, scale, precision, *, folded=False, schur=False, characters=False):
    """Return the common polynomial and an absolute per-coefficient bound.

    In each covered coefficient at most overlap windows contribute. The
    exact overlap count and power-of-two rescaling are part of the check.
    The endpoints are copied without an angular transform.
    """
    from math import isqrt
    from .entropy import Record
    from .local import two
    from .packets import Band, Surrogate, Window, intervals

    if sum(map(bool, (folded, schur, characters))) > 1:
        raise ValueError("choose only one quantizer")
    row = _row(row)
    n = len(row) - 1
    bits, scale, precision = map(index, (bits, scale, precision))
    if n < 3 or bits < 1 or not row[0] or not row[-1]:
        raise ValueError("invalid degree, precision or endpoints")
    if bits > 1074 or not -2048 <= scale <= 2048:
        raise Retry("unsupported proposal precision")
    edge = min((n + 1) // 4, isqrt(n))
    specs = []
    counts = np.zeros(n + 2, dtype=np.int32)
    for start, length in intervals(n, edge):
        q = min(n.bit_length(), max(1, length // 8))
        b = 1 << max(0, (length // (4 * q)).bit_length() - 1)
        w = Window(start, length, b, q)
        m = 1 << max(1, (length + 2 * w.h - 1).bit_length())
        if not (0 < w.left <= w.right < n and w.right - w.left < m):
            raise Retry("sample support guard")
        counts[w.left] += 1
        counts[w.right + 1] -= 1
        specs.append((w, m))
    overlap = int(np.cumsum(counts).max())
    grid = bits + 3 + (2 * overlap - 1).bit_length()
    if schur:
        from . import schur_grid

        # Allow four grid units at every length.
        grid += 1
    if folded:
        from . import fold

        # Reserve enough space for the analytic bound and a factor
        # of two for the final coefficient and shift check.
        ceiling = max((fold.bound(m) for _, m in specs), default=1.0)
        while ceiling > 2:
            grid += 1
            ceiling *= 0.5
    iterations = storage = total = wide = 0
    peak = 0.0
    bands = []
    for w, m in specs:
        v = np.zeros(m, dtype=np.complex128)
        active = row[w.start : w.start + w.length]
        slots = np.arange(w.start, w.start + w.length) % m
        physical = np.ascontiguousarray(active).view(np.float64)
        with np.errstate(under="ignore", over="ignore"):
            scaled = np.ldexp(physical, -scale)
            exact = np.isfinite(scaled).all() and np.array_equal(np.ldexp(scaled, scale), physical)
        v[slots] = scaled.view(np.complex128) if exact else active
        exponent = grid if exact else grid - scale
        if characters:
            from . import characters as character_grid

            y, bound = character_grid.checked(v, exponent)
        elif schur:
            y, bound = schur_grid.checked(v, exponent, precision=precision)
        elif folded:
            y, bound = fold.checked(v, exponent, precision=precision)
        else:
            y, bound = checked(v, exponent, limit=1.5, precision=precision)
        wide += int(y.real.dtype == np.dtype(object))
        samples = tuple((index(a), index(b)) for a, b in y.symbols())
        peak = max(peak, bound)
        total += len(samples)
        storage += Record(samples).bits
        iterations = max(iterations, y.iteration)
        height = max(a * a + b * b for a, b in samples)
        # Character rounding proves a bound in units of the requested
        # step but retains a finer integer denominator for its exact sums.
        shift = (y.fraction_bits - exponent) if characters else 0
        bands.append(Band(w, (m,), samples, grid - scale + shift, height))
    stats = Stats(grid, scale, len(bands), overlap, iterations, storage, total, peak, wide)
    s = Surrogate(
        n,
        tuple(map(complex, row[:edge])),
        tuple(map(complex, row[-edge:])),
        tuple(bands),
        precision,
    )
    with precision_lock, ctx.workprec(precision):
        return s, (overlap * arb(peak) * two(scale - grid)).upper(), stats
