"""Quantize a cyclic character once and apply it by exact integer products.

Only odd harmonics occur. After the mathematical inverse the error is a
sum of permutations, bounded for all inputs by one table estimate.

"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from math import frexp
from operator import index

import numpy as np
from flint import acb, arb, ctx, fmpz_poly

from .balance import Angular, _row
from .local import Retry, precision_lock


@dataclass(frozen=True)
class Table:
    power: int
    bins: int
    bits: int
    precision: int
    real: tuple[int, ...]
    imag: tuple[int, ...]

    def value(self, k):
        slot = (k % (1 << self.power)) >> (self.power - self.bins)
        return self.real[slot], self.imag[slot]


def _nearest(x):
    # The lower/upper choice at an exact half-integer is immaterial.
    a = (x.mid() + arb((1, -1))).mid().floor().unique_fmpz()
    if a is None:
        raise Retry("unresolved phase component")
    return int(a)


@lru_cache(maxsize=6)
def _table(power, bits, bins):
    m, B = 1 << power, 1 << bins
    length = m // B
    extra = power.bit_length()
    p = power + bits + 1 if B == m else (power + 1) // 2 + bits + bins + extra + 2
    real, imag = [], []
    # Prove the actual integer table to one complex unit. The phase
    # uses the midpoint of the discrete cell 0,...,length-1.
    with precision_lock, ctx.workprec(p + power + 64):
        scale = arb((1, p)) / arb(m).sqrt()
        for j in range(B // 2):
            phase = arb(((2 * j + 1) * length - 1, -power))
            w = acb(phase).exp_pi_i() * scale
            a, b = _nearest(w.real), _nearest(w.imag)
            if not abs(w - acb(a, b)) <= 1:
                raise Retry("unproved integer character")
            real.append(a)
            imag.append(b)
    # Construct the second half by negation, including at all ties.
    return Table(
        power,
        bins,
        bits,
        p,
        tuple(real) + tuple(-x for x in real),
        tuple(imag) + tuple(-x for x in imag),
    )


def table(power, bits, *, bins=None):
    """Use 2**bins consecutive cells. The default uses the requested precision and grid size."""
    power, bits = index(power), index(bits)
    if not (1 <= power <= 30 and 0 <= bits <= 8192):
        raise ValueError("unsupported table length or precision")
    minimum = min(power, bits + 5 + power.bit_length())
    bins = minimum if bins is None else index(bins)
    if not 1 <= bins <= power:
        raise ValueError("expected between two bins and the transform length")
    return _table(power, bits, bins)


def bound(t):
    """Dyadic bound on the sum of absolute harmonic errors."""
    k = t.power
    if t.bins == k:
        return arb((1, k - t.precision))
    ideal = arb((10 * (1 + k - t.bins), -t.bins))
    rounding = arb((1 + k, (k + 1) // 2 + t.bins - t.precision))
    return (ideal + rounding).upper()


def _cyclic(a, b):
    n = len(a)
    f = fmpz_poly(a) * fmpz_poly(b)
    # coeffs() drops high zero entries, even for the zero polynomial.
    v = list(map(int, f.coeffs()))
    v.extend([0] * (2 * n - len(v)))
    return [v[i] + v[i + n] for i in range(n)]


def _product(ar, ai, br, bi):
    """Product on a cyclic group, in Gaussian integers."""
    rr = _cyclic(ar, br)
    ii = _cyclic(ai, bi)
    mixed = _cyclic([a + b for a, b in zip(ar, ai)], [a + b for a, b in zip(br, bi)])
    return (
        tuple(a - b for a, b in zip(rr, ii)),
        tuple(c - a - b for a, b, c in zip(rr, ii, mixed)),
    )


@lru_cache(maxsize=20)
def _units(k):
    """The odd residues in the order 5**i followed by -5**i."""
    if k == 1:
        return ((0,),)
    m = 1 << k
    s = 1
    slots = []
    for _ in range(m // 4):
        slots.append(s // 2)
        s = (s * 5) % m
    return tuple(slots), tuple(m // 2 - 1 - t for t in slots)


def _odd(k, a, b, c, d):
    """Compute sums over odd u, with the kernel at u*v modulo 2**k."""
    if k == 1:
        return (a[0] * c[0] - b[0] * d[0],), (a[0] * d[0] + b[0] * c[0],)
    slots = _units(k)
    n = len(a)
    x, y = [0] * n, [0] * n
    for p, I in enumerate(slots):
        # Reverse cyclically so ordinary products give correlations.
        rev = I[:1] + I[:0:-1]
        ar, ai = [a[i] for i in rev], [b[i] for i in rev]
        for q, J in enumerate(slots):
            z, w = _product(ar, ai, [c[i] for i in J], [d[i] for i in J])
            for j, r, s in zip(slots[p ^ q], z, w):
                x[j] += r
                y[j] += s
    return tuple(x), tuple(y)


def _halve(a):
    n = len(a) // 2
    return tuple(a[i] + a[i + n] for i in range(n))


def _add_periodic(a, b):
    # The period of b divides len(a).
    n = len(b)
    return tuple(v + b[i % n] for i, v in enumerate(a))


def multiply(real, imag, t):
    """The full unnormalized integer map including all zero divisors.

    The caller provides two Python integer rows with common scale. There
    is no arithmetic in a finite ring, apart from indexing residues.
    """
    k = t.power
    m = 1 << k
    if len(real) != m or len(imag) != m:
        raise ValueError("row and table lengths differ")
    x, y = tuple(map(index, real)), tuple(map(index, imag))
    c0, d0 = t.value(0)
    xr, xi = sum(x), sum(y)
    a, b = [0] * m, [0] * m
    a[0], b[0] = c0 * xr - d0 * xi, c0 * xi + d0 * xr
    # At output valuation v, all inputs divisible by 2**(k-v)
    # see the same zero phase. Fold the remaining inputs successively.
    for v in range(k):
        r = k - v
        step = 1 << r
        zr, zi = sum(x[::step]), sum(y[::step])
        re, im = (c0 * zr - d0 * zi,), (c0 * zi + d0 * zr,)
        for s in range(1, r + 1):
            # Input valuation r-s. Its response has period 2**s in
            # the odd part of the output. Combine shorter periods first.
            skip = 1 << (r - s)
            u, w = x[skip :: 2 * skip], y[skip :: 2 * skip]
            c, d = zip(*(t.value(j << (k - s)) for j in range(1, 1 << s, 2)))
            g, f = _odd(s, u, w, c, d)
            re, im = _add_periodic(g, re), _add_periodic(f, im)
        a[1 << v :: 2 << v], b[1 << v :: 2 << v] = re, im
        if r > 1:
            x, y = _halve(x), _halve(y)
    return a, b


def _integer(x):
    """Represent binary64 components exactly on a shared dyadic mesh."""
    v = [float(t).as_integer_ratio() for t in x.real]
    w = [float(t).as_integer_ratio() for t in x.imag]
    s = max(d for _, d in v + w).bit_length() - 1

    def lift(seq):
        return [a << (s + 1 - d.bit_length()) for a, d in seq]

    return lift(v), lift(w), s


def transform(x, t):
    """Apply an already checked table to an exact binary64 row."""
    x = _row(x)
    a, b, s = _integer(x)
    re, im = multiply(a, b, t)
    return Angular(
        np.asarray(re, dtype=object), np.asarray(im, dtype=object), s + t.precision, 0, None
    )


def checked(x, bits=0):
    """Return the exact grid and a proven error in units 2**(-bits).

    The actual output can have a finer mesh than the requested absolute
    tolerance. No inverse DFT, retries or random choices enter this test.
    """
    bits = index(bits)
    x = _row(x)
    m = len(x)
    if m < 2 or m & (m - 1) or not -4096 <= bits <= 4096:
        raise ValueError("expected a dyadic grid of length at least two and valid scale")
    maximum = max(float(abs(x.real).max()), float(abs(x.imag).max()))
    exponent = frexp(maximum)[1] + 1 if maximum else 0
    request = max(0, bits + exponent + 2)
    t = table(m.bit_length() - 1, request)
    # With the minimum bins above the harmonic error is <= 2**(-request).
    # Use a dyadic upper bound so that no binary64 factor can round down.
    grid = transform(x, t)
    return grid, 0.25 if maximum else 0.0


def _grid_bounds(row, axes, bits, y, precision):
    """Use the harmonic norm of the actual unwindowed table on the padded input."""
    (m,) = axes
    if m != len(y.real) or m & (m - 1) or m < len(row):
        raise ValueError("inconsistent single character grid")
    with precision_lock, ctx.workprec(precision):
        error = bound(table(m.bit_length() - 1, bits))
        norm2 = peak = arb(0)
        for z in row:
            size = abs(acb(complex(z)))
            norm2 += size * size
            peak = peak.max(size)
        return (error * norm2.sqrt()).upper(), (error * peak).upper()


def solve(a, tolerance=1e-10, *, bits=58, audit=False):
    """Apply one integer character grid, then the finite deterministic disk solver.

    This small reference can decline. It uses neither windowed encoding nor
    the asymptotic Cauchy readout. audit=True also checks the entire inverse.
    """
    from select_roots import _inputs
    from .checkpoints import _readout

    original, tol = _inputs(a, tolerance)
    start = int(np.flatnonzero(original)[0])
    row = original[start:]
    n, bits = len(row) - 1, index(bits)
    if not 3 <= n < 512 or not 4 <= bits <= 256:
        raise ValueError("expected active degree 3..511 and 4..256 bits")
    m = 1 << n.bit_length()
    padded = np.zeros(m, dtype=np.complex128)
    padded[: len(row)] = row
    y = transform(padded, table(n.bit_length(), bits))
    return _readout(
        row,
        start,
        tol,
        (m,),
        bits,
        y,
        None,
        None,
        audit,
        "roots-character-grid",
        grid_bounds=_grid_bounds,
    )
