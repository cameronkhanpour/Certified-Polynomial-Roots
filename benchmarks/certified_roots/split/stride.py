"""Find a common small angular step of a sparse row or exact differences.

 The finite implementation screens with a single
short *integer* transform. Its trigonometric constants need only integer
square roots. The last filter uses exact centered residues on every index.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import gcd, isqrt
from operator import index

import numpy as np

from select_roots import _inputs


@dataclass(frozen=True)
class Scan:
    degree: int
    lags: tuple[int, ...]
    support: int
    window: int
    modulus: int
    limit: int
    transform: int
    candidates: int
    tests: int
    step: int | None
    radius: int | None


@dataclass(frozen=True)
class Frame:
    """The exponents i*a + j*b for 0 <= i < first and 0 <= j < second."""

    a: int
    first: int
    b: int
    second: int

    @property
    def size(self):
        return self.first * self.second

    @property
    def degree(self):
        return self.a * (self.first - 1) + self.b * (self.second - 1)


# This bounded implementation uses exact operations on signed int64.
# The grid has at most 2^26 sites and uses 24 fractional bits.
_MAX = 1 << 26
_ONE = 1 << 24


def _round(x):
    return (x + (_ONE // 2)) >> 24


def _roots(length):
    """First half of the positive-sign Fourier grid at scale 2^24."""
    if not 2 <= length <= _MAX or length & (length - 1):
        raise ValueError("expected a power of two from 2 through 2^26")
    if length == 2:
        return np.asarray([_ONE], dtype=np.int64), np.zeros(1, np.int64)
    c, s = 0, _ONE
    u, v = np.asarray([_ONE, 0], np.int64), np.asarray([0, _ONE], np.int64)
    while len(u) < length // 2:
        c = isqrt((_ONE + c) * (_ONE // 2))
        s = (s * _ONE + c) // (2 * c)
        # Actual twiddles at all old (even) indices stay unchanged.
        x, y = np.empty(2 * len(u), np.int64), np.empty(2 * len(v), np.int64)
        x[::2], y[::2] = u, v
        x[1::2] = _round(c * u - s * v)
        y[1::2] = _round(c * v + s * u)
        u, v = x, y
    return u, v


def _scores(support, modulus, limit):
    """Approximate real Fourier sums for q=1,...,limit, scaled by unit.

    The caller supplies distinct exponents in [0,modulus). Return a
    short row and its integer scale. No FFT of length modulus is needed.
    """
    length = 1 << (32 * limit - 1).bit_length()
    if not 1 <= limit or length > _MAX or modulus > _MAX:
        raise ValueError("integer screening size out of range")
    mass = len(support)
    unit = 1 << max(0, ((256 * length - 1) // mass).bit_length())
    cells = ((support * length + modulus // 2) // modulus) % length
    x = np.bincount(cells, minlength=length).astype(np.int64) * unit
    y = np.zeros_like(x)
    cx, cy = _roots(length)
    # DIF radix two. A transform of an integer support histogram only
    # needs real parts at the end, but its intermediate rows are complex.
    take = np.arange(1, limit + 1, dtype=np.int64)
    order = np.zeros_like(take)
    width = length
    while width >= 2:
        order = 2 * order + (take & 1)
        take >>= 1
        a, b = x.reshape(-1, width), y.reshape(-1, width)
        mid = width // 2
        u, v = a[:, :mid] - a[:, mid:], b[:, :mid] - b[:, mid:]
        a[:, :mid] += a[:, mid:]
        b[:, :mid] += b[:, mid:]
        r, s = cx[:: length // width], cy[:: length // width]
        a[:, mid:] = _round(u * r - v * s)
        b[:, mid:] = _round(u * s + v * r)
        width //= 2
    return x[order], unit, length


def differences(a, lags=()):
    """Return the exact support of p(X) times the factors 1-X^d.

    Zero work on exponent alignment is needed for a single difference.
    With multiple factors, use Gaussian integers at one binary64 scale.
    """
    lags = tuple(map(index, lags))
    c, _ = _inputs(a, 1.0e-10)
    if len(c) < 2 or not c[0] or not c[-1]:
        raise ValueError("remove zero endpoint factors before the scan")
    if any(d <= 0 for d in lags) or sum(lags) > len(c) - 1:
        raise ValueError("expected positive lags of total length at most the degree")
    if not lags:
        return np.flatnonzero(c).astype(np.int64)
    if len(lags) == 1:
        d = lags[0]
        return np.flatnonzero(np.r_[c[:d] != 0, c[d:] != c[:-d], c[-d:] != 0]).astype(np.int64)

    def integer(v):
        num, den = float(v).as_integer_ratio()
        return num << (1075 - den.bit_length())

    nonzero = np.zeros(len(c) + sum(lags), dtype=bool)
    for part in (c.real, c.imag) if c.dtype.kind == "c" else (c,):
        row = list(map(integer, part))
        for d in lags:
            end = len(row)
            row.extend([0] * d)
            for j in range(end - 1, -1, -1):
                row[j + d] -= row[j]
        nonzero |= np.fromiter((v != 0 for v in row), dtype=bool, count=len(row))
    return np.flatnonzero(nonzero).astype(np.int64)


def scan(a, *, window=64, lags=()):
    """Return the least admissible step, or a conclusive miss at this width.

    The test is for the supplied lags and window only. It is not a
    statement about all other possible coefficient representations.
    """
    window, lags = index(window), tuple(map(index, lags))
    if window < 32:
        raise ValueError("window must be at least 32")
    c, _ = _inputs(a, 1.0e-10)
    n = len(c) - 1
    if not 1 <= n < _MAX // 8:
        raise ValueError("finite scan requires 1 <= degree < 2^23")
    support = differences(c, lags)
    modulus = 8 << n.bit_length()
    limit = modulus // (window * max(lags, default=1))
    size = len(support)
    data = (n, lags, size, window, modulus, limit)
    # The kq mod M grid is repeated gcd(q,M) times over a full period.
    if not limit or size * window > 3 * modulus:
        return Scan(*data, 0, 0, 0, None, None)
    scores, unit, length = _scores(support, modulus, limit)
    candidates = np.flatnonzero(4 * scores >= 3 * unit * size) + 1
    tests = 0
    for hit in candidates:
        q = int(hit)
        rem = (support * q) % modulus
        radius = int(np.minimum(rem, modulus - rem).max())
        tests += size
        if radius * window <= modulus:
            return Scan(*data, length, len(candidates), tests, q, radius)
    return Scan(*data, length, len(candidates), tests, None, None)


def _power_four(num, den):
    return 1 << (2 * (max(1, num // den).bit_length() - 1 >> 1))


def frame(modulus, step, length, radius):
    """Construct a proper rectangle of small phase residues.

    Each exponent lies in [0,length] and its product with step has
    centered residue of magnitude <= radius modulo modulus. The area
    is at least length * radius / (64 * modulus).
    """
    m, q, length, r = map(index, (modulus, step, length, radius))
    if not (1 <= q < m and 1 <= length < m and 1 <= 2 * r < m):
        raise ValueError("invalid residue bounds")
    # Consecutive denominators of the continued fraction for q/m.
    v, u, prev, h = m, q, 0, 1
    while u:
        digit, rest = divmod(v, u)
        after = digit * h + prev
        if after * after * r > length * m:
            break
        v, u = u, rest
        prev, h = h, after
    if u and h * after * r <= length * m:
        result = Frame(h, _power_four(r * after, 2 * m), after, _power_four(length, 2 * after))
    else:
        result = Frame(h, _power_four(length, 2 * h), prev, _power_four(r * h, 2 * m))
    if not (
        gcd(result.a, result.b) == 1
        and (result.first <= result.b or result.second <= result.a)
        and result.degree <= length
        and result.size * 64 * m >= length * r
    ):
        raise ArithmeticError("bad rectangle")
    return result
