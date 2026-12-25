"""Linear recognition of exact proportional widths.

All tests are on the supplied binary64 values. The final screen in blocks
rechecks every accepted structure. These routines only propose a width.
"""
from math import isqrt

import numpy as np


def _proportional_prefixes(values, mul):
    """Z-array for equality up to a common nonzero complex multiplier.

    At a zero entry, record the number of consecutive zeros instead. Such
    entries never become the reference window for a nonzero suffix.
    """
    n = len(values)
    run = [0] * (n + 1)
    zero = (0, 0)
    for i in range(n - 1, 0, -1):
        if values[i] == zero:
            run[i] = run[i + 1] + 1
    run[0] = n
    ref = stop = 0
    for i in range(1, n):
        if values[i] == zero:
            continue
        if i < stop:
            run[i] = min(stop - i, run[i - ref])
            if i + run[i] < stop:
                continue
        a, b = values[0], values[i]
        j = max(1, run[i])
        while i + j < n and mul(a, values[i + j]) == mul(b, values[j]):
            j += 1
        run[i] = j
        if i + j > stop:
            ref, stop = i, i + j
    return run


def _divisors(n):
    ds = []
    for i in range(1, isqrt(n) + 1):
        q, r = divmod(n, i)
        if not r:
            ds.append(i)
            if i != q:
                ds.append(q)
    return ds


def _minima(n, divisors, run):
    """Minimum prefix length for every class gcd(i,n), 1 <= i < n.

    Euler's linear sieve produces each composite once. Given gcd(i,n)=d,
    gcd(i*p,n) is d*p precisely when d*p divides n, and d otherwise.
    """
    minimum = [n] * (n + 1)
    divisor = bytearray(n + 1)
    for d in divisors:
        divisor[d] = 1
    factor = [0] * n
    gcd = [1] * n
    primes = []
    minimum[1] = run[1]
    for i in range(2, n):
        if not factor[i]:
            factor[i] = i
            primes.append(i)
            if divisor[i]:
                gcd[i] = i
        d = gcd[i]
        minimum[d] = min(minimum[d], run[i])
        for p in primes:
            v = i * p
            if v >= n or p > factor[i]:
                break
            factor[v] = p
            dp = d * p
            gcd[v] = dp if divisor[dp] else d
    return minimum


def exact_width(c, t, units, mul, *, skip=None):
    """Find a valid dense block width even when it is far from sqrt(n+1)."""
    n = len(c)
    ds = _divisors(n)
    possible = []
    a = units(c[0])
    for s in ds:
        if s == skip or s < t or n // s < t or not c[s - 1]:
            continue
        # Check the second block and the final block before scanning all entries.
        pivot = units(c[s - 1])
        if mul(units(c[s]), pivot) == mul(a, units(c[2 * s - 1])) and mul(
            units(c[n - s]), pivot
        ) == mul(a, units(c[-1])):
            possible.append(s)
    if not possible:
        return None
    if len(possible) == 1:
        return possible[0]
    run = _proportional_prefixes(list(map(units, c)), mul)
    minima = _minima(n, ds, run)
    for s in sorted(possible, key=lambda x: x + n // x):
        if all(minima[d] >= s for d in ds if not d % s):
            return s
    return None


def sparse_width(c, threshold, minimum):
    """Greatest common divisor of all compulsory positions and the degree."""
    n = len(c) - 1
    required = (np.abs(c.real) > threshold) | (np.abs(c.imag) > threshold)
    required[0] = False
    required[n] = True
    nz = np.flatnonzero(required)
    if nz[0] < minimum:
        return None
    d = int(np.gcd.reduce(nz))
    return d if d >= minimum else None
