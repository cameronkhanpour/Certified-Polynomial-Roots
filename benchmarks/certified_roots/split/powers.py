"""Exact perfect-power recognition for a binary64 polynomial up to scale.

No roots are supplied. Each complex number in an integer polynomial is a
pair of Python integers. The combinatorial method uses no library product
or transform. For finite degrees a separate modular method avoids a large
constant on dense rows.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations_with_replacement
from math import gcd, isqrt
from operator import index

import numpy as np

from select_roots import _inputs

Pair = tuple[int, int]
ZERO = (0, 0)
ONE = (1, 0)


@dataclass(frozen=True)
class Power:
    """Write the input as 2**shift * X**zeros * P, P(0) = factor[0].

    Then factor**exponent == P(0)**(exponent-1) * P exactly. Prepend
    zeros // exponent low zero terms for a factor of the whole row.
    """

    exponent: int
    zeros: int
    shift: int
    factor: tuple[Pair, ...]
    method: str


def _lift(c):
    # Remove exactly the largest common power of two, including on subnormals.
    shift = None
    parts = []
    for x in c.view(np.float64):
        a, b = float(x).as_integer_ratio()
        if a:
            t = (a & -a).bit_length() - b.bit_length()
            if shift is None or t < shift:
                shift = t
        parts.append((a, 1 - b.bit_length()))
    parts = [a << (t - shift) if t >= shift else a >> (shift - t) for a, t in parts]
    if np.isrealobj(c):
        return [(x, 0) for x in parts], shift
    return list(zip(parts[::2], parts[1::2])), shift


def _mul(u, v):
    x, y = u
    a, b = v
    return x * a - y * b, x * b + y * a


def _power(z, m):
    v = ONE
    while m:
        if m & 1:
            v = _mul(v, z)
        m >>= 1
        if m:
            z = _mul(z, z)
    return v


def _norm(z):
    a, b = z
    return a * a + b * b


def _accumulate(out, k, z, count):
    x, y = out[k]
    out[k] = (x + count * z[0], y + count * z[1])


def _update(out, support, m):
    """All new m-tuples exactly once, grouped by unordered multiset."""
    i, z = support[-1]
    if m == 2:
        for j, w in support[:-1]:
            _accumulate(out, i + j, _mul(z, w), 2)
        _accumulate(out, i + i, _mul(z, z), 1)
        return
    # The first element is a distinguished maximum. Account for
    # permutations including all its other copies, if there are any.
    for rest in combinations_with_replacement(reversed(support), m - 1):
        k, v, last, same, count = i, z, i, 1, 1
        for size, (j, w) in enumerate(rest, 2):
            k += j
            v = _mul(v, w)
            same = same + 1 if j == last else 1
            last = j
            count = count * size // same
        _accumulate(out, k, v, count)


def _prefix(p, m, energy):
    n = len(p) - 1
    d = n // m
    a = _power(p[0], m - 1)
    den = m * _norm(a)
    # If H^m = aP then (sum |H_i|^2)^m <= |a|^2 sum |P_i|^2.
    cap = _norm(a) * energy
    used = _norm(p[0])
    out = [ZERO] * (n + 1)
    out[0] = _mul(p[0], a)
    support = [(0, p[0])]
    for i in range(1, d + 1):
        x, y = _mul(p[i], a)
        gap = x - out[i][0], y - out[i][1]
        if gap == ZERO:
            continue
        u, v = _mul(gap, (a[0], -a[1]))
        r, rx = divmod(u, den)
        t, ry = divmod(v, den)
        if rx or ry:
            return None
        z = r, t
        used += _norm(z)
        if (len(support) + 1) ** m > energy or used**m > cap:
            return None
        support.append((i, z))
        _update(out, support, m)
    if any(w != _mul(a, z) for w, z in zip(out, p)):
        return None
    h = [ZERO] * (d + 1)
    for i, z in support:
        h[i] = z
    return tuple(h)


def _root_mod(p, m, t, prime):
    """Unique root series with prescribed constant, then a full modular identity."""
    from flint import nmod_poly

    c = (p[0][0] + t * p[0][1]) % prime
    target = nmod_poly([(x + y * t) % prime for x, y in p], prime) * pow(c, -1, prime)
    d = (len(p) - 1) // m
    inv = pow(m, -1, prime)
    r = nmod_poly([1], prime)
    k = 1
    while k < d + 1:
        k = min(2 * k, d + 1)
        defect = 1 - r.pow_trunc(m, k).mul_low(target, k)
        r = r.mul_low(1 + inv * defect, k)
    root = r.inverse_series_trunc(d + 1)
    if root**m != target:
        return None
    vals = list(map(int, (root * c).coeffs()))
    return vals + [0] * (d + 1 - len(vals))


def _identity(p, m, h):
    from flint import fmpz_poly

    x = fmpz_poly([z[0] for z in h])
    y = fmpz_poly([z[1] for z in h])
    w = fmpz_poly([1])
    v = fmpz_poly([])
    a = _power(p[0], m - 1)
    while m:
        if m & 1:
            w, v = w * x - v * y, w * y + v * x
        m >>= 1
        if m:
            x, y = x * x - y * y, 2 * x * y
    return w == fmpz_poly([a[0] * u - a[1] * t for u, t in p]) and v == fmpz_poly(
        [a[0] * t + a[1] * u for u, t in p]
    )


def _modular(p, m, energy):
    from flint import fmpz

    # For nonzero H(0), |H_j|^2 <= (|P(0)|^(2m-2)*energy)^(1/m)
    # <= energy. Use split primes, so there are no quadratic extensions.
    d = (len(p) - 1) // m
    x = [0] * (d + 1)
    y = [0] * (d + 1)
    real = all(b == 0 for _, b in p)
    modulus = 1
    prime = (1 << 31) + 1
    while modulus <= 2 * isqrt(energy):
        while True:
            prime -= 4
            if prime <= 3:
                return _prefix(p, m, energy)
            if _norm(p[0]) % prime and m % prime and fmpz(prime).is_prime():
                break
        t = 0 if real else int(fmpz(prime - 1).sqrtmod(prime))
        u = _root_mod(p, m, t, prime)
        if u is None:
            return None
        if not real:
            v = _root_mod(p, m, -t, prime)
            if v is None:
                return None
            i2, it = (prime + 1) // 2, pow(2 * t, -1, prime)
            u, v = (
                [(a + b) * i2 % prime for a, b in zip(u, v)],
                [(a - b) * it % prime for a, b in zip(u, v)],
            )
        inv = pow(modulus, -1, prime)

        def combine(old, new):
            return [a + modulus * (((b - a) * inv) % prime) for a, b in zip(old, new)]

        x = combine(x, u)
        if not real:
            y = combine(y, v)
        modulus *= prime

    def signed(t):
        return t - modulus if t > modulus // 2 else t

    h = tuple((signed(a), signed(b)) for a, b in zip(x, y))
    return h if _identity(p, m, h) else None


def extract(a, exponent=None, *, modular=True):
    """Return an exact power of the binary64 row, or None.

    With no exponent supplied find the largest exponent >= 2. For a
    constant return None. Set modular=False to exercise only the linear
    word algorithm, whose constant depends on the input alphabet.
    """
    c, _ = _inputs(a, 0.5)
    if exponent is not None:
        exponent = index(exponent)
        if exponent < 2:
            raise ValueError("expected an integer exponent >= 2")
    n = len(c) - 1
    if n < 2 or (exponent is not None and n % exponent):
        return None
    zeros = int(np.argmax(c != 0))
    p, shift = _lift(c[zeros:])
    if zeros == n:
        return Power(exponent or n, zeros, shift, tuple(p), "monomial")
    first = next(z for z in p[1:] if z != ZERO)
    g = gcd(n, zeros, *first)
    if g < 2 or (exponent is not None and g % exponent):
        return None
    energy = sum(map(_norm, p))
    if exponent is not None:
        candidates = [exponent]
    else:
        candidates = range(min(g, energy.bit_length() - 1), 1, -1)
    for m in candidates:
        if g % m or m >= energy.bit_length():
            continue
        fast = modular and 256 <= len(p) - 1 <= 2**20 and m <= 16
        f = _modular if fast else _prefix
        h = f(p, m, energy)
        if h is not None:
            return Power(m, zeros, shift, h, "modular" if fast else "prefix")
    return None
