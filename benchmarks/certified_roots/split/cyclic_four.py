"""Positive cyclic Fourier samples using integer radix-four merges.

No CRT padding, Walsh subroutine, or floating-point transform. Phases are
inward dyadics. A single rounding follows each complete four-way merge.
All caches belong to one solve. This interpreter charges scalar operations.
"""
from dataclasses import dataclass
from math import isqrt
from operator import index

from flint import arb, ctx

from .charts import fixed, lift
from .local import Retry, precision_lock, two
from .packets import _phase, _times


@dataclass
class Counts:
    tables: int = 0
    rotations: int = 0
    butterflies: int = 0
    layers: int = 0
    samples: int = 0
    bands: int = 0


def axes_for(length):
    """Smallest power of four covering eight times the core length."""
    length = index(length)
    if length < 1:
        raise ValueError("empty band")
    return (1 << (2 * (((8 * length - 1).bit_length() + 1) // 2)),)


def _depth(m):
    d = (m.bit_length() - 1) // 2
    if m < 1 or 4**d != m:
        raise ValueError("expected a power of four")
    return d


def _factor(j, m, bits):
    # The extra inward margin pays for the two component floors.
    if j == 0:
        return 1 << bits, 0
    z = _phase(j, m)
    a, b = fixed(z * (1 - two(2 - bits)), bits)
    if a * a + b * b > 1 << (2 * bits) or not abs(lift((a, b), bits) - z) <= two(3 - bits):
        raise Retry("uncertified cyclic twiddle")
    return a, b


def _table(m, bits, counts):
    """Split the exponent into two halves. Products are exact at 2*bits."""
    r = isqrt(m)
    with precision_lock, ctx.workprec(bits + 48):
        low = [_factor(j, m, bits) for j in range(r)]
        high = [_factor(j * r, m, bits) for j in range(r)]
    counts.tables += 1
    counts.rotations += 2 * (r - 1)
    return tuple(_times(a, b) for a in high for b in low)


def _order(depth):
    """Source addresses for the leaves, in base-four reversed order."""
    order = [0]
    for _ in range(depth):
        order = [4 * j + i for i in range(4) for j in order]
    return order


class Transform:
    def __init__(self, counts=None, *, bits=144):
        self.bits = index(bits)
        if self.bits < 8:
            raise ValueError("phase precision too small")
        self.counts = Counts() if counts is None else counts
        self._tables = {}

    def __call__(self, values, axes, rnd):
        m = len(values)
        if tuple(axes) != (m,):
            raise ValueError("expected a single cyclic axis")
        depth = _depth(m)
        if m not in self._tables:
            self._tables[m] = _table(m, self.bits, self.counts), _order(depth)
        phases, order = self._tables[m]
        row = [values[j] for j in order]
        self.counts.samples += m
        self.counts.bands += 1
        self.counts.layers += depth
        self.counts.butterflies += m // 4 * depth
        scale = 2 * self.bits
        shift = scale + 1
        take = rnd.take
        d = 1
        while d < m:
            rnd.begin(m)
            stride = m // (4 * d)
            for k in range(d):
                p = k * stride
                w1, w2, w3 = phases[p], phases[2 * p], phases[3 * p]
                for a in range(k, m, 4 * d):
                    b, c, e = a + d, a + 2 * d, a + 3 * d
                    x, y = row[a]
                    x, y = x << scale, y << scale
                    u, v = _times(row[b], w1)
                    h, j = _times(row[c], w2)
                    s, t = _times(row[e], w3)
                    # Positive sign. Output 1 adds i*(B-D), output 3 subtracts it.
                    xr, xi, yr, yi = x + h, y + j, x - h, y - j
                    ur, ui, vr, vi = u + s, v + t, u - s, v - t
                    row[a] = take(xr + ur, shift), take(xi + ui, shift)
                    row[b] = take(yr - vi, shift), take(yi + vr, shift)
                    row[c] = take(xr - ur, shift), take(xi - ui, shift)
                    row[e] = take(yr + vi, shift), take(yi - vr, shift)
            d *= 4
        return row


def cost(s, norm, bits):
    """All-tape L2 cost of input snapping, merges and phase replacement.

    Compare to the unrounded, unitary trajectory. Exact output projection
    onto conjugate symmetry and taper restriction are contractions.
    """
    price = arb(0)
    for band in s.bands:
        m = len(band.samples)
        depth = _depth(m)
        price += (depth + 1) * arb(2 * m).sqrt() * two(-band.mesh_exponent)
        price += depth * two(4 - bits) * norm
    bound = price.upper()
    return bound, bound
