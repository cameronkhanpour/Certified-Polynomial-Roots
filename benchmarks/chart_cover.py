"""Exact radial sweep for the independent last-resort solver.

Heights are integer lower bounds for log2 of nonzero coefficient
magnitudes. The wide cut uses the interpolated concave majorant. The
narrow cut uses the actual nonzero terms, including nonvertices.
"""
from bisect import bisect_right
from itertools import groupby
from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Union


def heights(a):
    return [math.frexp(max(abs(c.real), abs(c.imag)))[1]-1 if c else None for c in a]


def _hull(y):
    h = []
    for k, v in enumerate(y):
        if v is None:
            continue
        while len(h) >= 2:
            i, j = h[-2:]
            if (y[j]-y[i])*(k-j) > (v-y[j])*(j-i):
                break
            h.pop()
        h.append(k)
    return h


def _envelope(y, hull):
    g = []
    for i, j in zip(hull, hull[1:]):
        slope = Fraction(y[j]-y[i], j-i)
        g.extend(y[i]+k*slope for k in range(j-i))
    g.append(Fraction(y[-1]))
    return g


def _right(x, y, k, h):
    """First higher-index line to overtake k by the required height."""
    start = bisect_right(x, k)
    if start == len(x):
        return None

    def ratio(i):
        return Fraction(h-y[x[i]], x[i]-k)

    # Each successive ratio averages the previous one with a
    # nondecreasing sequence of negative hull-edge slopes.
    end = len(x)-1
    while start < end:
        mid = (start+end)//2
        if ratio(mid) <= ratio(mid+1):
            end = mid
        else:
            start = mid+1
    return ratio(start)


def intervals(y, hull, curve, height):
    n = len(y)-1
    rev, yr = [n-k for k in reversed(hull)], y[::-1]
    for k, v in enumerate(curve):
        if v is None:
            continue
        right = _right(hull, y, k, v+height)
        left = _right(rev, yr, n-k, v+height)
        if left is not None:
            left = -left
        if left is None or right is None or left <= right:
            yield k, left, right


@dataclass(frozen=True)
class Band:
    scale: Union[int, Fraction]
    index: int
    tilt: Fraction
    peak: int
    lo: int
    hi: int


def cover(y, height, span=16, *, fractional=False):
    """Cover all possible root slopes by intervals of width 1/scale.

    Use a power-of-two scale so that the combined slope/angle chart
    has |u|<0.86 and the retained frequencies have size at most span.
    The same (scale, index) needs only one representative, even when
    the active set changes within its bucket.

    With fractional=True, scales below one use a single polynomial
    chart in a rescaled z coordinate.
    """
    n = len(y)-1
    if (n <= 0 or y[0] is None or y[-1] is None or height < n.bit_length()+4
            or span < 1 or span & (span-1) or height <= 2*span):
        raise ValueError("invalid endpoints, height or span")
    vertices = _hull(y)
    g = _envelope(y, vertices)
    breaks = [Fraction(y[i]-y[j], j-i) for i, j in zip(vertices, vertices[1:])]
    # Sort endpoints directly. Fraction hashes are input-dependent.
    events = []
    for col, curve, h in [(0, g, height), (2, y, n.bit_length()+4)]:
        for _, l, r in intervals(y, vertices, curve, h):
            if l is not None:
                events.append((l, col))
            if r is not None:
                events.append((r, col+1))

    # The interpolated intervals start and end in index order.
    # For the true coefficients we only need the current count.
    first = last = 0
    count = 1
    bands = []
    # The bucket index never decreases at a given dyadic scale.
    newest = [None]*(n.bit_length()+2)

    def retain(l, r):
        if count < 2:
            return
        length = 1 << (last-first-1).bit_length()
        scale = max(1, length//span)
        if fractional and length < span:
            scale = Fraction(length, span)
        # A singleton event is closed. The pieces between events
        # are open and exclude an exact right bucket boundary.
        i0 = math.floor(l*scale + Fraction(1, 2))
        i1 = math.ceil(r*scale + Fraction(1, 2))-1 if l < r else i0
        for i in range(i0, i1+1):
            level = length.bit_length() if fractional else scale.bit_length()
            if newest[level] == i:
                continue
            a = max(l, Fraction(2*i-1, 2*scale))
            b = min(r, Fraction(2*i+1, 2*scale))
            t = (a+b)/2
            peak = vertices[bisect_right(breaks, Fraction(i, scale))]
            if not first <= peak <= last or last-first > scale*span:
                raise ArithmeticError("inconsistent shell representative")
            bands.append(Band(scale, i, t, peak, first, last))
            newest[level] = i

    prev = None
    for s, group in groupby(sorted(events), key=lambda pair: pair[0]):
        if prev is not None:
            retain(prev, s)
        changes = [0]*4
        for _, col in group:
            changes[col] += 1
        add, remove, enter, leave = changes
        last += add
        count += enter
        retain(s, s)
        first += remove
        count -= leave
        prev = s
    if first != n or last != n or count != 1:
        raise ArithmeticError("unclosed radial sweep")
    return sorted(bands, key=lambda b: Fraction(abs(b.index), b.scale))
