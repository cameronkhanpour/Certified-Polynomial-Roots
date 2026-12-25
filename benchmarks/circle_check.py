"""Independent backward-error certificate by local circles and product sums.

Uses python-flint. No root separation, root ordering, or evaluation bounds
from the solver are inputs. This is a reference verifier, outside the timed C solver.
"""
from collections import defaultdict
from fractions import Fraction
import math

import numpy as np
from flint import acb, acb_poly, arb, ctx

from verify_roots import _upper


def _exponent(x):
    return math.frexp(max(abs(x.real), abs(x.imag)))[1] - 1


def _bands(a, height):
    """Exact rational tilts. Floor log2 of the max component is a lower bound."""
    hull = []
    for k, v in enumerate(a):
        if v == 0:
            continue
        y = _exponent(v)
        while len(hull) >= 2:
            i, x = hull[-2]
            j, z = hull[-1]
            if (z - x) * (k - j) > (y - z) * (j - i):
                break
            hull.pop()
        hull.append((k, y))

    n = len(a) - 1
    h = [None] * (n + 1)
    edges = []
    for (i, x), (j, y) in zip(hull, hull[1:]):
        s = Fraction(x - y, j - i)
        edges.append((i, j, s))
        for k in range(i, j + 1):
            h[k] = x - (k - i) * s

    # The two superlevel endpoints move monotonically as the tilt increases.
    intervals = []
    left = right = 0
    for i, j, s in edges:
        cut = h[i] + s*i - height
        while left < i and h[left] + s*left < cut:
            left += 1
        right = max(j, right)
        while right < n and h[right+1] + s*(right+1) >= cut:
            right += 1
        intervals.append((left, right, s))

    # Greedy interval cover. No index is covered by more than two choices.
    first, t = 0, 0
    jobs = []
    while first <= n:
        while t < len(intervals) and intervals[t][0] <= first:
            t += 1
        l, u, s = intervals[t - 1]
        assert l <= first <= u
        count = 1 << (min(n+1, 2*(u-l+1)) - 1).bit_length()
        jobs.append((first, u, s, count))
        first = u + 1
    assert sum(job[3] for job in jobs) <= 8 * (n + 1)
    return list(map(math.floor, h)), jobs


def _phase(roots, size):
    # Every transform length divides size. Shift the largest lattice into
    # a gap, avoiding near targets even if a root lies on a sampling circle.
    # Correctness is independent of this heuristic. Failed geometry checks
    # decline a certificate instead of assuming separation.
    turns = sorted((math.atan2(x.imag, x.real) * (size / math.tau)) % 1 for x in roots)
    turns.append(turns[0] + 1)
    j = max(range(len(roots)), key=lambda k: turns[k+1] - turns[k])
    return (acb((turns[j] + turns[j+1])) / size).exp_pi_i()


class _Moments:
    """Truncated log of a normalized product. All operations use complex balls."""
    def __init__(self, order):
        self.count = 0
        self.radius = arb(0)
        self.sums = [acb(0)] * (order + 1)

    def add(self, x):
        self.count += 1
        self.radius = max(self.radius, x.abs_upper())
        p = x
        for k in range(1, len(self.sums)):
            self.sums[k] += p
            p = p * x

    def freeze(self):
        return _Expansion(self)


class _Expansion:
    def __init__(self, data):
        self.count, self.radius = data.count, data.radius
        self.series = acb_poly([acb(0)] + [-x/k for k, x in enumerate(data.sums[1:], 1)])
        # For |u| <= 1/2, the absolute log-series tail per source is
        # <= 2^(-order)/(order+1). Bound both Cartesian components.
        radius = arb(0, self.count * arb(2)**(1 - len(data.sums)) / len(data.sums))
        self.tail = acb(radius, radius)

    def product(self, t):
        if not self.count:
            return acb(1)
        if not (2*self.radius*t.abs_upper() <= 1):
            raise ArithmeticError("product expansion too close to sources")
        return (self.series(t) + self.tail).exp()


class _Box:
    """A quadtree within one dyadic annulus. Coordinates here are normalized."""
    def __init__(self, points, center, half, depth, order, leaf):
        self.center = acb(center)
        self.children = []
        self.expansion = None
        self.points = None
        if len(points) <= leaf:
            self.points = points
            return
        moments = _Moments(order)
        for z in points:
            moments.add(z - self.center)
        self.expansion = moments.freeze()
        if depth == 0:
            return
        buckets = defaultdict(list)
        for z in points:
            key = (1 if z.real >= center.real else -1, 1 if z.imag >= center.imag else -1)
            buckets[key].append(z)
        for (dx, dy), group in buckets.items():
            child = center + complex(dx, dy) * (half/2)
            self.children.append(_Box(group, child, half/2, depth-1, order, leaf))

    def at(self, z):
        if self.points is not None:
            product = acb(1)
            for x in self.points:
                product *= z - x
            return product
        dz = z - self.center
        if dz.abs_lower() > 2.01 * self.expansion.radius:
            return dz**self.expansion.count * self.expansion.product(1/dz)
        if not self.children:
            raise ArithmeticError("crowded box at depth limit")
        product = acb(1)
        for child in self.children:
            product *= child.at(z)
        return product


class _Products:
    def __init__(self, roots, exponents, order, leaf):
        groups = defaultdict(list)
        for x in roots:
            groups[_exponent(x)].append(x)
        scales = sorted(groups)
        targets = sorted(set(exponents))
        self.boxes, self.small, self.large = {}, {}, {}
        # A common prefix of powers and suffix of inverse powers handle
        # arbitrarily distant annuli without a walk across exponent gaps.
        i = 0
        m = _Moments(order)
        for e in targets:
            while i < len(scales) and scales[i] <= e - 3:
                for x in groups[scales[i]]:
                    m.add(acb(x))
                i += 1
            self.small[e] = m.freeze()
        i = len(scales) - 1
        m = _Moments(order)
        factors = []
        for e in reversed(targets):
            # At e+2 the ratio can be arbitrarily close to 1/2. Keep an
            # extra band for a strict test on rounded radii.
            while i >= 0 and scales[i] >= e + 3:
                for x in groups[scales[i]]:
                    m.add(1/acb(x))
                    # A binary counter avoids a long serial chain of
                    # products of rectangular complex enclosures.
                    c = -acb(x)
                    size = 1
                    while factors and size == factors[-1][0]:
                        c *= factors.pop()[1]
                        size *= 2
                    factors.append((size, c))
                i -= 1
            self.large[e] = (math.prod((v for _, v in factors), start=acb(1)), m.freeze())
        for e in targets:
            for t in range(e-2, e+3):
                if t not in groups or t in self.boxes:
                    continue
                scale = arb(2)**t
                points = [acb(x)/scale for x in groups[t]]
                depth = 2*len(roots).bit_length() + 14
                box = _Box(points, 0j, 2, depth, order, leaf)
                self.boxes[t] = (box, scale, scale**len(points))

    def at(self, z, e):
        inner = self.small[e]
        constant, outer = self.large[e]
        p = z**inner.count * inner.product(1/z) * constant * outer.product(z)
        for t in range(e-2, e+3):
            if t in self.boxes:
                box, scale, factor = self.boxes[t]
                p *= factor * box.at(z/scale)
        return p


def circle_errors(a, roots, bits=64, leaf=48):
    """Return upper bounds (normwise, envelope, samples, circles).

    bits controls the desired absolute uncertainty in the scaled
    coefficients. Ball widths and all alias terms are included in the
    returned error bounds. ArithmeticError means no certificate.
    """
    if bits < 8 or leaf < 1:
        raise ValueError("expected at least 8 bits and a positive leaf size")
    a = list(map(complex, a))
    roots = list(map(complex, roots))
    if (len(roots) != len(a) - 1 or not np.all(np.isfinite(a))
            or not np.all(np.isfinite(roots)) or a[-1] == 0):
        raise ValueError("expected a finite polynomial and all its finite roots")
    lo = next(k for k, x in enumerate(a) if x)
    if sum(z == 0 for z in roots) != lo:
        raise ValueError("incorrect multiplicity at zero")
    a = a[lo:]
    roots = [z for z in roots if z]
    n = len(roots)
    if not n:
        return 0., 0., 0, 0

    height = bits + n.bit_length() + 6
    floors, jobs = _bands(a, height)
    order = 2*height + 2*n.bit_length() + 8
    with ctx.workprec(order + 40):
        products = _Products(roots, (math.floor(job[2]) for job in jobs), order, leaf)
        phase = _phase(roots, max(job[3] for job in jobs))
        norms = arb(0)
        scaled = arb(0)
        diffs = []
        for first, last, s, size in jobs:
            radius = arb(2)**(arb(s.numerator)/s.denominator)
            z0 = phase * radius
            values = []
            for j in range(size):
                point = z0 * (acb(2*j)/size).exp_pi_i()
                values.append(products.at(point, math.floor(s)))
            fft = acb.dft(values)
            for k in range(first, last+1):
                recovered = acb(a[-1]) * fft[k % size] / (size * z0**k)
                weight = arb(2)**floors[k]
                diff = (recovered - acb(a[k])).abs_upper()
                if not diff.is_finite():
                    raise ArithmeticError("inconclusive sample enclosure")
                diffs.append((diff, weight))
                scaled = max(scaled, (diff / weight).upper())
                norms += abs(acb(a[k]))**2
        alpha = 2*n*arb(2)**(-height)
        bound = (scaled + 3*alpha)/(1-alpha)
        alias = (3+bound)*alpha
        norm_bound = sum((diff + alias*w)**2 for diff, w in diffs)
        return (_upper((norm_bound / norms).sqrt()), _upper(bound),
                sum(job[3] for job in jobs), len(jobs))
