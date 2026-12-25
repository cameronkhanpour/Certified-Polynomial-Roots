"""Deterministic bisections for the full-precision product certificate.

A root outside the disk is reflected only for *partitioning*. The
actual convolution still uses the root supplied by the caller. Three
harmonic moments (orders 0, 1 and 2) control the log potential of a
node and of a complement of pairwise disjoint nodes. All coordinates, indices and weights are integers.
"""
from __future__ import annotations

from math import gcd

from dyadic_arithmetic import div, mul


def reflect(x, y, depth):
    """Return a grid point inside the unit disk in the same direction."""
    r = mul(x, x) + mul(y, y)
    if r <= 1 << (2*depth):
        return x, y
    def component(v):
        z = div(abs(v) << (2*depth), r)
        return -z if v < 0 else z
    return component(x), component(y)


def _direction(points):
    """Integer dependence of six columns (1, x, y, x²−y², 2xy).

    Fixed-dimensional fraction-free elimination. Duplicate points and
    lower-rank inputs do not require a perturbation or a second prime.
    """
    basis = [None]*5
    for k,(x,y) in enumerate(points):
        row = [1,x,y,mul(x,x)-mul(y,y),2*mul(x,y)] + [int(i==k) for i in range(6)]
        for j,base in enumerate(basis):
            b = row[j]
            if not b:
                continue
            if base is None:
                basis[j] = row
                break
            a = base[j]
            for i in range(j,len(row)):
                row[i] = mul(a,row[i]) - mul(b,base[i])
            g = gcd(*row)
            if g > 1:
                row = [div(v,g) for v in row]
        else:
            return row[5:]
    raise ArithmeticError("six columns must be dependent")


def _slide(weights, direction, unit):
    """Reach a face of the box and round the remaining weights, preserving mass."""
    num, den = 1, 0
    for w,v in zip(weights,direction):
        if v:
            a, b = (unit-w,v) if v>0 else (w,-v)
            if mul(a,den) < mul(num,b):
                num,den = a,b
    if not den:
        raise ArithmeticError("missing nonzero direction")
    rounded = []
    remainders = []
    for w,v in zip(weights,direction):
        x = mul(num,v)
        q = div(x,den)
        rounded.append(w+q)
        remainders.append(x-mul(den,q))
    need = sum(weights)-sum(rounded)
    for j in sorted(range(6),key=remainders.__getitem__,reverse=True)[:need]:
        rounded[j] += 1
    return rounded


class Balanced:
    """Each projected point lies in [−1,1]² on the 2^−depth grid.

    Divide [−2,2)² into dyadic boxes down to this grid. The two's
    complement bits below the sign are unaffected by the offset.
    """
    def __init__(self, points, depth):
        self.points = points
        self.depth = depth
        self.unit = 1 << (len(points).bit_length()+3)
        self.weights = [0]*len(points)

    def _thin(self, ids):
        while len(ids)>5:
            window = ids[-6:]
            del ids[-6:]
            v = _direction([self.points[j] for j in window])
            w = _slide([self.weights[j] for j in window],v,self.unit)
            for i,t in zip(window,w):
                self.weights[i] = t
                if 0 < t < self.unit:
                    ids.append(i)
        return ids

    def _boxes(self, ids, bit):
        if len(ids)<=5:
            return ids
        if bit<0:
            return self._thin(ids)
        groups = [[],[],[],[]]
        for i in ids:
            x,y = self.points[i]
            groups[((x>>bit)&1)+2*((y>>bit)&1)].append(i)
        remaining = []
        for group in groups:
            if group:
                remaining.extend(self._boxes(group,bit-1))
        return self._thin(remaining)

    def split(self, ids):
        """Freeze a near-half partition, returning new arrays of indices."""
        for i in ids:
            self.weights[i] = self.unit//2
        left = self._boxes(ids,self.depth+1)
        need = len(ids)//2 - sum(self.weights[i]==self.unit for i in ids)
        if not 0<=need<=len(left):
            raise ArithmeticError("fractional count invariant")
        left.sort(key=self.weights.__getitem__,reverse=True)
        for j,i in enumerate(left):
            self.weights[i] = self.unit if j<need else 0
        return [i for i in ids if self.weights[i]], [i for i in ids if not self.weights[i]]


def phase_key(point, depth):
    """An integer pseudoangle for the cheap first ordering."""
    x,y = point
    r = abs(x)+abs(y)
    if not r:
        return 0
    k = div((r-x)<<depth,r)
    return k if y>=0 else (4<<depth)-k


def guard(n):
    """Uniform log2 growth allowance for one omitted subtree."""
    return min(n, 2304*(2*n.bit_length()+8)+10)
