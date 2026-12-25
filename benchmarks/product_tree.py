"""Choose a product tree that balances counts and first moments on many scales.

The integer
partition is independent of the arithmetic used for polynomial products.
"""
from collections import defaultdict
import math

from flint import acb_poly


def _null_vector(x, y):
    """An integer affine dependence of four plane points."""
    a, b, c = (x[k]-x[3] for k in range(3))
    d, e, f = (y[k]-y[3] for k in range(3))
    u, v, w = b*f-c*e, c*d-a*f, a*e-b*d
    if u or v or w:
        return u, v, w, -u-v-w
    # Collinear. Use any three points with a nonconstant projection.
    for r, s, t in ((a, b, c), (d, e, f)):
        if r or s:
            return s, -r, 0, r-s
        if t:
            return t, 0, -r, r-t
    return 1, -1, 0, 0


def _push(weight, direction, unit):
    """Slide up to a face of [0,unit]^4, then round preserving the sum."""
    # Integer cross multiplication avoids a nearly singular linear solve.
    num, den = 1, 0
    for x, v in zip(weight, direction):
        if v:
            a, b = (unit-x, v) if v > 0 else (x, -v)
            if a*den < num*b:
                num, den = a, b
    parts = [divmod(num*v, den) for v in direction]
    new = [x+q for x, (q, _) in zip(weight, parts)]
    rounding = sum(weight) - sum(new)
    if rounding:
        for i in sorted(range(4), key=lambda j: -parts[j][1])[:rounding]:
            new[i] += 1
    return new


class ProductTree:
    """Balance a list of nonzero points. Scaled exponents are optional.

    Leaves are lists of indices. Internal nodes are pairs. Coordinates
    retain enough bits to resolve even the deepest quadtree boxes.
    """
    def __init__(self, roots, exponents=None, leaf=24):
        if leaf < 1:
            raise ValueError("expected a positive leaf size")
        n = len(roots)
        log = max(1, n.bit_length())
        self.unit = 1 << log
        depth = 2*log + 4
        prec = depth + log + 3
        self.top = prec + 1
        self.bottom = self.top - depth
        self.leaf = leaf
        self.point = []
        self.bands = []
        self.weights = [None] * n
        for j, z in enumerate(roots):
            z = complex(z)
            if not z or not math.isfinite(z.real) or not math.isfinite(z.imag):
                raise ValueError("balance only finite nonzero mantissas")
            e = math.frexp(max(abs(z.real), abs(z.imag)))[1]-1
            self.bands.append(e + (int(exponents[j]) if exponents is not None else 0))
            # Offset into [0,4). The upper endpoint is excluded.
            v = tuple((2 << prec) + int(math.ldexp(u, prec-e)) for u in (z.real, z.imag))
            self.point.append(v)
        self.root = self._build(list(range(n)))

    def _reduce(self, pending):
        """Leave at most three fractional weights in this box."""
        while len(pending) > 3:
            ids = pending[-4:]
            del pending[-4:]
            x, y = zip(*(self.point[i] for i in ids))
            v = _null_vector(x, y)
            old = [self.weights[i] for i in ids]
            new = _push(old, v, self.unit)
            for i, w in zip(ids, new):
                self.weights[i] = w
                if 0 < w < self.unit:
                    pending.append(i)
        return pending

    def _box(self, ids, bit):
        if len(ids) <= 3:
            return ids
        if bit == self.bottom:
            return self._reduce(ids)
        quad = [[], [], [], []]
        for i in ids:
            x, y = self.point[i]
            q = ((x >> bit) & 1) + 2*((y >> bit) & 1)
            quad[q].append(i)
        pending = []
        for child in quad:
            if child:
                pending.extend(self._box(child, bit-1))
        return self._reduce(pending)

    def split(self, ids):
        groups = defaultdict(list)
        for i in ids:
            self.weights[i] = self.unit // 2
            groups[self.bands[i]].append(i)
        remaining = []
        for group in groups.values():
            remaining.extend(self._box(group, self.top))
        need = len(ids)//2 - sum(self.weights[i] == self.unit for i in ids)
        assert 0 <= need <= len(remaining)
        remaining.sort(key=self.weights.__getitem__, reverse=True)
        for j, i in enumerate(remaining):
            self.weights[i] = self.unit if j < need else 0
        return [i for i in ids if self.weights[i]], [i for i in ids if not self.weights[i]]

    def _build(self, ids):
        if len(ids) <= self.leaf:
            return ids
        a, b = self.split(ids)
        return self._build(a), self._build(b)

    def product(self, roots):
        """Use this tree with the supplied acb roots at ambient precision."""
        def visit(node):
            if isinstance(node, list):
                return acb_poly.from_roots([roots[i] for i in node])
            return visit(node[0]) * visit(node[1])

        return visit(self.root)
