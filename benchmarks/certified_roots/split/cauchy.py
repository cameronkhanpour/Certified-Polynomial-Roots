"""Ball-arithmetic reference for the single-grid Cauchy readout.

This module tests the interpolation kernel separately from the solver.
Every returned value encloses the polynomial at the original query.
Tree arithmetic uses Arb, including multipoint polynomial remainders.
The theoretical word packing and root correction schedule are separate.
"""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from math import floor

from flint import acb, acb_poly, acb_series, arb, ctx

from .local import Retry, precision_lock, two


@dataclass
class Stats:
    shifted: int = 0
    far: int = 0
    near: int = 0
    early: int = 0
    depth: int = 0
    levels: int = 0
    sources: int = 0
    terminals: int = 0
    batches: int = 0
    max_leaf: int = 0


def _cover(error):
    """A disk is covered by the complex interval with these radii."""
    a = arb(0, error.upper())
    return acb(a, a)


def _level(x, depth):
    h = 4.0 * 2.0**-depth
    v = complex(x)
    return floor((v.real + 2.0) / h), floor((v.imag + 2.0) / h)


def _center(ij, h):
    return complex((ij[0] + 0.5) * h - 2, (ij[1] + 0.5) * h - 2)


def _parent(ij):
    return ij[0] // 2, ij[1] // 2


def _stop(z, limit):
    lo, hi = 0, limit
    while lo < hi:
        depth = (lo + hi) // 2
        h = 4.0 * 2.0**-depth
        if abs(abs(_center(_level(z, depth), h)) - 1) <= 10 * h:
            lo = depth + 1
        else:
            hi = depth
    return lo


def _normalized(nodes, indices, center, h):
    out = [(nodes[i] - center) / h for i in indices]
    if not all(z.abs_upper() < 0.75 for z in out):
        raise Retry("source or target outside its assigned square")
    return out


def _fractions(nodes, weights, indices, *, moments):
    # Two numerators over a shared denominator.
    rows = []
    for x, i in zip(nodes, indices):
        d = acb_poly([1, -x] if moments else [x, -1])
        rows.append((d, *(acb_poly([w[i]]) for w in weights)))
    while len(rows) > 1:
        pairs = [
            (p * q, a * q + p * c, b * q + p * d)
            for (p, a, b), (q, c, d) in zip(rows[::2], rows[1::2])
        ]
        if len(rows) & 1:
            pairs.append(rows[-1])
        rows = pairs
    return rows[0]


def _factorials(q):
    row = [arb(1)]
    for i in range(1, 2 * q):
        row.append(row[-1] * i / (2 * q))
    return row


def _upward(moments, e, f, q):
    # Binomial shift of moments, transposed relative to the Taylor shift.
    powers = [acb(1)]
    for i in range(1, q):
        powers.append(powers[-1] * e)
    left = acb_poly([powers[i] / f[i] for i in range(q)])
    for row in moments:
        right = acb_poly([row[i] * two(-i) / f[i] for i in range(q)])
        p = left * right
        yield acb_poly([p[i] * f[i] for i in range(q)])


def _kernel(a, f):
    values = []
    prev = acb(1)
    for scale in f:
        prev /= a
        values.append(prev * scale)
    return acb_poly(values)


def _diagonal(moments, f, q):
    return tuple(
        acb_poly([row[i] * (-1) ** i / f[i] for i in reversed(range(q))]) for row in moments
    )


def _interaction(diagonal, kernel, f, q, h):
    for row in diagonal:
        p = row * kernel
        yield acb_poly([p[i + q - 1] / (f[i] * h) for i in range(q)])


def _sum_pair(a, b):
    x, y = b
    return a[0] + x, a[1] + y


def _tree(nodes, weights, targets, stats, depth, q, block):
    """Return two Cauchy sums. Bound the discarded tail once per target."""
    stats.depth = depth
    stats.levels = depth + 1
    leaf_h = 4.0 * 2.0**-depth
    sources = defaultdict(list)
    for i, z in enumerate(nodes):
        sources[_level(z, depth)].append(i)
    stats.max_leaf = max(map(len, sources.values()))
    terminals = [defaultdict(list) for _ in range(depth + 1)]
    for i, z in enumerate(targets):
        j = _stop(z, depth)
        stats.early += int(j < depth)
        terminals[j][_level(z, j)].append(i)
    stats.terminals = sum(len(keys) for keys in terminals)

    f = _factorials(q)
    empty = acb_poly(), acb_poly()
    moments = [{} for _ in terminals]
    children = [defaultdict(list) for _ in terminals]
    active = [set(level) for level in terminals]
    for k, indices in sources.items():
        alpha = _normalized(nodes, indices, _center(k, leaf_h), leaf_h)
        d, a, b = _fractions(alpha, weights, indices, moments=True)
        inv = acb_series(d, q).inv()
        moments[-1][k] = tuple(acb_poly((acb_series(row, q) * inv).coeffs()) for row in (a, b))
    for j in reversed(range(depth)):
        h = 4.0 * 2.0**-j
        for k, rows in moments[j + 1].items():
            parent = _parent(k)
            children[j][parent].append(k)
            e = (_center(k, h / 2) - _center(parent, h)) / h
            moments[j][parent] = _sum_pair(moments[j].get(parent, empty), _upward(rows, e, f, q))
        active[j].update(_parent(k) for k in active[j + 1])
    if set(moments[0]) != {(0, 0)} or active[0] != {(0, 0)}:
        raise ValueError("queries must be strictly inside the initial square")
    stats.sources = sum(len(level) for level in moments)
    kernels = {}
    values = [None] * len(targets)
    # For |alpha|,|u| <= 3/4 and |a| > 8 the omitted double tail for
    # each source is <= (1/4)^q / h. A pair occurs at most once.
    tail = [_cover(sum(w.abs_upper() for w in row) * two(-2 * q) / leaf_h) for row in weights]
    near = {}
    expansions = {}
    for j in range(depth + 1):
        next_near = {}
        next_expansions = {}
        scaled = {}
        h = 4.0 * 2.0**-j
        for k in active[j]:
            t = _center(k, h)
            if j:
                parent = _parent(k)
                e = (t - _center(parent, 2 * h)) / (2 * h)
                shift = acb_poly([e, 0.5])
                pair = tuple(poly(shift) for poly in expansions[parent])
                pairs = (u for v in near[parent] for u in children[j - 1][v])
            else:
                pair = empty
                pairs = iter([(0, 0)])
            pending = []
            for src in pairs:
                a = complex(src[0] - k[0], src[1] - k[1])
                if a.real**2 + a.imag**2 <= 64:
                    pending.append(src)
                    continue
                if a not in kernels:
                    kernels[a] = _kernel(a, f)
                if src not in scaled:
                    scaled[src] = _diagonal(moments[j][src], f, q)
                pair = _sum_pair(pair, _interaction(scaled[src], kernels[a], f, q, h))
                stats.far += 1
            next_near[k], next_expansions[k] = pending, pair
            indices = terminals[j].get(k, [])
            if not indices:
                continue
            if pending and j != depth:
                raise Retry("stopped at a square with unresolved source neighbors")
            # Compute near denominators only once per terminal square.
            fractions = []
            for src in pending:
                support = sources[src]
                lambdas = [(nodes[i] - t) / h for i in support]
                fractions.append(_fractions(lambdas, weights, support, moments=False))
            stats.near += len(pending)
            for start in range(0, len(indices), block):
                ids = indices[start : start + block]
                u = _normalized(targets, ids, t, h)
                v = [poly.evaluate(u) for poly in pair]
                for d, a, b in fractions:
                    den = d.evaluate(u)
                    if any(z.contains(0) for z in den):
                        raise Retry("insufficient precision at a near denominator")
                    for col, row in zip(v, (a, b)):
                        for l, num in enumerate(row.evaluate(u)):
                            col[l] += num / (den[l] * h)
                for l, i in enumerate(ids):
                    values[i] = (v[0][l] + tail[0], v[1][l] + tail[1])
                stats.batches += 1
        near, expansions = next_near, next_expansions
    return values


def evaluate(y, n, targets, *, bits=96, order=None, workbits=None, block=None, reverse=False):
    """Enclose the truncated negative DFT of y as a polynomial at targets.

    The coefficient at j is sum_t y[t] * exp(-2 pi i t j/m). Include
    any desired normalization in y. With reverse=True use the coefficients
    in the opposite order. The enclosure includes analytic tail and query
    displacement. Requesting 'bits' controls the nominal precision. Inspect
    the returned radii for achieved accuracy.
    """
    m = len(y)
    if not 0 <= n < m or bits <= 0 or not targets:
        raise ValueError("need 0 <= n < m, a positive bit budget and at least one target")
    t = m.bit_length()
    block = 4 * t if block is None else block
    q = (bits + 4 * t + 1) // 2 if order is None else order
    if block < 1 or q < 1:
        raise ValueError("block length and series order must be positive")
    depth = max(0, (4 * m // block).bit_length() - 1)
    if depth > 42:
        raise ValueError("reference assigns squares with binary64 indices")
    workbits = 3 * bits + 6 * q + 10 * block + 32 if workbits is None else workbits
    if workbits < 32:
        raise ValueError("at least 32 working bits are required")
    with precision_lock, ctx.workprec(workbits):
        old = ctx.cap
        try:
            ctx.cap = q
            return _evaluate(
                [acb(v) for v in y], n, [acb(z) for z in targets], bits, q, block, depth, reverse
            )
        finally:
            ctx.cap = old


def _evaluate(y, n, queries, bits, q, block, depth, reverse):
    m = len(y)
    stats = Stats()
    if not all(z.is_finite() for z in y + queries):
        raise ValueError("all weights and queries must be finite")
    nodes = [(acb(2 * i) / m).exp_pi_i() for i in range(m)]
    if reverse:
        y = [nodes[(n * i) % m] * y[-i % m] for i in range(m)]
    weights = (
        [u * v for u, v in zip(nodes, y)],
        [nodes[(-n * i) % m] * v for i, v in enumerate(y)],
    )
    delta = two(-bits - 4 * m.bit_length())
    mass = sum(z.abs_upper() for z in y)
    targets = []
    loss = []
    for z in queries:
        w = z.mid()
        if not (abs(abs(w) - 1) > 2 * delta):
            w = (w * (1 + 5 * delta)).mid()
            stats.shifted += 1
        if not (abs(abs(w) - 1) >= delta):
            raise Retry("insufficient precision to displace a target from the unit circle")
        if not w.abs_upper() < 2:
            raise ValueError("queries must have modulus strictly below 2")
        r = max(arb(1), w.abs_upper(), z.abs_upper())
        loss.append(_cover((w - z).abs_upper() * mass * (n * (n + 1) // 2) * r ** max(n - 1, 0)))
        targets.append(w)
    pair = _tree(nodes, weights, targets, stats, depth, q, block)
    result = [g - w ** (n + 1) * h + err for (g, h), w, err in zip(pair, targets, loss)]
    if not all(z.is_finite() for z in result):
        raise Retry("nonfinite Cauchy value")
    return result, stats
