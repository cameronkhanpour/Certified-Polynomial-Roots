"""Exact finite tests of the nested power-sum construction.

This version explicitly materializes small mixed projections. It has two
separate observation routines, direct and recursive with shared frames.
Index zero is always the least significant tensor digit.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property, lru_cache
from itertools import product
from math import prod
from operator import index

from . import carries as ca
from .checkpoints import ZERO, Z, _add, _sub


Sparse = dict[int, Z]
Tensor = dict[tuple[int, ...], Z]


@dataclass(frozen=True)
class Domain:
    prime: int = 257
    power: int = 1

    def __post_init__(self):
        p, e = index(self.prime), index(self.power)
        if not 3 < p < (1 << 20) or not ca._prime(p) or not 1 <= e <= 64:
            raise ValueError("invalid prime power")

    @cached_property
    def modulus(self):
        return self.prime**self.power

    @lru_cache(maxsize=256)
    def nodes(self, n):
        if n >= self.prime:
            raise ValueError("power matrix exceeds the residue field")
        return ca._powers(ca._base(self.prime, n), n, self.modulus)


@dataclass
class Stats:
    splits: int = 0
    leaves: int = 0
    terminal: int = 0
    mixed: int = 0
    corrections: int = 0
    canceled: int = 0
    coarse: int = 0
    finers: int = 0
    spatial: int = 0
    empty: int = 0
    frames: int = 0
    recursive_frames: int = 0
    frame_combinations: int = 0


def _difference(a, b, modulus):
    z = dict(a)
    for k, v in b.items():
        ca._put(z, k, ca._mod(_sub(z.get(k, ZERO), v), modulus))
    return z


def _accumulate(a, b, modulus, stats):
    stats.corrections += len(b)
    for k, v in b.items():
        x = ca._mod(_add(a.get(k, ZERO), v), modulus)
        stats.canceled += int(x == ZERO)
        ca._put(a, k, x)


@lru_cache(maxsize=256)
def _indices(dims):
    return {key: j for j, key in enumerate(ca._keys(dims))}


def _tensor(row, sizes):
    keys = ca._keys(sizes)
    return {keys[k]: v for k, v in row.items()}


def _flat(values, sizes):
    ids = _indices(sizes)
    return {ids[k]: v for k, v in values.items()}


def sparse(values, modulus):
    out = {}
    for i, v in enumerate(values):
        ca._put(out, i, ca._mod((index(v[0]), index(v[1])), modulus))
    return out


def _linear_axis(data, i, tag, *, inverse=False, marked=False):
    out = {}
    for k, row in ca._groups(data, i).items():
        result = tag.apply(row, inverse=inverse, marked=marked)
        for j, z in result.items():
            out[ca._change(k, i, j)] = z
    return out


@dataclass(frozen=True)
class Label:
    ring: Domain
    radices: tuple[int, ...]
    selected: frozenset[int]

    @cached_property
    def size(self):
        return prod(self.radices)

    def apply(self, row, *, inverse=False, marked=True):
        if inverse and marked:
            raise ValueError("the inverse is for a full square map")
        x = _tensor(row, self.radices)
        m = self.ring.modulus
        for i, n in enumerate(self.radices):
            a = self.ring.nodes(n)
            x = ca._pass(x, i, ca._inverse(a, m) if inverse else a, m)
        z = _flat(x, self.radices)
        if marked:
            return {k: v for k, v in z.items() if k in self.selected}
        return z


@dataclass(frozen=True)
class Line:
    size: int
    checks: int
    ring: Domain = Domain()

    def __post_init__(self):
        if not 2 <= self.checks <= self.size <= 128 or self.checks % 2:
            raise ValueError("invalid power check count")
        self.ring.nodes(self.size)

    @cached_property
    def distance(self):
        return self.checks // 2 + 1

    @cached_property
    def labels(self):
        return (Label(self.ring, (self.size,), frozenset(range(self.checks))),)

    def decode(self, observations, stats=None):
        if stats is not None:
            stats.leaves += 1
        s, = observations
        plan = ca.Plan((self.size,), (self.checks,), 1, self.ring.prime, self.ring.power)
        return ca.line([s.get(i, ZERO) for i in range(self.checks)], self.size, plan)


@dataclass(frozen=True)
class Split:
    """Ordered levels run from the smallest to largest correction capacity.

    Each inner tuple describes the levels for one axis. A type is an
    ordered pair of a level index and a label index at that level.
    """

    axes: tuple[tuple[Line | Split, ...], ...]
    quotas: tuple[int, ...]

    def __post_init__(self):
        if not self.axes or not all(self.axes):
            raise ValueError("nonempty child codes required")
        if len(self.axes) >= self.ring.prime:
            raise ValueError("frame too wide")
        if any(len(a) != self.levels or any(v.ring != self.ring for v in a) for a in self.axes):
            raise ValueError("mismatched axes")
        for axis in self.axes:
            if any(v.size != axis[0].size for v in axis):
                raise ValueError("each axis must have a consistent width")
            if any(x.distance > y.distance for x, y in zip(axis, axis[1:])):
                raise ValueError("levels must have nondecreasing correction capacity")
        if self.size > 1 << 17 or (len(self.types) + 1) ** len(self.axes) > 1 << 17:
            raise ValueError("small exact study only")
        if len(self.types) != len(self.quotas) or not all(
            1 <= index(w) <= len(self.axes) for w in self.quotas
        ):
            raise ValueError("one valid quota required per type")

    @cached_property
    def ring(self):
        return self.axes[0][0].ring

    @cached_property
    def sizes(self):
        return tuple(a[0].size for a in self.axes)

    @cached_property
    def size(self):
        return prod(self.sizes)

    @cached_property
    def levels(self):
        return len(self.axes[0])

    @cached_property
    def types(self):
        return tuple(
            (j, k)
            for j in range(self.levels)
            for k in range(max(len(axis[j].labels) for axis in self.axes))
        )

    def child_label(self, i, f):
        j, k = self.types[f]
        tags = self.axes[i][j].labels
        return tags[k % len(tags)]

    @cached_property
    def labels(self):
        tags = []
        for f, w in enumerate(self.quotas):
            child = [self.child_label(i, f) for i in range(len(self.axes))]
            marked = frozenset(
                t
                for t, key in enumerate(ca._keys(self.sizes))
                if sum(v in tag.selected for v, tag in zip(key, child)) >= w
            )
            radices = tuple(v for item in child for v in item.radices)
            tags.append(Label(self.ring, radices, marked))
        return tuple(tags)

    def terminal(self, path):
        return next((f for f, w in enumerate(self.quotas) if path.count(f) >= w), None)

    @cached_property
    def distance(self):
        """Finite strict threshold, accounting for all earlier false proposals.

        A fiber left after a level has original weight at least the
        threshold of that level minus all preceding proposal capacities.
        The maximum over already completed levels is also a lower bound.
        """
        @lru_cache(None)
        def visit(path):
            if self.terminal(path) is not None:
                return self.size + 1
            i = len(path)
            if i == len(self.axes):
                return 1
            required = self.size + 1
            spent, survivors = 0, 1
            for level, code in enumerate(self.axes[i]):
                for f, (j, _) in enumerate(self.types):
                    if level == j:
                        required = min(required, survivors * visit(path + (f,)))
                survivors = max(survivors, code.distance - spent)
                spent += code.distance - 1
            return min(required, survivors * visit(path + (-1,)))

        return visit(())

    def _terminal_data(self, observations, stats):
        """Extract the terminal patterns, with all unmarked axes spatial."""
        result = {}
        count = len(self.axes)
        for path in product(range(-1, len(self.types)), repeat=count):
            f = self.terminal(path)
            if f is None:
                continue
            chosen = [i for i, u in enumerate(path) if f == u][: self.quotas[f]]
            x = {
                k: value
                for k, value in _tensor(observations[f], self.sizes).items()
                if all(k[i] in self.child_label(i, f).selected for i in chosen)
            }
            for i, u in enumerate(path):
                if i in chosen or u == f:
                    if u == f and i not in chosen:
                        x = {k: v for k, v in x.items() if k[i] in self.child_label(i, u).selected}
                    continue
                x = _linear_axis(x, i, self.child_label(i, f), inverse=True)
                if u != -1:
                    x = _linear_axis(x, i, self.child_label(i, u), marked=True)
            result[path] = x
            stats.mixed += int(len({j for j in path if j >= 0}) > 1)
        return result

    def _subtract(self, data, i, proposal):
        for path, payload in data.items():
            x = proposal
            for j in range(i, len(path)):
                f = path[j]
                if f >= 0:
                    x = _linear_axis(x, j, self.child_label(j, f), marked=True)
            data[path] = _difference(payload, x, self.ring.modulus)

    def _decode(self, path, data, stats):
        # Prior coordinates remain in the keys. Thus one call handles all
        # slices of the same prefix pattern at once.
        i = len(path)
        if self.terminal(path) is not None:
            stats.terminal += 1
            return data[path + (-1,) * (len(self.axes) - i)]
        if i == len(self.axes) or not any(data.values()):
            stats.empty += 1
            return {}

        def extend(f):
            return self._decode(
                path + (f,), {k: z for k, z in data.items() if k[i] == f}, stats
            )

        out = {}
        for level, code in enumerate(self.axes[i]):
            groups = []
            for label in range(len(code.labels)):
                f = self.types.index((level, label))
                groups.append(ca._groups(extend(f), i))
            proposal = {}
            for k in set().union(*(v.keys() for v in groups)):
                info = tuple(view.get(k, {}) for view in groups)
                row = code.decode(info, stats)
                if len(row) >= code.distance:
                    raise ArithmeticError("uncapped decoder")
                for j, z in row.items():
                    proposal[ca._change(k, i, j)] = z
            if level:
                stats.finers += len(proposal)
            else:
                stats.coarse += len(proposal)
            if proposal:
                _accumulate(out, proposal, self.ring.modulus, stats)
                self._subtract(data, i, proposal)
        rest = extend(-1)
        stats.spatial += len(rest)
        _accumulate(out, rest, self.ring.modulus, stats)
        return out

    def decode(self, observations, stats=None):
        stats = Stats() if stats is None else stats
        if len(observations) != len(self.types):
            raise ValueError("wrong observation count")
        if not any(observations):
            return {}
        stats.splits += 1
        data = self._terminal_data(observations, stats)
        x = self._decode((), data, stats)
        return _flat(x, self.sizes) if len(x) < self.distance else {}


def _parts(sizes, factors):
    if not factors:
        return ((),) * len(sizes)
    i = 0
    groups = []
    for width in sizes:
        n = 1
        start = i
        while n < width and i < len(factors):
            n *= len(factors[i])
            i += 1
        if n != width:
            raise ValueError("unaligned factor split")
        groups.append(tuple(factors[start:i]))
    if i != len(factors):
        raise ValueError("unused factor")
    return tuple(groups)


def _native(row, width, factors, modulus):
    if not factors:
        return row
    dense = [row.get(j, ZERO) for j in range(width)]
    stride = 1
    for a in factors:
        dense = ca._gaussian_act(dense, stride, a, modulus)
        stride *= len(a)
    if stride != width:
        raise ValueError("wrong factor product")
    return {j: z for j, z in enumerate(dense) if z != ZERO}


def _ordinary(values, axis, tag, factors):
    z = {}
    for k, row in ca._groups(values, axis).items():
        x = _native(row, tag.size, factors, tag.ring.modulus)
        for j, u in tag.apply(x, marked=False).items():
            z[ca._change(k, axis, j)] = u
    return z


def _mix(records, weights, mod, stats):
    sums = {}
    for v, row in zip(weights, records):
        for k, a in row.items():
            u = _add(sums.get(k, ZERO), ca._scale(a, v, mod))
            ca._put(sums, k, ca._mod(u, mod))
    stats.frame_combinations += 1
    return sums


def _marked_axis(values, i, code, label, factors, stats):
    groups = ca._groups(values, i)
    if not groups:
        return {}
    answer = _batch(tuple(groups.values()), code, label, factors, stats, True)
    return {
        ca._change(k, i, j): v
        for k, row in zip(groups, answer, strict=True)
        for j, v in row.items()
    }


def _batch(records, code, label, factors, stats, nested):
    ring = code.ring
    if isinstance(code, Line):
        return [
            code.labels[0].apply(_native(row, code.size, factors, ring.modulus)) for row in records
        ]
    # The same type must have enough marks. Their positions need not
    # agree at two different output addresses.
    mod = ring.modulus
    out = []
    w = code.quotas[label]
    level, child_id = code.types[label]
    parts = _parts(code.sizes, factors)
    frame = ring.nodes(len(code.axes))
    for start in range(0, len(records), w):
        group = records[start : start + w]
        stats.frames += 1
        stats.recursive_frames += int(nested)
        columns = []
        for i, axis in enumerate(code.axes):
            mixed = _tensor(_mix(group, frame[i], mod, stats), code.sizes)
            child = axis[level]
            index = child_id % len(child.labels)
            local = _marked_axis(mixed, i, child, index, parts[i], stats)
            for j in range(len(code.axes)):
                if j != i:
                    local = _ordinary(local, j, code.child_label(j, label), parts[j])
            columns.append(local)
        ans = [{} for row in group]
        ids = _indices(code.sizes)
        # A zero measurement in every column produces a zero answer.
        for k in set().union(*(v.keys() for v in columns)):
            hit = [i for i, t in enumerate(k) if t in code.child_label(i, label).selected]
            if len(hit) < w:
                continue
            inv = ca._inverse(tuple(frame[i][:w] for i in hit[:w]), mod)
            x = [columns[i].get(k, ZERO) for i in hit[:w]]
            for row, weights in zip(ans, inv):
                ca._put(row, ids[k], ca._sum(enumerate(x), weights, mod))
        out.extend(ans)
    return out


def observe(records, code, *, factors=(), stats=None):
    """Use the transposed frame recursively, returning the marked sums."""
    stats = Stats() if stats is None else stats
    inputs = tuple(records)
    if not inputs or any(any(i < 0 or i >= code.size for i in row) for row in inputs):
        raise ValueError("invalid records")
    measured = [
        _batch(inputs, code, j, factors, stats, False) for j in range(len(code.labels))
    ]
    return list(zip(*measured, strict=True))


def direct(records, code, *, factors=()):
    """Compute the entire product before restricting, for external checks."""
    out = []
    for row in records:
        v = _native(row, code.size, factors, code.ring.modulus)
        out.append(tuple(label.apply(v) for label in code.labels))
    return out


def correction(data, v, denominator, code, factors, stats=None):
    """Recover (A data - v) / D modulo the code's prime power.

    A is the tensor of the supplied factors. The caller must verify a
    weight bound strictly below code.distance.
    """
    m = code.ring.modulus
    if len(v) != len(data) or len(v) != code.size:
        raise ValueError("input length mismatch")
    left = observe([sparse(data, m)], code, factors=factors, stats=stats)[0]
    right = observe([sparse(v, m)], code, stats=stats)[0]
    measurements = tuple(ca._delta(x, y, denominator, m) for x, y in zip(left, right, strict=True))
    updates = code.decode(measurements, stats)
    return [updates.get(j, ZERO) for j in range(code.size)]



@dataclass(frozen=True)
class Plan:
    sizes: tuple[int, ...]
    code: Split

    @property
    def modulus(self):
        return self.code.ring.modulus

    @property
    def distance(self):
        return self.code.distance

    def quotient(self, x, v, d, factors):
        stats = Stats()
        return correction(x, v, d, self.code, factors, stats), stats


def experiment_plans(sizes):
    """Nested layout for very small cyclic grids, with one deeper split."""
    if not 2 <= len(sizes) <= 6 or not all(2 <= n <= 16 for n in sizes):
        raise ValueError("use two through six small axes")
    plans = []
    for p in (257, 263, 269):
        ring = Domain(p, 2)
        axes = []
        pos = 0
        if len(sizes) > 2 and sizes[0] * sizes[1] <= 128:
            halves = tuple((Line(n, 2, ring),) for n in sizes[:2])
            first = Split(halves, (2,))
            axes.append((first, Line(first.size, max(2, first.size - 2), ring)))
            pos = 2
        for n in sizes[pos:]:
            axes.append((Line(n, 2, ring), Line(n, max(2, n - 2), ring)))
        code = Split(tuple(axes), (1, 2))
        plans.append(Plan(sizes, code))
    return tuple(plans)
