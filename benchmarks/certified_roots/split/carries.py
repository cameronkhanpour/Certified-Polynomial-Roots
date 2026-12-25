"""Exact, small reference for deterministic sparse carry decoding.

Power matrices, local transforms and interpolation are deliberately dense
at these sizes. All arithmetic on the grids and syndromes is integral.
The solver refuses an insufficient support or end-of-pass energy bound.
"""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from operator import index
from typing import TYPE_CHECKING

import numpy as np

from . import checkpoints as cp
from .balance import Angular, _row
from .checkpoints import Z, ZERO, ONE, _add, _sub, _mul
from .local import Retry

if TYPE_CHECKING:
    from .nested import Stats as NestedStats

Key = tuple[int, ...]
Sparse = dict[Key, Z]


def _prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def _base(p, width):
    for a in range(2, p):
        if len({pow(a, t, p) for t in range(width)}) == width:
            return a
    raise ValueError("insufficient distinct powers")


@dataclass(frozen=True)
class Plan:
    sizes: tuple[int, ...]
    checks: tuple[int, ...]
    marked: int = 1
    prime: int = 17
    power: int = 1

    def __post_init__(self):
        s, h = tuple(map(index, self.sizes)), tuple(map(index, self.checks))
        w, p, e = index(self.marked), index(self.prime), index(self.power)
        if not s or not 1 <= w <= len(s) or len(s) != len(h):
            raise ValueError("inconsistent number of axes")
        if not all(2 <= t <= b <= 128 and t % 2 == 0 for b, t in zip(s, h)):
            raise ValueError("small positive even moment counts required")
        if max(max(s), len(s), 3) >= p or p >= 1 << 24 or not _prime(p) or not 1 <= e <= 128:
            raise ValueError("invalid odd prime power")
        if prod(s) > 1 << 18:
            raise ValueError("small exact study only")
        object.__setattr__(self, "sizes", s)
        object.__setattr__(self, "checks", h)
        object.__setattr__(self, "marked", w)
        object.__setattr__(self, "prime", p)
        object.__setattr__(self, "power", e)

    @property
    def modulus(self):
        return self.prime**self.power

    @property
    def base(self):
        return _base(self.prime, max(len(self.sizes), max(self.sizes)))

    @property
    def distance(self):
        """Guaranteed uniqueness for fewer than this many input positions."""
        terms = sorted(t // 2 + 1 for t in self.checks)
        return prod(terms[: len(terms) - self.marked + 1])

    @property
    def count(self):
        return prod(self.sizes)

    def quotient(self, x, v, d, factors):
        stats = Stats()
        target = measure([x], self, factors, stats)[0]
        known = measure([v], self, stats=stats)[0]
        signal = _delta(target, known, d, self.modulus)
        return dense(decode(signal, self, stats), self), stats


@dataclass
class Stats:
    mixed: int = 0
    measurements: int = 0
    subsets: int = 0
    fibers: int = 0
    proposals: int = 0
    canceled: int = 0
    sparse_updates: int = 0
    empty_children: int = 0
    depth: int = 0


def _mod(z, modulus):
    return z[0] % modulus, z[1] % modulus


def _scale(x, t, modulus):
    return x[0] * t % modulus, x[1] * t % modulus


def _center(x, m):
    return (x + m // 2) % m - m // 2


def _centered(z, m):
    return _center(z[0], m), _center(z[1], m)


def _linear(rows, rhs, modulus):
    """Solve a full-column-rank system with unit pivots or report no fit."""
    columns = len(rows[0])
    a = [[v % modulus for v in row] + [y % modulus] for row, y in zip(rows, rhs, strict=True)]
    for j in range(columns):
        i = next((k for k in range(j, len(a)) if gcd(a[k][j], modulus) == 1), None)
        if i is None:
            return None
        a[i], a[j] = a[j], a[i]
        f = pow(a[j][j], -1, modulus)
        a[j] = [v * f % modulus for v in a[j]]
        for i, row in enumerate(a):
            if i != j and row[j]:
                s = row[j]
                a[i] = [(x - s * y) % modulus for x, y in zip(row, a[j])]
    if any(row[-1] for row in a[columns:]):
        return None
    return tuple(row[-1] for row in a[:columns])


@lru_cache(maxsize=128)
def _powers(base, length, modulus):
    return tuple(tuple(pow(base, i * j, modulus) for j in range(length)) for i in range(length))


@lru_cache(maxsize=128)
def _inverse(rows, modulus):
    n = len(rows)
    cols = [_linear(rows, [int(i == j) for i in range(n)], modulus) for j in range(n)]
    if any(z is None for z in cols):
        raise ArithmeticError("noninvertible power matrix")
    return tuple(zip(*cols, strict=True))


def _field(sums, powers, p):
    """Decode up to h/2 known nodes by finding the monic locator."""
    h, n = len(sums), len(powers)
    q = [v % p for v in sums]
    if not any(q):
        return {}
    for degree in range(1, h // 2 + 1):
        rows = [q[j : j + degree] for j in range(h - degree)]
        sol = _linear(rows, [-v for v in q[degree:]], p)
        if sol is None:
            continue
        roots = [
            j
            for j in range(n)
            if (powers[degree][j] + sum(a * row[j] for a, row in zip(sol, powers))) % p == 0
        ]
        if len(roots) != degree:
            continue
        submatrix = [[r[i] for i in roots] for r in powers[:h]]
        values = _linear(submatrix, q, p)
        if values is not None:
            return {j: a for j, a in zip(roots, values) if a}
    return None


def _digits(sums, powers, p, e):
    """Lift sparse field answers one digit at a time with fixed node powers."""
    h = len(sums)
    out = {}
    weight = 1
    for _ in range(e):
        digit = _field(sums, powers, p)
        if digit is None:
            return None
        for j, a in digit.items():
            out[j] = out.get(j, 0) + weight * a
        if len(out) > h // 2:
            return None
        left = [v - sum(row[j] * a for j, a in digit.items()) for v, row in zip(sums, powers)]
        if any(x % p for x in left):
            raise ArithmeticError("inexact prime digit")
        sums = [x // p for x in left]
        weight *= p
    return out


def line(sums, size, plan):
    """Fit a light complex fiber. A heavy input may yield a false proposal."""
    p, e, modulus = plan.prime, plan.power, plan.modulus
    h = len(sums)
    if not 2 <= h <= size or h % 2 or size not in plan.sizes:
        raise ValueError("invalid fiber dimensions")
    powers = _powers(plan.base, size, modulus)
    u = _digits([v[0] for v in sums], powers, p, e)
    v = _digits([v[1] for v in sums], powers, p, e)
    if u is None or v is None or len(u.keys() | v.keys()) > h // 2:
        return {}
    out = {i: (u.get(i, 0), v.get(i, 0)) for i in u.keys() | v.keys()}
    for target, row in zip(sums, powers):
        if _sum(out.items(), row, modulus) != _mod(target, modulus):
            return {}
    return out


def _sum(entries, row, modulus):
    x = y = 0
    for j, z in entries:
        x += z[0] * row[j]
        y += z[1] * row[j]
    return x % modulus, y % modulus


def _put(data, key, z):
    if z == ZERO:
        data.pop(key, None)
    else:
        data[key] = z


def _change(key, axis, i):
    return key[:axis] + (i,) + key[axis + 1 :]


def _groups(data, axis):
    v = defaultdict(dict)
    for key, z in data.items():
        v[_change(key, axis, 0)][key[axis]] = z
    return v


def _pass(data, axis, matrix, modulus):
    out = {}
    for key, group in _groups(data, axis).items():
        for j, row in enumerate(matrix):
            _put(out, _change(key, axis, j), _sum(group.items(), row, modulus))
    return out


def _peel(views, plan, stats):
    """Process every spatial slice at a given depth in a single sparse list.

    A proposal is subtracted from *all* remaining moment arrays before
    the next coordinate is decoded. Other indices stay in the keys, so
    slices at previous coordinates remain independent.
    """
    out = {}
    modulus = plan.modulus
    work = dict(views)
    for depth, i in enumerate(views, 1):
        current = work.pop(i)
        stats.depth = max(stats.depth, depth)
        if not current:
            stats.empty_children += 1
            continue
        h = plan.checks[i]
        found = {}
        for key, group in _groups(current, i).items():
            stats.fibers += 1
            sums = [group.get(j, ZERO) for j in range(h)]
            new = line(sums, plan.sizes[i], plan)
            stats.proposals += len(new)
            for j, z in new.items():
                pos = _change(key, i, j)
                found[pos] = z
                total = _mod(_add(out.get(pos, ZERO), z), modulus)
                stats.canceled += int(total == ZERO)
                _put(out, pos, total)
        for j in work:
            a = _powers(plan.base, plan.sizes[j], modulus)[: plan.checks[j]]
            correction = _pass(found, j, a, modulus)
            if correction:
                # Inputs may be shared by several subsets at the next level.
                target = dict(work[j])
                for key, z in correction.items():
                    _put(target, key, _mod(_sub(target.get(key, ZERO), z), modulus))
                    stats.sparse_updates += 1
                work[j] = target
    return out


def decode(measurements, plan, stats=None):
    """Recover a sparse vector if its support is below plan.distance.

    The caller supplies the support guarantee. Agreement with projections
    alone is never a certificate that the support condition is true.
    """
    stats = Stats() if stats is None else stats
    axes = range(len(plan.sizes))
    mod = plan.modulus
    current = {}
    for selected in combinations(axes, plan.marked):
        work = {
            k: v for k, v in measurements.items() if all(k[i] < plan.checks[i] for i in selected)
        }
        for j in axes:
            if j not in selected:
                inv = _inverse(_powers(plan.base, plan.sizes[j], mod), mod)
                work = _pass(work, j, inv, mod)
        current[frozenset(selected)] = work
        stats.subsets += 1
    for weight in reversed(range(plan.marked)):
        level = {}
        for key in combinations(axes, weight):
            chosen = frozenset(key)
            views = {i: current[chosen | {i}] for i in axes if i not in chosen}
            level[chosen] = _peel(views, plan, stats)
            stats.subsets += 1
        current = level
    return current[frozenset()]


@lru_cache(maxsize=128)
def _keys(sizes):
    keys = ((),)
    for b in sizes:
        keys = tuple(k + (i,) for i in range(b) for k in keys)
    return keys


def dense(data, plan):
    return [data.get(k, ZERO) for k in _keys(plan.sizes)]


def _gaussian_act(row, stride, matrix, modulus):
    size = len(matrix)
    span = stride * size
    out = [ZERO] * len(row)
    for at in range(0, len(row), span):
        for k in range(at, at + stride):
            v = row[k : k + span : stride]
            for j, m in enumerate(matrix):
                out[k + j * stride] = _mod(cp._dot(m, v), modulus)
    return out


def _local(plan, factors):
    result = []
    mod = plan.modulus
    for i, size in enumerate(plan.sizes):
        a = tuple(tuple((v, 0) for v in r) for r in _powers(plan.base, size, mod))
        if factors is not None:
            c = factors[i]
            if len(c) != size:
                raise ValueError("wrong factor dimension")
            a = cp._multiply(a, c)
            a = tuple(tuple(_mod(v, mod) for v in row) for row in a)
        result.append(a)
    return result


def measure(rows, plan, factors=None, stats=None):
    """Use one transposed Vandermonde frame for up to W independent rows.

    Each individual array is processed first along its own axis, keeping
    only the marked outputs. The finite code fills the thin parts with
    zeros before the remaining transforms. It never evaluates A x in
    ordinary integers here.
    """
    stats = Stats() if stats is None else stats
    w, mod, m = plan.marked, plan.modulus, len(plan.sizes)
    if not 1 <= len(rows) <= w or any(len(r) != plan.count for r in rows):
        raise ValueError("expected one through W equal-sized arrays")
    if factors is not None and len(factors) != m:
        raise ValueError("wrong factor count")
    axes = _local(plan, factors)
    keys = _keys(plan.sizes)
    frame = _powers(plan.base, m, mod)
    strides = [prod(plan.sizes[:i]) for i in range(m)]
    arrays = []
    for i in range(m):
        mixed = [_sum(enumerate(values), frame[i], mod) for values in zip(*rows, strict=True)]
        stats.mixed += len(mixed)
        u = _gaussian_act(mixed, strides[i], axes[i], mod)
        for j, k in enumerate(keys):
            if k[i] >= plan.checks[i]:
                u[j] = ZERO
        for j in range(m):
            if j != i:
                u = _gaussian_act(u, strides[j], axes[j], mod)
        arrays.append(u)
    measurements = [{} for _ in rows]
    for j, k in enumerate(keys):
        marked = [i for i, t in enumerate(k) if t < plan.checks[i]]
        if len(marked) < w:
            continue
        selected = marked[:w]
        inv = _inverse(tuple(frame[i][:w] for i in selected), mod)
        values = [arrays[i][j] for i in selected]
        for out, row in zip(measurements, inv):
            _put(out, k, _sum(enumerate(values), row, mod))
            stats.measurements += 1
    return measurements


def _delta(left, right, d, mod):
    inv = pow(d, -1, mod)
    out = {}
    for key in left.keys() | right.keys():
        diff = _sub(left.get(key, ZERO), right.get(key, ZERO))
        _put(out, key, _scale(diff, inv, mod))
    return out


def _norm2(x):
    return sum(s * s + t * t for s, t in x)


def energy_bound(x, blocks):
    """Squared norm using the maximum absolute row sum of C* C."""
    energy = _norm2(x)
    for b in blocks:
        cols = tuple(zip(*b.c, strict=True))
        adjoint = tuple(tuple((u, -v) for u, v in row) for row in cols)
        gram = cp._multiply(adjoint, b.c)
        energy *= max(sum(abs(u) + abs(v) for u, v in r) for r in gram)
    return energy


def _peak(x):
    return max(max(abs(s), abs(t)) for s, t in x)


@dataclass(frozen=True)
class Pass:
    modulus: int
    prior_bits: int
    support_bound: int
    distance: int
    nonzero: int
    stats: Stats | NestedStats


@dataclass(frozen=True)
class Profile:
    denominator: int
    initial_bits: int
    binary: cp.Profile
    passes: tuple[Pass, ...]
    remaining_bound: int



def reconstruct(x, blocks, plans, initial_bits, *, audit=False):
    """Return the exact integer tensor in small dimensions, or decline.

    The only direct unreduced full transform is in audit mode. The finite
    version stores w and v as ordinary integers and never silently increases
    the initial modulus in response to an inconclusive support estimate.
    """
    initial_bits = index(initial_bits)
    sizes = tuple(b.width for b in blocks)
    if not sizes or not 1 <= initial_bits <= 1 << 18 or len(x) != prod(sizes):
        raise ValueError("invalid input width or dimension")
    if not plans or any(plan.sizes != sizes for plan in plans):
        raise ValueError("plans must match the block dimensions")
    x = [(index(z[0]), index(z[1])) for z in x]
    den = sum(b.scale for b in blocks)
    binary = cp.Profile(entries=len(x))
    low = cp._residue(x, blocks, den - initial_bits, binary, 1)
    return _recover(x, blocks, plans, initial_bits, low, energy_bound(x, blocks), binary, audit)


def _recover(x, blocks, plans, initial_bits, low, energy, binary, audit):
    """Decode from a binary residue and a proven squared norm bound."""
    den = sum(b.scale for b in blocks)
    d = 1 << initial_bits
    v = [_centered(z, d) for z in low]
    if audit:
        true = cp._apply(x, blocks, "c")
        if _norm2(true) > energy or v != [_centered(t, d) for t in true]:
            raise ArithmeticError("incorrect binary reduction or energy bound")
    history = []
    for plan in plans:
        if _peak(v) >= d:
            raise ArithmeticError("representative outside interval")
        limit = energy // (d - _peak(v)) ** 2
        if limit == 0:
            break
        if limit >= plan.distance:
            raise Retry("sparse support not certified")
        mod = plan.modulus
        if gcd(d, mod) != 1:
            raise ValueError("carry modulus must be coprime to previous moduli")
        correction, stats = plan.quotient(x, v, d, tuple(b.c for b in blocks))
        nonzero = sum(z != ZERO for z in correction)
        if len(correction) != len(x) or nonzero > limit:
            raise ArithmeticError("decoded support exceeds certificate")
        u = [_centered(z, mod) for z in correction]
        if audit:
            for t, a, q in zip(true, v, u, strict=True):
                delta = _sub(t, a)
                if delta[0] % d or delta[1] % d:
                    raise ArithmeticError("carry not integral")
                if _centered((delta[0] // d, delta[1] // d), mod) != q:
                    raise ArithmeticError("incorrect odd-modulus recovery")
        history.append(Pass(mod, d.bit_length(), limit, plan.distance, nonzero, stats))
        v = [_add(z, (d * a, d * b)) for z, (a, b) in zip(v, u, strict=True)]
        d *= mod
        if 4 * _peak(v) > 3 * d:
            raise ArithmeticError("carry growth")
    limit = energy // (d - _peak(v)) ** 2
    if limit:
        raise Retry("insufficient prime product")
    if audit and v != true:
        raise ArithmeticError("incorrect signed integer tensor")
    return v, Profile(den, initial_bits, binary, tuple(history), limit)


def transform(data, axes, *, bits=52, marked=1, shift=0, audit=False, nested=False):
    """Small cyclic experiment with a certified conservative bit choice.

    shift adjusts the starting power of two for sensitivity tests. A
    negative value may make the carry support too large to certify.
    """
    a = _row(data)
    axes = tuple(map(index, axes))
    bits, shift, marked = map(index, (bits, shift, marked))
    if not axes or any(not 2 <= a <= 16 for a in axes) or prod(axes) > 8192:
        raise ValueError("small reference axes required")
    if any(gcd(x, y) != 1 for i, x in enumerate(axes) for y in axes[:i]):
        raise ValueError("CRT axes must be pairwise coprime")
    if len(a) > prod(axes) or not 4 <= bits <= 256 or not -128 <= shift <= 128:
        raise ValueError("invalid dimensions or precision")
    time, freq, padded = cp.layout(axes)
    blocks = tuple(cp.block(v, bits, 2 * max(axes) - 1) for v in axes)
    sizes = tuple(b.width for b in blocks)
    if nested:
        from .nested import experiment_plans

        if marked != 1:
            raise ValueError("the nested experiment chooses its own quotas")
        plans = experiment_plans(sizes)
    else:
        checks = tuple(max(2, w // 2) for w in sizes)
        plans = [Plan(sizes, checks, marked, p, 2) for p in (17, 19, 23)]
    z, places = cp._scale(a)
    x = [ZERO] * padded
    for i, v in zip(time, z):
        x[i] = v
    # Require 4*energy / 2**(2*b) < distance. The extra unit below
    # preserves the strict inequality even at an exact power of two.
    threshold = 4 * energy_bound(x, blocks) // plans[0].distance
    initial = max(1, (threshold.bit_length() + 1) // 2 + shift)
    full, profile = reconstruct(x, blocks, plans, initial, audit=audit)

    # Match the final scalar and mesh of the checkpoint experiment.
    final = max(36, bits + 24)
    scalar = ONE
    den = 0
    for b in blocks:
        scalar = _mul(scalar, b.scalar)
        den += b.scalar_scale
    if abs(scalar[0]) + abs(scalar[1]) > 2 << den:
        raise Retry("excessive scalar gain")
    y = cp._truncate(full, profile.denominator, final)
    result = [cp._round(_mul(y[i], scalar), den) for i in freq]
    real, imag = np.asarray(result, dtype=object).T
    return Angular(real.copy(), imag.copy(), final + places, len(profile.passes), None), profile



def solve(a, axes, *, tolerance=1e-10, bits=58, marked=1, shift=0, audit=False, nested=False):
    """Run the exact carry encoder and the same finite disk readout."""
    from select_roots import _inputs

    original, tol = _inputs(a, tolerance)
    start = int(np.flatnonzero(original)[0])
    row = original[start:]
    axes = tuple(map(index, axes))
    bits = index(bits)
    if not 3 <= len(row) - 1 < prod(axes) <= 512:
        raise ValueError("finite root experiment requires 3 <= active degree < grid <= 512")
    y, info = transform(
        row, axes, bits=bits, marked=marked, shift=shift, audit=audit, nested=nested
    )
    name = "roots-nested" if nested else "roots-carries"
    return cp._readout(row, start, tol, axes, bits, y, info, None, audit, name)
