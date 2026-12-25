"""A finite compiled leaf for the 60-point nested transform.

Only the initial dyadic tensor changes precision. After power-sum recovery
we prove every integer used by the final scalar is exactly the same as in
carries.transform. Ambiguous floors go back to the original calculation.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from math import prod

import numpy as np

from . import carries as ca, checkpoints as cp, nested
from .balance import Angular
from .local import Retry

AXES = (4, 3, 5)
BITS = 58
FINAL = BITS + 24
KEEP = 224


@dataclass(frozen=True)
class _Factor:
    c: tuple
    scale: int
    width: int


def _factor(b):
    if b.scale < KEEP:
        raise ValueError("invalid scale for compiled factor")
    matrix = tuple(tuple(cp._round(x, b.scale - KEEP) for x in row) for row in b.c)
    return _Factor(matrix, KEEP, b.width)


def _matrix(label):
    """All selected tensor power sums, least significant axis first."""
    mod = label.ring.modulus
    v = np.ones((1, 1), np.int64)
    for n in label.radices:
        v = np.kron(np.asarray(label.ring.nodes(n), np.int64), v) % mod
    return v[sorted(label.selected)]


def _precompose(w, factors, mod):
    """Compile the two real components of W A modulo a small odd modulus."""
    re = np.ones((1, 1), np.int64)
    im = np.zeros_like(re)
    for b in factors:
        z = np.array([[ca._mod(x, mod) for x in row] for row in b.c], np.int64)
        u, v = z[:, :, 0], z[:, :, 1]
        re, im = ((np.kron(u, re) - np.kron(v, im)) % mod,
                  (np.kron(v, re) + np.kron(u, im)) % mod)
    return (w @ re) % mod, (w @ im) % mod


class _PowerSums:
    """Zero syndrome shortcut. Use the original decoder for all nonzero ones."""

    def __init__(self, plan, factors):
        self.plan = plan
        self.distance, self.modulus = plan.distance, plan.modulus
        # Every dot product is over 128 canonical residues. This also
        # covers sums/differences of three such dot products.
        if self.modulus > 269**2 or plan.code.size != 128:
            raise ValueError("outside compiled integer budget")
        self.w = np.vstack([_matrix(label) for label in plan.code.labels])
        self.re, self.im = _precompose(self.w, factors, self.modulus)

    def residual(self, x, v):
        m = self.modulus
        u = np.asarray([ca._mod(z, m) for z in x], dtype=np.int64)
        t = np.asarray([ca._mod(z, m) for z in v], dtype=np.int64)
        return (self.re @ u + self.im @ np.stack((-u[:, 1], u[:, 0]), axis=1)
                - self.w @ t) % m

    def quotient(self, x, v, d, factors):
        if not self.residual(x, v).any():
            # The common recovery loop checked the strict distance budget.
            # d is invertible. The unique admissible residue is zero.
            return [ca.ZERO] * len(v), nested.Stats()
        return self.plan.quotient(x, v, d, factors)


@lru_cache(maxsize=1)
def _compile():
    exact = tuple(cp.block(a, BITS, 9) for a in AXES)
    factors = tuple(_factor(b) for b in exact)
    plans = nested.experiment_plans(tuple(b.width for b in factors))
    # One pass suffices if its posterior energy test succeeds. Otherwise
    # retry the ordinary multi-pass encoder, preserving its refusal policy.
    frame = _PowerSums(plans[0], factors)
    scalar = ca.ONE
    for b in exact:
        scalar = cp._mul(scalar, b.scalar)
    shift = sum(b.scalar_scale for b in exact)
    if sum(map(abs, scalar)) > 2 << shift:
        raise Retry("excessive scalar gain")
    # Bound the exact dyadic product minus the shortened product in
    # units of 2^(-KEEP per factor), per unit input complex l1 maximum.
    h, err = 1, 0
    for b in factors:
        mass = max(sum(abs(x) + abs(y) for x, y in row) for row in b.c)
        err = (mass + b.width) * err + b.width * h
        h *= mass
    return (factors, frame, scalar, shift, err, ca.energy_bound([ca.ONE], factors),
            cp.layout(AXES))


def _short(a, audit):
    factors, frame, scalar, shift, err, factor, (time, freq, padded) = _compile()
    z, places = cp._scale(a)
    x = [ca.ZERO] * padded
    for j, t in zip(time, z):
        x[j] = t
    energy = ca._norm2(x) * factor
    threshold = 4 * energy // frame.distance
    initial = max(1, (threshold.bit_length() + 1) // 2)
    # Tiny fixed tensor only. Mask after each axis, never form the long
    # unreduced output merely to find the initial binary representative.
    low = cp._apply(x, factors, "c", bits=initial)
    binary = cp.Profile(entries=padded, largest_bits=initial)
    full, report = ca._recover(x, factors, [frame], initial, low, energy, binary, audit)
    radius = err * max(abs(u) + abs(v) for u, v in x)
    cut = report.denominator - FINAL
    samples = []
    for j in freq:
        u, v = full[j]
        a0, b0 = (u - radius) >> cut, (v - radius) >> cut
        if (u + radius) >> cut != a0 or (v + radius) >> cut != b0:
            raise Retry("completion interval straddles a dyadic floor")
        samples.append(cp._round(cp._mul((a0, b0), scalar), shift))
    re, im = np.array(samples, dtype=object).T
    return Angular(re.copy(), im.copy(), FINAL + places, len(report.passes), None), report


def transform(row, *, audit=False):
    """Return the original grid, recovery profile and whether shortening worked."""
    a = np.asarray(row, dtype=np.complex128)
    if a.ndim != 1 or not 0 < len(a) <= prod(AXES) or not np.isfinite(a).all():
        raise ValueError("expected a finite nonempty row of at most 60 entries")
    try:
        y, report = _short(a, audit)
    except Retry:
        y, report = ca.transform(a, AXES, bits=BITS, nested=True, audit=audit)
        return y, report, False
    if audit:
        ref, _ = ca.transform(a, AXES, bits=BITS, nested=True, audit=True)
        if y.fraction_bits != ref.fraction_bits or list(y.symbols()) != list(ref.symbols()):
            raise ArithmeticError("short tensor disagrees with reference")
    return y, report, True
