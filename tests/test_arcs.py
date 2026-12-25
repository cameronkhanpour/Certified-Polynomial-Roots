"""Independent checks for analytic deformations and the orbit obstruction."""
from math import exp
from pathlib import Path
import sys
from unittest.mock import patch

import numpy as np
import pytest
from flint import ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from certified_roots import arcs, proposed
from certified_roots.orbit_study import digest
from certified_roots.overlap_study import example
from certified_roots.proposed_audit import reconstruct
from certified_roots.split.local import Retry


@pytest.mark.parametrize("n", [997, 4096])
@pytest.mark.parametrize("family", ["witness", "phase", "two-edge"])
def test_product_and_integer_expansion(n, family):
    c = example(n, family)
    p, cap = ctx.prec, ctx.cap
    a = arcs.solve(c, require=True)
    b = arcs.solve(c, native=False, require=True)
    assert digest(a) == digest(b)
    assert not b.report.native and len(a.roots) == n
    assert (ctx.prec, ctx.cap) == (p, cap)
    norm, tropical, _, partial = reconstruct(c, a, True)
    assert max(norm, tropical, partial) <= a.uniform <= 1e-10


@pytest.mark.parametrize("e", [-975, 0, 870])
def test_scaled_two_ends(e):
    c = example(1600, "two-edge") * (2.0**e) * (1 + 1j)
    a = arcs.solve(c, 2.0**-52, require=True)
    n, t, _, u = reconstruct(c, a, True)
    assert max(n, t, u) <= a.uniform <= 2.0**-52


@pytest.mark.parametrize("j, value", [(1, 0.251), (999, 1e-14), (0, 0), (-1, 2)])
def test_reject_and_recover(j, value):
    c = example(2048, "witness")
    c[j] = value
    with pytest.raises(Retry):
        arcs.solve(c, require=True)
    assert digest(arcs.solve(c)) == digest(proposed.solve(c))


def test_work_limit_for_wide_edges():
    c = example(65536, "witness")
    c[1], c[257] = 0, c[1]
    with pytest.raises(Retry, match="wide"):
        arcs.solve(c, require=True)


def test_fail_closed_and_restore_context():
    c = example(1024, "phase")
    p, cap = ctx.prec, ctx.cap
    with patch.object(arcs, "_polynomial", side_effect=Retry("injected")):
        with pytest.raises(Retry):
            arcs.solve(c, require=True)
        assert (ctx.prec, ctx.cap) == (p, cap)
        assert digest(arcs.solve(c)) == digest(proposed.solve(c))


def test_obstruction_constants():
    assert 2 - exp(0.5) > 5 / 16 + 1 / 32
    assert 1 + (1 + 0.51 / 2) / 4 + exp(0.51) < 3
    assert exp(0.51) + 1 / 8 < 2
    assert ((1 - 0.51 / 2) / 4 - 1 / 16) / 3 > 1 / 25
    assert 25 * 1024 * exp(1) * (33 / 16) < 144000
    a = exp(2 * np.pi / 20 + 1 / 16) / 4
    assert -2 * np.log(1 - a) < 1 and a / (8 * (1 - a)) < 1 / 8


def test_dft_proof_of_disk_count():
    # Parseval sampling on the rotated grid, before the triangle inequality.
    rng = np.random.default_rng(911)
    for n in [2, 3, 9, 32, 101]:
        d = rng.normal(size=n) + 1j * rng.normal(size=n)
        z = np.exp(2j * np.pi * (np.arange(n) + 0.5) / n)
        weights = np.ones(n)
        bound = np.zeros(n)
        for j in range(n):
            values = np.polynomial.polynomial.polyval(z, d[j:] * weights[j:])
            bound += abs(values)
            # binom(k,j+1)/binom(k,j) = (k-j)/(j+1)
            weights[j + 1 :] *= np.arange(1, n - j) / ((j + 1) * 2 * n)
        assert bound @ bound < exp(1) * n * np.linalg.norm(d) ** 2
