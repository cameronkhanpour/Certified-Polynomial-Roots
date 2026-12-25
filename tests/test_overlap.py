"""Independent verification of generalized baseline Orbits."""
from pathlib import Path
import sys
from unittest.mock import patch

import numpy as np
import pytest
from flint import acb, acb_poly, ctx
from scipy.linalg import hadamard

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from certified_roots import overlap
from certified_roots.overlap_study import example
from certified_roots.proposed_audit import reconstruct
from certified_roots.split.local import Retry


@pytest.mark.parametrize("family", ["sign", "wave", "cancel", "noisy"])
@pytest.mark.parametrize("width", [16, 32])
def test_end_to_end(width, family):
    c = example(width, family)
    a = overlap.solve(c, require=True)
    assert a.report.stride == width and a.report.degrees == (2 * width - 1, width - 2)
    assert len(a.roots) == len(c) - 1 and a.proof == "overlap"
    n, e, _, u = reconstruct(c, a, True)
    assert max(n, e, u) <= a.uniform <= 1.0e-10
    assert np.linalg.matrix_rank(c.reshape(width, width)) >= 2


@pytest.mark.parametrize("complex_row", [False, True])
def test_partial_last_block(complex_row):
    rng = np.random.default_rng(94233)
    s = 21

    def vals(k):
        v = rng.uniform(0.8, 1.2, k)
        return v + 1j * rng.uniform(-0.5, 0.5, k) if complex_row else v

    g, h = vals(s + 13), vals(11)
    x = np.zeros(10 * s + 1, dtype=h.dtype)
    x[::s] = h
    c = np.convolve(g, x)
    a = overlap.solve(c, stride=s, require=True, native=False)
    assert a.report.degrees == (len(g) - 1, len(h) - 1)
    n, e, _, u = reconstruct(c, a, True)
    assert max(n, e, u) <= a.uniform
    # Independently form the exact uncorrected candidate. Apply the
    # leading multiplier before checking the certificate.
    with ctx.workprec(320):
        G, H = overlap._propose(c, s)
        p = acb_poly(list(map(complex, c)))
        x[::s] = H
        q = acb_poly(list(map(complex, G))) * acb_poly(list(map(complex, x)))
        delta = q * (p[len(c) - 1] / q[len(c) - 1]) - p
        d = max(abs(z) for z in delta.coeffs())
        assert d <= a.report.model_bound * max(abs(z) for z in p.coeffs())


@pytest.mark.parametrize("family", ["corrupt", "real", "complex"])
def test_declines(family):
    x = example(32, family)
    with pytest.raises(Retry):
        overlap.solve(x, require=True)
    with patch.object(overlap.proposed, "solve", return_value=7) as fallback:
        assert overlap.solve(x) == 7
        fallback.assert_called_once()


def test_structure_barrier():
    for s in (4, 8, 16, 32):
        a = hadamard(s).astype(float)
        with pytest.raises(Retry):
            overlap.solve(a.ravel(), require=True)
        # Best rank-two projection by orthogonality.
        b = a.copy()
        b[2:] = 0
        assert np.sum((a - b) ** 2) == s * (s - 2)


@pytest.mark.parametrize("c", [[3.0], [0.0, 1.0], [1.0, 1.0], [1.0] * 16])
def test_misses(c):
    with pytest.raises(Retry):
        overlap.solve(c, require=True)
    assert len(overlap.solve(c).roots) == len(c) - 1


def test_input():
    for stride in (0, 1, 5):
        with pytest.raises(ValueError):
            overlap.solve([1.0, 2.0, 3.0, 4.0, 5.0], stride=stride)
    with pytest.raises(ValueError):
        overlap.solve([1.0, np.nan, 2.0])
    a = example(16, "sign") * 2.0**220
    with pytest.raises(Retry):
        overlap.solve(a, require=True)
    a = example(16, "sign")
    with pytest.raises(Retry):
        overlap.solve(a, tolerance=2.0**-80, require=True)
