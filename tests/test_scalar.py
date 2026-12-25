"""End-to-end factor checks and independent tests of the additive expansion."""
from math import comb, factorial
from pathlib import Path
import sys
from unittest.mock import patch

import numpy as np
import pytest
from flint import acb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from certified_roots import orbits
from certified_roots.proposed_audit import reconstruct
from certified_roots.split import localized
from certified_roots.split.local import Retry, two


def tensor(g, h, s):
    row = np.zeros((len(h), s), dtype=np.complex128)
    row[:, : len(g)] = np.outer(h, g)
    return row.ravel()[: (len(h) - 1) * s + len(g)]


@pytest.mark.parametrize("s", [2, 5, 8, 9, 15, 51, 127, 4096, 2**51 + 1, 10**80])
def test_plan(s):
    p = orbits.plan(s * s - 1, s, 34)
    l, d = p.chunk, p.orders
    assert 1 <= d <= l <= s // 8 + 1
    assert p.chunks * l >= s > (p.chunks - 1) * l
    mass = sum(comb(l - 1, j) for j in range(d))
    assert 16 * p.chunks * mass <= 2 ** (p.fraction - p.accuracy)
    if d < l:
        assert 3 * 2**p.accuracy * (7 * (l - 1)) ** d <= s**d * factorial(d)


@pytest.mark.parametrize("s", [2, 8, 11, 53, 156, 1024, 8209])
def test_native_or_reference(s):
    p = orbits.plan(3 * s, s, 34)
    with ctx.workprec(280):
        top = [acb(-1), acb(1, -3) * two(-800), acb(1, 31) * two(710)]
        points = orbits._emit([], top, p, None)
        if (fn := orbits._kernel()) and p.fraction == 120:
            native = orbits._emit([], top, p, fn)
            assert points.shifts == native.shifts
            np.testing.assert_array_equal(points.storage, native.storage)
        for j, z in enumerate(top):
            for i in {0, p.chunk - 1, s // 2, s - 1}:
                exact = z.root(s) * (acb(2 * i) / s).exp_pi_i()
                assert abs(points[j * s + i] - exact) < abs(exact) * two(3 - p.accuracy)
        assert points[-1] == points[3 * s - 1]
        assert points[:3] == list(points[i] for i in range(3))
        with pytest.raises(IndexError):
            _ = points[len(points)]


@pytest.mark.parametrize(
    "g,h,s",
    [
        ([1, -2, 1], [1, -2, 1], 7),
        ([2j, -1, 1, -1j], [1j, 0, -2, 0, -1], 4),
        ([-0.5, 0.125], [2**-6, -1j, 1], 41),
        ([1], [1, 0, 1], 123),
    ],
)
def test_product(g, h, s):
    c = tensor(g, h, s)
    a = orbits.solve(c, stride=s, require=True)
    n, e, _, r = reconstruct(c, a, True)
    assert max(n, e, r) <= a.uniform <= 1e-10
    assert a.report.degrees == (len(g) - 1, len(h) - 1)
    assert a.proof == "tensor"


def test_recognition():
    for stride in (32, 37):
        g = [1, 0, -1j, 1] * (stride // 4)
        a = tensor(g, [1] * 32, stride)
        if stride == 32:
            assert orbits.solve(a, require=True).report.plan.width == stride
        for slot in [stride + 1, len(g), len(a) - 2]:
            broken = a.copy()
            broken[slot] += 2.0**-45
            with pytest.raises(Retry):
                orbits.solve(broken, stride=stride, require=True)
    with patch.object(orbits.proposed, "solve", return_value=7) as fb:
        assert orbits.solve(broken, stride=stride) == 7
        fb.assert_called_once()
    for s in [1, 0, len(a)]:
        with pytest.raises(ValueError):
            orbits.solve(a, stride=s)


def test_localized():
    # Short final block, null block, endpoints with very different scales.
    x = np.zeros(45, dtype=complex)
    x[0], x[27], x[-1] = 2.0**-20, -32j, 1
    r = localized.localized(x, (2, 3), strip=13, bits=56)
    assert r.merges == r.leaves - 1
    assert localized.audit(x, r) < r.bound < 1e-9
    with pytest.raises(ValueError):
        localized.localized(x[1:], strip=12)


def test_localized_full_list():
    x = np.random.default_rng(17).choice([1j, -1j, -1, 1], 29)
    answer = localized.solve(x, (2, 3), strip=10)
    norm, envelope, _, sampled = reconstruct(x, answer, True)
    assert answer.report[1].stats.shifts == 2
    assert len(answer.roots) == len(x) - 1
    assert max(norm, envelope, sampled) <= answer.uniform <= 1e-10
    with pytest.raises(Retry):
        localized.solve(x, (2, 3), strip=10, bits=16, target=34)


def test_adaptive_orbit_expansion():
    c = tensor([1, -2, 1], [1, 1j, -1], 65)
    answer = orbits.solve(c, stride=65, expansion="auto", require=True)
    ref = orbits.solve(c, stride=65, expansion="auto", require=True, native=False)
    assert answer.report.expansion == "binary"
    assert answer.report.scalar_additions == 0
    assert answer.dyadic_roots() == ref.dyadic_roots()
    n, e, _, sampled = reconstruct(c, answer, True)
    assert max(n, e, sampled) <= answer.uniform
    # The exact same stride may require a wider mesh.
    high = orbits.solve(c, 2.0**-90, stride=65, expansion="auto", require=True)
    assert high.report.expansion == "additive"
    with pytest.raises(ValueError):
        orbits.solve(c, expansion="unknown")
