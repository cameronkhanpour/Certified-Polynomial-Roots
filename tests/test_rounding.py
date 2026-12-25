"""Contract checks for conversion. No solver calls or compiled kernels needed."""
from types import SimpleNamespace

import numpy as np
import pytest

from certified_roots import certified_binary64


def result(*points):
    return SimpleNamespace(dyadic_roots=lambda: points, uniform=1e-25)


def test_recheck_uses_new_coordinates(monkeypatch):
    def verify(c, z, tol):
        assert z.dtype == np.complex128 and list(z) == [1 + 2j]
        assert list(c) == [-1 - 2j, 1] and tol == 1e-9
        return SimpleNamespace(verified=True, uniform=3e-14)
    monkeypatch.setattr("select_roots.verify_select_uniform", verify)
    original = result(1 + 2j)
    roots, bound = certified_binary64([-1 - 2j, 1], original, 1e-9)
    assert bound == 3e-14 and original.uniform == 1e-25 and roots.size == 1


@pytest.mark.parametrize("ok,bound", [(False, 0.), (True, float("nan")), (True, 1e-4)])
def test_no_uncertified_return(monkeypatch, ok, bound):
    monkeypatch.setattr("select_roots.verify_select_uniform",
                        lambda *args: SimpleNamespace(verified=ok, uniform=bound))
    with pytest.raises(ArithmeticError):
        certified_binary64([-1, 1], result(1))


def test_constant_and_invalid_lists():
    z, bound = certified_binary64([2], result())
    assert not z.size and bound == 0
    with pytest.raises(ValueError):
        certified_binary64([-1, 1], result())
    with pytest.raises(ArithmeticError):
        certified_binary64([-1, 1], result(float("inf")))
