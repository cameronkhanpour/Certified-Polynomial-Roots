"""Optional early unit-factor proposal for real inputs with repeated roots.

Use solve_structured with the same accuracy and storage contract as
solve_accelerated. A nearby repeated root need not represent exact multiplicity
of the input. The normal all-coefficient check always uses that input.
"""
import ctypes as ct
from functools import lru_cache

import numpy as np

from dyadic_solver import _solver, solve_accelerated
from five_stage import FiveStageResult
from packed_check import CheckedFailure
from recovery import LIBEXT


@lru_cache(maxsize=1)
def _kernel():
    try:
        fn = ct.CDLL(f"build/solver_grid.{LIBEXT}").polyroots_unit_grid
    except (OSError, AttributeError):
        return None
    fn.argtypes = (ct.c_int, ct.c_void_p, ct.c_void_p, ct.POINTER(ct.c_int))
    fn.restype = ct.c_int
    return fn


def _proposal(a):
    n = len(a)-1
    if not 4 <= n <= 32768 or np.iscomplexobj(a):
        return None
    fn = _kernel()
    if fn is None:
        return None
    c = np.ascontiguousarray(a, dtype=np.float64)
    if c.ndim != 1:
        return None
    q = np.empty(n+1)
    code = ct.c_int()
    removed = fn(n, c.ctypes.data, q.ctypes.data, ct.byref(code))
    if not removed:
        return None
    return c, q[:n-removed+1], code.value


def _try_grid(a, tolerance):
    row = _proposal(a)
    if row is None:
        return None
    c, q, code = row
    check = _solver().verifier
    # A single finite native solve. Never enter another grid search.
    try:
        z, _, report = check.solve(q,tolerance)
    except CheckedFailure as exc:
        if exc.status == -1:
            raise
        return None
    removed = len(c)-len(q)
    result = np.empty(len(c)-1,dtype=complex)
    if abs(code)==1:
        result[:removed] = code
    else:
        x = 1. if code==2 else 1.j
        result[:removed:2] = x
        result[1:removed:2] = -x
    result[removed:] = z
    try:
        bn,be,via = check.check(c,result,tolerance)
    except CheckedFailure as exc:
        if exc.status == -1:
            raise
        return None
    except ArithmeticError:
        return None
    if bn <= tolerance and be <= tolerance:
        # The quotient's report is only for diagnostics. A matching to
        # its exact roots would not transfer to the unrounded input.
        return FiveStageResult(result,bn,be,"accelerated","unit-grid-"+via,report)
    return None


def solve_structured(a, tolerance=1.e-10):
    """Consider a rounded proposal, then revert to the complete procedure."""
    if 2.**-48 <= tolerance < 1.:
        result = _try_grid(a,tolerance)
        if result is not None:
            return result
    return solve_accelerated(a,tolerance)
