"""Small input proposals. Any decline resumes the full recovery procedure."""
import ctypes as ct
from functools import lru_cache

import numpy as np

from dyadic_solver import solve_accelerated
from five_stage import FiveStageResult
from packed_check import Bounds
from recovery import LIBEXT


@lru_cache(maxsize=1)
def _kernel():
    try:
        fn = ct.CDLL(f"build/solver_micro.{LIBEXT}").polyroots_micro
    except (OSError, AttributeError):
        return None
    fn.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_double, ct.POINTER(Bounds)]
    fn.restype = ct.c_int
    return fn


def _attempt(a,tolerance):
    n = len(a)-1
    if not 1<=n<=384:
        return None
    fn = _kernel()
    if fn is None:
        return None
    a = np.ascontiguousarray(a,dtype=complex)
    if a.ndim!=1:
        return None
    z = np.empty(n,dtype=complex)
    b = Bounds()
    rc = fn(n,a.ctypes.data,z.ctypes.data,tolerance,ct.byref(b))
    if rc or not (0<=b.normwise<=tolerance and 0<=b.envelope<=tolerance):
        return None
    label = {-12:"packet",-14:"located",-15:"joint",-16:"groups"}[b.last_bits]
    return FiveStageResult(z,b.normwise,b.envelope,"accelerated","micro-"+label,b,
                           relative=1.e-10 if b.first_bits==-13 else None)


def solve_micro(a, tolerance=1.e-10):
    """At most one short proposal, followed on any miss by the full solver."""
    r = _attempt(a,float(tolerance))
    return r if r is not None else solve_accelerated(a,tolerance)
