"""Two-polygon lifting with checked global and relative bounds."""
import ctypes as ct
from functools import lru_cache

import numpy as np

from five_stage import FiveStageResult
from packed_check import Bounds
from recovery import LIBEXT


@lru_cache(maxsize=1)
def _kernel():
    try:
        fn = ct.CDLL(f"build/solver_dual.{LIBEXT}").polyroots_dual
    except (OSError,AttributeError):
        return None
    fn.argtypes = [ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_double,
                   ct.POINTER(Bounds),ct.POINTER(ct.c_double)]
    fn.restype = ct.c_int
    return fn


def dual(a,tolerance=1.e-10):
    """Return a certified lift, or None without changing the input."""
    a = np.asarray(a)
    if a.ndim!=1:
        raise ValueError("expected a vector of coefficients")
    n = len(a)-1
    if not 4<=n<=2**20 or a[1] or a[n-1] or not a[0] or not a[n]:
        return None
    fn = _kernel()
    if fn is None:
        return None
    c = np.ascontiguousarray(a,dtype=complex)
    z = np.empty(n,complex)
    b,r = Bounds(),ct.c_double()
    if fn(n,c.ctypes.data,z.ctypes.data,tolerance,ct.byref(b),ct.byref(r)):
        return None
    if not (0<=b.normwise<=tolerance and 0<=b.envelope<=tolerance and 0<=r.value<=1.e-10):
        raise ArithmeticError("inconsistent polygon bounds")
    label = {-18:"dual-quadratic",-17:"dual-binomial"}[b.last_bits]
    return FiveStageResult(z,b.normwise,b.envelope,"accelerated",label,b,relative=r.value)
