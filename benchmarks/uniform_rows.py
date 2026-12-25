"""Pointwise coefficient enclosures for the optional all-scale proof."""
import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
import math

import numpy as np

from recovery import LIBEXT


@dataclass(slots=True, frozen=True)
class RowProof:
    bound: float
    upper: np.ndarray
    floors: np.ndarray


@lru_cache(maxsize=1)
def _library():
    try:
        fn = ct.CDLL(f"build/solver_rows.{LIBEXT}").polyroots_uniform_rows
    except (OSError, AttributeError):
        return None
    fn.argtypes = [ct.c_int] + [ct.c_void_p]*5 + [ct.POINTER(ct.c_double)]
    fn.restype = ct.c_int
    return fn


def binary_array(z,n):
    """Exact conversion to interleaved doubles, without reading arbitrary objects."""
    return (type(z) is np.ndarray and z.shape==(n,)
            and z.dtype in (np.float16,np.float32,np.float64,np.complex64,np.complex128))


def row_certificate(a,z,*,exponents=None):
    """Return an all-scale upper and individual error bounds, or None.

    Coefficient j has error at most upper[j]*2**floors[j], interpreted
    exactly. The last entry is zero because the leading term is fixed.
    Real or complex binary64 coefficients are in ascending powers.
    """
    n = len(a)-1
    if not 1 <= n <= 8192 or not binary_array(z,n):
        return None
    f = _library()
    if f is None:
        return None
    c = np.ascontiguousarray(a,dtype=np.complex128)
    z = np.ascontiguousarray(z,dtype=np.complex128)
    if c.shape!=(n+1,):
        return None
    e = None
    if exponents is not None:
        if (type(exponents) is not np.ndarray or exponents.shape!=(n,)
                or exponents.dtype.kind not in "iu" or int(exponents.min()) < -65536
                or int(exponents.max()) > 65536):
            return None
        e = np.ascontiguousarray(exponents,dtype=np.intc)
    h = np.empty(n+1,dtype=np.intc)
    errors = np.empty(n+1)
    bound = ct.c_double()
    if f(n,c.ctypes.data,z.ctypes.data,None if e is None else e.ctypes.data,
         errors.ctypes.data,h.ctypes.data,ct.byref(bound)) and 0 < bound.value < math.inf:
        return RowProof(bound.value,errors,h)
    return None
