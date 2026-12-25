"""A low-cost first attempt at deterministic recovery.

Floating-point arithmetic only supplies provisional points. Compute
the intended endpoint changes *exactly*, prove n disjoint root disks
for that polynomial with integers and bound its distance to the input.
A failed attempt leaves the terminal search entirely independent.
"""
import ctypes as ct
import math

import numpy as np

from dyadic_disks import _library
from dyadic_restart import _integers, plan, solve_integer
from dyadic_arithmetic import peak


def _changed(row, bits):
    """Scale by 2^(b+10), increasing the endpoint multipliers by 4 and 1."""
    e = bits+10
    result = [(x << e,y << e) for x,y in row]
    for k,factor in ((0,4),(-1,1)):
        x,y = row[k]
        r,i = result[k]
        result[k] = r+factor*x,i+factor*y
    return result


def _propose(a, bits):
    """Use the capped native iteration, without a redundant product check."""
    try:
        fn = _library().polyroots_dispatch
    except AttributeError:
        return None
    fn.argtypes = [ct.c_int]+[ct.c_void_p]*4+[ct.c_int]
    fn.restype = ct.c_int
    v = np.array(a,dtype=complex,copy=True,order="C")
    # Approximate these coefficients only to obtain starting points.
    # For a small displacement a component may round to its old value.
    with np.errstate(over="ignore",under="ignore"):
        v[0] *= 1.+math.ldexp(1.,-bits-8)
        v[-1] *= 1.+math.ldexp(1.,-bits-10)
    if not np.all(np.isfinite(v)):
        return None
    z = np.empty(len(v)-1,dtype=complex)
    rc = fn(len(z),None,v.ctypes.data,z.ctypes.data,None,2)  # POLYROOTS_PROPOSE
    if rc == -1:
        raise MemoryError("native proposal allocation failed")
    if rc or not np.all(np.isfinite(z)):
        return None
    return z


def attempt(a, bits):
    """Return a verified perturbed answer or None. No assertion of simplicity."""
    if not isinstance(bits,int) or not 1 <= bits <= 1074:
        raise ValueError("expected 1 to 1074 bits")
    if not 24 <= len(a)-1 <= (1<<20):
        return None
    a = np.asarray(a,dtype=complex)
    if a.ndim != 1 or not a[-1] or not np.all(np.isfinite(a)):
        return None
    offset = int(np.flatnonzero(a)[0])
    a = a[offset:]
    n = len(a)-1
    if n < 24:
        return None
    guesses = _propose(a,bits)
    if guesses is None:
        return None
    row = _integers(list(map(complex,a)))
    # A general integer row can have more than 53 significand bits.
    # No rounding of the target polynomial is allowed after this point.
    q = _changed(row,bits)
    from dyadic_disks import select_row
    result = select_row(q,guesses,bits,offset)
    if result is not None:
        tau = max(map(peak,row)).bit_length()-min(peak(row[0]),peak(row[-1])).bit_length()+3
        result.stats.budget = plan(n,bits,tau)
        result.method = "preset-"+result.method
    return result


def restart(a, bits=34):
    """The integer terminal procedure with an optional numerical head start."""
    result = attempt(a,bits)
    return result if result is not None else solve_integer(a,bits)
