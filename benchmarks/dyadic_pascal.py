"""Optional exact GMP arithmetic for the two-tree integer audit.

These operations do not decide whether a root list passes. They use
the same fixed grid as dyadic_moments, preserving each floor in order.
"""
from __future__ import annotations

import ctypes as ct
from functools import lru_cache

from dyadic_arithmetic import peak
from dyadic_modes import _bytes, _decode


@lru_cache(maxsize=1)
def kernels():
    from dyadic_disks import _library
    try:
        series = _library().polyroots_integer_series
        samples = _library().polyroots_integer_samples
    except AttributeError:
        return None
    series.argtypes = [ct.POINTER(ct.c_int),ct.c_void_p,ct.c_void_p]
    samples.argtypes = [ct.POINTER(ct.c_int),ct.c_int64,ct.c_void_p,ct.c_void_p]
    series.restype = samples.restype = ct.c_int
    return series, samples


def _size(values, bits):
    return (max(max(map(peak,values)).bit_length(),bits)+7)//8


def _result(rc, buf, size):
    if rc==-1:
        raise MemoryError("integer audit workspace")
    if rc==-4:
        return None
    if rc:
        raise ArithmeticError(f"unrecognized integer audit status {rc}")
    return _decode(buf.raw,size)


def series(op, data, k, p):
    """Return the additive update, or None outside the native limits."""
    f = kernels()
    if (f is None or not 1<=k<=65536 or not 1<=p<=65536
            or not 1<=len(data)<=1<<26 or op and len(data)!=k+2):
        return None
    size = _size(data,p+32)
    if size>16383:
        return None
    args = (ct.c_int*5)(op,k,p,size+1,len(data))
    buf = ct.create_string_buffer(2*(size+1)*(k+1))
    rc = f[0](args,_bytes(data,size),buf)
    return _result(rc,buf,size)


def leaf(grid, first, length, center, offset, h, base, sources):
    """All target values for a leaf, after the exact exponent guard."""
    f = kernels()
    mantissa, exponent = base
    k = grid.k if h is not None else 0
    if (f is None or k>65536 or grid.p>65536 or grid.t>26 or length>65536
            or len(sources)>1<<26 or abs(exponent)>1<<48):
        return None
    values = [mantissa,center]+(h or [])+grid.w[first:first+length]+sources
    if len(values)!=2+(k+1 if k else 0)+length+len(sources):
        raise ValueError("invalid grid panel")
    size = _size(values,grid.p+grid.limit+2)
    if size>16383:
        return None
    args = (ct.c_int*9)(k,grid.p,size+1,length,len(sources),offset,
                        grid.t,grid.budget,grid.limit)
    buf = ct.create_string_buffer(2*(size+1)*length)
    rc = f[1](args,exponent,_bytes(values,size),buf)
    if rc==-2:
        from dyadic_logarithm import _Large
        raise _Large
    return _result(rc,buf,size)
