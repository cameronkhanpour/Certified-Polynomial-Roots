"""Integer Taylor models for the subdivision restart.

Each term contributes the first few positive weights of (r+v/sigma)^k
to one Fourier bucket. Only a small power of two divides each update.

"""
from __future__ import annotations

import ctypes as ct
from functools import lru_cache

from dyadic_arithmetic import ZERO, mul, peak, quotient, rescale, times, twiddles


def limits(work, sigma, edge):
    """Return the last frequency, Taylor degree and fractional bits."""
    t, tau, n = work.t, work.tau, work.n
    base = work.accuracy + tau + t
    # Regular ring radius plus (2/3)/sigma is 1 - 5/(6*sigma).
    stop = n if edge else min(n, (base+14)*sigma)
    growth = (n+sigma-1)//sigma if edge else 0
    d = min(work.degree, stop, (6*(base+2*growth+12)+6)//7)
    # Also bound term j by binom(stop,j)*(2/(3*sigma))^j.
    # The sequence above this bound has ratio <= 1/2 after the mode
    # test below. Two times the first omitted bound covers the tail.
    tail = 1 << (base+14)
    for j in range(1,d+1):
        den = 3*sigma*j
        num = 2*(stop-j+1)
        tail = (mul(tail,num)+den-1)//den
        if tail <= 1 and 2*num <= den:
            d = max(1, j-1)
            break
    return stop, d, work.model + 8*t + tau + growth + 48


def _fourier(values, table, bits):
    """The native kernel uses decimation in frequency, including the floors."""
    m = len(values)
    h = m//2
    while h:
        step = m//(2*h)
        for i in range(0,m,2*h):
            for j in range(h):
                x, y = values[i+j]
                u, v = values[i+j+h]
                values[i+j] = x+u, y+v
                values[i+j+h] = times((x-u,y-v),table[j*step],bits)
        h //= 2
    j = 0
    for i in range(1,m):
        mask = m//2
        while j & mask:
            j ^= mask
            mask //= 2
        j ^= mask
        if i<j:
            values[i],values[j] = values[j],values[i]


def _fold(row, high, sigma, radial, degree, p, m):
    """Unnormalized Taylor rows before the angular transforms."""
    folded = [[ZERO]*m for _ in range(degree+1)]
    weights = [1 << p]+[0]*degree
    shift = sigma.bit_length()
    c = (1 << shift)-radial
    for k,(x,y) in enumerate(row):
        top = min(k,degree)
        if k:
            # radial=2*sigma-c with c either 1 or 3. No large
            # multiplication is needed in this O(nL) inner loop.
            for j in range(top,0,-1):
                z = weights[j]
                weights[j] = z+((2*weights[j-1]-c*z) >> shift)
            z = weights[0]
            weights[0] = z+((-c*z) >> shift)
        if x or y:
            idx = k & (m-1)
            scale = high if k==len(row)-1 else 0
            for j in range(top+1):
                v = weights[j]
                if v:
                    a,b = folded[j][idx]
                    folded[j][idx] = a+(mul(x,v)>>scale), b+(mul(y,v)>>scale)
    return folded


def _reference(row, high, sigma, radial, degree, p, table, w, *, grouped=0):
    """Fold first, divide by the common complex endpoint only once."""
    m = len(table)
    folded = _fold(row, high, sigma, radial, degree, p, m)
    jets = [[] for _ in range(m)]
    for bucket in folded:
        v = [quotient(z,row[0],0) if z != ZERO else ZERO for z in bucket]
        if grouped:
            from dyadic_bit_charts import grouped_fourier
            v = grouped_fourier(v,table,p,grouped)
        else:
            _fourier(v,table,p)
        for jet,value in zip(jets,v):
            jet.append(rescale(value,w-p))
    return jets


@lru_cache(maxsize=1)
def _kernel():
    from dyadic_disks import _library
    try:
        fn = _library().polyroots_integer_ring
    except AttributeError:
        return None
    fn.argtypes = [ct.POINTER(ct.c_int),ct.c_void_p,ct.c_void_p,ct.c_void_p]
    fn.restype = ct.c_int
    return fn


def _native(row, high, sigma, radial, degree, p, table, w):
    from dyadic_modes import _bytes, _decode
    fn = _kernel()
    m, length = len(table), degree+1
    size = max((p+8)//8,(max(map(peak,row)).bit_length()+7)//8)
    if (fn is None or len(row)>1<<26 or m>1<<20 or degree>65536 or
            size>16383 or p>65536 or m*length>1<<24 or high>65536):
        return None
    stride = size+1
    params = (ct.c_int*9)(len(row)-1,m,radial,degree,p,w,stride,high,sigma)
    count = 2*length*stride
    data = ct.create_string_buffer(count*m)
    rc = fn(params,_bytes(row,size),_bytes(table,size),data)
    if rc==-1:
        raise MemoryError("native integer ring workspace")
    if rc:
        raise ArithmeticError(f"integer ring construction failed ({rc})")
    # Decode lazily so subdivision needs only one Python jet at a time.
    return (_decode(data[i:i+count],size) for i in range(0,count*m,count))


def models(row, shifts, work, sigma, edge, *, native=True):
    """Yield normalized jets and directions, both on the model grid."""
    stop,d,p = limits(work,sigma,edge)
    w = work.model
    radial = 2*sigma-(1 if edge else 3)
    table = twiddles(8*sigma,p)
    coeff = row[:stop+1]
    high = 0
    b,e = shifts[1]
    if stop==work.n and b:
        high = e
        factor = (1<<e)+b
        x,y = coeff[-1]
        coeff[-1] = mul(x,factor),mul(y,factor)
    args = coeff,high,sigma,radial,d,p,table,w
    jets = _native(*args) if native else None
    if jets is None:
        length = work.target+work.tau+work.t+16
        jets = _reference(*args,grouped=length if work.bitwise else 0)
    # The constant endpoint is the exact direction 1 in this orientation.
    b,e = shifts[0]
    offset = b << (w-e)
    for jet,omega in zip(jets,table,strict=True):
        if offset:
            x,y = jet[0]
            jet[0] = x+offset,y
        yield jet,rescale(omega,w-p),radial
