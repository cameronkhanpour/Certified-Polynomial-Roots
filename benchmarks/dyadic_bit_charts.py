"""Angular transform with several Fourier stages per integer convolution.

Bluestein's identity is applied inside power-of-two blocks. Integer
convolution is exact. Floor to the fixed chart grid after each scalar
product and once per output of the chirp convolution. Retain the existing
precision budget.
"""
from __future__ import annotations

from dyadic_arithmetic import rescale, times
from dyadic_transform import convolve


def _chirps(table,r):
    # r divides len(table)/2. omega = exp(pi i/r).
    # exp(2 pi i jk/r) = omega^(j*j) omega^(k*k) conj(omega^((k-j)^2)).
    step = len(table)//(2*r)
    mask = 2*r-1
    z = [table[((j*j)&mask)*step] for j in range(r)]
    half = [(x,-y) for x,y in z]
    return z,half[:0:-1]+half


def _butterflies(values,table,bits,m,r,plan):
    """DIF, one contiguous subtransform per active group."""
    size = len(values)
    step = size//m
    stride = m//r
    chirp,kernel = plan
    for start in range(0,size,m):
        for j in range(stride):
            origin = start+j
            initial = [times(values[origin+l*stride],c,bits)
                       for l,c in enumerate(chirp)]
            exact = convolve(initial,kernel)
            for k,c in enumerate(chirp):
                v = times(rescale(exact[r-1+k],-bits),c,bits)
                if k and j:
                    v = times(v,table[(k*j)*step],bits)
                values[origin+k*stride] = v


def _unshuffle(values,widths):
    """Reverse block order. Preserve bit order within each block."""
    length = len(values)
    top = length.bit_length()-1
    row = [None]*length
    for i,v in enumerate(values):
        pos = j = 0
        left = top
        for width in widths:
            left -= width
            j |= ((i >> left)&((1 << width)-1)) << pos
            pos += width
        row[j] = v
    return row


def grouped_fourier(values,table,bits,length,*,width=None):
    """Positive unnormalized DFT with natural output ordering.

    length is the bit-size parameter L. The optional width is for
    checking different radix decompositions of the same transform.
    The input is consumed, as in dyadic_rings._fourier.
    """
    size = len(values)
    if size<4 or size&(size-1) or size!=len(table):
        raise ValueError("expected a power-of-two grid with at least four values")
    if width is None:
        width = max(1,length.bit_length()//2)
    if width<1:
        raise ValueError("invalid radix width")
    # The half-angle for the largest block must be in the supplied table.
    width = min(width,size.bit_length()-2)
    widths = []
    m = size
    last = 0
    while m>1:
        s = min(width,m.bit_length()-1)
        widths.append(s)
        r = 1 << s
        if r!=last:
            plan = _chirps(table,r)
            last = r
        _butterflies(values,table,bits,m,r,plan)
        m //= r
    return _unshuffle(values,widths)
