"""Exact convolution with one short and one much wider operand.

Lift all slices of the wide row through a common power-of-two DFT.
A word holds several lanes. Multiplying by the one narrow transform
value in a column is a scalar multiplication, not a lane-wise product
of two wide words. There is no signed carry across lanes.
"""
from __future__ import annotations

from dyadic_arithmetic import div, mul, peak
from dyadic_transform import _transform, convolve


class _Lanes:
    """Reduced residues modulo 2**N+1 spaced 3*N bits apart."""

    __slots__ = ("n","stride","lanes","mod","low","high","tag","digit","sign_offset")

    def __init__(self, n, count):
        self.n = n
        self.stride = 3*n
        u = div((1 << (count*self.stride))-1,(1 << self.stride)-1)
        self.lanes = u
        self.mod = (u << n)+u
        self.low = (u << n)-u
        self.high = (u << (n+1))-u
        self.tag = u << (n+2)
        self.digit = (u << (n//2))-u
        self.sign_offset = self.tag-(u << (n-1))-u

    def reduce(self, x):
        """Input in [0,2B+1] per lane, B=2**N. Subtract B+1 if needed."""
        n = self.n
        ge = ((x+self.tag-self.mod)&self.tag) >> (n+2)
        return x-ge-(ge << n)

    def product(self, x):
        """Reduce nonnegative products up through B*B, including B*B."""
        return self.reduce((x&self.low)+self.mod-((x >> self.n)&self.high))

    def signed(self, x):
        """Read the ordinary integer after centering each of its lanes."""
        n = self.n
        neg = ((x+self.sign_offset)&self.tag) >> (n+2)
        return x-neg-(neg << n)

    def slice(self, x, shift):
        a = (abs(x) >> shift)&self.digit
        return self.reduce(self.mod-a) if x < 0 else a

    def fft(self, row, *, inverse=False):
        """Same roots of unity as dyadic_transform, one word per row index."""
        m = len(row)
        j = 0
        for i in range(1,m):
            h = m//2
            while j & h:
                j ^= h
                h //= 2
            j ^= h
            if i < j:
                row[i],row[j] = row[j],row[i]
        reduce,product,mod = self.reduce,self.product,self.mod
        h = 1
        while h < m:
            step = self.n//h
            for i in range(0,m,2*h):
                for j in range(h):
                    u,v = row[i+j],row[i+j+h]
                    if j:
                        shift = step*j
                        if inverse:
                            v = reduce(mod-product(v << (self.n-shift)))
                        else:
                            v = product(v << shift)
                    row[i+j] = reduce(u+v)
                    row[i+j+h] = reduce(u+mod-v)
            h *= 2
        if inverse:
            shift = self.n-(m.bit_length()-1)
            for i,x in enumerate(row):
                row[i] = reduce(mod-product(x << shift))


def _sliced(a,b,m,h,width):
    """a is the wider row, b the narrow row. Six interleavings suffice."""
    n = 2*h
    lanes = _Lanes(n,(width+3*n-1)//(3*n))
    s,t = _transform(b,m,n)
    size = len(a)+len(b)-1
    out_x,out_y = [0]*size,[0]*size
    tail = [0]*(m-len(a))
    reduce,product = lanes.reduce,lanes.product
    for shift in range(0,min(width,lanes.stride),h):
        x = [lanes.slice(u,shift) for u,_ in a]+tail
        y = [lanes.slice(v,shift) for _,v in a]+tail
        if not any(x) and not any(y):
            continue
        lanes.fft(x)
        lanes.fft(y)
        for i in range(m):
            u,v = x[i],y[i]
            x[i] = reduce(product(mul(u,s[i]))+lanes.mod-product(mul(v,t[i])))
            y[i] = reduce(product(mul(u,t[i]))+product(mul(v,s[i])))
        lanes.fft(x,inverse=True)
        lanes.fft(y,inverse=True)
        for i in range(size):
            out_x[i] += lanes.signed(x[i]) << shift
            out_y[i] += lanes.signed(y[i]) << shift
    return list(zip(out_x,out_y))


def asymmetric(a,b,*,force=False):
    """Use linearithmic bit cost in the narrow width and linear in the wide.

    The conventional transform is faster for similar widths. Direct products
    are sufficient for a bounded-length operand. force=True is for tests.
    """
    k = min(len(a),len(b))
    if not k or (k<=8 and not force):
        return convolve(a,b)
    x = max(map(peak,a)).bit_length()
    y = max(map(peak,b)).bit_length()
    if x<y:
        a,b,x,y = b,a,y,x
    if not y:
        return [(0,0)]*(len(a)+len(b)-1)
    m = 1 << (len(a)+len(b)-2).bit_length()
    h = m*((y+k.bit_length()+4+m-1)//m)
    if not force and x<=h*h:
        return convolve(a,b)
    return _sliced(a,b,m,h,x)
