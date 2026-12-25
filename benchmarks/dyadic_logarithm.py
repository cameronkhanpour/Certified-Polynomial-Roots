"""Arbitrary-list certification with short integer convolutions.

The long transform has only O(log n) stages of scalar work per site.
Each local product, Taylor shift and series division uses O(K) terms
for K linear in the accuracy, endpoint spread and bit length of n.


Call dyadic_audit.verify_grid for the public interface.
"""
from __future__ import annotations

from dyadic_arithmetic import (ZERO, convolve, div, mul, peak, product,
                              quotient, rescale, times, transform, twiddles)


def _factors(w, p):
    """Product of 1+w_i X. The constant remains exactly one."""
    unit = 1 << p
    polynomials = [[(unit, 0), v] for v in w]
    while len(polynomials) > 1:
        new = []
        for k in range(1, len(polynomials), 2):
            a = convolve(polynomials[k-1], polynomials[k])
            new.append([(x >> p, y >> p) for x,y in a])
        if len(polynomials) & 1:
            new.append(polynomials[-1])
        polynomials = new
    return polynomials[0]


def _log_series(w, degree, p):
    """Coefficients of the truncated logarithm of a short product.

    Solve F H' = F' as a unit triangular system. Each recursive call
    updates the RHS for the right half by a single convolution. No
    polynomial division with a numerically small divisor is needed.
    """
    f = _factors(w, p)
    x = [(mul(j,a),mul(j,b)) for j,(a,b) in enumerate(f[1:],1)]
    x.extend([ZERO]*(degree-len(x)))

    def solve(lo, hi):
        if hi-lo < 2:
            return
        mid = (lo+hi)//2
        solve(lo, mid)
        # Coefficient i of the product uses already known x_j with
        # lo <= j < mid and f_{i-j}. Omit f_0, which would not occur.
        a = convolve(x[lo:mid],f[1:hi-lo])
        for j in range(mid,min(hi,lo+1+len(a))):
            u,v = a[j-lo-1]
            r,s = x[j]
            x[j] = r-(u >> p),s-(v >> p)
        solve(mid, hi)

    solve(0, degree)
    return [ZERO] + [(div(a,j),div(b,j)) for j,(a,b) in enumerate(x,1)]


def _tables(k):
    fac = [1]
    for j in range(1,k+1):
        fac.append(mul(j,fac[-1]))
    return fac,[div(fac[-1],v) for v in fac]


def _shift(a, h, tables, p):
    """Translate a polynomial to h+X/2. h is an exact grid point."""
    fac, rev = tables
    k = len(a)-1
    order = [(mul(f,x),mul(f,y)) for (x,y),f in zip(a,fac)]
    powers = []
    v = 1 << p, 0
    for f in rev:
        powers.append((mul(f,v[0]),mul(f,v[1])))
        v = times(v,h,p)
    c = convolve(order[::-1],powers)
    result = []
    for j,f in enumerate(fac):
        x,y = c[k-j]
        d = mul(f,fac[-1]) << (p+j)
        result.append((div(x,d),div(y,d)))
    return result


def _normalize(a, exponent, p):
    """Represent a * 2^exponent by a normalized grid value and scale."""
    size = peak(a).bit_length()
    if not size:
        return ZERO,0
    return rescale(a,p-size),exponent+size


def _multiply(acc, v, p):
    """Multiply a scaled grid point by the exact grid point v."""
    a,e = acc
    return _normalize(product(a,v),e-2*p,p)


def _exp(value, t, degree, p):
    """Scaled complex exponential. The reduced argument is below 1/2."""
    unit = 1 << p
    if value == ZERO:
        return (unit,0),0
    u = rescale(value,-t-2)
    v = unit,0
    for j in range(degree,0,-1):
        a,b = product(v,u)
        v = unit+div(a,j << p),div(b,j << p)
    e = 0
    for _ in range(t+2):
        v,e = _normalize(product(v,v),2*e-2*p,p)
    return v,e


class _Large(Exception):
    """A sample excludes a valid list by the norm test alone."""


class _Grid:
    def _precision(self):
        return 4*self.k+6*self.k.bit_length()+2*self.t+32

    def __init__(self, n, t, tau, b):
        self.t = t
        self.limit = tau+t+6
        self.budget = b+2*tau+12*t+64
        self.k = (self.budget+1)//2
        self.p = self._precision()
        self.m = 1 << max(2,t)
        self.w = twiddles(self.m,self.p)
        self.values = [ZERO]*self.m
        self.unit = 1 << self.p
        self.tables = None
        # Keep the direct work bounded, also at very high precision.
        self.small = min(64,self.k)

    def _value(self, j, center, offset, h, base, sources):
        p = self.p
        z = self.w[j]
        if h is not None:
            x = z[0]-center[0],z[1]-center[1]
            x = rescale(x,offset)
            val = h[-1]
            for i in range(len(h)-2,-1,-1):
                u,v = times(val,x,p)
                val = u+h[i][0],v+h[i][1]
            s,e = _exp(val,self.t,self.budget,p)
            y,f = _multiply(base,s,p)
            base = y,f+e
        for a,b in sources:
            base = _multiply(base,(z[0]-a,z[1]-b),p)
        v,e = base
        if e > self.limit:
            raise _Large
        self.values[j] = rescale(v,e)

    def visit(self, first, length, base, h, sources):
        """Pass a scaled constant and one log expansion down the tree."""
        c = self.w[first+length//2]
        # R = 8*length/m. offset is -log2(R).
        offset = self.m.bit_length()-length.bit_length()-3
        if length<=self.small or len(sources)<=self.small:
            for j in range(first,first+length):
                self._value(j,c,offset,h,base,sources)
            return

        near = []
        block = []
        p = self.p
        radius = 1 << (p-offset)
        too_close = 1 << (2*(p-offset+1))

        def add_block(poly):
            v = _log_series(block,self.k,p)
            block.clear()
            if poly is None:
                return v
            return [(x+u,y+w) for (x,y),(u,w) in zip(poly,v)]

        for a,b in sources:
            x,y = c[0]-a,c[1]-b
            if mul(x,x)+mul(y,y) < too_close:
                near.append((a,b))
                continue
            base = _multiply(base,(x,y),p)
            block.append(quotient((radius,0),(x,y),p))
            if len(block)==self.k:
                h = add_block(h)
        if block:
            h = add_block(h)
        if h is not None and self.tables is None:
            self.tables = _tables(self.k)
        half = length//2
        for start in (first,first+half):
            child = None
            if h is not None:
                a,b = self.w[start+half//2]
                delta = rescale((a-c[0],b-c[1]),offset)
                child = _shift(h,delta,self.tables,p)
            self.visit(start,half,base,child,near)

    def _transform(self, conjugate):
        return transform(self.values,conjugate,self.p)

    def coefficients(self, z):
        self.visit(0,self.m,((self.unit,0),0),None,z)
        w = [(a,-b) for a,b in self.w]
        y = self._transform(w)
        shift = self.m.bit_length()-1
        result = [(a >> shift,b >> shift) for a,b in y[:len(z)]]
        result.append((self.unit,0))
        return result


def check_grid(row, z, tol, t, tau, b, *, moments=False, native=True, bitwise=False):
    """Inputs are the validated, zero-stripped arrays from dyadic_audit."""
    from dyadic_audit import Audit, _floor, _failed, _compare
    engine,tag = _Grid,"grid"
    if bitwise:
        from dyadic_bit_audit import _BitGrid
        engine,tag = _BitGrid,"bits"
    elif moments:
        from dyadic_moments import _Moments
        engine,tag = _Moments,"moments"
    grid = engine(len(z),t,tau,b,**({"native": native} if tag=="moments" else {}))
    p = grid.p
    rounded = [(_floor(x,e,p),_floor(y,f,p)) for (x,e),(y,f) in z]
    try:
        c = grid.coefficients(rounded)
    except _Large:
        return _failed(tag+" size",p,p,1)
    err = 1 << (p-grid.budget+tau+6*t+26)
    nb,eb,resolved = _compare(row,c,p,err,tol)
    if not resolved:
        raise ArithmeticError("insufficient grid guard in the coefficient comparison")
    return Audit(max(nb,eb)<=tol,nb,eb,p,p,1,tag)
