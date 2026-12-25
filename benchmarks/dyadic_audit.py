"""Whole-list check with a guaranteed margin and finite bit budget.

verify_dyadic(a,z,tol) accepts only if both global errors are at most
tol. It must accept if both are at most 0.99*tol. A negative answer in
that last 1% is inconclusive. Inputs are ascending binary64 coefficients
and exact dyadic roots, optionally with individual integer exponents.

This is a separate integer certificate. The solver normally uses the faster
native certificate or the proof supplied by the deterministic solver.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
import math
from operator import index

from dyadic_arithmetic import ZERO, convolve, div, mul, norm, peak, product, weight
from dyadic_balance import Balanced, guard, phase_key, reflect
from dyadic_restart import _integers


@dataclass(slots=True, frozen=True)
class Audit:
    verified: bool
    normwise: float
    envelope: float
    precision: int
    limit: int
    passes: int
    order: str


def _failed(reason, p=0, cap=0, passes=0):
    return Audit(False,math.inf,math.inf,p,cap,passes,reason)


def _root(z, exponent):
    if hasattr(z,"is_exact"):
        if not z.is_exact() or not z.is_finite():
            raise ValueError("root must be a finite dyadic point")
        def limb(w):
            m,e = w.man_exp()
            return int(m),int(e)+exponent
        return limb(z.real),limb(z.imag)
    # Do not round an integer, a dyadic rational or a wider NumPy
    # component to binary64 just to inspect its bits.
    def component(w):
        try:
            m,d = w.as_integer_ratio() if hasattr(w,"as_integer_ratio") else (index(w),1)
        except (TypeError, OverflowError, ValueError) as exc:
            raise ValueError("root must be a finite dyadic point") from exc
        m,d = index(m),index(d)
        if d<=0 or d & (d-1):
            raise ValueError("expected a dyadic component")
        return m,1-d.bit_length()+exponent
    if hasattr(z,"real") and hasattr(z,"imag"):
        return component(z.real),component(z.imag)
    return component(z),(0,0)


def _floor(m,e,p):
    if not m:
        return 0
    k = p+e
    return m << k if k>=0 else m >> -k


def _lost(m,e,p):
    if not m or p+e>=0:
        return 0
    return int((m & -m).bit_length()-1 < -(p+e))


def _square(z):
    x,y = z
    return mul(x,x)+mul(y,y)


def _ceil_sqrt(n):
    return 0 if not n else 1+math.isqrt(n-1)


def _up(num,den):
    if not num:
        return 0.
    try:
        x = num/den
    except OverflowError:
        return math.inf
    if math.isinf(x):
        return x
    a,b = x.as_integer_ratio()
    return math.nextafter(x,math.inf) if mul(a,den)<mul(b,num) else x


@lru_cache(maxsize=256)
def _fractional_power(r):
    """floor(2^(16+r/256)) for 0 <= r < 256, without floating point."""
    lo,hi = 1<<16,1<<17
    limit = 1 << (4096+r)
    while lo+1<hi:
        m = (lo+hi)//2
        if m**256<=limit:
            lo = m
        else:
            hi = m
    return lo


def _weights(row):
    """Lower bounds for the envelope, with 16 fractional bits."""
    hull = []
    for j,x in enumerate(row):
        if x==ZERO:
            continue
        h = (_square(x)**128).bit_length()-1
        while len(hull)>=2:
            i,a = hull[-2]
            k,b = hull[-1]
            if mul(b-a,j-k)>mul(h-b,k-i):
                break
            hull.pop()
        hull.append((j,h))
    pos = 1
    for j in range(len(row)):
        if j>hull[pos][0]:
            pos += 1
        i,a = hull[pos-1]
        k,b = hull[pos]
        v = a+div(mul(j-i,b-a),k-i)
        q,r = divmod(v,256)
        yield _fractional_power(r)<<q


class _Growth(Exception):
    """The assumed coefficient or error budget has been exceeded."""


def _tree(roots, order, split, p, limit, propagate):
    """Fixed-grid coefficients and a component one-norm error in grid units."""
    unit = 1<<p
    def visit(ids):
        if len(ids)==1:
            (x,e),(y,f) = roots[ids[0]]
            z = _floor(-x,e,p),_floor(-y,f,p)
            return [z,(unit,0)],norm(z)+unit,_lost(x,e,p)+_lost(y,f,p)
        left,right = split(ids) if split else (ids[::2],ids[1::2])
        a,ma,ea = visit(left)
        b,mb,eb = visit(right)
        # Clear the common denominator once per node. The monic term
        # is exact, even when every non-leading term needs rounding.
        prod = convolve(a,b)
        if propagate:
            loss = mul(ma,eb)+mul(ea,mb+eb)
            err = (loss+unit-1)>>p
            if err.bit_length()>limit:
                raise _Growth
            mask = unit-1
            err += sum(bool(x&mask)+bool(y&mask) for x,y in prod)
        else:
            err = 0
        c = [(x>>p,y>>p) for x,y in prod]
        mass = weight(c)
        if mass.bit_length()>limit:
            raise _Growth
        return c,mass,err
    return visit(order)


def _compare(a,c,p,err,tol):
    """Return two outward bounds for the original list."""
    slack = mul(norm(a[-1]),err)
    total = scale = 0
    num,den = 0,1
    for (x,y),v,w in zip(a,c,_weights(a)):
        u,t = product(a[-1],v)
        d2 = _square((u-(x<<p),t-(y<<p)))
        total += d2
        scale += _square((x,y))
        s = _ceil_sqrt(d2)+slack
        if mul(s,den)>mul(w,num):
            num,den = s,w
    nb = _up((_ceil_sqrt(total)+len(a)*slack)<<32,math.isqrt(scale<<64)<<p)
    eb = _up(num<<16,den<<p)
    # If every numerator allowance is this small, a true 99% pass
    # cannot have been lost through either enclosure.
    lo = min(peak(a[0]),peak(a[-1]))
    t,d = tol.as_integer_ratio()
    resolved = mul((2*len(a)*slack+1)<<12,d) <= mul(t,lo)<<p
    return nb,eb,resolved


def _prepare(a, roots, tolerance, exponents):
    """Remove exact zeros and reject excessive root sizes for either proof."""
    a = list(map(complex,a))
    n = len(a)-1
    tol = float(tolerance)
    if (n<0 or len(roots)!=n or not a[-1] or not 0<tol<1
            or not all(math.isfinite(v.real) and math.isfinite(v.imag) for v in a)
            or (exponents is not None and len(exponents)!=n)):
        raise ValueError("expected finite coefficients, nonzero leading term, "
                         "a complete root list and tolerance in (0,1)")
    row = _integers(a)
    start = next(i for i,v in enumerate(row) if v!=ZERO)
    row = row[start:]
    z = []
    for j,w in enumerate(roots):
        v = _root(w,0 if exponents is None else index(exponents[j]))
        if v[0][0] or v[1][0]:
            z.append(v)
    if len(z)!=n-start:
        return _failed("origin count")
    if not z:
        return Audit(True,0.,0.,0,0,0,"origins")
    n = len(z)
    t = n.bit_length()
    tau = max(map(peak,row)).bit_length()-min(peak(row[0]),peak(row[-1])).bit_length()+3
    b = 1-math.frexp(tol)[1]
    g = guard(n)
    cap = g+5*t+2*tau+b+24
    if any(m and abs(m).bit_length()+e>t+tau+1 for v in z for m,e in v):
        return _failed("root size",cap=cap)
    return row,z,tol,t,tau,b,g,cap


def verify_grid(a, roots, tolerance=1.e-10, *, exponents=None):
    """Guaranteed gap check by logarithmic expansions and an integer FFT.

    Always use the grid algorithm, even on small degrees. The two
    output bounds apply to the original points including their scales.
    """
    data = _prepare(a,roots,tolerance,exponents)
    if isinstance(data,Audit):
        return data
    from dyadic_logarithm import check_grid
    return check_grid(*data[:6])


def verify_moments(a, roots, tolerance=1.e-10, *, exponents=None, native=True):
    """Independent gap check with O(n L) operations on O(L)-bit integers.

    Force the two-tree integer method, even at small degrees. Set
    native=False to use the portable integer recurrences throughout.
    """
    data = _prepare(a,roots,tolerance,exponents)
    if isinstance(data,Audit):
        return data
    from dyadic_logarithm import check_grid
    return check_grid(*data[:6],moments=True,native=native)


def verify_bits(a, roots, tolerance=1.e-10, *, exponents=None):
    """Whole-list gap check in O(n L^2) indexed bits with fast arithmetic.

    Force the bit-efficient two-tree schedule. The ordinary fast path
    in verify_accelerated is preferable for checking binary64 results.
    """
    data = _prepare(a,roots,tolerance,exponents)
    if isinstance(data,Audit):
        return data
    from dyadic_logarithm import check_grid
    return check_grid(*data[:6],bitwise=True)


def verify_dyadic(a, roots, tolerance=1.e-10, *, exponents=None,
                  terminal=False, balanced=False):
    """Verify exact points including repeated roots and zeros.

    Positive answers give outward upper bounds. A negative answer
    excludes a pass with at least 1% slack. Additional powers of two
    multiply whole roots. Use terminal=True to bypass cheap attempts,
    balanced=True to force the geometric coloring even for short lists.
    """
    data = _prepare(a,roots,tolerance,exponents)
    if isinstance(data,Audit):
        return data
    row,z,tol,t,tau,b,g,cap = data
    n = len(z)
    # For n polynomial in the precision budget, all the product
    # tree's extra log(n) factors are polylogarithmic in that budget.
    # Beyond that range switch to the grouped integer grid.
    if not balanced and n > (b+tau+t+16)**4:
        from dyadic_logarithm import check_grid
        return check_grid(row,z,tol,t,tau,b,bitwise=True)
    # For small n the distribution-free bound 2^n is already smaller.
    # The asymptotic guarantee uses the geometric split for large n.
    depth = 2*t+6
    points = [reflect(_floor(x,e,depth),_floor(y,f,depth),depth)
              for (x,e),(y,f) in z]
    ids = list(range(n))
    order = "angle"
    split = None
    if balanced:
        split = Balanced(points,depth).split
        order = "harmonic"
    else:
        ids.sort(key=lambda j:phase_key(points[j],depth))
    passes = 0
    p = cap if terminal else min(cap,max(96,b+3*t+32))
    while p<cap:
        passes += 1
        try:
            c,_,err = _tree(z,ids,split,p,p+t+tau+min(g,p)+t+7,True)
        except _Growth:
            pass
        else:
            nb,eb,resolved = _compare(row,c,p,err,tol)
            ok = max(nb,eb)<=tol
            if ok or resolved:
                return Audit(ok,nb,eb,p,cap,passes,order)
        p = min(2*p,cap)

    if not split and g<n:
        split = Balanced(points,depth).split
        order = "harmonic"
    passes += 1
    try:
        c,mass,_ = _tree(z,ids,split,p,p+2*t+tau+g+6,False)
    except _Growth:
        return _failed("product size",p,cap,passes)
    # In units of 2^(-p), the error is <= 2^(g+2t+5)*||Q||_infty.
    # Use the computed mass to eliminate the unobservable true norm.
    shift = p-g-2*t-6
    err = (mass+(1<<shift)-1)>>shift
    nb,eb,_ = _compare(row,c,p,err,tol)
    return Audit(max(nb,eb)<=tol,nb,eb,p,cap,passes,order+"-cap")
