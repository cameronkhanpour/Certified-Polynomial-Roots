"""Lossless and enclosed representations for checking lists of exact acb points.

Try exact binary64 arrays first. A high-precision point can also enter
the packed product as an integer center with a one-unit radius in each
coordinate. Only success accepts that list. Otherwise the ordinary
integer auditor decides the untouched input.
"""
from __future__ import annotations

import ctypes as ct
import math

import numpy as np


def _limbs(m, e):
    """If possible, write an exact arb significand as a nonoverlapping pair.

    The input is normalized (an odd signed mantissa or zero). Use integer
    ties-to-even before testing the signed remainder. Rounding to a double
    at the beginning would make a corrupted low limb invisible.
    """
    if not m:
        return 0., 0.
    if e < -1074 or m.bit_length()+e > 1024:
        return None
    shift = max(m.bit_length()-53, 0)
    if not shift:
        return math.ldexp(m,e), 0.
    mantissa, residual = divmod(m,1<<shift)
    half = 1 << (shift-1)
    if residual>half or (residual==half and mantissa&1):
        mantissa += 1
        residual -= 1<<shift
    if residual.bit_length()>53 or mantissa.bit_length()+e+shift>1024:
        return None
    return math.ldexp(mantissa,e+shift), math.ldexp(residual,e)


def _digits(w):
    return tuple(map(int,w.man_exp()))


def _pair(points):
    """Represent all coordinates as exact sums, or return None."""
    hi = np.empty(len(points),np.complex128)
    lo = np.empty_like(hi)
    for i,w in enumerate(points):
        x = _limbs(*_digits(w.real))
        if x is None:
            return None
        y = _limbs(*_digits(w.imag))
        if y is None:
            return None
        hi[i] = complex(x[0],y[0])
        lo[i] = complex(x[1],y[1])
    return hi, ({"low":lo} if np.any(lo) else {})


def as_arrays(points):
    """Use only with a validated list of finite exact points."""
    pair = _pair(points)
    if pair is not None:
        return pair

    # Exponent outside the plain array range. Keep the larger component
    # near one, provided the smaller component can be retained exactly.
    if len(points)>32768:
        return points, {}
    hi = np.empty(len(points),np.complex128)
    shifts = np.empty(len(points),np.int32)
    for i,w in enumerate(points):
        x,u = _digits(w.real)
        y,v = _digits(w.imag)
        if max(x.bit_length(), y.bit_length())>53:
            return points, {}
        s = max((m.bit_length()+e for m,e in ((x,u),(y,v)) if m),default=0)
        if (not -32768 <= s <= 32768 or (x and u-s < -1074) or (y and v-s < -1074)):
            return points, {}
        shifts[i] = s
        hi[i] = complex(math.ldexp(x,u-s),math.ldexp(y,v-s))
    return hi, {"exponents":shifts}


def _code(w, p):
    """Signed floor, without converting the significand to a float."""
    m,e = _digits(w)
    if not m:
        return 0
    k = p+e
    if m.bit_length()+e>62:
        raise OverflowError("coordinate too large for the packed grid")
    return m << k if k>=0 else m >> -k


def _encode(points, p):
    """Angle affects only the order in which factors are multiplied."""
    width = p//8+8
    pairs = []
    for w in points:
        x,y = _code(w.real,p), _code(w.imag,p)
        # Protect atan2 even if p is well beyond double's exponent range.
        s = max(x.bit_length(),y.bit_length(),53)-53
        angle = math.atan2(y >> s,x >> s)
        pairs.append((angle,x.to_bytes(width,"little",signed=True)+
                            y.to_bytes(width,"little",signed=True)))
    pairs.sort(key=lambda pair:pair[0])
    return b"".join(v for _,v in pairs)


def _packed(dll, a, points, p):
    if (not 64<=p<=2688 or p%32 or not 1<=len(points)<=65536 or
            len(a)!=len(points)+1):
        return None
    a = np.ascontiguousarray(a,dtype=np.complex128)
    if a.ndim != 1:
        return None
    fn = getattr(dll,"polyroots_bound_point_grid",None)
    if fn is None:
        return None
    try:
        data = _encode(points,p)
    except OverflowError:
        return None
    fn.argtypes = [ct.c_int, ct.c_void_p, ct.c_char_p, ct.c_size_t, ct.c_int,
                   ct.POINTER(ct.c_double), ct.POINTER(ct.c_double)]
    fn.restype = ct.c_int
    nb,eb = ct.c_double(),ct.c_double()
    rc = fn(len(points),a.ctypes.data,data,len(data),p,ct.byref(nb),ct.byref(eb))
    return None if rc else (nb.value, eb.value)


def precision(n,b):
    """A routing hint only. Every discarded bit is enclosed explicitly."""
    t = n.bit_length()
    return (b+24+2*t+(t*t+3)//4+31)//32*32


def certify_points(verifier, a, roots, tol):
    """Return an audit or None. Preserve the original points on any miss."""
    if (type(roots) not in (list,tuple) or not 0 < tol < 1 or
            len(a)!=len(roots)+1 or not 1<=len(roots)<=65536):
        return None
    from flint import acb
    if not all(type(w) is acb for w in roots):
        return None
    if not all(w.is_exact() and w.is_finite() for w in roots):
        raise ValueError("expected finite, exact dyadic points")
    c = np.ascontiguousarray(a, dtype=np.complex128)
    if c.ndim != 1 or not c[-1] or not np.isfinite(c).all():
        raise ValueError("invalid coefficient vector")
    if not c[0]:
        start = int(np.argmax(c!=0))
        c,roots = c[start:], [w for w in roots if not w.is_zero()]
        if not roots or len(c)!=len(roots)+1:
            return None
    b = 1-math.frexp(tol)[1]
    if b <= 100:
        z,kw = as_arrays(roots)
        if z is not roots:
            return verifier.certify(c,z,tol,**kw)
    p = precision(len(roots),b)
    bounds = _packed(verifier.dll,c,roots,p)
    if bounds is not None and bounds[0]<=tol and bounds[1]<=tol:
        from dyadic_audit import Audit
        return Audit(True,*bounds,p,2688,1,"packed-points")
    return None
