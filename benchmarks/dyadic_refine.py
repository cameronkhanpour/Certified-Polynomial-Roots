"""Additional verified exits for unusual endpoint scales or tight targets.

No proposal or approximate ratio from this module can authorize a result.
Each proposed output is checked at its actual precision.
"""
import ctypes as ct
import math

import numpy as np
from flint import acb, arb, ctx

from five_stage import FiveStageResult
from packed_check import Bounds, CheckedFailure


def _component(z):
    return max(abs(z.real), abs(z.imag))


def low_degree(a, tol, target=None):
    """Closed-form balls for a tight linear or quadratic solve.

    Choose the larger numerator for the division, then use the
    constant term for the second root. Check the midpoint product
    directly. Even a poor discriminant estimate cannot certify it.
    """
    v = np.asarray(a, dtype=np.complex128)
    if (v.ndim != 1 or len(v) not in (2,3) or not v[0] or not v[-1]
            or not np.all(np.isfinite(v))):
        return None
    bits = 1-math.frexp(min(tol,target) if target is not None else tol)[1]
    with ctx.workprec(bits+80):
        c = [acb(complex(x)) for x in v]
        if len(c) == 2:
            balls = [-c[0]/c[1]]
        else:
            d = (c[1]*c[1]-4*c[0]*c[2]).sqrt()
            u, w = -c[1]+d, -c[1]-d
            q = (u if u.abs_lower() >= w.abs_lower() else w)/2
            if not q.abs_lower() > 0:
                return None
            balls = [q/c[2], c[0]/q]
        if any(not x.is_finite() or not x.abs_lower() > 0 for x in balls):
            return None
        roots = [x.mid() for x in balls]
        if len(c) == 2:
            mismatch = [(c[0]+c[1]*roots[0]).abs_upper()]
            weights = [abs(c[0])]
        else:
            x, y = roots
            mismatch = [(c[0]-c[2]*x*y).abs_upper(), (c[1]+c[2]*(x+y)).abs_upper()]
            middle = max(c[1].abs_lower(), (abs(c[0]*c[2]).sqrt()).lower())
            weights = [abs(c[0]), middle]
        nerr = (sum(x*x for x in mismatch).upper() /
                sum(x.abs_lower()**2 for x in c).lower()).sqrt()
        eerr = max((x/w).upper() for x,w in zip(mismatch,weights))
        rel = max((abs(x-z)/x.abs_lower()).upper() for x,z in zip(balls,roots))

        def up(x):
            if x.is_zero():
                return 0.
            top = x.upper()
            bound = math.nextafter(float(top),math.inf)
            return bound if top <= bound else math.inf

        nb, eb, relative = map(up, (nerr,eerr,rel))
        if not (nb <= tol and eb <= tol and math.isfinite(relative)):
            return None
        if target is not None and relative > target:
            return None
        return FiveStageResult(roots,nb,eb,"local","formula",None,relative=relative)


def endpoint(verifier, a, tol):
    """Try one very small or large root and solve a shorter polynomial.

    H is the input with the small endpoint removed. A successful native
    certificate for H, followed by one linear-factor error estimate,
    controls both errors of the full output. Exponents are never discarded.
    """
    a = np.asarray(a, dtype=complex if np.iscomplexobj(a) else float)
    if a.ndim != 1 or not np.all(np.isfinite(a)) or not a[0] or not a[-1]:
        return None
    first = _component(a[0]) <= _component(a[-1])
    short = a[1:] if first else a[:-1]
    if not short[0] or not short[-1]:
        return None
    numerator, denominator = (a[0], a[1]) if first else (a[-2], a[-1])
    exponent = (math.frexp(_component(numerator))[1] -
                math.frexp(_component(denominator))[1])
    if (exponent if first else -exponent) > -64:
        return None
    peak = max(float(np.max(np.abs(short.real))),float(np.max(np.abs(short.imag))))
    with ctx.workprec(192):
        x, y = acb(complex(numerator)), acb(complex(denominator))
        unit = arb((1, exponent))
        mantissa = complex((-x/y)/unit)
        root = acb(mantissa)*unit
        # Relative endpoint mismatch and a coefficient leakage term.
        beta = abs((x+y*root)/x)
        gamma = abs(root) if first else abs(y/x)
        floor = min(_component(short[0]), _component(short[-1]))
        extra = beta + gamma*(2*arb(peak)/float(floor))
        if not extra < tol/2:
            return None
        try:
            z, b, report = verifier.solve(short, tol/2)
        except CheckedFailure as exc:
            if exc.status == -1:
                raise
            return None
        eta = arb(max(b.normwise, b.envelope))
        error = (eta+(1+eta)*extra).upper()
        bound = math.nextafter(float(error),math.inf)
        if not error <= bound <= tol:
            return None
    roots = np.empty(len(z)+1, dtype=complex)
    roots[:-1], roots[-1] = z, mantissa
    exponents = np.zeros(len(roots), dtype=np.intc)
    exponents[-1] = exponent
    return FiveStageResult(roots,bound,bound,"scaled","endpoint",report,0,exponents)


def corrections(verifier,a,z):
    """One batched Newton proposal. No root claims attach to the steps."""
    if z is None or not len(z) or not hasattr(verifier, "dll"):
        return None
    a = np.ascontiguousarray(a,dtype=complex)
    if a.ndim != 1 or not a[0] or not a[-1] or not np.all(np.isfinite(a)):
        return None
    z = np.ascontiguousarray(z,dtype=complex)
    if z.shape != (len(a)-1,) or not np.all(np.isfinite(z)) or not np.all(z):
        return None
    delta = np.empty_like(z)
    ptr = ct.c_void_p
    propose = verifier.dll.fast_ea_accelerated_corrections
    propose.argtypes = [ct.c_int,ptr,ptr,ptr]
    propose.restype = ct.c_int
    n = len(z)
    if propose(n,a.ctypes.data,z.ctypes.data,delta.ctypes.data):
        return None
    return delta


def split(verifier, a, z, tol, report, *, native_status=0):
    """One batched step. Check the exact sum of the two binary64 limbs."""
    delta = corrections(verifier,a,z)
    if delta is None:
        return None
    a = np.ascontiguousarray(a,dtype=complex)
    z = np.ascontiguousarray(z,dtype=complex)
    n = len(z)
    ptr = ct.c_void_p
    order = np.argsort(np.angle(z),kind="stable")
    hi, lo = z[order], -delta[order]
    check = verifier.dll.polyroots_check_split_accelerated
    check.argtypes = [ct.c_int,ptr,ptr,ptr,ct.c_double,ct.POINTER(Bounds)]
    check.restype = ct.c_int
    bounds = Bounds()
    if check(n,a.ctypes.data,hi.ctypes.data,lo.ctypes.data,tol,ct.byref(bounds)):
        return None
    return FiveStageResult(exact_sums(hi,lo),bounds.normwise,bounds.envelope,"local",
                           "split-"+bounds.label,report,native_status)


def exact_sums(hi, lo):
    """Convert paired native arrays to exact points with no double rounding."""
    if len(hi) != len(lo):
        raise ValueError("mismatched limb counts")
    # Even a sum of the most distant binary64 components fits exactly.
    with ctx.workprec(2112):
        roots = [acb(complex(x))+acb(complex(y)) for x,y in zip(hi,lo)]
    if any(not r.is_exact() or not r.is_finite() for r in roots):
        raise ArithmeticError("failed to form exact dyadic sums")
    return roots
