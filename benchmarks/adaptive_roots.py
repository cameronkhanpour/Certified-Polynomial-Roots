"""Additional structure trials ahead of the complete search.

Both probes can be omitted at build time. All changed point lists need
an independent certificate on the unmodified input with fixed leading
coefficient. No original-root multiplicity or location claim is implied.
"""
import ctypes as ct
from functools import lru_cache

import numpy as np

from dyadic_solver import _solver, solve_accelerated
from five_stage import FiveStageResult
from packed_check import Bounds
from recovery import LIBEXT
from structured_roots import _proposal, solve_structured


@lru_cache(maxsize=1)
def _kernel():
    try:
        fn = ct.CDLL(f"build/solver_power.{LIBEXT}").polyroots_power_points
    except (OSError,AttributeError):
        return None
    fn.argtypes = [ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int]
    fn.restype = ct.c_int
    return fn


def _build(a, *, correct, pairs):
    """Numerical proposal only. The two arrays denote an unevaluated sum."""
    fn = _kernel()
    n = len(a)-1
    if fn is None or not 64<=n<=32768 or (n%2 and n%3):
        return None
    c = np.ascontiguousarray(a,dtype=complex)
    if c.ndim!=1:
        raise ValueError("expected a vector of coefficients")
    hi = np.empty(n,complex)
    lo = np.empty_like(hi)
    mode = fn(n,c.ctypes.data,hi.ctypes.data,lo.ctypes.data,correct,pairs)
    if mode not in (2,3,4,5):
        return None
    return c,hi,lo,mode


def _check(row,tol):
    """Check the exact point list. A false positive costs at most this trial."""
    c,h,l,mode = row
    n = len(h)
    order = np.argsort(np.angle(h),kind="stable")
    hi,lo = h[order],l[order]
    check = _solver().verifier.dll.polyroots_check_split_accelerated
    check.argtypes = [ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p,ct.c_double,
                      ct.POINTER(Bounds)]
    check.restype = ct.c_int
    b = Bounds()
    rc = check(n,c.ctypes.data,hi.ctypes.data,lo.ctypes.data,tol,ct.byref(b))
    if rc or not (0<=b.normwise<=tol and 0<=b.envelope<=tol):
        return None
    from dyadic_refine import exact_sums
    label = {2:"square",3:"cube",4:"pairs",5:"triples"}.get(mode,mode)
    prefix = "direct" if label in ("extended","newton","packet") else "power"
    return FiveStageResult(exact_sums(hi,lo),b.normwise,b.envelope,"local",
                           f"{prefix}-{label}-{b.label}",b)


@lru_cache(maxsize=1)
def _quotient_kernels():
    try:
        dll = ct.CDLL(f"build/solver_power.{LIBEXT}")
        points = dll.polyroots_quotient_points
        project = dll.polyroots_quotient_project
    except (OSError,AttributeError):
        return None
    ptr,integer = ct.c_void_p,ct.c_int
    points.argtypes = [integer,ptr,ptr,ptr,integer]
    points.restype = integer
    project.argtypes = [integer,ptr,ptr,ct.c_double,integer]
    project.restype = integer
    return points,project


def _quotient(a, tol, *, limit=9, project_only=False):
    """Real grid first, then approximate factors at +1 or -1."""
    kernels = _quotient_kernels()
    if kernels is None:
        return None
    _,project = kernels
    c = np.ascontiguousarray(a,dtype=complex)
    n = len(c)-1
    if c.ndim!=1 or not 32<=n<=32768:
        return None
    if not project_only:
        row = _proposal(a)
        if row is not None:
            _,q,code = row
            return c,np.ascontiguousarray(q,dtype=complex),code,1,"grid"
    q = np.empty_like(c)
    d = project(n,c.ctypes.data,q.ctypes.data,tol,limit)
    if not d:
        return None
    sign = 1 if d>0 else -1
    return c,q[:n-abs(d)+1],sign,sign,"project"


def _extend(row, correct):
    """Lift every copy and any sign change into both native limbs."""
    c,q,code,sign,label = row
    n = len(c)-1
    m = len(q)-1
    points,_ = _quotient_kernels()
    hi,lo = np.empty(n,complex),np.zeros(n,complex)
    if not points(m,q.ctypes.data,hi.ctypes.data,lo.ctypes.data,correct):
        return None
    if sign<0:
        hi[:m] *= -1
        lo[:m] *= -1
    if abs(code)==1:
        hi[m:] = code
    else:
        z = 1. if code==2 else 1.j
        hi[m::2],hi[m+1::2] = z,-z
    return c,hi,lo,label


def _exact_grid(a):
    """The coarsest (32-bit) grid represents every component exactly.

    The two finer grids are exact in this case as well. Require
    equality after returning to the original scale, including tiny data.
    """
    if np.iscomplexobj(a):
        return False
    c = np.ascontiguousarray(a,dtype=float)
    high = np.max(np.abs(c))
    if not 0<high<np.inf:
        return False
    e = 32-int(np.frexp(high)[1])
    with np.errstate(under="ignore",over="ignore"):
        return np.array_equal(c,np.ldexp(np.rint(np.ldexp(c,e)),-e))


def _try_quotient(a,tol,row=None):
    if row is None:
        row = _quotient(a,tol)
    if row is None:
        return None
    first = tol < 2.**-48
    for correct in ([True] if first else [False,True]):
        proposed = _extend(row,correct)
        if proposed is None:
            break
        result = _check(proposed,tol)
        if result is not None:
            return result
    return None


def _trial(a,tol):
    fine = tol < 2.**-46
    row = _build(a,correct=fine,pairs=True)
    if row is None:
        return None
    answer = _check(row,tol)
    if answer is not None or fine:
        return answer
    corrected = _build(a,correct=True,pairs=True)
    return None if corrected is None else _check(corrected,tol)


@lru_cache(maxsize=1)
def _packet():
    try:
        fn = ct.CDLL(f"build/solver_power.{LIBEXT}").polyroots_packet_correction
    except (OSError,AttributeError):
        return None
    fn.argtypes = [ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p,ct.c_int]
    fn.restype = ct.c_int
    return fn


def _direct(a,tol,*,refine=False):
    """Try a two-limb solve and, on demand, replace just the low limb.

    An initial check can fail on a few badly cancelled evaluations even
    when the large components already locate every root well. Retain the
    high components and perform one batched Newton sweep before restarting.
    """
    kernels = _quotient_kernels()
    if kernels is None:
        return None
    c = np.ascontiguousarray(a,dtype=complex)
    n = len(c)-1
    if c.ndim!=1 or not 32<=n<=32768 or not c[0] or not c[-1]:
        return None
    points,_ = kernels
    hi,lo = np.empty(n,complex),np.empty(n,complex)
    if not points(n,c.ctypes.data,hi.ctypes.data,lo.ctypes.data,False):
        return None
    if not refine and tol >= 2.**-48:
        r = _check((c,hi,lo,"extended"),tol)
        if r is not None:
            return r
    # A packet sweep uses the same cover as the initial generator.
    # Retry the ordinary (more conservative) correction on a miss.
    fn = _packet()
    if fn is not None:
        delta = np.empty_like(hi)
        if fn(n,c.ctypes.data,hi.ctypes.data,delta.ctypes.data,58):
            r = _check((c,hi,-delta,"packet"),tol)
            if r is not None:
                return r
    from dyadic_refine import corrections
    delta = corrections(_solver().verifier,c,hi)
    if delta is None:
        return None
    return _check((c,hi,-delta,"newton"),tol)


def _sparse(a):
    """Run the polygon tests go first when both inner bands are empty."""
    n = len(a)-1
    return (n>=64 and isinstance(a,np.ndarray) and a.ndim==1
            and not (a[n//4] or a[n//4+1] or a[n//3] or a[n//3+1]
                     or a[2*n//3] or a[2*n//3+1] or a[3*n//4] or a[3*n//4+1]))


def solve_adaptive(a, tolerance=1.e-10):
    """Solve with optional unit-factor and two-limb power proposals."""
    n = len(a)-1
    tol = float(tolerance)
    if 256<=n<=32768 and 2.**-70<=tol<=max(3.e-14,1.5e-17*n):
        # If restoring a factor would change the polynomial, prefer
        # distinct points of the actual input whenever possible.
        q = _quotient(a,tol)
        exact = q is not None and q[-1]=="grid" and _exact_grid(a)
        if exact:
            r = _try_quotient(a,tol,q)
            if r is not None:
                return r
        r = _trial(a,tol)
        if r is not None:
            return r
        r = _direct(a,tol,refine=q is not None)
        if r is not None:
            return r
        if q is not None and not exact:
            r = _try_quotient(a,tol,q)
            if r is not None:
                return r
    if n<64 or _sparse(a):
        return solve_accelerated(a,tol)
    return solve_structured(a,tol)
