"""Complete backward factorization with bounded shortcuts.

The input is a vector of real or complex binary64 coefficients in
ascending order, with nonzero leading coefficient. Results use the
FiveStageResult interface. Use dyadic_roots() if a uniform representation
is needed for lists outside the ordinary precision or exponent range.
"""
import ctypes as ct
from functools import lru_cache

import numpy as np

from adaptive_roots import solve_adaptive
from dyadic_solver import locate_accelerated, solve_accelerated, verify_accelerated
from dual_roots import dual
from five_stage import FiveStageResult
from micro_roots import _attempt as _short
from packed_check import Bounds
from recovery import LIBEXT


def _inputs(a, tolerance, *, defer_finite=False):
    tol = float(tolerance)
    if not 0. < tol < 1.:
        raise ValueError("expected a tolerance in (0,1)")
    x = a if type(a) is np.ndarray else np.asarray(a)
    if x.ndim!=1 or not x.size:
        raise ValueError("expected a nonempty coefficient vector")
    # All decisions and all certificates refer to this same input.
    c = np.ascontiguousarray(x,dtype=complex if x.dtype.kind in "cO" else float)
    if not c[-1] or (not defer_finite and not np.isfinite(c).all()):
        raise ValueError("expected finite coefficients with a nonzero leading term")
    return c,tol


class SelectReport(ct.Structure):
    _fields_ = [("bounds",Bounds), ("relative",ct.c_double), ("route",ct.c_int)]

    @property
    def detail(self):
        b = self.bounds
        if self.route==1:
            label = {-12:"packet",-14:"located",-15:"joint",-16:"groups"}[b.last_bits]
            return "micro-"+label
        if self.route==2:
            return {-17:"dual-binomial",-18:"dual-quadratic"}[b.last_bits]
        if self.route==15:
            return "graded-residual"
        if self.route==12:
            return "compressed-lift"
        if self.route==8:
            return "rescaled"
        if b.first_bits==-20:
            return {9:"curved-radial",14:"edges-radial"}.get(self.route,"radial")
        prefix = {0:"",3:"sweep-",4:"unit-grid-",5:"unit-sweep-",6:"",7:"",9:"curved-",10:"spread-",11:"paired-",13:"centered-",14:"edges-"}[self.route]
        if b.first_bits==-23:
            return prefix+"lattice"
        return prefix+("reflected" if b.first_bits==-21 else b.label)


@lru_cache(maxsize=1)
def _native():
    try:
        fn = ct.CDLL(f"build/solver_select.{LIBEXT}").polyroots_try_select
    except (OSError,AttributeError):
        return None
    fn.argtypes = [ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p,ct.c_double,
                   ct.c_int,ct.POINTER(SelectReport)]
    fn.restype = ct.c_int
    return fn


def _try(c,tol,fn,*,core=False):
    n = len(c)-1
    z = np.empty(n,complex)
    report = SelectReport()
    real = c.dtype==np.float64
    ptr = c.ctypes.data
    rc = fn(n,ptr if real else None,None if real else ptr,z.ctypes.data,tol,core,
            ct.byref(report))
    if rc:
        if rc==-4:
            raise ValueError("expected finite coefficients with a nonzero leading term")
        if rc==-1:
            raise MemoryError("allocation for the native solver")
        if rc not in (-2,-3,-5,-6):
            raise ArithmeticError(f"unexpected native status {rc}")
        return None
    b = report.bounds
    relative = report.relative if report.relative>=0. else None
    if not (0<=b.normwise<=tol and 0<=b.envelope<=tol and
            (relative is None or relative<=1.e-10)):
        raise ArithmeticError("inconsistent native certificate")
    return FiveStageResult(z,b.normwise,b.envelope,"accelerated",report.detail,report,relative=relative)


def _early(c,tol):
    n = len(c)-1
    if n>=4 and not (c[1] or c[-2]):
        result = dual(c,tol)
        if result is not None:
            return result
    if n<=384:
        return _short(c,tol)
    return None


def _solve(c,tol):
    n = len(c)-1
    if 1<=n<=2**20 and tol>max(3.e-14,1.5e-17*n):
        fn = _native()
        if fn is not None:
            result = _try(c,tol,fn)
            if result is not None:
                return result
            # Native code may decline before reading every coefficient
            # (e.g., an unsupported rounding mode). Validate on any miss.
            if not np.isfinite(c).all():
                raise ValueError("expected finite coefficients")
            return solve_accelerated(c,tol)
    if not np.isfinite(c).all():
        raise ValueError("expected finite coefficients")
    # Extra binary64 attempts rarely help below machine epsilon.
    # Start directly on the split or integer path at those targets.
    if tol<2.**-52:
        return solve_accelerated(c,tol) if n<256 else solve_adaptive(c,tol)
    result = _early(c,tol)
    return result if result is not None else solve_adaptive(c,tol)


@lru_cache(maxsize=1)
def _short_check():
    try:
        fn = ct.CDLL(f"build/solver_micro.{LIBEXT}").polyroots_micro_check
    except (OSError,AttributeError):
        return None
    fn.argtypes = [ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_double,ct.POINTER(Bounds)]
    fn.restype = ct.c_int
    return fn


@lru_cache(maxsize=1)
def _scale_check():
    try:
        fn = ct.CDLL(f"build/solver_select.{LIBEXT}").polyroots_check_scale
    except (OSError,AttributeError):
        return None
    fn.argtypes = [ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_double,ct.POINTER(Bounds)]
    fn.restype = ct.c_int
    return fn


@lru_cache(maxsize=2)
def _radial_check(*,automatic=False):
    try:
        lib = ct.CDLL(f"build/solver_select.{LIBEXT}")
        fn = lib.polyroots_check_select if automatic else lib.polyroots_check_radial
    except (OSError,AttributeError):
        return None
    fn.argtypes = [ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p,ct.c_double,ct.POINTER(Bounds)]
    fn.restype = ct.c_int
    return fn


def _verify_selected(c,z,exponents,tol):
    from dyadic_audit import Audit
    sh = None
    n = len(z)
    if exponents is not None:
        if n<=128 or type(exponents) not in (np.ndarray,list,tuple):
            return None
        e = np.asarray(exponents)
        if (e.shape!=(n,) or e.dtype.kind not in "iu" or
                int(e.min()) < -4096 or int(e.max()) > 4096):
            return None
        sh = np.ascontiguousarray(e,dtype=np.intc)
    fn = _short_check() if n<=128 else _radial_check(automatic=True)
    if fn is None:
        return None
    v = np.ascontiguousarray(c,dtype=complex)
    z = np.ascontiguousarray(z,dtype=complex)
    b = Bounds()
    if n<=128:
        rc = fn(n,v.ctypes.data,z.ctypes.data,tol,ct.byref(b))
        order = "short-product"
    else:
        rc = fn(n,v.ctypes.data,z.ctypes.data,None if sh is None else sh.ctypes.data,
                tol,ct.byref(b))
        order = {-19:"rescaled",-20:"radial",-21:"reflected",-22:"compressed-lift",
                 -23:"lattice"}.get(b.first_bits)
    if not rc and 0<=b.normwise<=tol and 0<=b.envelope<=tol:
        return Audit(True,b.normwise,b.envelope,0,0,1,order)
    return None


def verify_select(a,roots,tolerance=1.e-10,*,exponents=None,low=None):
    """Check this exact list without polishing, with the solver's 1% margin.

    An acceptance proves both errors at most tolerance. A decline
    excludes both errors at most 0.99 times tolerance.
    """
    c,tol = _inputs(a,tolerance)
    n = len(c)-1
    if (low is None and 1<=n<=2**20 and type(roots) is np.ndarray
            and roots.shape==(n,) and roots.dtype in (np.float16,np.float32,np.float64,
                                                       np.complex64,np.complex128)):
        result = _verify_selected(c,roots,exponents,tol)
        if result is not None:
            return result
    # Preserve high-precision lists and both forms of extended output.
    return verify_accelerated(c,roots,tol,exponents=exponents,low=low)


def locate_select(a,tolerance=1.e-10,*,target=1.e-10,refine=True):
    """Require the two global bounds and a bijection to the input roots."""
    c,tol = _inputs(a,tolerance)
    target = float(target)
    if not 0. < target <= 1.e-6:
        raise ValueError("expected a location tolerance in (0,1e-6]")
    if target>=1.e-10:
        n = len(c)-1
        if (1<=n<=384 or 384<n<=2**20 and not (c[1] or c[-2])) and _native() is not None:
            result = _try(c,tol,_native())
            if result is not None and result.relative is not None and result.relative<=target:
                return result
        result = _early(c,tol)
        if result is not None and result.relative is not None and result.relative<=target:
            return result
    return locate_accelerated(c,tol,target=target,refine=refine)


@lru_cache(maxsize=1)
def _joint_check():
    for lib in ("solver_select","solver_micro"):
        try:
            fn = ct.CDLL(f"build/{lib}.{LIBEXT}").polyroots_micro_joint
        except (OSError,AttributeError):
            continue
        fn.argtypes = [ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_double,ct.POINTER(Bounds)]
        fn.restype = ct.c_int
        return fn
    return None


@lru_cache(maxsize=1)
def _residual_check():
    try:
        fn = ct.CDLL(f"build/solver_select.{LIBEXT}").polyroots_check_residual
    except (OSError,AttributeError):
        return None
    fn.argtypes = [ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_double,ct.POINTER(Bounds),
                   ct.POINTER(ct.c_double)]
    fn.restype = ct.c_int
    return fn


def _joint(c,z,tol):
    if not (1<=len(c)-1<=384 and type(z) is np.ndarray and z.shape==(len(c)-1,)
            and z.dtype in (np.float16,np.float32,np.float64,np.complex64,np.complex128)):
        return None
    fn = _joint_check()
    if fn is None:
        return None
    v = np.ascontiguousarray(c,dtype=complex)
    w = np.ascontiguousarray(z,dtype=complex)
    b = Bounds()
    if not fn(len(z),v.ctypes.data,w.ctypes.data,tol,ct.byref(b)):
        if b.first_bits!=-13 or b.last_bits!=-15 or not 0<=b.envelope==b.normwise<=tol:
            raise ArithmeticError("invalid interpolation bound")
        return b.envelope
    precise = _residual_check()
    if precise is not None and not precise(len(z),v.ctypes.data,w.ctypes.data,tol,ct.byref(b),None):
        if b.first_bits!=-13 or b.last_bits!=-24 or not 0<=b.envelope==b.normwise<=tol:
            raise ArithmeticError("invalid residual bound")
        return b.envelope
    return None


def verify_select_uniform(a,roots,tolerance=1.e-10,*,exponents=None,low=None):
    """Sufficient check at all variable scales. A decline is inconclusive."""
    from uniform_roots import UniformCheck, verify_uniform
    c,tol = _inputs(a,tolerance)
    if exponents is None and low is None:
        bound = _joint(c,roots,tol)
        if bound is not None:
            from dyadic_audit import Audit
            audit = Audit(True,bound,bound,0,0,1,"interpolation")
            return UniformCheck(True,bound,None,audit,"interpolation")
    return verify_uniform(c,roots,tol,exponents=exponents,low=low)


def _all_scales(c,r,tol):
    from dataclasses import replace
    from uniform_roots import _extend, _hull_factor, _upper
    if r.detail in ("micro-joint","graded-residual"):
        return replace(_extend(r,None,r.envelope),proof="interpolation")
    factor = max(1,len(c)-1)
    u = _upper(r.envelope,factor)
    if u>tol:
        factor = _hull_factor(c)
        u = _upper(r.envelope,factor)
    if u<=tol:
        return _extend(r,factor,u)
    if r.exponents is None:
        u = _joint(c,r.roots,tol)
        if u is not None:
            return replace(_extend(r,None,u),proof="interpolation",relative=1.e-10)
    return None


def solve_select(a,tolerance=1.e-10,*,uniform=False,real=False):
    """Return all roots, certified in both coefficient metrics.

    A nonempty relative field gives an additional root matching bound.
    Use locate_select for a required forward bound. That request can fail.
    uniform=True requires weak majorization at every variable scale.
    real=True requires a conjugate-closed multiset for real coefficients.
    """
    # The successful native path checks finite components in its
    # input scan. Every other path validates before further use.
    c,tol = _inputs(a,tolerance,defer_finite=not (uniform or real))
    if real:
        from real_roots import _closed, _certified, _proposals, solve_real_accelerated
        if c.dtype.kind=="c":
            if c.imag.any():
                raise ValueError("expected real coefficients")
            c = np.ascontiguousarray(c.real)
    if not uniform and not real:
        return _solve(c,tol)
    if len(c)<=2**20+1 and tol>=1.e-14:
        result = _solve(c,tol)
        if uniform:
            result = _all_scales(c,result,tol)
        if result is not None:
            if not real:
                return result
            if result.exponents is None and isinstance(result.roots,np.ndarray):
                if _closed(result.roots):
                    return result
                for proposed in _proposals(result.roots):
                    answer = _certified(c,result,proposed,tol,uniform)
                    if answer is not None:
                        return answer
    if real:
        return solve_real_accelerated(c,tol,uniform=uniform)
    from uniform_roots import solve_uniform
    return solve_uniform(c,tol)
