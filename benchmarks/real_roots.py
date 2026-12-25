"""Compute exact conjugate pairs for real inputs.

Returns every root, real and nonreal, with multiplicity. Guarantees a
nearby REAL polynomial. Does not claim the number of real roots of the
unperturbed input.
"""
from dataclasses import replace
import math

import numpy as np

from dyadic_solver import _NATIVE_LIMIT, verify_accelerated
from five_stage import FiveStageResult


def _axis(x, y, b):
    """Exact |Im| <= 2**(-b) |Re| using mantissa/exponent coordinates."""
    if not y[0]:
        return True
    if not x[0]:
        return False
    a, c = abs(x[0]), abs(y[0])
    e = y[1]+b-x[1]
    height = c.bit_length()+e-a.bit_length()
    if height:
        return height < 0
    return c << e <= a if e >= 0 else c <= a << (-e)


def _reflect(roots, b, side=1):
    from flint import acb, arb
    from dyadic_audit import _root
    result = []
    for z in roots:
        x,y = _root(z,0)
        if _axis(x,y,b):
            result.append(acb(z.real))
        elif side*y[0] > 0:
            # Negate the integer. An arithmetic operation on an arb at
            # the current precision could discard trailing places.
            result.extend((z, acb(z.real, arb((-y[0],y[1])))))
    return result


def _terminal(c, tol, uniform):
    from dyadic_restart import solve_integer
    r = solve_integer(c, 1-math.frexp(tol)[1], disks=False, cover=False)
    if r.method == "monomial":
        z = r.roots
    else:
        if r.method != "integer":
            raise ArithmeticError("missing terminal separation witness")
        z = _reflect(r.roots,r.stats.budget.relative)
    if len(z) != len(c)-1 or not all(v.is_exact() and v.is_finite() for v in z):
        raise ArithmeticError("lost a terminal root or point digit")
    args = (z,r.bound,r.bound,"local","real-"+r.method,r.stats)
    if uniform:
        from uniform_roots import UniformResult
        return UniformResult(*args,uniform=r.bound,proof="relative")
    return FiveStageResult(*args)


def _closed(z):
    """Exact conjugate multiset test on unscaled, finite native points."""
    y = z.imag
    pos = z[y>0.]
    neg = z[y<0.][::-1].conj()
    if len(pos) != len(neg):
        return False
    if np.array_equal(pos,neg):
        return True
    return np.array_equal(np.sort(pos),np.sort(neg))


def _closed_exact(z):
    """Avoid a hash-table assumption. man_exp() returns odd nonzero limbs."""
    from dyadic_audit import _root
    pos, neg = [], []
    for v in z:
        x, (y,e) = _root(v,0)
        if y:
            (pos if y>0 else neg).append((x,abs(y),e))
    return len(pos) == len(neg) and sorted(pos) == sorted(neg)


def _proposals(z):
    """Balanced half-plane projections. All changed lists require a recheck."""
    with np.errstate(under="ignore"):
        near = np.abs(z.imag) <= 2.**-41*np.abs(z.real)
    pos = z[(z.imag>0) & ~near]
    neg = z[(z.imag<0) & ~near].conj()
    if len(pos) != len(neg):
        return
    axis = z.real[near]
    if len(pos):
        # Sort by argument for averaging. Neither a rounding error nor
        # an ill-conditioned tie can bypass independent verification.
        p = pos[np.argsort(np.angle(pos),kind="stable")]
        q = neg[np.argsort(np.angle(neg),kind="stable")]
        with np.errstate(under="ignore"):
            mid = 0.5*p + 0.5*q
        yield np.concatenate((axis,mid,mid[::-1].conj()))
    yield np.concatenate((axis,pos,pos[::-1].conj()))
    if len(neg):
        yield np.concatenate((axis,neg,neg[::-1].conj()))


def _certified(c, r, z, tol, uniform):
    if len(z)!=len(c)-1:
        return None
    native = isinstance(z,np.ndarray)
    if native:
        if not np.isfinite(z).all():
            return None
    elif not all(w.is_exact() and w.is_finite() for w in z):
        return None
    if uniform:
        from uniform_roots import verify_uniform, UniformResult
        proof = verify_uniform(c,z,tol)
        audit = proof.audit
        if not proof.verified:
            return None
    else:
        audit = verify_accelerated(c,z,tol)
    if not audit.verified:
        return None
    # A rechecked projection need not inherit a forward guarantee
    # or any witness supplied for the unprojected list.
    args = (z,audit.normwise,audit.envelope,"accelerated" if native else "local",
            "paired-"+audit.order,audit,r.native_status)
    if uniform:
        return UniformResult(*args,uniform=proof.uniform,factor=proof.factor,proof=proof.proof)
    return FiveStageResult(*args)


def solve_real_accelerated(a, tolerance=1.e-10, *, uniform=False):
    """Return n roots in a conjugate-closed multiset, including real zeros.

    Use uniform=True to also require the all-scales certificate.
    Inputs are finite real binary64 coefficients in ascending order.
    Preserve the original precision and exponents of the result.
    """
    from uniform_roots import _input, solve_uniform
    c,tol = _input(a,tolerance)
    if np.iscomplexobj(c):
        if np.any(c.imag):
            raise ValueError("expected real coefficients")
        c = np.ascontiguousarray(c.real)
    if len(c)-1 <= _NATIVE_LIMIT:
        if uniform:
            r = solve_uniform(c,tol)
        elif len(c)-1 < 64:
            # A rounded factor can cost a good location on a tiny
            # multiple-root problem even when both backward tests pass.
            from dyadic_solver import solve_accelerated
            r = solve_accelerated(c,tol)
        else:
            from adaptive_roots import solve_adaptive
            r = solve_adaptive(c,tol)
        if r.exponents is None and isinstance(r.roots,np.ndarray):
            if _closed(r.roots):
                return replace(r,detail="closed-"+r.detail)
            candidates = _proposals(r.roots)
        else:
            z = r.dyadic_roots()
            if _closed_exact(z):
                return replace(r,detail="closed-"+r.detail)
            candidates = (_reflect(z,b,s) for b in (41,1-math.frexp(tol)[1])
                          for s in (1,-1))
        for proposed in candidates:
            result = _certified(c,r,proposed,tol,uniform)
            if result is not None:
                return result
    return _terminal(c,tol,uniform)
