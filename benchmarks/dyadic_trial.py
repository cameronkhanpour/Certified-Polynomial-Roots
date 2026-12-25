"""A short, seed-free integer count before parameter selection.

An unsuccessful trial supplies no answers to the general search. All
accepted disks enclose a zero of the SAME explicit nearby polynomial.
Completeness on success follows from disjointness and the global count.
"""
from dataclasses import replace
from functools import partial

from dyadic_restart import _Distinct, RestartStats, _charts, _count, _finish, _local_budget


def trial_budget(work, *, width=None, extra=None):
    """No assumption that derivative or separation estimates hold."""
    n, bits, tau, t = work.n,work.target,work.tau,work.t
    length = bits + tau + t + 16
    span = (length+3)//4 if width is None else width
    if span<1 or span>length:
        raise ValueError("invalid trial span")
    # The two orientations have constant modulus >=1 and coefficients
    # of modulus <=2^tau, so no zero has magnitude below 2^(-tau-2).
    relative = bits+2*t+6
    radius = tau+2
    m = relative+radius+8
    g = m+(max(32,(bits+1)//2+t+6) if extra is None else extra)
    w = g+t+18
    p = w+32
    # Full models are advantageous while the screen fits one chart.
    d = min(n,(6*(g+tau+t+2*span+12)+6)//7)
    if n<=min(1024,12*length):
        d = n
    last = 0 if d==n else 1 << max(1,((n-1)//span).bit_length())
    charts = 1 if not last else 8*(3*last-2)
    return replace(work,span=span,degree=d,last=last,charts=charts,relative=relative,
                   m=m,radius=radius,model=w,accuracy=g,precision=p,slope=1,depth=m,
                   curvature=tau+3*t+(span if last else 0)+6,
                   cells=1+4*128*d*(m+3))


def attempt(row, offset, work, *, width=None, extra=None):
    """Try the deterministic two-endpoint change on shorter models."""
    from dyadic_cells import available, traverse
    trial = trial_budget(work,width=width,extra=extra)
    if not available(trial):
        return None
    short = partial(traverse,screen=2)
    stats = RestartStats(budget=trial)
    distinct = _Distinct(trial)
    b = work.target
    t0,t1 = (1,b+8),(1,b+10)
    for rev,coeff,shifts in ((False,row,(t0,t1)),(True,row[::-1],(t1,t0))):
        for chart in _charts(coeff,shifts,trial,boundary_first=True):
            local,kernel = _local_budget(chart,trial,short)
            _count(chart,rev,local,stats,distinct,True,kernel)
            if len(distinct.points)==work.n:
                stats.disks = work.n
                return _finish(distinct.points,-trial.m-8,offset,b,stats,"integer-cover")
    return None
