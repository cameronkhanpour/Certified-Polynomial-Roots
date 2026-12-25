"""A multiscale integer traversal with an O(n L) short-operation bound.

The short and full levels both use dyadic arithmetic. Only the full
levels are used to construct later full levels. The two selectors,
coverage, map back to the input plane and duplicate index are shared
with dyadic_restart.
"""
from __future__ import annotations

from dataclasses import dataclass, replace

from dyadic_arithmetic import excludes, norm, peak, rescale
from dyadic_restart import _inside, _linear, _outside, _polish
from dyadic_transform import convolve, jump, step as shift_one


@dataclass(slots=True)
class _Full:
    level: int
    x: int
    y: int
    length: int
    span: int
    v: list


def _parameters(work):
    height = max(work.degree,work.depth,work.m+7).bit_length()
    p = work.model+32*work.degree+64*height+320
    return p, 1 << (5*work.degree+2*height+4)


def _length(work, p, level):
    if level<=12:
        return work.degree+1
    return 1+min(work.degree,(p+work.curvature+2*work.degree+4)//(level-12))


def _first_jump(work):
    length = work.target+work.tau+work.t+16
    return 12+(length.bit_length()+3)//4


def _schedule(work, p, stop):
    first = _first_jump(work)
    spans = [-1]*(stop+1)
    level = 0
    while level<stop:
        k = _length(work,p,level)
        gap = 1 if level<first else min(level-12,(k+2).bit_length()**3)
        spans[level] = min(gap,stop-level)
        level += gap
    spans[stop] = 0
    return spans


def _refresh(initial, anchor, x, y, level, span, work, p, multiply=convolve):
    """One full translation from the last full ancestor."""
    keep = _length(work,p,level)
    if anchor is None:
        v = [rescale(z,p-work.precision+5*i) for i,z in enumerate(initial)]
    else:
        r = level-anchor.level
        dx,dy = x-(anchor.x<<r),y-(anchor.y<<r)
        if r==1 and anchor.level < _first_jump(work):
            v = shift_one(anchor.v,dx,dy,keep,multiply)
        else:
            v = jump(anchor.v,dx,dy,r,keep,multiply)
    return _Full(level,x,y,keep,span,v)


def _masses(v, selecting):
    if selecting:
        return [j*norm(v[j]) for j in range(1,len(v))]
    return [norm(z) for z in v]


def _probe(v, e, masses, total, length, span):
    """Shorten the local vector using estimated coefficient growth.

    Error e includes all terms lost at previous probe levels in the
    stronger norm at radius 32. Clipping is for the estimate alone.
    """
    h = (length+2).bit_length()
    # Even the minimum possible growth score cannot shorten this row.
    if len(v)-1 <= 32*(span+8)*(5+h):
        return v,e
    growth = 0
    for j,b in enumerate(masses):
        # True coefficients can have more fractional bits than the
        # working grid. Round the clipping allowance UP, even when
        # the signal remaining in a coefficient is only one unit.
        value = b-1-((e-1)>>(5*j))
        if value>0:
            growth += value << (7*j)
    score = 1+max(0,growth.bit_length()-total.bit_length())
    degree = 32*(span+8)*(score+4+h)
    if len(v)<=degree+1:
        return v,e
    # Add one unit rather than branching on the last remainder.
    error = (length+2)*e+(total >> (2*degree-score))+1
    return v[:degree+1],error


def _screen_parameter(v, masses, e, r, lo, hi, threshold):
    """Return 1 to skip, 2 to block a short interval, 0 to keep."""
    x,y = v[0]
    variation = sum(b >> (6*j) for j,b in enumerate(masses))
    radius = (variation+e+len(masses)+63)>>6
    slack = radius+e+(r>>3)
    if abs(y)>slack or x+lo>slack or x+hi < -slack:
        return 1
    if variation<=2*r:
        return 2
    if (peak(v[1]) >
            variation-masses[0]+len(masses)+e+threshold):
        return 1
    return 0


def _try_linear(v, e, x, y, level, chart, work, budget):
    """Enclose a coarse root, then a much smaller disk within it."""
    p = work.precision
    c = rescale((x,y),p-level)
    if level==work.m+7:
        if _inside(c,-work.m,chart,work) and _linear(v,e):
            return c
        return None
    if level<3 or level>work.m-2 or not budget[0]:
        return None
    # The inexpensive count is on a disk 1/32 of the test radius.
    # This is exactly the radius used by the short-kernel driver.
    u = [rescale(z,-5*j) for j,z in enumerate(v)]
    err = e+2*len(v)
    if not _linear(u,err):
        return None
    charge = (5+work.m.bit_length())*len(u)
    if charge>budget[0]:
        return None
    # In the bit schedule even a failed full-width geometry comparison
    # is charged. Reserve credit before the two coordinate squares.
    if not _inside(c,2-level,chart,work):
        if work.bitwise:
            budget[0] -= charge
        return None
    budget[0] -= charge
    delta = _polish(u,err,level,work)
    if delta is None:
        return None
    dx,dy = rescale(delta,2-level)
    return c[0]+dx,c[1]+dy


def traverse(initial, chart, work, stats, step, polish, visit, *, native=True, screen=True):
    """Cell callback compatible with dyadic_cells.traverse.

    A block callback uses the negative constant as in the reference
    driver. Only the output grid is converted back to the base grid.
    """
    p,local = _parameters(work)
    local_shift = local.bit_length()-1
    if native:
        from dyadic_cells import depth
        if depth(initial,chart,work,stats,step,polish,visit,p,screen=screen):
            return
    output = work.precision
    fine = replace(work,precision=p)
    selecting = step!=0
    stop = work.depth if selecting else work.m+7
    spans = _schedule(work,p,stop)
    first = stats.cells
    xi = 1 << (p-work.accuracy)
    length = work.target+work.tau+work.t+16
    budget = [128*work.degree*length if polish else 0]
    multiply = convolve
    if work.bitwise:
        from dyadic_bit_transform import asymmetric
        multiply = asymmetric
        budget[0] //= length.bit_length()
    if selecting:
        r = 1 << (p-step)
        hi = r<<work.grid
        lo = hi//2
        threshold = r >> ((work.degree+15)//16)
    # Each entry holds a reference to the common full ancestor and a
    # reference to the parent's probe, never a deep copy of either.
    pending = [(0,0,0,0,None,None)]
    while pending:
        level,x,y,squared,anchor,parent = pending.pop()
        stats.cells += 1
        stats.deepest = max(stats.deepest,level)
        if stats.cells-first>work.cells:
            raise ArithmeticError("multiscale chart exceeded its visit bound")
        if _outside(x,y,level,chart,squared):
            continue
        if spans[level]>=0:
            anchor = _refresh(initial,anchor,x,y,level,spans[level],work,p,multiply)
            stats.checkpoints += 1
            if anchor.span>1:
                stats.long_moves += 1
            v,e = anchor.v,(level+1) << local_shift
        else:
            values,error,sx,sy = parent
            v = shift_one(values,sx,sy,len(values),multiply)
            e = error+local
        masses = _masses(v,selecting)
        total = sum(masses)
        if total<=xi:
            if selecting:
                visit(level,rescale(v[0],output-p))
            continue
        terminal = level==stop
        if not terminal:
            new,err = _probe(v,e,masses,total,anchor.length,anchor.span)
            if new is not v:
                stats.shortened += 1
                v,e = new,err
                masses = masses[:len(v)-int(selecting)]
        if selecting:
            action = _screen_parameter(v,masses,e,r,lo,hi,threshold)
            if action:
                if action==2:
                    visit(level,rescale(v[0],output-p))
                else:
                    stats.pellet += 1
                continue
            if terminal:
                raise ArithmeticError("multiscale parameter depth exceeded")
            tested = [(j*a,j*b) for j,(a,b) in enumerate(v) if j]
        else:
            if terminal or polish:
                value = _try_linear(v,e+xi,x,y,level,chart,fine,budget)
                if value is not None:
                    status = visit(work.m+2 if terminal else level,rescale(value,output-p))
                    if status==2:
                        return
                    if status:
                        continue
            if terminal:
                continue
            tail = sum(b>>(6*j) for j,b in enumerate(masses) if j)
            if peak(v[0])>tail+len(masses)+e+xi:
                stats.pellet += 1
                continue
            tested = v
        stats.graeffe += 1
        if excludes(tested,e,len(v)-1,convolution=convolve):
            continue
        stats.near += 1
        for sx,sy in ((-1,-1),(-1,1),(1,-1),(1,1)):
            next_row = (v,e,sx,sy) if spans[level+1]<0 else None
            child_square = 4*(squared+sx*x+sy*y)+2
            pending.append((level+1,2*x+sx,2*y+sy,child_square,anchor,next_row))
