"""Accelerate short fixed-grid searches. Reference control in dyadic_restart.py.

The native traversal consumes one model at a time and emits only blocked
parameter intervals and certified disks. The original Python index,
coordinate conversion and duplicate handling are shared by both paths.
"""
import ctypes as ct
from functools import lru_cache

from dyadic_arithmetic import peak
from dyadic_disks import _library
from dyadic_modes import _bytes, _decode

_Visit = ct.CFUNCTYPE(ct.c_int, ct.c_int, ct.c_void_p)


@lru_cache(maxsize=1)
def kernel():
    try:
        # V3 adds the angular pruning box and the short disk pass.
        # Old builds must decline these new proof parameters.
        fn = _library().polyroots_integer_cells_v3
    except AttributeError:
        return None
    fn.argtypes = [ct.POINTER(ct.c_int), ct.c_void_p, _Visit, ct.POINTER(ct.c_uint64)]
    fn.restype = ct.c_int
    return fn


def available(work, *, rings=False):
    """The cap on direct translations preserves the asymptotic bound."""
    return ((work.degree <= 1024 or (rings and work.last))
            and work.precision <= 65536 and kernel() is not None)


def traverse(initial, chart, work, stats, step, polish, visit, *, screen=True):
    size = (max(work.precision+4,max(map(peak,initial)).bit_length())+7)//8
    if len(initial) != work.degree+1 or size >= 16384:
        raise ValueError("invalid initial polynomial for short subdivision")
    args = (ct.c_int*14)(work.degree,work.precision,work.depth,work.m,work.curvature,
                         bool(chart.scale),polish,size+1,work.t,work.accuracy,
                         work.slope,step,work.grid,screen)
    error = None

    @_Visit
    def emit(level, data):
        nonlocal error
        try:
            pair, = _decode(ct.string_at(data,2*(size+1)),size)
            return visit(level,pair)
        except BaseException as exc:
            # Exceptions must cross the ctypes boundary explicitly.
            error = exc
            return -1

    counters = (ct.c_uint64*8)()
    rc = kernel()(args, _bytes(initial,size), emit, counters)
    if error is not None:
        raise error
    if rc == -1:
        raise MemoryError("native integer cell workspace")
    if rc or counters[0] > work.cells:
        raise ArithmeticError(f"native cell traversal exceeded its bounds ({rc})")
    cells,depth,pellet,graeffe,near,saved,half,lazy = counters
    stats.cells += cells
    stats.deepest = max(stats.deepest,depth)
    stats.pellet += pellet
    stats.graeffe += graeffe
    stats.near += near
    stats.screened += saved
    stats.half += half
    stats.delayed += lazy


@lru_cache(maxsize=1)
def depth_kernel():
    """The multiscale traversal has a separate grid, schedule and ABI."""
    try:
        fn = _library().polyroots_integer_depth_v1
    except AttributeError:
        return None
    fn.argtypes = [ct.POINTER(ct.c_int), ct.c_void_p, _Visit, ct.POINTER(ct.c_uint64)]
    fn.restype = ct.c_int
    return fn


def depth(initial, chart, work, stats, step, polish, visit, p, *, screen):
    """Use the fine lattice at every internal comparison, including jumps."""
    from dyadic_arithmetic import rescale
    if work.degree>32768 or depth_kernel() is None:
        return False
    scout = work.degree>1024 or p>65536
    if scout:
        if not screen or work.degree<24 or work.precision>65536:
            return False
        p = work.precision
    delta = p-work.precision
    if delta:
        initial = [rescale(z,delta) for z in initial]
    size = (max(p+4,max(map(peak,initial)).bit_length())+(0 if scout else work.degree)+15)//8
    if size>=16384 or len(initial)!=work.degree+1:
        return False
    length = work.target+work.tau+work.t+16
    args = (ct.c_int*15)(work.degree,p,work.depth,work.m,work.curvature,bool(chart.scale),
                         polish,size+1,work.t,work.accuracy,work.slope,step,work.grid,
                         3 if scout else screen,length)
    error = None

    @_Visit
    def emit(level, data):
        nonlocal error
        try:
            pair, = _decode(ct.string_at(data,2*(size+1)),size)
            return visit(level,rescale(pair,-delta))
        except BaseException as exc:
            error = exc
            return -1

    counters = (ct.c_uint64*11)()
    rc = depth_kernel()(args, _bytes(initial,size), emit, counters)
    if error is not None:
        raise error
    if rc == -1:
        raise MemoryError("native multiscale workspace")
    if scout:
        stats.scouts += 1
        if rc==1:
            stats.declined += 1
    if (rc and not (scout and rc==1)) or counters[0] > work.cells:
        raise ArithmeticError(f"native multiscale traversal exceeded its bounds ({rc})")
    cells,deepest,pellet,graeffe,near,saved,half,lazy,full,long,short = counters
    stats.cells += cells
    stats.deepest = max(stats.deepest,deepest)
    stats.pellet += pellet
    stats.graeffe += graeffe
    stats.near += near
    stats.screened += saved
    stats.half += half
    stats.delayed += lazy
    stats.checkpoints += full
    stats.long_moves += long
    stats.shortened += short
    return not rc
