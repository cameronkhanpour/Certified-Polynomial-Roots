"""Native 16-point integer leaves and an independent exact-product audit."""
from __future__ import annotations

import ctypes as ct
from functools import lru_cache
from math import ldexp
from pathlib import Path

import numpy as np

from recovery import LIBEXT
from .local import Retry

B = 16
BITS = 30
BUDGET = (3 * (1 << (128 - 2 * BITS)) - 1) // (4 * 17)


@lru_cache(maxsize=1)
def library():
    name = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_arc_leaf." + LIBEXT)
    try:
        lib = ct.CDLL(str(name))
        p, i = ct.c_void_p, ct.c_int
        lib.certified_roots_arc_leaves.argtypes = [p, i, i, p, p]
        lib.certified_roots_arc_leaves.restype = i
        lib.certified_roots_arc_decode.argtypes = [p, p]
        lib.certified_roots_arc_decode.restype = i
        lib.certified_roots_arc_outer.argtypes = [p, i, i, p]
        lib.certified_roots_arc_outer.restype = i
        lib.certified_roots_arc_merge.argtypes = [p, i, i, i, i, i, p]
        lib.certified_roots_arc_merge.restype = i
        lib.certified_roots_arc_stencil.argtypes = [p, p, p, i, i, i, i, i]
        lib.certified_roots_arc_stencil.restype = i
        lib.certified_roots_arc_continue.argtypes = [p, i, i]
        lib.certified_roots_arc_continue.restype = i
    except (OSError, AttributeError) as exc:
        raise Retry("build the optional --grid-arcs library") from exc
    return lib


def encode(a, *, audit=False, fast=None, wide=False):
    if not 1 <= len(a) <= 2**20 + 1 or a.ndim != 1:
        raise ValueError("expected a nonempty normalized vector")
    x = np.ascontiguousarray(a, dtype=np.complex128)
    n = (len(a) + B - 1) // B
    log = np.empty((n, 2), np.int32)
    y = np.empty((n, B), np.complex128)
    args = x.ctypes.data, len(x), a.dtype.kind == "f", y.ctypes.data, log.ctypes.data
    if fast is None and not wide:
        code = library().certified_roots_arc_leaves(*args)
    else:
        try:
            fn = library().certified_roots_arc_wide if wide else library().certified_roots_arc_quick
        except AttributeError as exc:
            hint = "rebuild --grid-arcs, the wide mode also requires __int128"
            raise Retry(hint) from exc
        fn.argtypes = [ct.c_void_p, ct.c_int, ct.c_int, ct.c_void_p, ct.c_void_p,
                       ct.POINTER(ct.c_int)]
        fn.restype = ct.c_int
        measured = ct.c_int()
        code = fn(*args, ct.byref(measured))
        if fast is not None:
            fast["measurements"] = measured.value
    if code:
        raise Retry(f"localized power sum code refused ({code})")
    if audit:
        check(x, y, log, wide=wide)
    return y, log


@lru_cache(maxsize=2)
def _matrix(bits=BITS):
    from flint import acb, arb, ctx
    from .local import precision_lock

    with precision_lock, ctx.workprec(192):
        row = []
        for j in range(B):
            v = (acb(arb(j) / (B // 2))).exp_pi_i() * (1 << bits)
            z = tuple(int((a+arb("0.5")).floor().unique_fmpz()) for a in (v.real, v.imag))
            if not abs(v - acb(*z)) < 1:
                raise ArithmeticError("bad integer phase")
            row.append(z)
    return tuple(tuple(row[(k * j) % B] for j in range(B)) for k in range(B))


def check(x, y, log, *, wide=False):
    """Use unbounded signed products, with no power-sum decoding."""
    bits, width = (64, 128) if wide else (BITS, 64)
    limit = (3*(1 << (2*width-2*bits))-1)//(4*17)
    for t, (b, events) in enumerate(log.tolist()):
        row = x[t * B:(t + 1) * B]
        z = [(round(ldexp(v.real, b)), round(ldexp(v.imag, b))) for v in row]
        if sum(u*u + v*v for u, v in z) > limit or (not b and np.any(row)):
            raise ArithmeticError("leaf violated its energy allowance")
        hits = 0
        for k, terms in enumerate(_matrix(bits)):
            re = sum(u*p - v*q for (u, v), (p, q) in zip(z, terms))
            im = sum(u*q + v*p for (u, v), (p, q) in zip(z, terms))
            hits += sum(not -(1 << (width-1)) <= v < (1 << (width-1)) for v in (re, im))
            for v, stored in zip((re, im), (y[t, k].real, y[t, k].imag)):
                # Conversion in C may round twice after lifting a residue.
                expected = ldexp(v, -b - bits - 2)
                if abs(expected - stored) > 2 * abs(np.spacing(expected)):
                    raise ArithmeticError("incorrect high part")
        if hits != events or hits > 2:
            raise ArithmeticError("incorrect carry count")


def merge(y, real, reverse, delta):
    from scipy import fft

    r = len(y)
    if y.shape != (r, B) or y.dtype != np.complex128 or not y.flags.c_contiguous:
        raise ValueError("invalid frequency matrix")
    if r < 1 or r > 1 << 19:
        raise ValueError("invalid number of blocks")
    half = False
    power = r // 3 if r % 3 == 0 else r
    if not power & (power - 1):
        u = np.empty((r, B // 2 if real else B), np.complex128)
        rc = library().certified_roots_arc_outer(y.ctypes.data, r, real, u.ctypes.data)
        if rc == -2:
            raise MemoryError("outer phases")
        if rc:
            raise ArithmeticError("invalid outer grid")
        half = real
    else:
        u = np.ascontiguousarray(fft.ifft(y, axis=0, norm="forward", workers=1, overwrite_x=True))
    z = np.empty(B * r // 2 + 1 if real else B * r, np.complex128)
    rc = library().certified_roots_arc_merge(
        u.ctypes.data, r, real, reverse, delta % (B * r), half, z.ctypes.data,
    )
    if rc:
        raise ArithmeticError("invalid retained grid shape")
    return z


@lru_cache(maxsize=1)
def _prefix_masks():
    """Transposed prefix projectors acting on positive angular samples."""
    from .arc_grids import _mask
    masks = np.empty((B+1, B, B), np.complex128)
    masks[0] = 0.
    masks[B] = np.eye(B)
    for length in range(1, B):
        masks[length] = _mask(0, length, B).T
    masks.flags.writeable = False
    return masks


def batched(samples, n, prefix, sites, real, reverse):
    """Build centered local grids for a complete radial level."""
    from operator import index
    n, prefix, sites = index(n), index(prefix), index(sites)
    power = sites//3 if not sites % 3 else sites
    if (not 1 <= prefix <= n <= (1 << 20)+1 or not 4*B <= sites <= 1 << 18
            or power & (power-1) or samples.ndim != 2 or samples.shape[1] != B
            or len(samples)*B < n or samples.dtype != np.complex128 or not samples.flags.c_contiguous):
        raise ValueError("invalid radial grid batch")
    try:
        fn = library().certified_roots_arc_batches
    except AttributeError as exc:
        raise Retry("rebuild the batch kernel with --grid-arcs") from exc
    p, i = ct.c_void_p, ct.c_int
    fn.argtypes = [p, p, i, i, i, i, i, p]
    fn.restype = i
    width = sites//2
    count = (prefix+width-1)//width
    y = np.empty((count, width+1 if real else sites), np.complex128)
    masks = _prefix_masks()
    rc = fn(samples.ctypes.data, masks.ctypes.data, n, prefix, sites, bool(real),
            bool(reverse), y.ctypes.data)
    if rc == -2:
        raise MemoryError("angular batch workspace")
    if rc:
        raise ArithmeticError("invalid retained angular batch")
    return y
