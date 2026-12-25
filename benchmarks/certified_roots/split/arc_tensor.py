"""Compile the finite 4 by 3 by 5 dyadic tensor into integer columns.

A block is processed modulo 2^156 with ten mixed power sums per
component modulo 257. Outside the contraction and rounding tests the
original multi-pass encoder or an exact column sum handles that block. The returned samples
follow the same 82+places dyadic convention as nested_leaf.transform.
"""
from __future__ import annotations

import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from pathlib import Path

import numpy as np

from recovery import LIBEXT
from . import checkpoints as cp, nested_leaf
from .local import Retry

BLOCK = 32
AXIS = 60
BITS = 80
WIDE = 180
LIFT = 156 - BITS
MOD = 257


@dataclass(frozen=True)
class Plan:
    matrix: np.ndarray
    wide: np.ndarray
    weights: np.ndarray
    forward: np.ndarray
    gamma: np.ndarray
    raw: np.ndarray


def _labels():
    # The CRT frequency permutation merely permutes the labels in each axis.
    u, v, w = (np.arange(AXIS) % a for a in nested_leaf.AXES)
    return np.stack((np.ones_like(u), u, v, w, u*u, v*v, w*w, u*v, u*w, v*w))


def _compose():
    """Compute the exact 6264-place matrix before its single rounding."""
    blocks = [cp.block(a, nested_leaf.BITS, 9) for a in nested_leaf.AXES]
    time, freq, _ = cp.layout(nested_leaf.AXES)
    gamma = (1, 0)
    for factor in blocks:
        gamma = cp._mul(gamma, factor.scalar)
    if (not 0 < gamma[0] < 1 << 270 or not -(1 << 270) < gamma[1] < 0
            or sum(b.scalar_scale for b in blocks) != 270 or nested_leaf.FINAL != 82):
        raise ArithmeticError("outside the compiled dyadic profile")
    extra = sum(b.scale for b in blocks)-BITS

    def entry(x, y):
        p = (1, 0)
        for b in blocks:
            p = cp._mul(p, b.c[x % b.width][y % b.width])
            x //= b.width
            y //= b.width
        return p

    # Compile the full and reduced products from the same exact dyadics.
    if extra + BITS != 6264:
        raise ArithmeticError("unsupported lattice height")
    short, wide = [], []
    raw = bytearray()
    sign = 1 << 6271
    for k in freq:
        v = [entry(k, j) for j in time[:BLOCK]]
        for pair in v:
            for u in pair:
                if abs(u) >= sign:
                    raise ArithmeticError("exact column exceeds signed magnitude range")
                raw.extend((sign*(u < 0)+abs(u)).to_bytes(784, "little"))
        wide.append([cp._round(z, extra+BITS-WIDE) for z in v])
        short.append([cp._round(cp._mul(z, gamma), extra+270) for z in v])
    bank = np.frombuffer(bytes(raw), "<u8").astype(np.uint64, copy=False)
    return _checked(short, BITS), _checked(wide, WIDE), gamma, bank


def _checked(raw, bits):
    """Check the integer Gershgorin bound for the Gram matrix."""
    z = np.array(raw, dtype=object)
    re, im = z[:, :, 0], z[:, :, 1]
    g = re.T@re + im.T@im
    h = re.T@im - im.T@re
    if int(np.max(np.sum(abs(g)+abs(h), axis=1))) << 30 > ((1 << 30)+1) << (2*bits):
        raise ArithmeticError("integer tensor exceeds norm budget")
    return np.block([[re, -im], [im, re]])


def _pack(a, width):
    # The digit multiplier is unsigned. Add 2^76 to each active
    # coordinate, then subtract the aggregate offset once per row.
    bias = [-np.sum(a[:, :s], axis=1) << LIFT for s in (BLOCK, 2*BLOCK)]
    coeff = np.column_stack((a, *bias))
    digits = np.stack([np.array((coeff >> (52*j)) & ((1 << 52)-1), dtype=np.uint64)
                       for j in range(width)])
    return digits.reshape(width, 15, 8, 66).transpose(1, 3, 0, 2).copy()


def compile_plan():
    a, large, gamma, raw = _compose()
    w = _labels()
    forward = np.concatenate((w@a[:AXIS], w@a[AXIS:])) % MOD
    # Put the two self-conjugate sites in the same group for real data.
    order = np.arange(AXIS)
    order[1], order[30] = 30, 1
    rows = np.stack((order, AXIS+order), axis=1).ravel()
    data = _pack(a, 3)
    wide = _pack(large[rows], 5)
    scalars = np.array([[(abs(x) >> (64*j)) & ((1 << 64)-1) for j in range(5)]
                        for x in gamma], dtype=np.uint64)
    p = Plan(data, wide, np.ascontiguousarray(w, np.int32), np.array(forward, np.int32), scalars, raw)
    for z in (p.matrix, p.wide, p.weights, p.forward, p.gamma, p.raw):
        z.flags.writeable = False
    return p


# Optional build-time cache. Fixed shapes and the digest cover every
# byte passed to the native library. It has neither Python objects nor
# deserialization supplied by the file. The checked compiler above is
# still available when building for another set of constants.
_TABLE = Path(__file__).resolve().parents[3] / "build" / "certified_roots_arc_tensor.table"
_HASH = "13f89331dd14d1a53ce86a2228778649458f5f6be63df4b81f55acfb55bb7462"
_LAYOUT = (("<u8", (15, 66, 3, 8)), ("<u8", (15, 66, 5, 8)), ("<i4", (10, 60)),
           ("<i4", (20, 64)), ("<u8", (2, 5)), ("<u8", (60*32*2*98,)))
_BYTES = sum(np.dtype(k).itemsize*int(np.prod(s)) for k, s in _LAYOUT)


def _serialize(p):
    arrays = (p.matrix, p.wide, p.weights, p.forward, p.gamma, p.raw)
    if any(a.shape != shape for a, (_, shape) in zip(arrays, _LAYOUT, strict=True)):
        raise ArithmeticError("wrong tensor plan shape")
    return b"".join(a.astype(dtype, copy=False).tobytes()
                    for a, (dtype, _) in zip(arrays, _LAYOUT))


def write_table(path):
    """Compile a validated, input-independent optional cache."""
    data = _serialize(compile_plan())
    if len(data) != _BYTES or sha256(data).hexdigest() != _HASH:
        raise ArithmeticError("dyadic constants differ from the pinned tensor")
    Path(path).write_bytes(data)


def _read_table(path):
    try:
        with Path(path).open("rb") as f:
            data = f.read(_BYTES+1)
    except OSError:
        return None
    if len(data) != _BYTES or sha256(data).hexdigest() != _HASH:
        return None
    offset, arrays = 0, []
    for dtype, shape in _LAYOUT:
        n = int(np.prod(shape))
        a = np.frombuffer(data, dtype=dtype, offset=offset, count=n)
        a = a.astype(a.dtype.newbyteorder("="), copy=False).reshape(shape)
        a.flags.writeable = False
        arrays.append(a)
        offset += a.nbytes
    return Plan(*arrays)


@lru_cache(maxsize=1)
def plan():
    return _read_table(_TABLE) or compile_plan()


@lru_cache(maxsize=1)
def library():
    path = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_arc_tensor." + LIBEXT)
    try:
        lib = ct.CDLL(str(path))
        p, i = ct.c_void_p, ct.c_int
        lib.certified_roots_tensor.argtypes = [p, i, i, p, p, p, p, p, p, p]
        lib.certified_roots_tensor.restype = i
        lib.certified_roots_tensor_decode.argtypes = [p, p, p]
        lib.certified_roots_tensor_decode.restype = i
        lib.certified_roots_tensor_cell.argtypes = [p, i, i, p]
        lib.certified_roots_tensor_cell.restype = i
        lib.certified_roots_tensor_sites.argtypes = lib.certified_roots_tensor.argtypes + [p, p, i]
        lib.certified_roots_tensor_sites.restype = i
    except (AttributeError, OSError) as exc:
        raise Retry("build the optional 60-point library with --grid-arcs") from exc
    return lib


def encode(a, *, audit=False, selective=True, exact=False, stats=None):
    """Return positive unitary rows and logarithms of the selected scales.

    The four columns of the log are denominator bits, power sums measured
    (0/1), carried coordinates, and a flag raised by the narrow filter
    (0 for ordinary range, 1 for range, 2 for ambiguous truncation).
    With selective=True the exact calculation is limited to sites whose
    rounding is still unknown. exact=True forces all nonzero rows through
    the unshortened dot products as a test.
    """
    if a.ndim != 2 or a.shape[1] != BLOCK or not 1 <= len(a) <= 1 << 15:
        raise ValueError("expected one to 32768 complete 32-coefficient rows")
    if a.dtype not in (np.float64, np.complex128):
        raise TypeError("expected binary64 coordinates")
    x = np.ascontiguousarray(a, dtype=np.complex128)
    y = np.empty((len(x), AXIS), np.complex128)
    log = np.empty((len(x), 4), np.int32)
    lib = library()
    p = plan()
    args = (x.ctypes.data, len(x), a.dtype.kind == "f", p.matrix.ctypes.data,
            p.wide.ctypes.data, p.weights.ctypes.data, p.forward.ctypes.data,
            p.gamma.ctypes.data, y.ctypes.data, log.ctypes.data)
    if selective:
        sites = np.empty(len(x), np.int32)
        rc = lib.certified_roots_tensor_sites(*args, p.raw.ctypes.data, sites.ctypes.data, exact)
        if rc == -7:
            raise Retry("leaf outside finite proposal range")
    else:
        if exact:
            raise ValueError("exact requires the per-site kernel")
        rc = lib.certified_roots_tensor(*args)
    if rc:
        raise ArithmeticError(f"invalid tensor computation ({rc})")
    if selective:
        # The final scaling of a possible subnormal is delegated to
        # the same ldexp as in the reference. Some host C libraries
        # differ by one least subnormal unit for this operation.
        for i in np.flatnonzero(log[:, 0] > 940):
            s = y[i].view(np.float64)
            with np.errstate(under="ignore"):
                np.ldexp(s, -int(log[i, 0])-nested_leaf.FINAL, out=s)
    if stats is not None:
        stats["exact_sites"] = int(sites.sum()) if selective else 0
    if audit or (not selective and log[:, 3].any()):
        from flint import ctx
        from .local import precision_lock

        indices = range(len(x)) if audit else np.flatnonzero(log[:, 3])
        with precision_lock, ctx.workprec(224):
            for i in indices:
                ref, profile, _ = nested_leaf.transform(x[i], audit=audit)
                try:
                    values = np.asarray(list(ref.symbols()), dtype=np.float64)
                except OverflowError as exc:
                    raise Retry("leaf outside finite proposal range") from exc
                z = np.ldexp(values, -ref.fraction_bits).view(np.complex128).ravel()
                if not selective and log[i, 3]:
                    y[i] = z
                    log[i, :3] = (ref.fraction_bits-nested_leaf.FINAL, len(profile.passes),
                                  sum(v.nonzero for v in profile.passes))
                elif (log[i, 0]+nested_leaf.FINAL != ref.fraction_bits or
                      not np.array_equal(y[i].view(np.uint64), z.view(np.uint64))):
                    raise ArithmeticError("compiled tensor disagrees with the full transform")
    if not np.isfinite(y).all():
        raise Retry("nonfinite nested samples")
    return y, log


@lru_cache(maxsize=1)
def _projections():
    """Interpolate a 60-site row into two consecutive unitary 16-site rows."""
    from . import arc_leaf

    b = arc_leaf.B
    if 2*b != BLOCK:
        raise ValueError("incompatible power-sum widths")
    q = np.arange(AXIS)[:, None]
    p = np.arange(b)[None, :]
    # Work in turns on the phase circle. The finite sum of b powers
    # is sinc(b*x)/sinc(x) times b and one centering phase.
    x = ((p*AXIS-q*b+AXIS*b//2) % (AXIS*b)-AXIS*b//2)/(AXIS*b)
    phase = np.exp(1j*np.pi*(b-1)*x)
    first = np.sqrt(b/AXIS) * phase * np.sinc(b*x) / np.sinc(x)
    second = first * np.exp((-2j*np.pi/AXIS) * ((q*b) % AXIS))
    matrix = np.ascontiguousarray(np.hstack((first, second)))
    matrix.flags.writeable = False
    return matrix


def project(samples, length):
    """Interpolate selected rows on demand without recovering coefficients."""
    if (samples.ndim != 2 or samples.shape[1] != AXIS or samples.dtype != np.complex128
            or not 1 <= len(samples) <= length <= 1 << 17):
        raise ValueError("invalid 60-site projection request")
    out = np.empty((length, BLOCK), np.complex128)
    np.matmul(samples, _projections(), out=out[:len(samples)])
    out[len(samples):] = 0.
    return out.reshape(2*length, BLOCK//2)
