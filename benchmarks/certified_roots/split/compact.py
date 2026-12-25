"""Deterministic compact output and optional smaller Focus grids.

The byte count is for the returned coordinates. Decompression and independent
product tests are separate operations. The public split solver retains (and
can fall back to) the original format whenever packing would lose a guarantee.
"""
from __future__ import annotations

from collections.abc import Sequence
import ctypes as ct
from dataclasses import replace
from functools import lru_cache
from hashlib import sha256
from math import isfinite, isqrt
from operator import index
from pathlib import Path
from time import perf_counter_ns

from flint import acb, arb, ctx
import numpy as np

from recovery import LIBEXT
from select_roots import _inputs
from . import enclose, tiles
from .local import Retry, precision_lock
from .windowed import _float_bound


_LIBRARY = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_compact." + LIBEXT)
_ESCAPE = 1 << 63
_LOW = (1 << 38) - 1


@lru_cache(maxsize=1)
def _encoder():
    try:
        f = ct.CDLL(str(_LIBRARY)).certified_roots_encode_points
    except (OSError, AttributeError) as exc:
        raise Retry("build the optional compact library first") from exc
    f.argtypes = (ct.c_void_p, ct.c_int, ct.c_int) + (ct.c_void_p,) * 4
    f.restype = ct.c_int
    return f


@lru_cache(maxsize=1)
def _decoder():
    # Older optional builds can still expand their lists through NumPy.
    try:
        read = ct.CDLL(str(_LIBRARY)).certified_roots_unpack_points
    except (OSError, AttributeError):
        return None
    read.argtypes = (ct.c_int,) * 3 + (ct.c_void_p,) * 5
    read.restype = ct.c_int
    return read


@lru_cache(maxsize=1)
def _kernel():
    try:
        return enclose._load(_LIBRARY, focus=True)
    except (OSError, AttributeError) as exc:
        raise Retry("build the optional compact library first") from exc


_SHORT_LIBRARY = _LIBRARY.with_name("certified_roots_short_grid." + LIBEXT)


@lru_cache(maxsize=1)
def _short_kernel():
    try:
        return enclose._load(_SHORT_LIBRARY, focus=True)
    except (OSError, AttributeError) as exc:
        raise Retry("build the compact grids with --short-sweep") from exc


_PAIRED_LIBRARY = _LIBRARY.with_name("certified_roots_paired_grid." + LIBEXT)


@lru_cache(maxsize=1)
def _paired_kernel():
    try:
        return enclose._load(_PAIRED_LIBRARY, focus=True)
    except (OSError, AttributeError) as exc:
        raise Retry("build the shared grids with --paired") from exc


def _signed(x, width):
    top = 1 << (width - 1)
    return (x ^ top) - top


def _decode(a, b):
    """Two exact signed integers in units of 2^-68. No floating predictor."""
    iy = _signed(a >> 33, 31)
    ix = isqrt((1 << 60) - iy * iy) + _signed((b >> 2) & 0x7FFFF, 19)
    x = (ix << 38) + ((b >> 21) & _LOW)
    y = (iy << 38) + (((a << 5) | (b >> 59)) & _LOW)
    if b & 2:
        x = -x
    return (y, x) if b & 1 else (x, y)


def _block(records, exceptions):
    """Vectorized equivalent of _decode. Verify the integer square root."""
    a, b = records.T
    iy = a.view(np.int64) >> 33
    norm = (1 << 60) - iy * iy
    pred = np.sqrt(norm).astype(np.int64)
    pred -= pred * pred > norm
    pred += (pred + 1) ** 2 <= norm
    if np.any(pred * pred > norm) or np.any((pred + 1) ** 2 <= norm):
        raise ArithmeticError("unresolved integer square root")
    ix = pred + _signed(((b >> 2) & 0x7FFFF).astype(np.int64), 19)
    rx = (b >> 21) & _LOW
    ry = ((a << 5) | (b >> 59)) & _LOW
    x = ix * 2.0**-30
    y = iy * 2.0**-30
    dx = rx * 2.0**-68
    dy = ry * 2.0**-68
    neg, swap = (b & 2) != 0, (b & 1) != 0
    x[neg] *= -1
    dx[neg] *= -1
    high = np.empty((len(a), 2))
    low = np.empty_like(high)
    high[:, 0], high[:, 1] = np.where(swap, y, x), np.where(swap, x, y)
    low[:, 0], low[:, 1] = np.where(swap, dy, dx), np.where(swap, dx, dy)
    # TwoSum on dyadics. Do not discard the residual of the addition.
    total = high + low
    right = total - high
    err = (high - (total - right)) + (low - right)
    bad = a == _ESCAPE
    if np.any(bad):
        exact = exceptions[b[bad]]
        total[bad], err[bad] = exact[:, ::2], exact[:, 1::2]
    return total.view(np.complex128).ravel(), err.view(np.complex128).ravel()


class Packed(Sequence):
    """Read-only records with constant-time exact point access.

    Two 64-bit words per stored point. In paired mode an omitted coordinate
    is the conjugate of the preceding stored coordinate. Exceptional records
    index an array of original limbs. Use parts() for a vectorized decoder.
    """

    def __init__(self, n, records, exceptions, mask, before):
        self._n = n
        self.records = records
        self.exceptions = exceptions
        self.mask = mask
        self.before = before
        for v in self.buffers:
            v.flags.writeable = False

    @property
    def buffers(self):
        return self.records, self.exceptions, self.mask, self.before

    @property
    def nbytes(self):
        return sum(v.nbytes for v in self.buffers)

    def fingerprint(self):
        """Content hash for comparisons of lists of the same length."""
        digest = sha256()
        for v in self.buffers:
            digest.update(v.nbytes.to_bytes(8, "little"))
            digest.update(v)
        return digest.hexdigest()

    def __len__(self):
        return self._n

    def __getitem__(self, i):
        if isinstance(i, slice):
            return [self[j] for j in range(*i.indices(self._n))]
        i = index(i)
        if i < 0:
            i += self._n
        if not 0 <= i < self._n:
            raise IndexError("point index out of range")
        flip = False
        if self.mask.size:
            block, pos = divmod(i, 64)
            word = int(self.mask[block])
            flip = (word >> pos) & 1
            skipped = (word & ((2 << pos) - 1)).bit_count()
            i -= int(self.before[block]) + skipped
        a, b = map(int, self.records[i])
        if a == _ESCAPE:
            u, v, s, t = self.exceptions[b]
            # Negate the exact binary limbs first. Negating an Arb value
            # directly can round when its context has low precision.
            if flip:
                s, t = -s, -t
            return acb(enclose._sum(u, v), enclose._sum(s, t))
        x, y = _decode(a, b)
        return acb(arb((x, -68)), arb((-y if flip else y, -68)))

    def parts(self):
        read = _decoder()
        if read is None:
            return self._numpy_parts()
        data, raw, mask = self.records, self.exceptions, self.mask
        if not (
            1 <= self._n <= 2**20
            and data.dtype == mask.dtype == np.uint64
            and data.shape == (len(data), 2)
            and mask.shape in ((0,), ((self._n + 63) // 64,))
            and raw.dtype == np.float64
            and raw.shape == (len(raw), 4)
            and all(a.flags.c_contiguous and a.flags.aligned for a in (data, raw, mask))
        ):
            raise ArithmeticError("invalid short-record arrays")
        high = np.empty(self._n, dtype=np.complex128)
        low = np.empty_like(high)
        rc = read(
            self._n,
            len(data),
            len(raw),
            data.ctypes.data,
            mask.ctypes.data if mask.size else None,
            raw.ctypes.data,
            high.ctypes.data,
            low.ctypes.data,
        )
        if rc == -1:
            raise ArithmeticError("unsupported short-record decoding environment")
        if rc:
            raise ArithmeticError("invalid short-record indices")
        return high, low

    def _numpy_parts(self):
        high = np.empty(self._n, dtype=np.complex128)
        low = np.empty_like(high)
        # No full unpacking into Python objects or integer arrays.
        for i in range(0, self._n, 32768):
            j = min(self._n, i + 32768)
            if not self.mask.size:
                high[i:j], low[i:j] = _block(self.records[i:j], self.exceptions)
                continue
            words = self.mask[i // 64 : (j + 63) // 64].astype("<u8", copy=False)
            flip = np.unpackbits(words.view(np.uint8), bitorder="little", count=j - i)
            off = int(self.before[i // 64])
            start = i - off - int(flip[0])
            stop = j - off - int(flip.sum())
            hn, ln = _block(self.records[start:stop], self.exceptions)
            ids = np.arange(j - i) + int(flip[0]) - np.cumsum(flip, dtype=np.int64)
            high[i:j], low[i:j] = hn[ids], ln[ids]
            high.imag[i:j] *= 1 - 2 * flip.astype(np.int8)
            low.imag[i:j] *= 1 - 2 * flip.astype(np.int8)
        return high, low


def encode(roots, *, pairs=False):
    """Compress a Refined sequence. The guaranteed relative change is <= 2^-68."""
    if not isinstance(roots, enclose.Refined):
        raise TypeError("expected two-limb points")
    data = roots.limbs
    n = len(data)
    if data.dtype != np.float64 or data.shape != (n, 4) or not 1 <= n <= 2**20:
        raise ValueError("expected a nonempty array of at most 2^20 real and imaginary limb pairs")
    data = np.require(data, requirements=("C", "A"))
    length = (n + 63) // 64 if pairs else 0
    mask = np.empty(length, dtype=np.uint64)
    before = np.empty(length, dtype=np.uint32)
    records = np.empty((n, 2), dtype=np.uint64)
    count = ct.c_int()
    used = _encoder()(
        data.ctypes.data,
        n,
        bool(pairs),
        records.ctypes.data,
        mask.ctypes.data,
        before.ctypes.data,
        ct.byref(count),
    )
    if used == -2:
        raise ValueError("expected finite coordinates")
    if not 1 <= used <= n:
        raise Retry("unsupported compact encoding environment")
    if used < n:
        records.resize((used, 2), refcheck=False)
    if count.value:
        missing = records[:, 0] == _ESCAPE
        if int(missing.sum()) != count.value:
            raise ArithmeticError("incorrect escape count")
        exceptions = data[records[missing, 1]]
        records[missing, 1] = np.arange(count.value, dtype=np.uint64)
    else:
        exceptions = np.empty((0, 4))
    return Packed(n, records, exceptions, mask, before)


def pack(result, tolerance, *, pairs=False, sorted_points=False):
    """Keep the full list if the extra error or output storage is too large."""
    tol = float(tolerance)
    if not isfinite(tol) or tol <= 0:
        raise ValueError("expected a positive finite tolerance")
    if (
        result.method != "local"
        or not isinstance(result.roots, enclose.Refined)
        or result.exponents is not None
        or result.relative is not None
    ):
        return result
    n = len(result.roots)
    if not 1 <= n <= 2**20:
        return result
    with precision_lock, ctx.workprec(160):
        allowance = 2 * (n + 1) * arb(n).sqrt() * arb((1, -68))
        bounds = tuple(
            _float_bound(arb(b) + allowance * (1 + arb(b)))
            for b in (result.normwise, result.envelope)
        )
    if not max(bounds) <= tol:
        return result
    if sorted_points:
        from .sorted_records import encode as encode_sorted

        roots = encode_sorted(result.roots, pairs=pairs)
    else:
        roots = encode(result.roots, pairs=pairs)
    if roots.nbytes >= result.roots.limbs.nbytes:
        return result
    return replace(
        result,
        roots=roots,
        normwise=bounds[0],
        envelope=bounds[1],
        detail=result.detail + ("-sorted" if sorted_points else "-packed"),
    )


def refine(a, candidates, tolerance=1.0e-10, *, workers=1, store=True):
    """Certify guesses with the compact kernel. A failed check raises Retry."""
    c, tol = _inputs(a, tolerance)
    result = enclose._refine(c, candidates, tol, workers, focus=True, compact=True)[0]
    return pack(result, tol, pairs=c.dtype.kind == "f") if store else result


def certify(
    c, z, tol, checks, counts, info, proposal_ms, *, sorted_points=False,
    short_sweep=False, store=True, paired=False,
):
    answer, refine_ms, check_ms = enclose._refine(
        c, z, tol, checks, counts, focus=True, compact=True, short_sweep=short_sweep, paired=paired
    )
    start = perf_counter_ns()
    if store:
        answer = pack(answer, tol, pairs=c.dtype.kind == "f", sorted_points=sorted_points)
    if info is not None:
        info.update(
            used="paired" if paired else "short_sweep" if short_sweep else "compact",
            workers=counts[-1],
            verification_workers=answer.report.workers,
            proposal_ms=proposal_ms,
            refine_ms=refine_ms,
            distinct_ms=check_ms,
            pack_ms=(perf_counter_ns() - start) * 1e-6,
        )
    return answer


def attempt(
    c, tol, workers, checks, info, *, sorted_points=False, short_sweep=False, store=True, paired=False,
    fill_gaps=False,
):
    start = perf_counter_ns()
    z, counts, _, _, _ = tiles._proposal(
        c, workers, False, sweep=True, compact=True, short_sweep=short_sweep,
        fill_gaps=fill_gaps, fill_info=info,
    )
    return certify(
        c,
        z,
        tol,
        checks,
        counts,
        info,
        (perf_counter_ns() - start) * 1e-6,
        sorted_points=sorted_points,
        short_sweep=short_sweep,
        store=store,
        paired=paired,
    )
