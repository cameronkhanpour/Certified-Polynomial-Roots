"""Read consecutive local nested Fourier leaves without reconstructing a row.

Only the leaf constructor can see coefficients. All crops, changes of
orientation and angular queries are on samples. This is a numerical proposal
source. Caller must verify candidates independently against the original row.
"""
from __future__ import annotations

from functools import lru_cache
from math import pi, sqrt

import numpy as np
from scipy import fft

from . import arc_leaf, nested_leaf
from .local import Retry

BLOCK = 32
AXIS = 60
ORDER = 22


def _phase(n, power, size):
    j = np.arange(size, dtype=np.int64)
    return np.exp((2j * pi / n) * ((power * j) % n))


@lru_cache(maxsize=2 * BLOCK)
def _mask(left, right, axis):
    """Project a boundary leaf onto its retained subinterval on the grid."""
    j = np.arange(axis)
    x = np.exp((2j * pi / axis) * np.outer(j, np.arange(left, right)))
    return (x @ x.conj().T) / axis


@lru_cache(maxsize=1)
def _kernels():
    """Short Cauchy interpolation matrices in a shared Taylor basis.

    For t=k/r in [0,1), expand exp(2 pi i (j-16)(t-1/2)/32)
    in 2t-1. The argument has modulus at most pi/2. The omitted
    exponential tail is below 7e-18. Setup is independent of degree.
    """
    j = np.arange(BLOCK)
    l = np.arange(AXIS)
    p = np.arange(BLOCK)
    exponents = (p[:, None] + .5) / BLOCK - l[None, :] / AXIS
    base = np.exp((2j * pi) * exponents[:, :, None] * j) / sqrt(AXIS)
    step = (1j * pi / BLOCK) * (j - BLOCK // 2)
    w = np.ones(BLOCK, dtype=np.complex128)
    terms = []
    for h in range(ORDER + 1):
        terms.append((base @ w).T.copy())
        w *= step / (h + 1)
    return tuple(reversed(terms))


def _merge(y, length, count):
    """Return the first count positive samples on a length-point grid.

    Column l is itself a grid signal at consecutive blocks. Its positive
    transform at k is used at all k + p*r for 0 <= p < 32.
    """
    r = length // BLOCK
    u = fft.ifft(y, axis=0, norm="forward", workers=1, overwrite_x=True)
    x = 2. * np.arange(r) / r - 1.
    width = (count + r - 1) // r
    # Evaluate in strips so no matrix of shape (length, AXIS) is needed.
    out = np.empty((width, r), dtype=np.complex128)
    weights = _kernels()
    for first in range(0, r, 256):
        s = slice(first, first + 256)
        block = u[s]
        v = block @ weights[0][:, :width]
        for a in weights[1:]:
            v *= x[s, None]
            v += block @ a[:, :width]
        v *= np.exp((1j * pi / 2) * x[s, None])
        out[:, s] = v.T
    return out.ravel()[:count]


class Leaves:
    """All retained data from a single coefficient scan, in original order."""

    def __init__(self, a, *, audit=False, ordinary=False, native=False, quick=False,
                 wide=False, compiled=False, selective=True):
        from .local import precision_lock
        from flint import ctx

        self.size = len(a)
        self.real = a.dtype.kind == "f"
        self.passes = self.nonzero = self.shortened = self.encoded = 0
        self.compiled = bool(compiled)
        self.exceptions = self.exact_sites = 0
        if self.compiled:
            self.width = BLOCK
            self._tensor(a, audit, selective)
            return
        if native:
            self.width = arc_leaf.B
            self._native(a, audit, quick, wide)
            return
        self.width = BLOCK
        rows = (self.size + BLOCK - 1) // BLOCK
        y = np.empty((rows, AXIS), np.complex128)
        with precision_lock, ctx.workprec(224):
            for t in range(rows):
                row = a[t * BLOCK:(t + 1) * BLOCK]
                # Accurate endpoint strips and all-zero leaves need no decoder.
                if ordinary or t in (0, rows - 1):
                    y[t] = fft.ifft(row, AXIS, norm="ortho", workers=1)
                elif not np.any(row):
                    y[t] = 0.
                else:
                    g, profile, short = nested_leaf.transform(row, audit=audit)
                    self.encoded += 1
                    self.shortened += short
                    self.passes += len(profile.passes)
                    self.nonzero += sum(p.nonzero for p in profile.passes)
                    try:
                        z = np.asarray(list(g.symbols()), dtype=np.float64)
                    except OverflowError as exc:
                        raise Retry("leaf outside finite proposal range") from exc
                    y[t] = np.ldexp(z, -g.fraction_bits).view(np.complex128).ravel()
        if not np.isfinite(y).all():
            raise Retry("nonfinite angular leaf")
        y.flags.writeable = False
        self.samples = y

    def _tensor(self, a, audit, selective):
        from . import arc_tensor

        rows = (self.size + BLOCK - 1) // BLOCK
        y = np.empty((rows, AXIS), np.complex128)
        for j in {0, rows-1}:
            y[j] = fft.ifft(a[j*BLOCK:(j+1)*BLOCK], AXIS, norm="ortho", workers=1)
        if rows > 2:
            interior = a[BLOCK:(rows-1)*BLOCK].reshape(-1, BLOCK)
            stats = {}
            y[1:-1], log = arc_tensor.encode(interior, audit=audit, selective=selective, stats=stats)
            self.exact_sites = stats["exact_sites"]
            self.encoded = int(np.any(interior != 0, axis=1).sum())
            self.exceptions = int(np.count_nonzero(log[:, 3]))
            self.shortened = self.encoded-self.exceptions
            self.passes = int(log[:, 1].sum())
            self.nonzero = int(log[:, 2].sum())
        y.flags.writeable = False
        self.samples = y

    def _native(self, a, audit, quick, wide):
        b = self.width
        rows = (len(a) + b - 1) // b
        y = np.empty((rows, b), np.complex128)
        # Reserve fixed end strips for the direct disk corrections.
        end = min(rows // 2, 512 // b + 1)
        for t, stop in ((0, end), (rows - end, rows)):
            if stop > t:
                data = np.zeros((stop - t) * b, a.dtype)
                values = a[t * b:stop * b]
                data[:len(values)] = values
                y[t:stop] = fft.ifft(data.reshape(-1, b), axis=1, norm="ortho", workers=1)
        if rows > 2 * end:
            trace = {} if quick or wide else None
            leaf, log = arc_leaf.encode(a[end * b:(rows - end) * b], audit=audit, fast=trace, wide=wide)
            y[end:rows - end] = leaf
            self.encoded = int(np.count_nonzero(log[:, 0]))
            self.passes = trace["measurements"] if trace is not None else self.encoded
            self.nonzero = int(log[:, 1].sum())
        y.flags.writeable = False
        self.samples = y

    def batches(self, sites, prefix, reverse):
        """Read a complete set of consecutive intervals in one native call."""
        if self.compiled:
            from . import arc_tensor
            # Cache the regridding of each full row, retaining the 60-point
            # source for deep disks and all requests without block alignment.
            if not hasattr(self, "_short_rows"):
                v = arc_tensor.project(self.samples, len(self.samples))
                v.flags.writeable = False
                self._short_rows = v
            y = self._short_rows
        elif self.width == arc_leaf.B:
            y = self.samples
        else:
            raise ValueError("batching requires native angular grids")
        return arc_leaf.batched(y, self.size, prefix, sites, self.real, reverse)

    def query(self, length, prefix, center, reverse=False):
        """Compute a centred positive grid of an oriented prefix on demand."""
        first = self.size - prefix if reverse else 0
        return self.interval(length, first, first+prefix, center, reverse)

    def interval(self, length, first, end, center, reverse=False):
        """Retain the interval [first,end), orient it, then move its origin."""
        b = self.width
        axis = self.samples.shape[1]
        if (length % b or not 0 <= first < end <= self.size or
                end-first > length // 2 + 1):
            raise ValueError("need a covered interval and a compatible number of sites")
        r = length // b
        start, stop = first // b, (end + b - 1) // b
        # Shift the selected blocks to the origin, then undo their offset
        # in the common phase. A boundary mask never needs coefficients.
        if stop - start > r:
            raise ValueError("too many occupied blocks")
        y = np.zeros((r, axis), dtype=np.complex128)
        y[:stop - start] = self.samples[start:stop]
        for t in {start, stop - 1}:
            left = max(0, first - t * b)
            right = min(b, end - t * b)
            if left or right < b:
                y[t - start] = _mask(left, right, axis) @ self.samples[t]
        if self.compiled:
            from . import arc_tensor
            y = arc_tensor.project(y[:stop-start], r)
        if b == arc_leaf.B or self.compiled:
            offset = end - 1 - start * b if reverse else start * b - first
            return arc_leaf.merge(y, self.real, reverse, offset - center)
        count = length // 2 + 1 if self.real else length
        raw = _merge(y, length, count)
        offset = start * b - first
        if reverse:
            if self.real:
                raw = raw.conj()
            else:
                raw = np.roll(raw[::-1], 1)
            offset = end - first - 1 - offset
        if (offset - center) % length:
            raw *= _phase(length, offset - center, count)
        return raw
