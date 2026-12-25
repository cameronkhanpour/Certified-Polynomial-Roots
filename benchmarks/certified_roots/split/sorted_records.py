"""Sorted native-endian two-limb coordinates with indexed range decoding.

Sorting changes the order of the points. The return value represents a
multiset, including any exact zeros and repeated or conjugate roots.
This is an in-memory record layout, not a file format for external data.
"""
from __future__ import annotations

from collections.abc import Sequence
import ctypes as ct
from functools import lru_cache
from hashlib import sha256
from operator import index
from pathlib import Path

from flint import acb
import numpy as np

from recovery import LIBEXT
from . import enclose
from .local import Retry

_LIBRARY = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_sorted_records." + LIBEXT)
_BLOCK = 128


@lru_cache(maxsize=1)
def _library():
    try:
        dll = ct.CDLL(str(_LIBRARY))
        write = dll.certified_roots_sorted_write
        read = dll.certified_roots_sorted_read
    except (OSError, AttributeError) as exc:
        raise Retry("build the compact and sorted record libraries with --compact") from exc
    ptr, integer = ct.c_void_p, ct.c_int
    write.argtypes = (ptr, integer, integer, ptr, ptr, ptr, ptr)
    write.restype = integer
    read.argtypes = (ptr, integer, ptr, integer, integer, integer, ptr, ptr)
    read.restype = integer
    return write, read


class Sorted(Sequence):
    """Read-only ordered records, with at most 128 points to scan per lookup."""

    __slots__ = ("_n", "_data", "_restart", "_count", "_exceptions")

    def __init__(self, n, data, restart, count, exceptions):
        if (
            not 1 <= n <= 2**20
            or not (n + 1) // 2 <= count <= n
            or not 0 <= exceptions <= count
            or data.dtype != np.uint8
            or data.ndim != 1
            or not data.flags.c_contiguous
            or not 1 <= data.nbytes <= 34 * n
            or restart.shape != ((n + _BLOCK - 1) // _BLOCK, 2)
            or restart.dtype != np.uint32
            or not (restart.flags.c_contiguous and restart.flags.aligned)
        ):
            raise ValueError("invalid sorted point array")
        self._n, self._data, self._restart = n, data, restart
        self._count, self._exceptions = count, exceptions
        data.flags.writeable = restart.flags.writeable = False

    @property
    def buffers(self):
        return self._data.view(), self._restart.view()

    @property
    def nbytes(self):
        return self._data.nbytes + self._restart.nbytes

    @property
    def stored(self):
        return self._count

    @property
    def escapes(self):
        return self._exceptions

    def fingerprint(self):
        h = sha256()
        for value in (self._n, self._count, self._exceptions, self._data.nbytes):
            h.update(value.to_bytes(8, "little"))
        h.update(self._data)
        h.update(self._restart)
        return h.hexdigest()

    def __len__(self):
        return self._n

    def parts(self, start=0, stop=None):
        """Return high and low arrays of an exact contiguous subrange."""
        n = len(self)
        start, stop, _ = slice(start, stop).indices(n)
        points = max(stop - start, 0)
        hi = np.empty(points, dtype=np.complex128)
        lo = np.empty_like(hi)
        if points:
            data, at = self._data, self._restart
            if at.nbytes != 8 * ((n + _BLOCK - 1) // _BLOCK):
                raise ArithmeticError("invalid sorted restart table")
            rc = _library()[1](
                data.ctypes.data,
                data.nbytes,
                at.ctypes.data,
                n,
                start,
                stop,
                hi.ctypes.data,
                lo.ctypes.data,
            )
            if rc:
                raise ArithmeticError("cannot decode sorted coordinates")
        return hi, lo

    @staticmethod
    def _exact(x, y):
        return acb(enclose._sum(x.real, y.real), enclose._sum(x.imag, y.imag))

    def __getitem__(self, i):
        if isinstance(i, slice):
            start, stop, stride = i.indices(len(self))
            if stride == 1:
                hi, lo = self.parts(start, stop)
                return [self._exact(x, y) for x, y in zip(hi, lo)]
            return [self[j] for j in range(start, stop, stride)]
        i = index(i)
        if i < 0:
            i += self._n
        if not 0 <= i < self._n:
            raise IndexError("point index out of range")
        h, l = self.parts(i, i + 1)
        return self._exact(h[0], l[0])

    def __iter__(self):
        for i in range(0, self._n, 8192):
            h, l = self.parts(i, i + 8192)
            for x, y in zip(h, l):
                yield self._exact(x, y)


def encode(roots, *, pairs=False):
    """Sort and pack Refined coordinates. Charge 2^-68 relative error to use them."""
    if not isinstance(roots, enclose.Refined):
        raise TypeError("expected two-limb points")
    a = roots.limbs
    n = len(a)
    if not 1 <= n <= 2**20 or a.dtype != np.float64 or a.shape != (n, 4):
        raise ValueError("expected an n by 4 array of double precision limbs")
    a = np.require(a, requirements=("C", "A"))
    data = np.empty(34 * n, np.uint8)
    at = np.empty(((n + _BLOCK - 1) // _BLOCK, 2), np.uint32)
    ct_count, ct_raw = ct.c_int(), ct.c_int()
    size = _library()[0](
        a.ctypes.data,
        n,
        bool(pairs),
        data.ctypes.data,
        at.ctypes.data,
        ct.byref(ct_count),
        ct.byref(ct_raw),
    )
    if size == -3:
        raise MemoryError("cannot allocate the two radix buffers")
    if size == -2:
        raise ValueError("expected finite coordinates")
    if not 0 < size <= len(data):
        raise Retry("sorted encoding unavailable")
    data.resize((size,), refcheck=False)
    return Sorted(n, data, at, ct_count.value, ct_raw.value)
