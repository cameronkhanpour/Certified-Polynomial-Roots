"""Variable-width Fourier records and scale-separated perturbations.

Reference routines for the deterministic readout.
The actual bit stream is used, with finite pieces extracted by slicing.
The Python implementation uses offsets and bisect instead of tabulating
every word. It is a check on data layout and identities, not a timing model.
"""
from __future__ import annotations

from bisect import bisect_right
from dataclasses import dataclass
from operator import index

from flint import acb, acb_poly


@dataclass(frozen=True)
class Piece:
    start: int
    length: int
    bits: int
    payload: int

    def decode(self):
        """Decode the little-endian length, sign and magnitude fields."""
        x, left = self.payload, self.bits
        if x < 0 or left < 0 or self.length < 0 or x.bit_length() > left:
            raise ValueError("invalid bit interval")

        def component():
            nonlocal x, left
            if not x:
                raise ValueError("missing length terminator")
            b = (x & -x).bit_length() - 1
            width = 2 * b + 2
            if width > left:
                raise ValueError("truncated component")
            tail = (x >> (b + 1)) & ((1 << (b + 1)) - 1)
            mag = tail >> 1
            if mag.bit_length() != b or tail == 1:
                raise ValueError("noncanonical integer")
            x >>= width
            left -= width
            return -mag if tail & 1 else mag

        for _ in range(self.length):
            yield component(), component()
        if left:
            raise ValueError("trailing bits")


class Record:
    """A complete period of pairs of signed grid integers."""

    def __init__(self, row):
        base = [(index(a), index(b)) for a, b in row]
        if not base:
            raise ValueError("empty sample set")
        self.size = len(base)
        self.forward = self._pack(base)
        self.backward = self._pack([base[0], *reversed(base[1:])])

    @staticmethod
    def _pack(row):
        buf = bytearray()
        offsets = [0]
        energy = [0]
        total = word = used = 0
        for _ in range(2):
            for a, b in row:
                for x in (a, b):
                    mag = abs(x)
                    bsize = mag.bit_length()
                    value = (1 | ((x < 0) << 1) | (mag << 2)) << bsize
                    word |= value << used
                    used += 2 * bsize + 2
                    total += 2 * bsize + 2
                    while used >= 8:
                        buf.append(word & 255)
                        word >>= 8
                        used -= 8
                offsets.append(total)
                energy.append(energy[-1] + a * a + b * b)
        if used:
            buf.append(word)
        return bytes(buf), offsets, energy

    @property
    def bits(self):
        return self.forward[1][self.size]

    def stats(self, start, length, reverse=False):
        if not 0 <= length <= self.size:
            raise ValueError("run longer than a period")
        _, index_at, e = self.backward if reverse else self.forward
        i = start % self.size
        return index_at[i + length] - index_at[i], e[i + length] - e[i]

    def pieces(self, start, length, capacity, reverse=False):
        """Yield intact symbols in order through a cyclic seam."""
        if not 0 <= length <= self.size or capacity < 1:
            raise ValueError("invalid piece dimensions")
        buf, index_at, _ = self.backward if reverse else self.forward
        low = start % self.size
        high = low + length
        while low < high:
            begin = index_at[low]
            end = bisect_right(index_at, begin + capacity, lo=low, hi=high + 1) - 1
            if end == low:
                raise OverflowError("a single symbol exceeds the piece capacity")
            stop = index_at[end]
            raw = int.from_bytes(buf[begin // 8 : (stop + 7) // 8], "little")
            bits = stop - begin
            payload = (raw >> (begin % 8)) & ((1 << bits) - 1)
            yield Piece(start, end - low, bits, payload)
            start += end - low
            low = end


def _ceilsqrt2(n):
    """Smallest power of two greater than or equal to sqrt(n)."""
    return 1 << (((n - 1).bit_length() + 1) // 2)


def _pair(z, s, a=1, b=1):
    x, y, w = acb(a), acb(b), acb(z)
    d = 1
    while d < s:
        q = w * y
        x, y = x + q, x - q
        w *= w
        d *= 2
    return x, y


def _groups(z, n, first, a=1, b=1):
    """Ten groups, two entries per group, omitting the normalizer."""
    out = [acb(0) for _ in range(20)]
    w = acb(z)
    d = first
    x, y = acb(a), acb(b)
    while 8 * d <= n:
        j = 2 * (((d.bit_length() - 1) // 2) % 10)
        out[j] += w * x
        out[j + 1] += w * y
        for _ in range(2):
            t = y * w
            x, y = x + t, x - t
            w *= w
        d *= 4
    return out


def directions(z, n, split=1):
    """The 20 forward directions. split>1 uses two high basis inputs."""
    n, split = index(n), index(split)
    if n < 8 or split < 1 or split & (split - 1) or (split.bit_length() - 1) % 2 or split > n:
        raise ValueError("split must be a power of four within the degree")
    z = acb(z)
    U = _ceilsqrt2(n)
    if split == 1:
        return [v / U for v in _groups(z, n, 1)]
    low = _groups(z, min(n, 8 * split - 1), 1)
    x, y = _pair(z, split)
    w = z**split
    a = _groups(w, n, split, 1, 0)
    b = _groups(w, n, split, 0, 1)
    return [(u + x * v + y * t) / U for u, v, t in zip(low, a, b)]


def explicit_directions(n):
    """Build coefficient blocks independently for direct evaluation tests."""
    if n < 8:
        raise ValueError("degree too small")
    U = _ceilsqrt2(n)
    polys = [acb_poly() for _ in range(20)]
    d = 1
    x = y = [1]
    while 8 * d <= n:
        j = 2 * (((d.bit_length() - 1) // 2) % 10)
        for i, row in enumerate((x, y)):
            polys[j + i] += acb_poly([0] * d + row) * (acb(1) / U)
        for _ in range(2):
            x, y = x + y, x + [-v for v in y]
        d *= 4
    return polys
