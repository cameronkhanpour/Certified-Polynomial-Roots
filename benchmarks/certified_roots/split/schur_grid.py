"""Causal Schur rounding of arbitrary complex angular samples.

The exact rule has a length-independent bound on the entire unit circle.
The accelerated floating calculation only proposes Gaussian integers.
checked() verifies the actual inverse in the original coefficient units.
"""
from __future__ import annotations

import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
from math import frexp, inf, sqrt
from operator import index
from pathlib import Path

import numpy as np

from recovery import LIBEXT

from .balance import Angular, _row, audit, separate
from .fold import fast_audit
from .local import Retry


@dataclass
class State:
    # Prefix of the two displaced rows and the two bottom transfer entries.
    # The Laurent rows G, H, Q and D each have 2*m-1 coefficients.
    rows: np.ndarray
    cross: np.ndarray
    mass: np.ndarray


@dataclass
class Trace:
    symbols: np.ndarray
    reflected: np.ndarray
    series: np.ndarray
    gain: float
    peak_energy: float
    steered: int


def _initial(m):
    rows = np.zeros((4, m), dtype=complex)
    rows[1:3, 0] = 1
    cross = np.zeros(2 * m - 1, dtype=complex)
    mass = np.zeros_like(cross)
    mass[m - 1] = 1
    return State(rows, cross, mass)


def _length(n):
    return 1 << (n - 1).bit_length()


def widths(m):
    """The exact formula uses u[j] = (j+1/2)^(-3/8)."""
    m = index(m)
    if m < 1:
        raise ValueError("expected a positive grid length")
    u = (np.arange(m, dtype=float) + 0.5) ** (-3 / 8)
    if m < 64:
        w = np.convolve(u, u)[:m]
    else:
        size = _length(2 * m - 1)
        w = np.fft.irfft(np.fft.rfft(u, size) ** 2, size)[:m]
    width = np.ascontiguousarray(w[::-1] * sqrt(1.25 * np.sum(1.0 / w**2)))
    if not (np.isfinite(width).all() and width.min() > 0):
        raise Retry("invalid Schur multiplier")
    return width


def _pick(p, v, scale, energy):
    # Complete the square for the loss of gain minus energy/16.
    # Ties in the two Gaussian components are harmless.
    shifted = p - scale * v / (8 * energy)
    z = complex(round(shifted.real), round(shifted.imag))
    return z, int(z != complex(round(p.real), round(p.imag)))


def _filter(h):
    h = np.ascontiguousarray(_row(h))
    if h[0] != 1:
        raise ValueError("the causal filter must have constant coefficient one")
    return h


def direct(y, *, kernel=None):
    """Independent quadratic reference using explicit prefix coefficients."""
    y = _row(y)
    if kernel is not None:
        kernel = _filter(kernel)
    m = len(y)
    w = widths(m)
    out = np.empty_like(y)
    alpha = np.empty_like(y)
    series = np.empty_like(y)
    gain, peak, steered = 1.0, 1.0, 0
    a = np.zeros(m + 1, dtype=complex)
    q = np.zeros_like(a)
    q[0] = 1
    for k in range(m):
        pred = a[k] - np.dot(q[1 : k + 1], series[:k][::-1])
        cross = np.dot(a[: k + 1], q[: k + 1][::-1])
        energy = np.vdot(a[: k + 1], a[: k + 1]).real + np.vdot(q[: k + 1], q[: k + 1]).real
        peak = max(peak, energy)
        p = y[k] + w[k] * pred
        if kernel is not None:
            d = min(k, len(kernel) - 1)
            p += np.dot(kernel[1 : d + 1], (series[k - d : k] * w[k - d : k])[::-1])
        out[k], choice = _pick(p, cross, w[k] * gain, gain + energy / 16)
        steered += choice
        r = (out[k] - p) / (w[k] * gain)
        alpha[k] = r
        series[k] = pred + gain * r
        gain *= 1 - abs(r) ** 2
        if not (gain > 0.245 and 0 < energy < 12.1):
            raise Retry("Schur reference outside its range")
        ra = a[: k + 1][::-1].conjugate()
        a[: k + 1] += r * q[: k + 1][::-1].conjugate()
        q[: k + 1] += r * ra
    return Trace(out, alpha, series, float(gain), float(peak), steered)


def _leaf(state, y, w, trace, offset):
    """Single-step update, without series inversion."""
    g, h, q, d = state.rows[:, 0]
    gain = h.real
    v, energy = state.cross[0], state.mass[0].real
    p = y + w * g
    sym, count = _pick(p, v, w * gain, gain + energy / 16)
    a = (sym - p) / (w * gain)
    f = g + gain * a
    trace.symbols[offset] = sym
    trace.reflected[offset] = a
    trace.series[offset] = f
    trace.gain = gain * (1 - abs(a) ** 2)
    trace.peak_energy = max(trace.peak_energy, energy)
    trace.steered += count
    if not (trace.gain > 0.245 and 0 < energy < 12.1 and abs(q - 1) + abs(d) + abs(h.imag) < 0.01):
        raise Retry("Schur prediction outside its range")
    return np.array([[a], [1]], dtype=complex)


def _sharp_transform(pair, length):
    # Evaluate A,Q,z^k A*,z^k Q* on a common cyclic grid. The degree of
    # each reversed entry is k, including the initial zero.
    left = np.fft.fft(pair, length)
    stars = np.zeros_like(left)
    stars[:, 1 : pair.shape[1] + 1] = pair[:, ::-1].conjugate()
    return left, np.fft.fft(stars)


def _merge(pair, other):
    size = pair.shape[1] + other.shape[1]
    length = _length(size)
    (a, q), (ra, rq) = _sharp_transform(pair, length)
    b, v = np.fft.fft(other, length)
    return np.ascontiguousarray(np.fft.ifft([a * v + rq * b, q * v + ra * b])[:, :size])


def _left(state, l):
    m = state.rows.shape[1]
    s = slice(m - l, m + l - 1)
    return State(state.rows[:, :l], state.cross[s], state.mass[s])


def _cyclic(values, m, length):
    v = np.zeros(length, dtype=complex)
    v[:m] = values[m - 1 :]
    if m > 1:
        v[1 - m :] = values[: m - 1]
    return np.fft.fft(v)


def _right(state, pair, series):
    """Advance both rows and the energy recurrence by one whole left child."""
    m = state.rows.shape[1]
    l = len(series)
    r = m - l
    # Each ordinary product is shorter than 2*m. For the two Laurent
    # products only the central coefficients are used.
    length = _length(2 * m)
    (a, q), (ra, rq) = _sharp_transform(pair, length)
    g, h, v, d = np.fft.fft(state.rows, length)
    f = np.fft.fft(series, length)
    vp, dp = v * q + d * a, v * ra + d * rq
    rows = np.empty((4, r), dtype=complex)
    rows[:2] = np.fft.ifft([g * q + h * a - vp * f, g * ra + h * rq - dp * f])[:, l:m]
    rows[2:] = np.fft.ifft([vp, dp])[:, :r]
    c = _cyclic(state.cross, m, length)
    e = _cyclic(state.mass, m, length).real
    u = np.fft.ifft(c * q * q + e * a * q + c.conjugate() * a * a)
    # r<=l+1, so these exponents have nonnegative indices.
    cross = u[l - r + 1 : m].copy()
    k = np.fft.ifft(e * (abs(q) ** 2 + abs(a) ** 2) + 4 * (c * q * a.conjugate()).real)
    mass = np.concatenate((k[length + 1 - r :], k[:r]))
    return State(rows, cross, mass)


def _past(y, u, kernel):
    """Add a completed left half's contribution to the next inputs."""
    # Only the last d outputs and the first d future queries can interact.
    d = len(kernel) - 1
    size = min(len(y), d)
    if size == 0:
        return
    u = u[-d:]
    stop = len(u) + size
    taps = kernel[:stop]
    if stop < 128:
        y[:size] += np.convolve(u, taps)[len(u) : stop]
        return
    # Wrap lands strictly before len(u), the first required output.
    k = _length(stop)
    y[:size] += np.fft.ifft(np.fft.fft(u, k) * np.fft.fft(taps, k))[len(u) : stop]


def _visit(state, y, w, trace, j, base, native, kernel=None):
    m = len(y)
    if m == 1:
        return _leaf(state, y[0], w[0], trace, j)
    if native is not None and m <= base:
        return _block(state, y, w, trace, j, native, kernel)
    l = m // 2
    left = _visit(_left(state, l), y[:l], w[:l], trace, j, base, native, kernel)
    if kernel is not None:
        _past(y[l:], w[:l] * trace.series[j : j + l], kernel)
    next_state = _right(state, left, trace.series[j : j + l])
    right = _visit(next_state, y[l:], w[l:], trace, j + l, base, native, kernel)
    return _merge(left, right)


def round_grid(y, *, block=256, native=None, kernel=None):
    """Propose integers for arbitrary angular data in units of one mesh step."""
    y = np.ascontiguousarray(_row(y))
    m = len(y)
    block = index(block)
    if not 1 <= block <= 2048:
        raise ValueError("invalid block")
    if not abs(y).max() < 2**48:
        raise Retry("use the separate integer path for a wide row")
    if kernel is not None:
        kernel = _filter(kernel)
        y = y.copy()  # Later inputs receive earlier filtered emissions.
    f = _native(kernel is not None) if native is not False else None
    if native is True and f is None:
        raise Retry("build the optional Schur blocks with --schur")
    trace = Trace(np.empty_like(y), np.empty_like(y), np.empty_like(y), 1.0, 1.0, 0)
    _visit(_initial(m), y, widths(m), trace, 0, block, f, kernel)
    if not (np.isfinite(trace.symbols).all() and np.isfinite(trace.series).all()):
        raise Retry("nonfinite Schur symbols")
    return trace


@lru_cache(maxsize=2)
def _native(guard=False):
    path = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_schur_grid." + LIBEXT)
    try:
        lib = ct.CDLL(str(path))
        f = lib.certified_roots_schur_guard if guard else lib.certified_roots_schur_block
    except (OSError, AttributeError):
        return None
    extra = (ct.c_uint, ct.c_void_p) if guard else ()
    f.argtypes = (ct.c_uint,) + (ct.c_void_p,) * 8 + extra
    f.restype = ct.c_int
    return f


def _block(state, y, w, trace, j, f, kernel=None):
    m = len(y)
    work = np.empty((12, m), dtype=complex)
    work[:4] = state.rows
    work[4:6].reshape(-1)[:-1] = state.cross
    work[6:8].reshape(-1)[:-1] = state.mass
    pair = np.empty((2, m), dtype=complex)
    stats = np.empty(3, dtype=float)
    args = (y, w, work, pair, trace.symbols[j:], trace.reflected[j:], trace.series[j:], stats)
    extra = (min(len(kernel), m) - 1, kernel.ctypes.data) if kernel is not None else ()
    if f(m, *(a.ctypes.data for a in args), *extra):
        raise Retry("Schur block outside its floating-point range")
    trace.gain = float(stats[0])
    trace.peak_energy = max(trace.peak_energy, float(stats[1]))
    trace.steered += int(stats[2])
    return pair


def proposal(x, *, block=256, native=None):
    """Encode a coefficient row in units of one mesh step."""
    x = _row(x)
    y = np.fft.ifft(x, norm="ortho")
    # Separate large integer parts even on the ordinary path so the
    # predictor does not lose its small increments in an addition.
    whole = np.rint(y)
    t = round_grid(y - whole, block=block, native=native)
    t.symbols += whole
    if not abs(t.symbols).max() < 2**51:
        raise Retry("grid outside the binary64 integer range")
    return t


def propose(x, bits=0, *, precision=160, **kwargs):
    x = _row(x)
    bits, precision = index(bits), index(precision)
    if not -4096 <= bits <= 4096 or precision < 32:
        raise ValueError("invalid scale or precision")
    peak = max(float(abs(x.real).max()), float(abs(x.imag).max()))
    size = frexp(peak)[1] + bits + (len(x).bit_length() + 1) // 2
    if 0 <= bits <= 50 and size <= 40:
        whole = None
        target = x * (1 << bits)
    else:
        whole, target = separate(x, bits, precision)
    t = proposal(target, **kwargs)
    estimate = float(abs(np.fft.fft(t.symbols, norm="ortho") - target).max())
    a, b = t.symbols.real.astype(np.int64), t.symbols.imag.astype(np.int64)
    if whole is not None:
        a, b = whole[0] + a, whole[1] + b
    return Angular(a, b, bits, 0, estimate)


def checked(x, bits=0, *, precision=160, limit=4.0, auditor="auto", **kwargs):
    """Certify all inverse coefficients, including the large integer parts."""
    if not 0 < limit < inf or auditor not in ("auto", "native", "arb"):
        raise ValueError("invalid grid tolerance or auditor")
    data = propose(x, bits, precision=precision, **kwargs)
    upper = inf
    if auditor != "arb":
        try:
            upper = fast_audit(x, data)
        except Retry:
            if auditor == "native":
                raise
    if upper > limit and auditor != "native":
        upper = audit(x, data, precision=precision)
    if not upper <= limit:
        raise Retry("Schur inverse discrepancy budget exceeded")
    return data, upper
