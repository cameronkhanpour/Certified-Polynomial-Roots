"""Proposal for a few clusters in an otherwise dense polynomial.

Use solve(a, mode="cepstrum") for a forced attempt. Neither a small
least-squares residual nor a plausible multiplicity authorizes a return.
A separate product certificate always uses the original coefficient row
(up to a checked, reversible power-of-two scaling).
"""
from __future__ import annotations

import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
from math import isfinite
from operator import index
from pathlib import Path
from time import perf_counter_ns

from flint import acb, acb_poly, ctx
import numpy as np

from five_stage import FiveStageResult
from recovery import LIBEXT
from . import tiles
from .local import Retry, precision_lock

_MAX_DEGREE = 1 << 20
_MAX_FACTOR = 64
_JETS = 12
_BINS = 16384


@dataclass(frozen=True)
class Report:
    method: str
    groups: tuple[tuple[complex, int], ...]
    damping: float
    fit_error: float
    attempts: int
    proposal_stats: tuple[int, ...]
    product: object
    qr_bytes: int

    @property
    def removed(self):
        return sum(k for _, k in self.groups)


@lru_cache(maxsize=1)
def _native():
    path = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_quotient." + LIBEXT)
    ptr, size, scalar = ct.c_void_p, ct.c_int, ct.c_double
    try:
        lib = ct.CDLL(str(path))
        lib.certified_roots_qr_bytes.argtypes = (size, size)
        lib.certified_roots_qr_bytes.restype = ct.c_size_t
        lib.certified_roots_quotient.argtypes = (ptr, ptr, ptr, size, size, scalar, ptr)
        lib.certified_roots_jet_basis.argtypes = (scalar, size, size, ptr)
        lib.certified_roots_jets.argtypes = (ptr, size, size, scalar, scalar, size, ptr)
        lib.certified_roots_jet_centers.argtypes = (ptr, size, size, size, ptr, ptr, ptr)
    except (OSError, AttributeError):
        return None
    return lib


def _kernel():
    lib = _native()
    if lib is None:
        raise Retry("build the optional banded least-squares library with --cepstrum")
    return lib


def _scores(c, bins=_BINS):
    """Forty-eight moments of the log magnitude on a fixed Fourier grid."""
    end = len(c) // bins * bins
    folded = np.zeros(bins, dtype=complex)
    if end:
        folded[:] = c[:end].reshape(-1, bins).sum(axis=0)
    folded[: len(c) - end] += c[end:]
    amp = abs(np.fft.fft(folded)) / np.linalg.norm(c)
    # The first FFT uses e^(-i theta). The second therefore returns
    # moments of the roots themselves for points in the open unit disk.
    b = -2 * np.fft.fft(np.log(np.maximum(amp, 5e-15)))[1:49] / bins
    return amp, b


def _spectrum(b):
    """Matrix pencil for the dominant poles, then a joint continuous fit."""
    hankel = np.lib.stride_tricks.sliding_window_view(b[:16] * np.arange(1, 17), 9)
    left, s, _ = np.linalg.svd(hankel, full_matrices=False)
    rank = min(6, int(np.sum(s > max(0.85, 0.023 * s[0]))))
    if not rank:
        return ()
    cols = left[:, :rank]
    z = np.linalg.eigvals(np.linalg.lstsq(cols[:-1], cols[1:], rcond=None)[0])
    z = z.astype(np.complex128, copy=False)
    z /= np.maximum(1.0, abs(z))
    j = np.arange(1, len(b) + 1)[:, None]
    basis = z[None, :] ** j / j

    def fit(A, y):
        return np.linalg.lstsq(np.vstack([A.real, A.imag]), np.r_[y.real, y.imag], rcond=1e-6)[0]

    weight = fit(basis, b)
    for _ in range(7):
        derivative = weight[None, :] * z[None, :] ** (j - 1)
        delta = fit(np.column_stack([basis, derivative, 1j * derivative]), b - basis @ weight)
        step = delta[rank : 2 * rank] + 1j * delta[2 * rank :]
        shrink = max(1.0, float(max(abs(step))) / 0.1, float(max(abs(delta[:rank]))) / 2)
        weight += delta[:rank] / shrink
        z += step / shrink
        z /= np.maximum(1.0, abs(z))
        basis = z[None, :] ** j / j
    return tuple(
        (complex(a), float(w)) for a, w in zip(z, weight) if 0.35 <= abs(a) <= 1.001 and isfinite(w)
    )


def _centers(v, seeds):
    """Return the best attempted center, contrast and absolute residual."""
    if not seeds:
        return ()
    if v.dtype != np.dtype(complex) or abs(v.strides[0]) != v.itemsize or not v.flags.aligned:
        raise ValueError("expected a contiguous complex vector or its reversal")
    z = np.array([a for a, _ in seeds], dtype=complex)
    orders = np.array([k for _, k in seeds], dtype=np.intc)
    result = np.empty((len(z), 4))
    rc = _kernel().certified_roots_jet_centers(
        v.ctypes.data,
        len(v),
        v.strides[0] // v.itemsize,
        len(z),
        z.ctypes.data,
        orders.ctypes.data,
        result.ctypes.data,
    )
    if rc:
        raise Retry("unsupported trial centers")
    return tuple((complex(x, y), float(r), float(e)) for x, y, r, e in result)


def _angle(amp, z):
    """Center of a low-amplitude arc close to the predicted direction."""
    p = round(np.angle(z) * (len(amp) / (2 * np.pi)))
    j = np.arange(p - 90, p + 91)
    values = amp[-j % len(amp)]
    near = values < 3e-14
    arg = float(np.mean(j[near])) if near.sum() > 1 else j[values.argmin()]
    return complex(np.exp((2j * np.pi / len(amp)) * arg))


def _reflected(z, k, real):
    if not real:
        return ((z, k),)
    if abs(z.imag) < 0.0001:
        return ((complex(z.real), k),)
    return ((z, k), (z.conjugate(), k))


def _initial(c, v, amp, poles, *, extend=False):
    real = c.dtype.kind == "f"
    groups = []
    for u, size in poles:
        k = round(size)
        if not 2 <= k <= 15 or (real and u.imag < -0.01):
            continue
        if abs(u) >= (0.996 if extend else 0.978):
            z = _angle(amp, u)
        else:
            forward = _centers(v, [(u, k)])[0]
            reverse = _centers(v[::-1], [(u.conjugate(), k)])[0]
            if extend and abs(u) >= .978 and min(forward[1], reverse[1]) > .02:
                z = _angle(amp, u)
            else:
                z = forward[0] if forward[1] <= reverse[1] else 1 / reverse[0]
        if real and u.imag <= 0.01:
            z = complex(z.real)
        groups.extend(_reflected(z, k, real))
    return tuple(groups)


@lru_cache(maxsize=1)
def _rings():
    """Real coefficients for the values of twelve recentered derivatives."""
    result = []
    for radius in (0.60, 0.70, 0.78, 0.84, 0.883, 0.915, 0.94, 0.957, 0.971, 0.981, 0.989):
        bins = 1 << int(32 / (1 - radius)).bit_length()
        rows = min(4096 // bins, 1 + int(146 / (bins * (1 - radius))))
        weights = np.empty((_JETS + 1, rows, bins))
        if _kernel().certified_roots_jet_basis(radius, rows * bins, _JETS, weights.ctypes.data):
            raise Retry("jet table unavailable")
        weights.flags.writeable = False
        result.append((radius, weights))
    return tuple(result)


def _grid(v, real):
    """Look for a sharp jump between the first k jets and the k-th jet."""
    if len(v) < 4096:
        raise Retry("the ring detector requires 4096 samples")
    short = np.require(v[:4096].real if real else v[:4096], requirements=("C", "A"))
    seeds = []
    for r, weights in _rings():
        _, rows, bins = weights.shape
        folded = (weights * short[: rows * bins].reshape(rows, bins)).sum(axis=1)
        y = abs(np.fft.ifft(folded, axis=1)) ** 2
        score = np.cumsum(y[:-1], axis=0)[1:] / np.maximum(y[2:], 1e-64)
        peaks = (
            (score < 0.5)
            & (score < np.roll(score, 1, axis=1))
            & (score <= np.roll(score, -1, axis=1))
        )
        if real:
            peaks[:, bins // 2 + 1 :] = False
        for j, i in zip(*np.nonzero(peaks)):
            seeds.append((score[j, i], r * np.exp(2j * np.pi * i / bins), int(j + 2)))
    seeds.sort(key=lambda t: t[0])
    seeds = [(z, k) for _, z, k in seeds[:32]]
    norm = np.linalg.norm(v)
    pool = []
    for (_, k), (z, ratio, err) in zip(seeds, _centers(v, seeds)):
        if ratio <= 0.04 and err < 5e-14 * norm:
            pool.append((z, k, ratio))
    # A good center for k derivatives can expose a higher order. Evaluate
    # those possible orders together instead of forming a new angle grid.
    pool.sort(key=lambda a: (-a[1], a[2]))
    unique = []
    for z, k, ratio in pool:
        if not any(abs(z - u) < 0.3 * (1 - abs(z)) for u, _, _ in unique):
            unique.append((z, k, ratio))
            if len(unique) == 12:
                break
    orders = [(z, k) for z, low, _ in unique for k in range(low + 1, min(low + 3, _JETS) + 1)]
    finer = iter(_centers(v, orders))
    refined = []
    for z, low, ratio in unique:
        t, d = z, low
        for k in range(low + 1, min(low + 3, _JETS) + 1):
            u, f, err = next(finer)
            if k == d + 1 and f <= 0.06 and err <= 8e-14 * norm and abs(u - t) < 0.2 * (1 - abs(t)):
                t, d, ratio = u, k, f
        refined.append((t, d, ratio))
    refined.sort(key=lambda a: (-a[1], a[2]))
    return refined


def _localized(c, v):
    real = c.dtype.kind == "f"
    groups = []
    for reverse, row in enumerate((v, v[::-1])):
        for z, k, score in _grid(row, real):
            if reverse:
                z = 1 / z
            if any(abs(t - z) < 0.35 * abs(abs(z) - 1) for t, _ in groups):
                continue
            groups.extend(_reflected(z, k, real))
    return tuple(groups)


def _factor(groups, real):
    """Compute the short monic polynomial from the actual dyadic centers."""
    roots = tuple(z for z, k in groups for _ in range(k))
    if not 1 <= len(roots) <= _MAX_FACTOR or not all(0.25 < abs(z) < 4 for z in roots):
        raise Retry("factor outside the supported degree or range")
    with precision_lock, ctx.workprec(192):
        h = acb_poly.from_roots([acb(z) for z in roots])
        a = np.array([complex(t) for t in h.coeffs()], dtype=complex)
    if real:
        a = a.real.copy()
    return roots, a


def _fit(c, factor, weight, damping):
    """Fit the unknown interior components, enforcing both endpoint values."""
    n, d = len(c) - 1, len(factor) - 1
    if not (
        1 <= d <= _MAX_FACTOR
        and d + 2 <= n <= _MAX_DEGREE
        and factor[-1] == 1
        and factor[0]
        and weight.shape == c.shape
    ):
        raise ValueError("invalid shape or factor")
    height = float(np.max(abs(factor)))
    h = np.require(factor / height, dtype=complex, requirements=("C", "A"))
    p = np.require(c / height, dtype=complex, requirements=("C", "A"))
    weight = np.require(weight, dtype=float, requirements=("C", "A"))
    q = np.empty(n - d + 1, dtype=complex)
    q[0] = c[0] / factor[0]
    q[-1] = c[-1]
    p[: d + 1] -= q[0] * h
    p[-d - 1 :] -= q[-1] * h
    rc = _kernel().certified_roots_quotient(
        p[1:].ctypes.data,
        h.ctypes.data,
        q[1:].ctypes.data,
        n - 2,
        d,
        damping,
        weight[1:].ctypes.data,
    )
    if rc == -2:
        raise MemoryError("banded QR allocation")
    if rc or not np.isfinite(q).all():
        raise Retry("regularized fit failed")
    return q.real.copy() if c.dtype.kind == "f" else q


def _weights(c):
    magnitude = abs(c)
    # A lower bound on the log envelope, up to floating-point roundoff.
    # Used only to choose the least-squares weights.
    floor = np.minimum(
        np.maximum.accumulate(magnitude), np.maximum.accumulate(magnitude[::-1])[::-1]
    )
    return np.minimum(1e12, float(np.max(floor)) / floor)


def _proposals(c, v, short=False):
    amp, b = _scores(c, 8192 if short else _BINS)
    try:
        poles = _spectrum(b)
    except np.linalg.LinAlgError:
        poles = ()
    if poles:
        yield "moments", _initial(c, v, amp, poles)
    if not short:
        yield "local", _localized(c, v)


def _recover(c, tol, workers, checks, info, short):
    if not 4096 <= len(c) - 1 <= _MAX_DEGREE or not c[0]:
        raise Retry("expected degree 4096 through 2^20 with nonzero endpoints")
    start = perf_counter_ns()
    from .enclose import _normalized

    v = _normalized(c)
    row = v.real.copy() if c.dtype.kind == "f" else v
    weights = None
    scale = None
    attempts = 0
    tried = set()
    limit = 32 if short else _MAX_FACTOR
    for method, groups in _proposals(row, v, short):
        degree = sum(k for _, k in groups)
        if not 2 <= degree <= min(limit, len(row) - 1 - 1024) or groups in tried:
            continue
        tried.add(groups)
        try:
            roots, h = _factor(groups, row.dtype.kind == "f")
        except Retry:
            continue
        if weights is None:
            weights = _weights(row)
            scale = np.linalg.norm(row)
        for damping in (5e-15,) if short else (5e-15, 1e-13, 2e-16):
            attempts += 1
            try:
                q = _fit(row, h, weights, damping)
            except Retry:
                continue
            err = float(np.linalg.norm(np.convolve(q, h) - row) / scale)
            if not err <= tol:
                break
            try:
                z, stats, _, _, _ = tiles._proposal(q, workers, False, sweep=True, compact=True)
            except Retry:
                continue
            result = np.concatenate((z, np.array(roots, dtype=complex)))
            middle = perf_counter_ns()
            audit = tiles._check(row, result, tol, checks, info, 1)
            if (
                audit is None
                or not audit.verified
                or not (0 <= audit.normwise <= tol and 0 <= audit.envelope <= tol)
            ):
                continue
            if info is not None:
                info.update(
                    used="cepstrum",
                    workers=stats[-1],
                    proposal_ms=(middle - start) * 1e-6,
                    certificate_ms=(perf_counter_ns() - middle) * 1e-6,
                    factor_degree=degree,
                    fit_attempts=attempts,
                )
            return FiveStageResult(
                result,
                audit.normwise,
                audit.envelope,
                "certified_roots",
                "cepstrum-" + str(audit.order),
                Report(
                    method,
                    groups,
                    damping,
                    err,
                    attempts,
                    stats,
                    audit,
                    _kernel().certified_roots_qr_bytes(len(c) - 3, degree),
                ),
            )
    raise Retry("no certified cluster fit")


def attempt(c, tol, workers=1, checks=1, info=None, *, short=False):
    """c and tol have passed select_roots._inputs. Refuse on any failure."""
    workers, checks = index(workers), index(checks)
    if not 1 <= workers <= 64 or not 1 <= checks <= 64:
        raise ValueError("expected 1 through 64 CPU workers")
    with np.errstate(all="ignore"):
        return _recover(c, tol, workers, checks, info, short)
