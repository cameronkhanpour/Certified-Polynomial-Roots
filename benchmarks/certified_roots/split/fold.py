"""Deterministic rounding of all angular samples with a shared potential.

The floating implementation is a proposal. For a guarantee on its output,
call checked() which encloses the inverse of the actual grid integers.

"""
from __future__ import annotations
import ctypes as ct
from functools import lru_cache
from math import asinh, frexp, hypot, inf, log, pi, sinh, sqrt
from operator import index
from pathlib import Path

import numpy as np

from recovery import LIBEXT
from .balance import Angular, _row, audit, separate
from .local import Retry


def _reference(x, w, roots, y, stride, beta2):
    """Radix-two recursion, with x overwritten by the realized discrepancy."""
    n = len(x)
    if n == 1:
        z = x[0]
        if not abs(z) < 2**52:
            raise Retry("grid integer range")
        y[0] = complex(round(z.real), round(z.imag))
        x[0] = y[0] - z
        return
    h = n // 2
    tau = roots[::stride][:h]
    m = 2**-0.5
    low, high = x[:h], x[h:]
    a = (low + high) * m
    high[:] = (low - high) * tau.conjugate() * m
    low[:] = a
    mass = w[:h] + w[h:]
    alpha2 = beta2 * 0.5
    _reference(low, mass, roots, y[::2], stride * 2, alpha2)
    delta = np.empty(h, dtype=complex)
    for i, u in enumerate(low):
        a, b = w[i], w[i + h]
        t = sqrt(alpha2) * abs(u)
        if not (t <= 400 and 0 < a + b < 2**480):
            raise Retry("potential outside floating-point range")
        s = sinh(t)
        mass[i] = hypot(a + b, 2 * sqrt(a * b) * s)
        delta[i] = u * (asinh((a - b) * s / mass[i]) / t) if t else 0
    high -= tau.conjugate() * delta
    _reference(high, mass, roots, y[1::2], stride * 2, alpha2)
    v = tau * high - delta
    high[:] = (low - v) * m
    low[:] = (low + v) * m


@lru_cache(maxsize=1)
def _native():
    path = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_fold." + LIBEXT)
    try:
        f = ct.CDLL(str(path)).certified_roots_fold
    except (OSError, AttributeError):
        return None
    f.argtypes = (
        ct.c_size_t,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_double,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_void_p,
    )
    f.restype = ct.c_int
    return f


def _phases(n):
    t = np.arange(max(1, n // 2), dtype=np.float64) * (-2 * pi / n)
    w = np.empty_like(t, dtype=complex)
    np.cos(t, out=w.real)
    np.sin(t, out=w.imag)
    if n >= 4:
        w[n // 4] = -1j
    return w


def bound(n, beta2=None):
    """Analytic bound in grid units in exact arithmetic."""
    n = index(n)
    if n < 1 or n & (n - 1):
        raise ValueError("expected a positive power-of-two length")
    b = 4 * log(2 * n) if beta2 is None else float(beta2)
    if not 0 < b < inf:
        raise ValueError("expected a positive finite squared parameter")
    return (log(2 * n) + b / 4) / sqrt(b)


def proposal(target, *, beta2=None, native=None):
    """Solve the unit grid problem at power-of-two length.

    Returns the Gaussian integers as complex128 and an estimated inverse
    residual vector. The latter is produced during the recursion.
    """
    x = _row(target).copy(order="C")
    n = len(x)
    _ = bound(n, beta2)
    beta2 = 4 * log(2 * n) if beta2 is None else float(beta2)
    if beta2 >= 2**32:
        raise ValueError("squared parameter exceeds the supported range")
    if not (max(abs(x.real).max(), abs(x.imag).max()) < 2**52):
        raise Retry("grid outside the native search range")
    w = _phases(n)
    y = np.empty_like(x)
    f = _native() if native is not False else None
    if f is None:
        if native is True:
            raise Retry("build the optional quantizer with --fold")
        _reference(x, np.ones(n), w, y, 1, beta2)
    else:
        work = np.empty(n * 2, dtype=float)
        delta = np.empty_like(x)
        rc = f(
            n,
            x.ctypes.data,
            w.ctypes.data,
            beta2,
            y.ctypes.data,
            work.ctypes.data,
            delta.ctypes.data,
        )
        if rc:
            raise Retry("grid or potential outside the native search range")
    if not np.isfinite(x).all():
        raise Retry("nonfinite proposal")
    return y, x


def propose(x, bits=0, *, precision=160, beta2=None, native=None):
    """Use separate integer parts when the grid has a large dynamic range."""
    x = _row(x)
    n = len(x)
    bits, precision = index(bits), index(precision)
    if not -4096 <= bits <= 4096 or precision < 32:
        raise ValueError("unsupported grid size or precision")
    peak = max(float(abs(x.real).max()), float(abs(x.imag).max()))
    size = frexp(peak)[1] + bits + (n.bit_length() + 1) // 2
    if 0 <= bits <= 50 and size <= 40:
        whole = None
        target = x * (1 << bits)
    else:
        whole, target = separate(x, bits, precision)
    y, err = proposal(target, beta2=beta2, native=native)
    a, b = y.real.astype(np.int64), y.imag.astype(np.int64)
    if whole is not None:
        a, b = whole[0] + a, whole[1] + b
    return Angular(a, b, bits, 0, float(abs(err).max()))


@lru_cache(maxsize=1)
def _inverse():
    path = Path(__file__).resolve().parents[3] / "build" / ("certified_roots_inverse." + LIBEXT)
    try:
        f = ct.CDLL(str(path)).certified_roots_inverse
    except (OSError, AttributeError):
        return None
    f.argtypes = (
        ct.c_uint,
        ct.c_void_p,
        ct.c_uint,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_void_p,
    )
    f.restype = ct.c_double
    return f


def fast_audit(x, data):
    """Independent binary64 bound, in grid units, or Retry outside its domain.

    Neither the estimated error nor any internal state of the search is used.
        """
    x = np.require(_row(x), requirements=("C", "A"))
    n = len(x)
    bits = index(data.fraction_bits)
    if n > 2**20 or n & (n - 1) or not 0 <= bits <= 50:
        raise Retry("length or scale outside the native certificate")
    arrays = []
    for symbols in (data.real, data.imag):
        array = np.require(symbols, requirements=("C", "A"))
        if array.shape != (n,):
            raise ValueError("mismatched grid and coefficient lengths")
        if array.dtype != np.dtype(np.int64):
            raise Retry("the native certificate requires int64 symbols")
        arrays.append(array)
    f = _inverse()
    if f is None:
        raise Retry("build the optional inverse certificate with --fold")
    work = np.empty_like(x)
    phases = np.empty_like(x)
    upper = f(
        n,
        x.ctypes.data,
        bits,
        arrays[0].ctypes.data,
        arrays[1].ctypes.data,
        work.ctypes.data,
        phases.ctypes.data,
    )
    if not 0 <= upper < inf:
        raise Retry("input or arithmetic outside the native certificate")
    return upper


def checked(x, bits=0, *, precision=160, limit=None, beta2=None, native=None, auditor="auto"):
    """Enclose the actual inverse, with the analytic target as the default ceiling.

    auto tries the strict binary64 certificate first and uses Arb if it is
    unavailable or inconclusive. native and arb each use only that auditor.
    """
    x = _row(x)
    limit = bound(len(x), beta2) if limit is None else float(limit)
    if not 0 < limit < inf:
        raise ValueError("expected a positive finite discrepancy budget")
    if auditor not in ("auto", "native", "arb"):
        raise ValueError("expected auto, native or arb for auditor")
    result = propose(x, bits, precision=precision, beta2=beta2, native=native)
    high = inf
    if auditor != "arb":
        try:
            high = fast_audit(x, result)
        except Retry:
            if auditor == "native":
                raise
    if high > limit and auditor != "native":
        high = audit(x, result, precision=precision)
    if not high <= limit:
        raise Retry("folded inverse discrepancy budget exceeded")
    return result, high
