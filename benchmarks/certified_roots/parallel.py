"""Optional host teams for point generation and whole-product certification."""
import ctypes as ct
from functools import lru_cache
import operator
import os
from pathlib import Path
import shutil

import numpy as np

from five_stage import FiveStageResult
from recovery import LIBEXT
from select_roots import _inputs
from packed_check import Bounds


@lru_cache(maxsize=1)
def _library():
    path = Path("build", "certified_roots." + LIBEXT).resolve()
    if os.name == "nt" and (gcc := shutil.which("gcc")):
        # Python 3.8+ restricts dependency search. Scope libgomp lookup
        # to loading this library, without changing the global PATH.
        with os.add_dll_directory(str(Path(gcc).parent)):
            dll = ct.CDLL(str(path))
    else:
        dll = ct.CDLL(str(path))
    return dll


@lru_cache(maxsize=1)
def _worker():
    dll = _library()
    f = dll.certified_roots_propose
    f.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_int, ct.c_void_p, ct.POINTER(ct.c_int)]
    f.restype = ct.c_int
    accept = dll.certified_roots_accept
    accept.argtypes = [
        ct.c_int,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_double,
        ct.c_int,
        ct.POINTER(Bounds),
    ]
    accept.restype = ct.c_int
    return f, accept


@lru_cache(maxsize=1)
def _product():
    fn = _library().certified_roots_product
    fn.argtypes = [
        ct.c_int,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_double,
        ct.c_int,
        ct.c_int,
        ct.c_int,
        ct.POINTER(Bounds),
        ct.POINTER(ct.c_int),
    ]
    fn.restype = ct.c_int
    return fn


def _threads(workers):
    count = operator.index(workers)
    if not 1 <= count <= 64:
        raise ValueError("expected 1 to 64 CPU workers")
    return count


def _certify(v, z, tol, real, project, workers, info):
    """Only a solver proposal may be projected onto conjugate pairs."""
    check, actual = Bounds(), ct.c_int(1)
    args = len(z), v.ctypes.data, z.ctypes.data, tol, real
    if workers == 1 and project:
        ok = _worker()[1](*args, ct.byref(check))
    else:
        try:
            fn = _product()
        except (AttributeError, OSError):
            # Installations with the earlier proposal-only library.
            if not project:
                return None
            ok = _worker()[1](*args, ct.byref(check))
        else:
            ok = fn(*args, project, workers, ct.byref(check), ct.byref(actual))
    if not ok or not (0 <= check.normwise <= tol and 0 <= check.envelope <= tol):
        return None
    if info is not None:
        info["verification_workers"] = actual.value
    return check


def audit(a, roots, tolerance, workers, info):
    from dyadic_audit import Audit

    workers = _threads(workers)
    c, tol = _inputs(a, tolerance)
    n = len(c) - 1
    if (
        not 4096 <= n <= 2**20
        or c[0] == 0
        or type(roots) is not np.ndarray
        or roots.shape != (n,)
        or roots.dtype not in (np.float16, np.float32, np.float64, np.complex64, np.complex128)
    ):
        return None
    z = np.ascontiguousarray(roots, dtype=np.complex128)
    if not np.isfinite(z).all():
        return None
    v = np.ascontiguousarray(c, dtype=np.complex128)
    check = _certify(v, z, tol, c.dtype.kind == "f", False, workers, info)
    if check is None:
        return None
    order = {-21: "reflected", -23: "lattice"}.get(check.first_bits, "native-arcs")
    return Audit(True, check.normwise, check.envelope, 0, 0, 1, order)


def attempt(a, tolerance, backend, workers, device, real, uniform, info, verification_workers):
    def miss(reason):
        if info is not None:
            info["reason"] = reason
        return None

    workers = min(6, os.cpu_count() or 1) if workers is None else operator.index(workers)
    device = operator.index(device)
    if not 1 <= workers <= 64 or device < 0 or (backend != "gpu" and device):
        raise ValueError("expected 1 to 64 workers and a valid GPU index")
    verify_count = workers if verification_workers is None else _threads(verification_workers)
    if real or uniform:
        return miss("extended contract")
    c, tol = _inputs(a, tolerance)
    n = len(c) - 1
    if not 4096 <= n <= 2**20 or tol <= max(3e-14, 1.5e-17 * n) or c[0] == 0:
        return miss("outside sweep range")
    try:
        worker, _ = _worker()
    except (AttributeError, OSError) as exc:
        return miss(f"optional library unavailable ({exc})")
    gpu = None
    if backend == "gpu":
        try:
            from .device import grid

            gpu = grid(device)
        except (ImportError, OSError, RuntimeError) as exc:
            miss(f"OpenCL unavailable ({exc})")
    v = np.ascontiguousarray(c, dtype=np.complex128)
    z = np.empty(n, dtype=np.complex128)
    grids = ct.c_int()
    if info is not None:
        info["workers"] = workers
    ok = worker(
        n, v.ctypes.data, z.ctypes.data, workers, gpu.callback if gpu else None, ct.byref(grids)
    )
    if info is not None:
        info["grids"] = grids.value
        if gpu and not grids.value:
            info["reason"] = gpu.error or "no device grid"
    if not ok or not np.isfinite(z).all():
        return miss("inconclusive proposal")
    check = _certify(v, z, tol, c.dtype.kind == "f", True, verify_count, info)
    if check is None:
        return miss("inconclusive product check")
    used = "gpu" if grids.value else "cpu"
    if info is not None:
        info["used"] = used
    return FiveStageResult(
        z,
        check.normwise,
        check.envelope,
        "certified_roots",
        used + "-" + {-21: "reflected", -23: "lattice"}.get(check.first_bits, check.label),
        check,
    )
