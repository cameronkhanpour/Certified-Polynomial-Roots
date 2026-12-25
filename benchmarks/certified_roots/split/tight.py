"""Optional whole-product certificates. Decline on any failed guard or missing library."""
import ctypes as ct
from functools import lru_cache
from operator import index
from pathlib import Path

import numpy as np

from dyadic_audit import Audit
from packed_check import Bounds
from recovery import LIBEXT
from select_roots import _inputs


@lru_cache(maxsize=1)
def _library():
    return _product("tight")


@lru_cache(maxsize=1)
def _interleave():
    return _product("interleave")


def _product(kernel):
    path = Path(__file__).resolve().parents[3] / "build" / (f"certified_roots_{kernel}." + LIBEXT)
    try:
        f = getattr(ct.CDLL(str(path)), f"certified_roots_{kernel}_product")
    except (OSError, AttributeError):
        return None
    f.argtypes = (
        ct.c_int,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_double,
        ct.c_int,
        *((ct.c_int,) if kernel == "interleave" else ()),
        ct.POINTER(Bounds),
        ct.POINTER(ct.c_int),
    )
    f.restype = ct.c_int
    return f


def audit(a, roots, tolerance, workers=1, info=None):
    """Sufficient bounds for the supplied binary64 points, without projection."""
    return _audit(a, roots, tolerance, workers, info, _library(), "tight-arcs")


def interleaved(a, roots, tolerance, workers=1, info=None, *, reflect=None):
    """Check the exact list with optional sharing at internal lattice nodes.

    reflect is a performance hint only. Every reused multiset must match
    by exact conjugation. With None, try sharing on real rows only.
    """
    return _audit(a, roots, tolerance, workers, info, _interleave(), "interleaved", reflect)


def _audit(a, roots, tolerance, workers, info, f, label, reflect=False):
    c, tol = _inputs(a, tolerance)
    n = len(c) - 1
    workers = index(workers)
    if not 1 <= workers <= 64:
        raise ValueError("expected 1 to 64 CPU workers")
    if (
        f is None
        or not 4096 <= n <= 2**20
        or not c[0]
        or type(roots) is not np.ndarray
        or roots.shape != (n,)
        or roots.dtype != np.complex128
        or not np.isfinite(roots).all()
    ):
        return None
    v = np.ascontiguousarray(c, dtype=np.complex128)
    z = np.ascontiguousarray(roots)
    b, summary = Bounds(), (ct.c_int * 3)(1, 0, 0)
    if reflect is None:
        reflect = c.dtype.kind == "f"
    extra = (bool(reflect),) if label == "interleaved" else ()
    ok = f(n, v.ctypes.data, z.ctypes.data, tol, workers, *extra, ct.byref(b), summary)
    if ok != 1 or not (0 <= b.normwise <= tol and 0 <= b.envelope <= tol):
        return None
    if info is not None:
        info["verification_workers"] = summary[0]
        if label == "interleaved":
            info["mirror_groups"], info["matched_groups"] = summary[1:]
    return Audit(True, b.normwise, b.envelope, 0, 0, 1, label)
