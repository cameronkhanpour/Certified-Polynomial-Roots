from hashlib import sha256

import numpy as np
from flint import ctx
from .enclose import Refined


def _digest(r):
    if isinstance(r.roots, Refined):
        return "two-limb", sha256(r.roots.limbs).hexdigest()
    if type(r.roots) is np.ndarray and r.method != "local":
        h = sha256(r.roots)
        if r.exponents is None:
            return "binary64", h.hexdigest()
        h.update(r.exponents)
        return "scaled", h.hexdigest()
    with ctx.workprec(512):
        points = r.dyadic_roots()
        if not all(z.is_exact() and z.is_finite() for z in points):
            raise ArithmeticError("inexact or nonfinite points")
        parts = [x.man_exp() for z in points for x in (z.real, z.imag)]
    return "dyadic", sha256(str(parts).encode("ascii")).hexdigest()
