"""Independent global backward-error check with python-flint complex balls.

The polynomial is built from the returned binary64 roots, including all
multiplicities, with the input leading coefficient. Interleaving by angle
controls intermediate coefficient growth. The enclosure width, not this
ordering heuristic, determines whether to accept a measurement.
"""
import math

import numpy as np
from flint import acb, acb_poly, arb, ctx


def _interleave(roots):
    if len(roots) <= 1:
        return list(roots)
    return _interleave(roots[1::2]) + _interleave(roots[::2])


def _hull(a):
    # A floating-point hull is only a hint. Every chord connecting two
    # nonzero coefficients gives a lower bound on the true log envelope.
    hull = []
    y = np.full(len(a), -np.inf)
    for k, x in enumerate(a):
        if x == 0:
            continue
        value = complex(x)
        lo, hi = sorted((abs(value.real), abs(value.imag)))
        y[k] = math.log(hi) + 0.5*math.log1p((lo/hi)**2)
        while len(hull) >= 2:
            i, j = hull[-2:]
            if (y[j] - y[i]) * (k - j) > (y[k] - y[j]) * (j - i):
                break
            hull.pop()
        hull.append(k)
    return hull


def _envelope_bounds(poly, hull):
    for i, j in zip(hull, hull[1:]):
        left, right = abs(poly[i]), abs(poly[j])
        slope = (right / left).log() / (j - i)
        yield left
        for k in range(1, j - i):
            yield left * (k * slope).exp()
    yield abs(poly[hull[-1]])


def _upper(x, tight=False):
    # Converting the upper endpoint to double can round down.
    if x.is_zero():
        return 0.0
    if not x.is_finite():
        raise ArithmeticError("nonfinite upper bound")
    endpoint = x.upper()
    y = float(endpoint)
    if tight and math.isfinite(y) and arb(y) >= endpoint:
        return y
    return math.nextafter(y, math.inf)


def backward_errors(a, roots, max_bits=6144, *, exponents=None, ordering="angle", tight=False,
                    max_width=1.e-19, start_bits=192, low=None):
    """Return upper bounds (relative 2-norm, envelope, ball width, bits).

    Raise on invalid or incomplete root sets and on inconclusive enclosures.
    The separate width is max coefficient error-ball radius / envelope.
    For extended range, pass integer exponents to check roots[i]*2**exponents[i].
    With low=lo, check the exact sums roots[j]+lo[j] in complex balls.
    No addition of the binary64 arrays is performed before the ball audit.
    Inputs and unscaled mantissas are interpreted as binary64 components.
    "angle" interleaves by phase, "annuli" interleaves by scale then phase,
    and "moments" uses a box-balanced product tree. With tight=True
    keep a binary64 conversion when it already bounds the Arb endpoint.
    This avoids adding an unnecessary ulp in cross-checks of close bounds.
    Decrease max_width to distinguish two near-identical upper bounds.
    For large reconstructions set start_bits to skip a costly low-precision
    pass. The enclosure-width test and upper endpoints are unchanged.
    """
    a = np.asarray(a, dtype=np.complex128 if np.iscomplexobj(a) else np.float64)
    roots = np.asarray(roots, dtype=np.complex128)
    if (roots.ndim != 1 or a.ndim != 1 or len(roots) != len(a) - 1
            or not np.all(np.isfinite(roots))
            or not np.all(np.isfinite(a)) or a[-1] == 0):
        raise ValueError("Expected a finite polynomial and all its finite roots")
    if ordering not in ("angle", "annuli", "moments"):
        raise ValueError("unknown product ordering")
    if exponents is not None:
        exponents = np.asarray(exponents)
        if (exponents.shape != roots.shape or exponents.dtype.kind not in "iu"
                or np.any(exponents > 8192) or np.any(exponents < -8192)):
            raise ValueError("Expected one integer exponent in [-8192,8192] per root")
    if low is not None:
        if exponents is not None:
            raise ValueError("expected either exponents or low limbs")
        low = np.asarray(low, dtype=np.complex128)
        if low.shape != roots.shape or not np.all(np.isfinite(low)):
            raise ValueError("expected one finite low limb per root")
    lo = int(np.flatnonzero(a)[0])
    if lo:
        zeros = np.flatnonzero(roots == (0 if low is None else -low))
        if len(zeros) < lo:
            raise ValueError("Missing exact roots at the origin")
        a = a[lo:]
        roots = np.delete(roots, zeros[:lo])
        if low is not None:
            low = np.delete(low, zeros[:lo])
        if exponents is not None:
            exponents = np.delete(exponents, zeros[:lo])
    if not len(roots):
        return 0.0, 0.0, 0.0, 0
    hull = _hull(a)
    tree = None
    if ordering == "angle":
        order = _interleave(np.argsort(np.angle(roots), kind="stable"))
    elif ordering == "annuli":
        bands = np.frexp(np.maximum(abs(roots.real), abs(roots.imag)))[1]
        if exponents is not None:
            bands += exponents.astype(bands.dtype)
        order = _interleave(np.lexsort((np.angle(roots), bands)))
    else:
        from product_tree import ProductTree
        if np.any(roots == 0):
            raise ValueError("unexpected root at the origin")
        tree = ProductTree(roots, exponents)
        order = np.arange(len(roots))
    ordered = list(map(complex, roots[order]))
    if not isinstance(start_bits,int) or start_bits<2:
        raise ValueError("expected a positive initial precision of at least two bits")
    bits = start_bits
    while bits <= max_bits:
        with ctx.workprec(bits):
            poly = acb_poly(list(map(complex, a)))
            if low is None:
                factors = [acb(z) for z in ordered]
            else:
                factors = [acb(z) + acb(complex(y)) for z,y in zip(ordered,low[order])]
            if exponents is not None:
                for j, power in enumerate(exponents[order]):
                    if power:
                        factors[j] *= arb((1, int(power)))
            product = tree.product(factors) if tree is not None else acb_poly.from_roots(factors)
            diff = product * poly[len(roots)] - poly
            norm, delta = arb(0), arb(0)
            envelope = width = 0.0
            for k, bound in enumerate(_envelope_bounds(poly, hull)):
                err = diff[k]
                if not err.is_finite() or not bound.lower() > 0:
                    break
                width = max(width, _upper(err.rad() / bound))
                if width > max_width:
                    break
                # Separate endpoints avoid powering a real enclosure
                # straddling zero (including exactly vanishing terms).
                lower, high = poly[k].abs_lower(), err.abs_upper()
                norm += lower * lower
                delta += high * high
                envelope = max(envelope, _upper(high / bound, tight))
            else:
                return _upper((delta.upper() / norm.lower()).sqrt(), tight), envelope, width, bits
        bits *= 2
    raise ArithmeticError(f"Coefficient reconstruction inconclusive at {max_bits} bits")
