"""Check a new binary64 root list after converting the output of solve."""


def certified_binary64(a, result, tolerance=1e-10):
    """Return a complex128 array and its own uniform error bound.

    Conversion can lose low limbs or range. Raise ArithmeticError if the
    converted points are nonfinite or the all-scale check is inconclusive.
    The supplied result and its certificate are unchanged.
    """
    import numpy as np
    from select_roots import _inputs, verify_select_uniform

    c, target = _inputs(a, tolerance)
    try:
        z = np.fromiter((complex(t) for t in result.dyadic_roots()), dtype=np.complex128)
    except OverflowError as exc:
        raise ArithmeticError("A root is outside the binary64 range") from exc
    if len(z) != len(c) - 1:
        raise ValueError("Expected one point per degree, counting multiplicity")
    if not z.size:
        return z, 0.0
    if not np.isfinite(z).all():
        raise ArithmeticError("A root is outside the binary64 range")
    check = verify_select_uniform(c, z, target)
    if not check.verified or not 0 <= check.uniform <= target:
        raise ArithmeticError("Could not certify the rounded list at this tolerance")
    return z, check.uniform
