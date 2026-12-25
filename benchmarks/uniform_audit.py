"""Independent exact tests of top-k errors at positive rational radii."""
from fractions import Fraction
from math import isqrt

from exact_certificate import reconstruct


def check_all(product, bound, radii, bits=128):
    """Test every k using integer enclosures. Return the number of tests.

    For R=x/y the weights x^j y^(n-j) avoid division. For each modulus,
    round sqrt(error square) up and sqrt(input square) down, with a common
    fixed-point grid. No floating arithmetic, hull or root conditioning.
    """
    tol = Fraction(bound)
    if not 0 <= tol < 1 or bits < 0:
        raise ValueError("invalid absolute precision or bound")
    delta, base = [], []
    for e, p in zip(product.errors, product.squares, strict=True):
        t = isqrt(e << (2*bits))
        delta.append(t + (t*t != e << (2*bits)))
        base.append(isqrt(p << (2*bits)))
    n = len(delta)-1
    tests = 0
    for r in radii:
        radius = Fraction(r)
        if radius <= 0:
            raise ValueError("radii must be positive")
        x, y = radius.as_integer_ratio()
        weight = y**n
        err, norm = [], []
        for i in range(n+1):
            err.append(weight*delta[i])
            norm.append(weight*base[i])
            if i < n:
                weight = weight//y*x
        err.sort(reverse=True)
        norm.sort(reverse=True)
        s = t = 0
        for k in range(n+1):
            s += err[k]
            t += norm[k]
            if s*tol.denominator > t*tol.numerator << product.power:
                raise ArithmeticError(("top-k bound not confirmed", radius, k+1, bound))
            tests += 1
    return tests


def check_list(a, result):
    """Reconstruct a modest complete list and check 13 rational radii."""
    product = reconstruct(a, result.roots, exponents=result.exponents)
    radii = [Fraction(2)**k for k in (-256,-32,-8,-2,-1,0,1,2,8,32,256)]
    radii.extend((Fraction(7,10), Fraction(11,9)))
    return check_all(product, result.uniform, radii)
