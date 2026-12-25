"""Slow independent check of the two backward-error inequalities.

This is an audit tool for modest degrees. It accepts finite dyadics,
clears denominators and multiplies one Gaussian-integer factor at a time.
No FFT, logarithm, floating-point product, approximate hull or special
root solver is used. FLINT point inputs are read by their exact limbs.

Work and storage can grow rapidly with degree and exponent range. The
production solver never calls this module.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from operator import index


def _rational(x):
    """Read a real component exactly, including binary64 subnormals."""
    if hasattr(x, "man_exp"):
        if not x.is_exact() or not x.is_finite():
            raise ValueError("expected an exact finite component")
        a, k = map(int, x.man_exp())
        return Fraction(a << max(0, k), 1 << max(0, -k)) if a else Fraction(0)
    try:
        if hasattr(x, "as_integer_ratio"):
            a, b = x.as_integer_ratio()
            return Fraction(index(a), index(b))
        return Fraction(index(x))
    except (OverflowError, TypeError, ValueError) as exc:
        raise ValueError("expected a finite rational component") from exc


def _point(z):
    """Read real and imaginary components without calling complex(z)."""
    if hasattr(z, "real") and hasattr(z, "imag"):
        return _rational(z.real), _rational(z.imag)
    return _rational(z), Fraction(0)


def _dyadic(x, y):
    d = max(x.denominator, y.denominator)
    if (x.denominator & (x.denominator-1) or y.denominator & (y.denominator-1)):
        raise ValueError("only dyadic input data are supported")
    return (x.numerator * (d // x.denominator), y.numerator * (d // y.denominator),
            d.bit_length()-1)


def _squared(x, y):
    return x*x + y*y


def _vertices(squares):
    """Exact upper log hull of the nonzero squared coefficient magnitudes."""
    stack = []
    for k, u in enumerate(squares):
        if not u:
            continue
        while len(stack) >= 2:
            i, j = stack[-2:]
            # Keep j precisely when the adjacent slopes strictly decrease.
            if squares[j]**(k-i) > squares[i]**(k-j)*u**(j-i):
                break
            stack.pop()
        stack.append(k)
    return tuple(stack)


def _below(a, b, left, right, numerator, span):
    """Decide (a/b)**span <= left**(span-numerator)*right**numerator."""
    if a <= b*min(left,right):
        return True
    if a > b*max(left,right):
        return False
    # The interpolated value lies between the endpoints. A few quotient
    # bits often decide the comparison without powering a long product.
    rhs = left**(span-numerator) * right**numerator
    floor = (a << 32) // b
    target = rhs << (32*span)
    if (floor+1)**span <= target:
        return True
    if floor**span > target:
        return False
    return a**span <= rhs * b**span


@dataclass(frozen=True, slots=True)
class Decision:
    normwise: bool
    first_bad: int | None

    @property
    def envelope(self):
        return self.first_bad is None

    @property
    def verified(self):
        return self.normwise and self.envelope


@dataclass(frozen=True, slots=True)
class Product:
    """Exact data reusable for the solver's bounds and tighter controls."""
    squares: tuple[int, ...]
    errors: tuple[int, ...]
    power: int
    vertices: tuple[int, ...]

    def decide(self, normwise, envelope=None):
        """Compare to the exact supplied bounds. Equality is a pass."""
        n = _rational(normwise)
        e = n if envelope is None else _rational(envelope)
        if n < 0 or e < 0:
            raise ValueError("negative error bound")
        norm_ok = (sum(self.errors)*n.denominator**2 <=
                   sum(self.squares)*n.numerator**2 << (2*self.power))
        a, b = e.denominator**2, e.numerator**2 << (2*self.power)
        j = 0
        for k, error in enumerate(self.errors):
            if error == 0:
                continue
            if k < self.vertices[0] or b == 0:
                return Decision(norm_ok, k)
            while self.vertices[j] < k:
                j += 1
            right = self.vertices[j]
            if k == right:
                ok = error*a <= b*self.squares[k]
            else:
                left = self.vertices[j-1]
                ok = _below(error*a, b, self.squares[left], self.squares[right],
                            k-left, right-left)
            if not ok:
                return Decision(norm_ok, k)
        return Decision(norm_ok, None)


def reconstruct(a, roots, *, exponents=None, low=None):
    """Reconstruct a_n*prod(X-z_j) as a Gaussian-integer polynomial.

    Coefficients are in ascending order. Supply either optional powers of
    two or a second exact component per root, using the same ordering.
    Both inputs and roots must be dyadic. Use with trusted, modest-size
    data. A very large exponent entails a correspondingly large integer.
    """
    n = len(a)-1
    if (n < 0 or len(roots) != n or
            (low is not None and len(low) != n) or
            (exponents is not None and len(exponents) != n)):
        raise ValueError("expected one point per degree")
    if low is not None and exponents is not None:
        raise ValueError("choose low components or exponents")
    c = [_dyadic(*_point(v)) for v in a]
    scale = max(k for _, _, k in c)
    base = [(x << (scale-k), y << (scale-k)) for x, y, k in c]
    if base[-1] == (0, 0):
        raise ValueError("zero leading coefficient")
    product = [base[-1]]
    power = 0
    for j, value in enumerate(roots):
        x, y = _point(value)
        if low is not None:
            u, v = _point(low[j])
            x += u
            y += v
        a0, b0, den = _dyadic(x, y)
        if exponents is not None and (a0 or b0):
            den -= index(exponents[j])
            if den < 0:
                a0 <<= -den
                b0 <<= -den
                den = 0
        # Multiply by (2^den X - (a0 + i b0)). The leading coefficient
        # here already contains the input's unmodified leading term.
        power += den
        row = []
        u = v = 0
        for r, s in product:
            row.append((u - (a0*r-b0*s), v - (a0*s+b0*r)))
            u, v = r << den, s << den
        row.append((u, v))
        product = row

    squares = tuple(_squared(x, y) for x, y in base)
    errors = tuple(_squared(u-(x << power), v-(y << power))
                   for (x, y), (u, v) in zip(base, product))
    if errors[-1]:
        raise ArithmeticError("reconstruction changed the leading term")
    return Product(squares, errors, power, _vertices(squares))
