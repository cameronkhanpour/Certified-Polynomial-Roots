"""Exact reductions for the short ends of a lacunary polynomial.

The common factor of H and G may cancel some roots of 1 - X**d.
Treat those cancellations before taking any logarithm. Repeated roots
of the short factors are kept with multiplicity. No high-degree dense
polynomial division is used.
"""

from __future__ import annotations

from typing import NamedTuple

from flint import acb, acb_poly, arb, fmpq_poly, nmod_poly

from .local import Retry


def _modular(f):
    """The homomorphism from Gaussian dyadics sends i to 256 mod 65537."""
    p = 65537

    def reduce(x):
        a, b = x.man_exp()
        return (int(a) % p) * pow(2, int(b), p)

    return nmod_poly([(reduce(z.real) + 256 * reduce(z.imag)) % p for z in f.coeffs()], p)


def separate(h, g):
    """A positive test proves the product square-free in characteristic zero."""
    f = _modular(h) * _modular(g)
    return f.degree() == h.degree() + g.degree() and f.gcd(f.derivative()).degree() == 0


class Gaussian(NamedTuple):
    re: fmpq_poly
    im: fmpq_poly

    @classmethod
    def exact(cls, f):
        return cls(
            fmpq_poly([z.real.fmpq() for z in f.coeffs()]),
            fmpq_poly([z.imag.fmpq() for z in f.coeffs()]),
        )

    @classmethod
    def one(cls):
        return cls(fmpq_poly([1]), fmpq_poly())

    @property
    def degree(self):
        return max(self.re.degree(), self.im.degree())

    def balls(self):
        return acb_poly([acb(arb(self.re[i]), arb(self.im[i])) for i in range(self.degree + 1)])

    def monic(self):
        d = self.degree
        if d < 0:
            raise Retry("unexpected zero Gaussian divisor")
        a, b = self.re[d], self.im[d]
        norm = a * a + b * b
        return Gaussian(
            (self.re * a + self.im * b) / norm,
            (self.im * a - self.re * b) / norm,
        )

    def divmod(self, other):
        # A = Q B + R implies A conj(B) = Q |B|^2 + R conj(B),
        # and the last term has degree below 2 deg B.
        a, b = self
        c, d = other
        norm = c * c + d * d
        x = (a * c + b * d) // norm
        y = (b * c - a * d) // norm
        return Gaussian(x, y), Gaussian(a - x * c + y * d, b - y * c - x * d)

    def quotient(self, other):
        if other == self.one():
            return self
        q, r = self.divmod(other)
        if r.degree >= 0:
            raise Retry("inexact Gaussian polynomial quotient")
        return q

    def gcd(self, other):
        if not self.im and not other.im:
            return Gaussian(self.re.gcd(other.re), fmpq_poly())
        a, b = self, other
        while b.degree >= 0:
            if b.degree == 0:
                return self.one()
            a, b = b, a.divmod(b)[1]
            if b.degree >= 0:
                b = b.monic()
        return a.monic()

    def components(self):
        """Yield the distinct square-free parts and positive multiplicities."""
        if self.degree < 1:
            return
        if not self.im:
            for f, mult in self.re.factor_squarefree()[1]:
                yield Gaussian(f, self.im).balls(), int(mult)
            return
        repeated = self.gcd(Gaussian(self.re.derivative(), self.im.derivative()))
        layer = self.quotient(repeated)
        i = 1
        while layer.degree > 0:
            common = layer.gcd(repeated)
            simple = layer.quotient(common)
            if simple.degree > 0:
                yield simple.balls(), i
            layer = common
            repeated = repeated.quotient(common)
            i += 1


def split(h, g, period):
    """Return low, high, extra roots to keep and auxiliary factors canceled."""
    h, g = Gaussian.exact(h), Gaussian.exact(g)
    common = h.gcd(g)
    cancel = Gaussian.one()
    if period and common.degree > 0:
        aux = fmpq_poly([-1] + [0] * (period - 1) + [1])
        cancel = common.gcd(Gaussian(aux, fmpq_poly()))
    return h.quotient(common), g.quotient(common), common.quotient(cancel), cancel
