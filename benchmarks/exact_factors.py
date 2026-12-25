"""Optional exact multiplicity groups for real and complex dyadic input.

Modular square-free decompositions propose factors. Check their full
product over the integers, solve the smaller square-free groups, and
enclose both global errors after restoring multiplicities.
"""
from dataclasses import dataclass
import math

from flint import fmpz_poly, nmod_poly
import numpy as np

from recovery import Library, LIBEXT
from verify_roots import backward_errors

PRIME = (1 << 61) - 1
MAX_MULTIPLICITY = 64
MAX_PRODUCT_BITS = 4096


def _primitive(a):
    ratios = [float(x).as_integer_ratio() for x in a]
    scale = max(d for _, d in ratios)  # denominators are powers of two
    values = [c*(scale//d) for c, d in ratios]
    content = math.gcd(*values)
    return [v//content for v in values]


def _groups(monic):
    """Yun-style iteration over a field of characteristic > degree."""
    repeated = monic.gcd(monic.derivative())
    radical = monic // repeated
    for m in range(1, MAX_MULTIPLICITY+1):
        if radical.degree() == 0:
            return
        following = repeated.gcd(radical)
        exact = radical // following
        if exact.degree():
            yield exact, m
        radical = following
        repeated //= following
    if radical.degree():
        raise ArithmeticError("modular multiplicity budget exceeded")


# Two embeddings of the Gaussian integers into a 61-bit prime field.
SPLIT_PRIME = (1 << 61) - 31
IMAG_UNIT = pow(7, (SPLIT_PRIME-1)//4, SPLIT_PRIME)


def _gmul(a, b):
    """Exact Gaussian polynomial product via three integer products."""
    x, y = a
    u, v = b
    r, s = x*u, y*v
    return r-s, (x+y)*(u+v)-r-s


def _gpow(a, m):
    result = fmpz_poly([1]), fmpz_poly([])
    while m:
        if m & 1:
            result = _gmul(result, a)
        m >>= 1
        if m:
            a = _gmul(a, a)
    return result


def _gaussian_groups(a):
    """Certified square-free factors up to a nonzero common scalar."""
    p = SPLIT_PRIME
    if len(a) > p:
        raise ValueError("degree too large for the split prime")
    contents = _primitive(np.r_[a.real, a.imag])
    x, y = contents[:len(a)], contents[len(a):]

    def norm(k):
        return x[k]*x[k]+y[k]*y[k]

    rev = not norm(-1) % p or (norm(0) % p != 0 and norm(0) < norm(-1))
    if rev:
        x.reverse()
        y.reverse()
    if not norm(-1) % p:
        raise ArithmeticError("the split prime divides both endpoint norms")

    def image(i):
        f = nmod_poly([(u+i*v) % p for u, v in zip(x, y)], p)
        lead = int(f[len(a)-1])
        return [(g*lead, m) for g, m in _groups(f*pow(lead, -1, p))]

    plus = image(IMAG_UNIT)
    if len(plus) == 1 and plus[0][1] == 1:
        return [(a, 1)]
    minus = image(-IMAG_UNIT)
    if len(minus) == 1 and minus[0][1] == 1:
        return [(a, 1)]
    if [(g.degree(), m) for g, m in plus] != [(g.degree(), m) for g, m in minus]:
        raise ArithmeticError("incompatible modular decompositions")

    def center(v):
        return (v + p//2) % p - p//2

    result = []
    cost = 0
    product = fmpz_poly([1]), fmpz_poly([])
    half, imag = pow(2, -1, p), pow(2*IMAG_UNIT, -1, p)
    for (g, m), (h, _) in zip(plus, minus):
        r = [center((int(u)+int(v))*half) for u, v in zip(g, h)]
        s = [center((int(u)-int(v))*imag) for u, v in zip(g, h)]
        divisor = math.gcd(*r, *s)
        r, s = [v//divisor for v in r], [v//divisor for v in s]
        cost += m*(sum(map(abs, r))+sum(map(abs, s))).bit_length()
        if cost > MAX_PRODUCT_BITS:
            raise ArithmeticError("exact Gaussian product height budget exceeded")
        if any(int(float(v)) != v for part in (r, s) for v in part):
            raise ArithmeticError("Gaussian lift needs more than binary64 precision")
        product = _gmul(product, _gpow((fmpz_poly(r), fmpz_poly(s)), m))
        lifted = np.array([complex(u, v) for u, v in zip(r, s)])
        result.append((lifted[::-1].copy() if rev else lifted, m))

    # Compare projectively, avoiding Gaussian gcds and unit choices.
    n = len(a)-1
    target = fmpz_poly(x), fmpz_poly(y)
    lead = fmpz_poly([x[-1]]), fmpz_poly([y[-1]])
    trial = fmpz_poly([product[0][n]]), fmpz_poly([product[1][n]])
    if _gmul(product, lead) != _gmul(target, trial):
        raise ArithmeticError("Gaussian groups failed the exact product test")
    return result


def square_free_groups(a):
    """Pairs of square-free factor coefficients and exact exponent over Q or Q(i).

    Supply ascending, nonconstant binary64 data with nonzero endpoints.
    An unlucky prime, a large lift, or excessive coefficient growth can cause
    rejection. A coincidental modular factor is insufficient to return a pair.
    """
    a = np.asarray(a)
    if (a.ndim != 1 or len(a) < 2 or len(a) > PRIME
            or not np.all(np.isfinite(a)) or not a[0] or not a[-1]):
        raise ValueError("expected a finite polynomial with nonzero endpoints")
    if np.iscomplexobj(a) and np.any(a.imag):
        return _gaussian_groups(a.astype(np.complex128, copy=False))
    a = a.real.astype(np.float64, copy=False)
    values = _primitive(a)
    # The leading coefficient of each primitive factor divides the
    # original one. A small leading term helps lift monic residues.
    rev = (not values[-1] % PRIME or
           (values[0] % PRIME != 0 and abs(values[0]) < abs(values[-1])))
    if rev:
        values.reverse()
    if not values[-1] % PRIME:
        raise ArithmeticError("the selected prime divides both endpoints")
    if values[-1] < 0:
        values = [-v for v in values]
    lead = values[-1] % PRIME
    f = nmod_poly([x % PRIME for x in values], PRIME)
    modular = list(_groups(f * pow(lead, -1, PRIME)))
    if len(modular) == 1 and modular[0][1] == 1:
        # Degree preserved and gcd(f,f')=1 proves square-freeness over Q.
        return [(a, 1)]

    result = []
    product = fmpz_poly([1])
    cost = 0
    for g, m in modular:
        vals = [int(x) for x in g*lead]
        vals = [x if x <= PRIME//2 else x-PRIME for x in vals]
        content = math.gcd(*vals)
        if vals[-1] < 0:
            content = -content
        vals = [v//content for v in vals]
        cost += m*sum(map(abs, vals)).bit_length()
        if cost > MAX_PRODUCT_BITS:
            raise ArithmeticError("exact multiplication height budget exceeded")
        if any(int(float(v)) != v for v in vals):
            raise ArithmeticError("lifted factor needs more than binary64 precision")
        product *= fmpz_poly(vals)**m
        result.append((np.array(vals[::-1] if rev else vals, dtype=float), m))
    if product != fmpz_poly(values):
        raise ArithmeticError("proposed square-free groups failed the exact product test")
    return result


@dataclass
class MultiplicityResult:
    centers: np.ndarray
    counts: np.ndarray
    normwise: float
    envelope: float
    degrees: list

    def expanded(self):
        return np.repeat(self.centers, self.counts)


def solve_multiplicities(a, *, tolerance=1e-10, library=f"build/libpolyroots.{LIBEXT}"):
    """Prove multiplicity groups, solve each and check or raise.

    Counts refer to exact factor exponents. Center locations are numerical
    approximations. This routine does not certify individual forward error.
    """
    a = np.asarray(a, dtype=np.complex128 if np.iscomplexobj(a) else np.float64)
    if a.ndim != 1 or not len(a) or not np.all(np.isfinite(a)) or not a[-1]:
        raise ValueError("expected finite input of the stated degree")
    if not 0 < tolerance < 1:
        raise ValueError("expected tolerance in (0,1)")
    start = int(np.flatnonzero(a)[0])
    centers, counts, degrees = [], [], []
    if start:
        centers.append(0j)
        counts.append(start)
        degrees.append((1, start))
    if start < len(a)-1:
        groups = square_free_groups(a[start:])
        solver = library if isinstance(library, Library) else Library(library, bounded=True)
        for g, m in groups:
            status, z, _, _ = solver.solve(g)
            if status:
                raise ArithmeticError(f"factor of degree {len(g)-1} returned status {status}")
            centers.extend(z)
            counts.extend([m]*len(z))
            degrees.append((len(z), m))
    if len(set(centers)) != len(centers):
        raise ArithmeticError("numerical centers of distinct roots coincided")
    centers = np.asarray(centers, dtype=np.complex128)
    counts = np.asarray(counts, dtype=int)
    nb, eb, _, _ = backward_errors(a, np.repeat(centers, counts))
    if not (nb <= tolerance and eb <= tolerance):
        raise ArithmeticError(f"multiplicity output exceeds tolerance (N={nb:.3g}, E={eb:.3g})")
    return MultiplicityResult(centers, counts, nb, eb, degrees)
