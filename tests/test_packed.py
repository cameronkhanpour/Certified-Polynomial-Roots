"""Independent rational oracle for the optional integer checker."""
import ctypes as ct
from fractions import Fraction as F
import math
from pathlib import Path
import random
import sys
import unittest

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "benchmarks"))

from annular import solve_hybrid
from annular_experiment import reconstruct
from checked_solve import solve_checked
from packed_check import PackedVerifier
from recovery import LIBEXT, polynomial

LIB = ROOT / "build" / ("libpolyroots." + LIBEXT)
PACK = ROOT / "build" / ("libpolyroots_check." + LIBEXT)


def product(z, p):
    """No packing, arbitrary rational complex arithmetic, same tree."""
    if len(z) >= 48 and len(z) % 3 == 0:
        if all(z[j] == z[j+1] == z[j+2] for j in range(0, len(z), 3)) and (
                len(z) % 2 or any(z[j] != z[j+1] for j in range(0, len(z), 2))):
            q = _product(z[::3], p)
            return _merge(_merge(q, q, p), q, p)[:2]
    return _product(z, p)[:2]


def _product(z, p):
    if len(z) == 1:
        x, y = -F(z[0].real), -F(z[0].imag)
        if p is None:
            return [(x, y), (1, 0)], 0, 0
        e = max(0, math.frexp(max(abs(x), abs(y)))[1]-22) if p > 128 else 0
        d = 1 << (p-e)
        w = [F(int(t*d), d) for t in (x, y)]
        return [tuple(w), (1, 0)], F((w[0] != x)+(w[1] != y), d), e
    return _merge(_product(z[::2], p), _product(z[1::2], p), p)


def _merge(left, right, p):
    a, ra, ea = left
    b, rb, eb = right
    h = [[0, 0] for _ in range(len(a)+len(b)-1)]
    for i, (x, y) in enumerate(a):
        for j, (u, v) in enumerate(b):
            h[i+j][0] += x*u-y*v
            h[i+j][1] += x*v+y*u
    if p is None:
        return h, 0, 0

    def norm(c):
        return sum(abs(x)+abs(y) for x, y in c)

    e = 0
    if p > 128:
        # Compute the local scale, then use exact *unscaled* rationals.
        x = int(norm(a)*(1 << (p-ea))).bit_length()
        y = int(norm(b)*(1 << (p-eb))).bit_length()
        e = ea+eb+8*max(0, (x+y-2*p-24+7)//8)
    d = 1 << (p-e)
    r = norm(a)*rb + norm(b)*ra + ((len(a)+len(b))//2)*ra*rb
    return [[F(math.floor(t*d), d) for t in row] for row in h], F(math.ceil(r*d)+2, d), e


def expected(a, z, p, *, compensated=False):
    """The exact quantity bounded by the C function, before float rounding."""
    f, radius = product(z, p)
    lr, li = F(a[-1].real), F(a[-1].imag)
    heights = {k: math.frexp(max(abs(v.real), abs(v.imag)))[1]-1
               for k, v in enumerate(a) if v}
    norm = err = worst = 0
    for k, (x, y) in enumerate(f):
        r, i = F(a[k].real), F(a[k].imag)
        norm += r*r+i*i
        bound = abs(x*lr-y*li-r)+abs(x*li+y*lr-i)+(abs(lr)+abs(li))*radius
        err += bound*bound
        # Independent exhaustive chord maximum at each index.
        h = max(u + (k-l)*(v-u)//(j-l) for l, u in heights.items()
                for j, v in heights.items() if l < j and l <= k <= j)
        if compensated:
            anchor = min(max(abs(F(a[j].real)), abs(F(a[j].imag))) for j in (0, len(a)-1))
            lower = max(anchor, abs(r), abs(i))
        else:
            lower = F(2)**h
        worst = max(worst, bound/lower)
    return err/norm, worst


def tapered_unity(z, bits):
    """Integer coefficient arrays with FLINT polynomial multiplication."""
    from flint import fmpz_poly

    def quantize(x, e):
        t = -F(x)*(1 << e)
        return int(t), int(t != int(t))

    def multiply(z, height, top):
        p = max(88, bits+24-32*((height**2+4*height+16)//128))
        if top:
            p = max(88, bits+24-32*(((height-1)**2+4*(height-1)+16)//128))
        if len(z) == 1:
            w = z[0]
            h = math.frexp(max(abs(w.real), abs(w.imag)))[1]
            e = 2*max(0, (h-4+1)//2)
            r, b = quantize(w.real, p-e)
            i, c = quantize(w.imag, p-e)
            return [r, 1 << (p-e)], [i, 0], b+c, p-e, p

        x, y, err1, s1, u = multiply(z[::2], height-1, False)
        r, i, err2, s2, v = multiply(z[1::2], height-1, False)
        assert u == v
        a, b = sum(map(abs, x+y)), sum(map(abs, r+i))
        # Logarithms refer to the unscaled masses. Choose the largest
        # available even exponent satisfying all the size constraints.
        size = a.bit_length()-s1+b.bit_length()-s2
        exponent = min(p, p+6-size, s1+s2-2*(u-p)-8)
        exponent -= exponent % 2
        scale = 1 << (s1+s2-exponent)
        err = a*err2+b*err1+(1+len(z)//2)*err1*err2
        x, y, r, i = map(fmpz_poly, (x, y, r, i))

        def down(f):
            return [int(f[k])//scale for k in range(len(z)+1)]
        return down(x*r-y*i), down(x*i+y*r), 2-(-err//scale), exponent, p

    x, y, err, exp, _ = multiply(z, (len(z)-1).bit_length(), True)
    unit = 1 << exp
    x[0] += unit
    x[-1] -= unit
    loss = [abs(t)+abs(w)+err for t, w in zip(x, y)]
    return F(sum(t*t for t in loss), 2*unit**2), F(max(loss), unit)


@unittest.skipUnless(PACK.is_file(), "optional GMP library, make packed first")
class PackedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.verifier = PackedVerifier(PACK)

    def check(self, a, z, p):
        nb, eb, method = self.verifier.check(a, z, precision=p, sort=False)
        self.assertEqual(method, "packed-"+str(p))
        for bits in (p, None):
            n2, e = expected(a, z, bits)
            self.assertGreaterEqual(F(nb)**2, n2)
            self.assertGreaterEqual(F(eb), e)
            if bits is not None:
                self.assertLessEqual(F(nb)**2, n2*F(1.+1.e-13))
                self.assertLessEqual(F(eb), e*F(1.+1.e-13))

    def test_integer_oracle(self):
        rng = random.Random(817)
        for p in range(64, 257, 32):
            for n in (1, 2, 3, 4, 7, 10, 13):
                def draw(lo, hi):
                    def f():
                        return rng.uniform(-1, 1)*2.**rng.randrange(lo, hi)
                    return complex(f(), f())

                a = [draw(-60, 60) if k in (0, n) or rng.random() < .55 else 0
                     for k in range(n+1)]
                z = [draw(-p-80, 4) if j % 3 == 1 else draw(-3, 2) for j in range(n)]
                self.check(a, z, p)
        self.check([1+1j, 4, -3j, 1], [1j, -2j, .25], 96)

    def test_adjacent_rational_oracle(self):
        """Check the streamed ratios including both ends and stripped zeros."""
        fn = self.verifier.dll.polyroots_product_adjacent
        fn.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_int, ct.c_int] + [
            ct.POINTER(ct.c_double)] * 3
        fn.restype = ct.c_int
        rng = np.random.default_rng(773)
        cases = [
            ([1, 1], [2]),
            ([1, 0, 2], [-1, 1]),
            ([1, 0, 0, 2], [-1, 1, 2]),
            ([0, 0, 3j, 1, 1], [1j, 0, -1, 0]),
            ([2.**-1074, 1, 2.**-1040], [1j, 2]),
        ]
        for n in (2, 5, 8, 11):
            cases.append((rng.standard_normal(n+1) + 1j*rng.standard_normal(n+1),
                          rng.standard_normal(n) + 1j*rng.standard_normal(n)))
        for a, z in cases:
            c = np.ascontiguousarray(a, complex)
            roots = np.ascontiguousarray(z, complex)
            values = c[int(np.argmax(c != 0)):]
            base = [max(abs(F(x.real)), abs(F(x.imag))) for x in values]
            lr, li = F(c[-1].real), F(c[-1].imag)
            for bits in (96, 192):
                nb, eb, ab = (ct.c_double() for _ in range(3))
                rc = fn(len(z), c.ctypes.data, roots.ctypes.data, bits, 0,
                        ct.byref(nb), ct.byref(eb), ct.byref(ab))
                self.assertEqual(rc, 0)
                f, rad = product(roots[roots != 0], bits)
                ratios = []
                for j, (x, y) in enumerate(f[:-1]):
                    bound = (abs(x*lr-y*li-F(values[j].real)) + abs(x*li+y*lr-F(values[j].imag))
                             + (abs(lr)+abs(li))*rad)
                    den = base[j] + min(base[j-1] if j else 0, base[j+1])
                    ratios.append(2*bound/den if den else math.inf if bound else 0)
                exact = max(ratios)
                if math.isinf(ab.value):
                    self.assertEqual(exact, math.inf)
                else:
                    self.assertGreaterEqual(F(ab.value), exact)
                    self.assertLessEqual(F(ab.value), exact*F(1.+1.e-13))
        self.check([1, 0, 0, 0, -1], [1, 1j, -1, -1j], 160)
        self.check([2.**-1074, 0, (3+2j)*2.**-1064], [.5+1j, 2.**-1074], 96)
        self.check([2.**1023, 2.**-1074, -2.**1023], [1+1j, -.125], 192)

    def test_fine_reciprocals(self):
        src = (ROOT / "src" / "packed_check.c").read_text(encoding="utf8")
        entries = src.split("reciprocal[32] = {")[1].split("}")[0]
        values = [int(v) for v in entries.split(",")]
        self.assertEqual(len(values), 32)
        for j, u in enumerate(values):
            self.assertLess((u-1)**32, 1 << (768-j))
            self.assertGreaterEqual(u**32, 1 << (768-j))
        # Envelope slack including the conversion to a normal double.
        b = 1 << 30
        factor32 = 4*((1+F(1, 2**23))*(1+F(1, 2**47)))**32 / (1-F(206, b))
        self.assertLess(factor32, F(10443, 10000)**32)

    def test_fine_comparison(self):
        # Exact complex magnitudes, no fixed-point logarithm. Compare the
        # maximum over every chord in rational arithmetic by taking powers.
        fn = self.verifier.dll.polyroots_product_core
        ptr, number = ct.c_void_p, ct.c_double
        fn.argtypes = [ct.c_int, ptr, ptr, ct.c_int, ct.c_int, ct.POINTER(number), ct.POINTER(number)]
        fn.restype = ct.c_int
        rng = random.Random(274927)

        def draw():
            return complex(*(rng.uniform(-1, 1)*2.**rng.randrange(-60, 60) for _ in range(2)))

        def compare(a, z, p):
            a = np.array(a, np.complex128)
            z = np.array(z, np.complex128)
            nb, eb = number(), number()
            self.assertEqual(fn(len(z), a.ctypes.data, z.ctypes.data, p, 2,
                                ct.byref(nb), ct.byref(eb)), 0)
            # ceil of the complex modulus on the common dyadic grid.
            low = min(math.frexp(t)[1] for x in a for t in (x.real, x.imag) if t)
            grid = F(2)**(p+53-low)
            lr, li = F(a[-1].real), F(a[-1].imag)
            f, radius = product(z, p)
            mass = [F(x.real)**2+F(x.imag)**2 for x in a]
            heights = {}
            for j, v in enumerate(mass):
                if v:
                    sq = v**16
                    heights[j] = sq.numerator.bit_length()-sq.denominator.bit_length()
            total = largest = 0
            for j, (x, y) in enumerate(f):
                real = grid*(x*lr-y*li-F(a[j].real))
                imag = grid*(y*lr+x*li-F(a[j].imag))
                s = real*real+imag*imag
                self.assertEqual(s.denominator, 1)
                norm = 1+math.isqrt(s.numerator-1) if s else 0
                v = norm/grid+(abs(lr)+abs(li))*radius
                total += v*v
                h = max(u+(j-l)*(w-u)//(r-l) for l, u in heights.items()
                        for r, w in heights.items() if l < r and l <= j <= r)
                largest = max(largest, v**32 / F(2)**h)
            self.assertGreaterEqual(F(nb.value)**2, total/sum(mass))
            self.assertLessEqual(F(nb.value)**2, total/sum(mass)*F(1.+1.e-13))
            self.assertGreaterEqual(F(eb.value)**32, largest)
            self.assertLessEqual(F(eb.value)**32, largest*F(2.0001))

        for p in (64, 96, 128, 160, 288, 544):
            for n in (1, 2, 5, 11):
                a = [draw() if j in (0, n) or rng.random() < .7 else 0 for j in range(n+1)]
                z = [complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(n)]
                compare(a, z, p)
        compare([2.**-1074, 0, (3+2j)*2.**-1064], [.5+1j, 2.**-1074], 128)
        compare([2.**1023, 2.**-1074, -2.**1023], [1+1j, -.125], 192)
        compare([-1j, 0, 0, 0, 1j], [1, 1j, -1, -1j], 160)

    def test_taper(self):
        # Independent integer polynomial products, including negative
        # shifts of the local scale and arbitrary non-solutions.
        fn = self.verifier.dll.polyroots_product_core
        ptr, integer, number = ct.c_void_p, ct.c_int, ct.c_double
        fn.argtypes = [integer, ptr, ptr, integer, integer, ct.POINTER(number), ct.POINTER(number)]
        fn.restype = integer
        for n, p in ((5, 64), (109, 96), (600, 128), (1024, 96), (1025, 160),
                     (1537, 192), (4160, 224), (16400, 160)):
            a = np.zeros(n+1, np.complex128)
            a[0], a[-1] = -1., 1.
            z = np.exp(2j*np.pi*np.arange(n)/n)
            if n % 2:
                z[1] *= 2.**35
                z[-1] *= 2.**-99
            x, y = number(), number()
            self.assertEqual(fn(n, a.ctypes.data, z.ctypes.data, p, 1, ct.byref(x), ct.byref(y)), 0)
            nb, eb = tapered_unity(z, p)
            for got, exact in ((F(x.value)**2, nb), (F(y.value), eb)):
                self.assertGreaterEqual(got, exact)
                self.assertLessEqual(got, exact*F(1.+1.e-13))

    def test_wide_rescaling(self):
        # Both signs, non-limb shifts, rounding of the low components
        # and cancellation among many roots with unequal exponents.
        rng = random.Random(1184)
        for p in (160, 192, 224, 256, 288, 320, 480, 512, 800, 1056, 1664, 2240, 2688):
            z = [complex(rng.uniform(-1, 1)*2.**h, rng.uniform(-1, 1)*2.**j)
                 for h, j in [(39, 41), (33, -479), (-1000, 57), (0, -99),
                              (-900, -340), (-64, 29), (-52, -776)]]
            self.check([2j, 0, 0, 7, 0, 0, -5j, -.125], z, p)
        self.check([1., 0., 0., -1.],
                   [2.**900*(1+1j*2.**-52), 2.**-400*(1-2j), 2.**-870], 1184)
        with self.assertRaises(ArithmeticError):
            self.verifier.check([1., 0., 1.], [2.**240, 2.**240], precision=320)
        with self.assertRaises(ValueError):
            self.verifier.check([-1., 1.], [1.], precision=2720)

    def test_repeated_products(self):
        for m in (2, 3):
            d = 25 if m == 2 else 17
            z = np.exp(2j*np.pi*np.arange(d)/d)
            repeated = list(map(complex, np.repeat(z, m)))
            a = np.zeros(m*d+1)
            a[::d] = [(-1)**(m-k)*math.comb(m, k) for k in range(m+1)]
            for p in (96, 160):
                self.check(a, repeated, p)
            # All roots are dyadic here. The exact product has small
            # integer coefficients. Break only the final copy by one ulp.
            roots = np.tile([1., 1j, -1., -1j]*(12//m), m)
            a = np.zeros(49)
            a[::4] = [(-1)**k*math.comb(12, k) for k in range(13)]
            good = self.verifier.check(a, roots, tolerance=1.e-24)
            self.assertLessEqual(max(good[:2]), 1.e-24)
            roots[-1] = -1j*math.nextafter(1., 2.)
            bad = self.verifier.check(a, roots, tolerance=1.e-24)
            self.assertGreater(max(bad[:2]), 1.e-17)
            repeated[-1] *= math.nextafter(1., 2.)
            self.check(np.r_[1., np.zeros(m*d-1), 1.], repeated, 128)

    def test_extreme_heights(self):
        for name in ("parabolic", "flat-spectrum", "full-range", "dynamic"):
            a = polynomial(name, 320, 8854)
            z, b, _ = self.verifier.solve(a)
            self.assertGreater(b.first_bits, 256)
            self.assertLessEqual(max(b.normwise, b.envelope), 1.e-10)
            self.assertEqual(len(z), 320)
        for exp in (300, 900, -900):
            z, b, _ = self.verifier.solve([-2.**exp, 1.])
            self.assertEqual(z[0], 2.**exp)
            self.assertEqual(max(b.normwise, b.envelope), 0.)

    def test_orbit_and_cofactor(self):
        # All four phases. Force a near worst-case envelope error with
        # common radial drift as well as isolated and angular errors.
        for n in (17, 24, 31):
            for c in (1, -1, 1j, -1j):
                h = np.array([1., -2., 1.]) if n == 24 else np.array([1.])
                a = np.r_[-c*h, np.zeros(n-len(h)), h]*(1-1j)
                r = len(h)-1
                unity = np.exp(1j*(np.angle(c)+2*np.pi*np.arange(n))/n)
                for change in (np.full(n, 4.e-5/n), np.eye(1, n)[0]*(1-1j)*2.e-5/n):
                    z = np.r_[np.ones(r), unity*(1+change)]
                    if r:
                        z[0] += 1.e-7j
                    b, e, method = self.verifier.check(a, z, tolerance=1.e-3)
                    self.assertLessEqual(max(b, e), 1.e-3)
                    # Exact rational product. All nonzero coefficients in
                    # this test are real multiples of the same rotated unit.
                    f = product(list(map(complex, z)), None)[0]
                    residuals = []
                    for k, (x, y) in enumerate(f):
                        residuals.append((x+y-F(a[k].real))**2 + (y-x-F(a[k].imag))**2)
                    n2 = sum(residuals) / sum(F(t.real)**2+F(t.imag)**2 for t in a)
                    self.assertGreaterEqual(F(b)**2, n2)
                    for k, err2 in enumerate(residuals):
                        peak = max(F(h[j])**2 for j in range(r+1) if j <= k <= j+n)
                        self.assertGreaterEqual(F(e)**2 * 2*peak, err2)
                    if n == 17 and not r:
                        self.assertIn(method, ("orbit", "compensated", "packed-96"))

    def test_orbit_winding(self):
        for n in (31, 64):
            a = polynomial("unity", n, 0)
            z, b, _ = self.verifier.solve(a)
            self.assertEqual(self.verifier.check(a, np.roll(z, 3))[2], b.label)
            # These are full lists. A slow path may sort them.
            for w in (z[::-1], z[(np.arange(n)*3) % n]):
                nb, eb, tag = self.verifier.check(a, w)
                self.assertNotEqual(tag, "orbit")
                self.assertLessEqual(max(nb, eb), 1.e-10)
            # Duplicates and missing roots with tiny individual residuals,
            # including two counterclockwise laps at n = 64.
            for w in (np.r_[z[:-1], z[-2]], np.r_[z[1:], z[1]],
                      z[(np.arange(n)*2) % n] if n % 2 == 0 else np.roll(z[:-1], 2).tolist()+[z[0]]):
                nb, eb, tag = self.verifier.check(a, w)
                self.assertNotEqual(tag, "orbit")
                self.assertGreater(max(nb, eb), 1.e-8)
            a[n//2] = 1.e-6
            self.assertGreater(max(self.verifier.check(a, z)[:2]), 1.e-8)

    def test_short_products(self):
        rng = np.random.default_rng(194)
        for n in (2, 3, 5, 8, 13, 21, 32, 48, 63, 64):
            for _ in range(2):
                theta = (np.arange(n)+rng.random(n))/n
                z = list(map(complex, np.exp(2j*np.pi*theta)))
                # Round the exact dyadic coefficients once. This keeps
                # the result meaningful even if binary64 products cancel.
                a = [complex(r, i) for r, i in product(z, None)[0]]
                nb, eb, method = self.verifier.check(a, z)
                n2, e = expected(a, z, None, compensated=method == "compensated")
                self.assertGreaterEqual(F(nb)**2, n2)
                self.assertGreaterEqual(F(eb), e)

    def check_scaled(self, a):
        """Compare both bounds to an exact rational product and every chord."""
        z, e, r = self.verifier.solve_scaled(a)
        self.assertEqual(len(z), len(a)-1)
        self.assertLessEqual(max(r.normwise, r.envelope), 1.e-10)
        self.assertLess(r.max_qr, 320)
        f = [[(F(a[-1].real), F(a[-1].imag))], 0, 0]
        for w, h in zip(z, e):
            scale = F(2)**int(h)
            x, y = -F(w.real)*scale, -F(w.imag)*scale
            f = _merge(f, ([(x, y), (1, 0)], 0, 0), None)
        mass = [F(c.real)**2+F(c.imag)**2 for c in a]
        losses = [(x-F(c.real))**2+(y-F(c.imag))**2 for c, (x, y) in zip(a, f[0])]
        self.assertLessEqual(sum(losses), F(r.normwise)**2*sum(mass))
        for k, loss in enumerate(losses):
            if loss <= F(r.envelope)**2*mass[k]:
                continue
            # The log-linear chord test can be raised to an integer power.
            self.assertTrue(any(
                loss**(j-i) <= F(r.envelope)**(2*(j-i))*mass[i]**(j-k)*mass[j]**(k-i)
                for i in range(k) if mass[i] for j in range(k+1, len(a)) if mass[j]))
        return r, e

    def test_scaled_extremes(self):
        lo, hi = 2.**-1074, 2.**1023
        for a in ([1], [0, 0, 1j], [lo, hi], [hi, lo], [lo, 0, hi, lo],
                  [1+1j, 0, hi, 0, 0, lo*1j], [1., 0., -2j, 1.],
                  [0, 0, lo, hi, lo], [lo*1j, hi, lo, lo, hi*1j, lo]):
            self.check_scaled(a)
        r, e = self.check_scaled([lo, hi, lo])
        self.assertEqual(r.tilted, 2)
        self.assertEqual(list(e), [-2097, 2097])
        for a in ([], [0], [1, 0], [math.inf, 1]):
            with self.assertRaises(ValueError):
                self.verifier.solve_scaled(a)
        with self.assertRaises(ArithmeticError):
            self.verifier.solve_scaled([-2, 0, 1], 1.e-40)

    def test_scaled_trimming(self):
        # Include the leading coefficient. A missing imaginary part
        # changes the common normalization of the entire product.
        t = 2.**-150
        for a in ([1., 0., complex(1., t)], [1., t, 0., 1.],
                  [complex(1., t), 0, -1.], [2.**-1000, t, 2.**1000],
                  [1., 2.**-130, 1.], [1.+1j, 0., 2.**-200, 1.-1j]):
            r, e = self.check_scaled(a)
            self.assertEqual(r.trimmed, 1)
            self.assertEqual(r.blocks, 1)
        r, _ = self.check_scaled([1., 2.**-129, 1.])
        self.assertEqual(r.trimmed, 0)

    def test_scaled_joins(self):
        rng = random.Random(87134)
        for sign in (-1, 1):
            for delta in (55, 56, 57, 80, 110, 145):
                for count in (2, 3, 4, 5):
                    # Strictly decreasing slopes, including monotone
                    # and interior-peak examples in either direction.
                    slopes = [(sign*(count-1)*delta + (count-1-2*i)*delta)//2
                              for i in range(count)]
                    y = [0]
                    for slope in slopes:
                        y.append(y[-1]+slope)
                    center = (min(y)+max(y))//2
                    a = [complex(1., rng.uniform(-1, 1))*2.**(h-center) for h in y]
                    r, _ = self.check_scaled(a)
                    self.assertEqual(r.blocks, count if delta >= 56 else 1)
                    self.check_scaled([c for pair in zip(a, [0]*len(a)) for c in pair][:-1])

    def test_direct_interface(self):
        for name in ("complex", "dense-5", "complex-square", "real"):
            for d in (19, 64, 321):
                a = polynomial(name, d, 524)
                z, b, stats = self.verifier.solve(a)
                self.assertEqual(len(z), len(a)-1)
                self.assertLessEqual(max(b.envelope, b.normwise), 1.e-10)
                self.assertLess(stats.max_qr, 320)
        with self.assertRaises(ArithmeticError):
            self.verifier.solve([-2, 0, 1], 1.e-40)
        with self.assertRaises(ValueError):
            self.verifier.solve([1, 0])
        s = solve_hybrid([1.e300, 1.e-300], seed=8, packed=self.verifier)
        self.assertEqual(s.method, "scaled C")
        self.assertIsNone(s.annular)
        self.assertTrue(s.roots[0].is_exact())
        self.assertGreater(s.roots[0].abs_lower(), 2.**1023)
        # Tight targets can still require a guarded restart.
        s = solve_hybrid([1.e300, 1.e-300], seed=8, bits=64, packed=self.verifier)
        self.assertIsNotNone(s.annular)

    def test_retry_after_global_rejection(self):
        from verify_roots import backward_errors
        tol = 2.**-43
        recovered = 0
        for name, d in (("real", 128), ("complex", 128), ("dense-5", 128),
                        ("integer-10", 128), ("random-cluster", 1024),
                        ("complex-square", 1024), ("cube", 1024), ("pair", 1024)):
            a = polynomial(name, d, 15)
            if name in ("integer-10", "cube"):
                a = np.r_[0., 0., a].astype(complex)
            z0, _, _ = self.verifier.solve(a)
            old = z0.copy()
            first = self.verifier.check(a, z0, tolerance=tol)
            self.assertEqual(old.tobytes(), z0.tobytes())
            z, b, r = self.verifier.solve(a, tolerance=tol)
            self.assertLess(r.max_qr, 320)
            if max(first[:2]) <= tol:
                self.assertEqual(z.tobytes(), z0.tobytes())
            else:
                recovered += 1
            self.assertLessEqual(max(b.normwise, b.envelope), tol)
            n, e, *_ = backward_errors(a, z, tight=True)
            self.assertLessEqual(n, b.normwise)
            self.assertLessEqual(e, b.envelope)
        self.assertGreater(recovered, 0)

    def test_deterministic_restart(self):
        # A target tight enough to reject the binary64 candidate. This
        # goes through C, unlike bits > 53, then counts disks of one
        # nearby polynomial using extra precision.
        for a in ([-2., 0., 1.], polynomial("real", 320, 6164)):
            with self.assertRaises(ArithmeticError):
                self.verifier.solve(a, tolerance=2.**-53)
            s = solve_hybrid(a, bits=53, packed=self.verifier, deterministic=True)
            self.assertEqual(s.method, "deterministic")
            self.assertTrue(all(z.is_exact() for z in s.roots))
            n, e, _ = reconstruct(a, s.roots, 53)
            self.assertLessEqual(max(n, e), 2.**-53)

    def test_near_solution(self):
        # The residual is much smaller than most of the inputs.
        for p in (64, 96, 128, 192, 256):
            self.check([-1, 0, 1], [1+2.**-51, -1+1.e-40j], p)
            self.check([1-1j, 0, 0, 0, -1+1j], [1j, -1j, -1, 1], p)
            self.check([-2, 1], [2], p)

    def test_duplicate_and_missing(self):
        n, e, _ = self.verifier.check([-1, 0, 1], [1, 1])
        self.assertGreaterEqual(min(n, e), 2.)
        with self.assertRaises(ArithmeticError):
            self.verifier.check([1, 1], [0])
        with self.assertRaises(ArithmeticError):
            self.verifier.check([1, 1], [1.e300])
        with self.assertRaises(ValueError):
            self.verifier.check([1, 0], [1])
        with self.assertRaises(ValueError):
            self.verifier.check([1, 2], [np.nan])
        with self.assertRaises(ValueError):
            self.verifier.check([1, 1], [-1], precision=72)

    def test_origin_counts(self):
        for a, z in [([1j], []), ([0, 0, 1.], [0, 0]), ([0, 0, -2, 1], [0, 2, 0])]:
            self.assertEqual(self.verifier.check(a, z)[:2], (0., 0.))
        with self.assertRaises(ArithmeticError):
            self.verifier.check([0, 0, 1.], [0., 1.])

    def test_end_to_end(self):
        a = polynomial("real", 512, 87341)
        r = solve_checked(a, verifier=self.verifier, library=LIB)
        self.assertTrue(r.verified_by == "compensated" or r.verified_by.startswith("packed-"))
        s = solve_hybrid(a, packed=self.verifier, library=LIB)
        self.assertIsNone(s.annular)
        # The extended product now accepts this large representable root.
        s = solve_hybrid([2.**300, 1.], packed=self.verifier, library=LIB, seed=3)
        self.assertIsNone(s.annular)
        self.assertGreater(s.roots[0].abs_lower(), 2.**299)


if __name__ == "__main__":
    unittest.main()
