"""All positive variable scales and every partial sum of magnitudes."""
from fractions import Fraction
import math
from pathlib import Path
import re
from random import Random
import sys
import unittest
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"benchmarks"))

from exact_certificate import Product
from uniform_audit import check_all, check_list
from uniform_roots import (solve_uniform, verify_uniform, transfer_factor,
                           _density_kernel, _lower, _upper)


def table(s, name):
    tail = s.split(name+"[",1)[1].split("{",1)[1].split("}",1)[0]
    return list(map(int,re.findall(r"\d+",tail)))


def height(z):
    if z == 0:
        return None
    h = math.frexp(max(abs(z.real),abs(z.imag)))[1]-1
    a,b = [int(Fraction(float(q))*Fraction(2)**(23-h)) for q in (abs(z.real),abs(z.imag))]
    return 32*h + ((a*a+b*b)**16).bit_length()-1-46*16


def brute_force(a, discounts):
    # Use all chords rather than a monotone stack and all intervals rather
    # than the prefix scan. A vertex is strictly above every spanning chord.
    n = len(a)-1
    h = list(map(height,a))
    weights, vertices = [], []
    for k in range(n+1):
        above = [Fraction((r-k)*h[l]+(k-l)*h[r],r-l)
                 for l in range(k) for r in range(k+1,n+1)
                 if h[l] is not None and h[r] is not None]
        chord = max(above,default=-10**6)
        if h[k] is None:
            weights.append(0)
        else:
            if h[k]>chord:
                vertices.append(k)
            d = max(0,math.floor(chord)-h[k])
            weights.append(discounts[d%32] >> (d//32))
    result = 0
    for l in range(n+1):
        for r in range(l,n+1):
            if any(l<=v<=r for v in vertices):
                result = max(result,math.ceil(Fraction(17485*(r-l+1),sum(weights[l:r+1]))))
    return min(n,result)


class Uniform(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = (ROOT/"benchmarks/uniform_factor.c").read_text(encoding="utf8")
        cls.discounts = table(cls.source,"discount")

    def test_tables(self):
        cuts = table(self.source,"cuts")
        self.assertEqual((len(cuts),len(self.discounts)),(48,32))
        for j,c in enumerate(cuts):
            self.assertLess((c-1)**16,1<<(46*16+j))
            self.assertGreaterEqual(c**16,1<<(46*16+j))
        for j,c in enumerate(self.discounts):
            self.assertLessEqual(c**32,1<<(14*32-j))
            self.assertGreater((c+1)**32,1<<(14*32-j))
        cost = int(re.search(r"COST = (\d+)",self.source).group(1))
        self.assertEqual(cost,17485)
        self.assertLess((cost-1)**32,1<<(14*32+3))
        self.assertGreaterEqual(cost**32,1<<(14*32+3))

    def test_integer_scan(self):
        kernel = _density_kernel()
        self.assertIsNotNone(kernel,"build the optional library with make uniform")
        rng = Random(341)
        for n in range(1,22):
            for lo,hi in ((-1074,1023),(-6,8),(0,0)):
                def number():
                    return math.ldexp(rng.uniform(1.,1.999),rng.randint(lo,hi))
                a = np.array([complex(number(),number()) if i in (0,n) or rng.random()<.82
                              else 0. for i in range(n+1)],dtype=np.complex128)
                got = kernel(n,a.ctypes.data)
                self.assertEqual(got,brute_force(a,self.discounts))
                self.assertLessEqual(transfer_factor(a),got)

    def test_density_and_gaps(self):
        self.assertEqual(transfer_factor([1.]),1)
        self.assertEqual(transfer_factor([0,0,1,1]),1)
        self.assertEqual(transfer_factor(np.ones(8193)),2)
        with patch("uniform_roots._density_kernel",return_value=None):
            self.assertEqual(transfer_factor(np.ones(8193)),6)
            self.assertEqual(transfer_factor([1.]+[0.]*100+[1.]),101)
        for a in ([],[0.],[1.,0.],[math.inf,1.],[1.,math.nan],[[1.,2.]]):
            with self.assertRaises(ValueError):
                transfer_factor(a)

    def test_rounding(self):
        for x in (math.ulp(0.), 7*math.ulp(0.), 2.**-1022, 2.**-500, 1.e-10, .97):
            for k in (1,2,3,7,100,65535,1<<22):
                lo, hi = _lower(x,k), _upper(x,k)
                self.assertLessEqual(Fraction(lo)*k,Fraction(x))
                self.assertGreater(Fraction(math.nextafter(lo,math.inf))*k,Fraction(x))
                self.assertLessEqual(Fraction(x)*k,Fraction(hi))
                self.assertGreater(Fraction(x)*k,Fraction(math.nextafter(hi,0.)))
                self.assertLessEqual(_upper(lo,k),x)

    def test_partial_sums(self):
        # Difference vector (0,1,1,1,1,0) passes the maximum test but
        # fails a larger partial sum when p=X^5-1 and the bound is raised
        # to just over 1/2 after dividing the errors by two.
        p = Product((1,0,0,0,0,1),(0,1,1,1,1,0),1,(0,5))
        with self.assertRaises(ArithmeticError):
            check_all(p,.6,[1])

    def test_complete_solver(self):
        for a in ([1.],[0.,0.,3.],[1.,2.,3.],[-1.,0.,0.,1.],
                  [1.e-308,2.,1.e308], [0,0,1,2,1],
                  [complex(1,-1),0.,2.,0.,1.], [1.,3.,0.,1.,-4.,0.,1.],
                  [math.comb(12,i) for i in range(13)]):
            for b in (34,60):
                t = 2.**-b
                r = solve_uniform(a,t)
                self.assertLessEqual(max(r.uniform,r.normwise,r.envelope),t)
                self.assertEqual(check_list(a,r),len(a)*13)

    def test_direct_proof(self):
        # The tolerance divided by two is smaller than the least subnormal.
        a = [1.,1.,1.]
        r = solve_uniform(a,math.ulp(0.))
        self.assertIsNone(r.factor)
        self.assertEqual(r.uniform,math.ulp(0.))
        self.assertEqual(check_list(a,r),39)

    def test_bad_candidate(self):
        a = [-1.,0.,1.]
        self.assertFalse(verify_uniform(a,[1.,1.]).verified)
        self.assertTrue(verify_uniform(a,[1.,-1.]).verified)
        self.assertTrue(verify_uniform(a,np.array([.5,-.5]),exponents=[1,1]).verified)
        self.assertTrue(verify_uniform(a,np.array([1.,-1.]),low=np.zeros(2)).verified)


if __name__=="__main__":
    unittest.main()
