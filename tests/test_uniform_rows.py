"""Compare per-row bounds and their combined certificate to exact arithmetic."""
from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"benchmarks"))

from exact_certificate import reconstruct
from uniform_audit import check_all
from uniform_rows import _library, row_certificate


def reference(a, proof):
    """Brute-force integer columns, filling the assignment matrix explicitly."""
    n = len(a)-1
    unit = Fraction(2)**(math.frexp(float(max(proof.upper)))[1]-24)
    d = [math.ceil(Fraction(float(t))/unit) for t in proof.upper]
    best = sum(d)
    f = list(map(int,proof.floors))
    g = [math.frexp(float(max(abs(c.real),abs(c.imag))))[1]-1
         if c else -(1<<30) for c in a]
    for threshold in range(15):
        anchors = [i for i in range(n+1) if f[i]-g[i] <= threshold]
        m = [[0]*(n+1) for _ in range(n+1)]
        for i in range(n+1):
            if i in anchors:
                m[i][i] = d[i] << (f[i]-g[i])
                continue
            l = max(j for j in anchors if j<i)
            r = min(j for j in anchors if j>i)
            for j,h in ((l,r-i),(r,i-l)):
                shift = f[j]-g[j] + int(j not in (0,n) and f[j]<max(f))
                m[i][j] = math.ceil(Fraction(d[i]*h,r-l)) << shift
        best = min(best,max(max(map(sum,m)),max(map(sum,zip(*m)))))
    return unit*best


class RowBound(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if _library() is None or row_certificate([1.,1.],np.array([-1.])) is None:
            raise unittest.SkipTest("build the optional FMA rows helper with make rows")

    def validate(self,a,z,e=None):
        a = np.asarray(a,dtype=complex)
        self.assertEqual(a[-1],1.)
        proof = row_certificate(a,z,exponents=e)
        self.assertIsNotNone(proof)
        product = reconstruct(a,z,exponents=e)
        scale = (product.squares[-1].bit_length()-1)//2
        self.assertEqual(product.squares[-1],1<<(2*scale))
        for j,x in enumerate(product.errors):
            up = Fraction(float(proof.upper[j]))
            upper = up * Fraction(2)**(int(proof.floors[j])+scale+product.power)
            self.assertLessEqual(x,upper**2)
        self.assertEqual(Fraction(proof.bound),reference(a,proof))
        self.assertLess(proof.bound,1.)
        check_all(product,proof.bound,[Fraction(2)**j for j in (-800,-40,-1,0,1,40,800)])

    def test_exact_bounds_random_and_tilted(self):
        rng = np.random.default_rng(729165)
        for n in (1,2,3,4,5,9,12,16,23,32):
            for power in (-15,0,15):
                roots = (rng.normal(size=n)+1j*rng.normal(size=n))*2.**power
                row = np.poly(roots)[::-1]
                self.validate(row,roots)
                # The rounded polynomial need not be the nearest input to this list.
                roots[0] *= 1.+3.e-9j
                self.validate(row,roots)

    def test_holes_and_endpoints(self):
        for n in (2,3,5,8,12,24,40):
            roots = np.exp(2j*np.pi*np.arange(n)/n)
            for power in (-20,0,20):
                row = [-2.**(n*power)]+[0.]*(n-1)+[1.]
                self.validate(row,roots,np.full(n,power))

    def test_scales_subnormals(self):
        for e in (-1074,-995,-100,0,555,1023):
            a = [-2.**e,1.]
            self.validate(a,np.array([1.]),np.array([e]))
        self.validate([2.**-1000,-2.**900,1.],np.ones(2),np.array([900,-1900]))

    def test_invalid(self):
        for z in (np.array([np.nan]),np.array([np.inf]),np.zeros(1),[1.],np.ones(2),
                  np.ones(1,dtype=object)):
            self.assertIsNone(row_certificate([1,1],z))
        for e in (np.array([1<<17]),np.array([2.]),np.array([[1]])):
            self.assertIsNone(row_certificate([1,1],np.array([1.]),exponents=e))
        for a in ([0.,1.],[1.,0.],[math.nan,1.],[1.,-math.inf]):
            self.assertIsNone(row_certificate(a,np.array([1.])))


if __name__=="__main__":
    unittest.main()
