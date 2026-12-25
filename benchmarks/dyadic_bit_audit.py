"""Independent whole-list check in O(n L^2) indexed bits with fast integers.

The source tree stores power sums. Across a separated pair we multiply by
one scaled power and transport a logarithm through a fractional linear map.
Only short integer convolutions, bounded-rounding recurrences and exact
comparisons occur.

Call dyadic_audit.verify_bits to exercise the entire schedule.
"""
from __future__ import annotations

from bisect import bisect_left

from dyadic_arithmetic import ZERO, div, mul, product, quotient, rescale, times
from dyadic_bit_charts import grouped_fourier
from dyadic_logarithm import _Large, _multiply, _normalize
from dyadic_moments import _Panels, _difference, _far
from dyadic_transform import convolve


def _add(out, row):
    for i,(a,b) in enumerate(row):
        x,y = out[i]
        out[i] = x+a,y+b
    return out


def _mulrow(a, b, p):
    return [(x >> p,y >> p) for x,y in convolve(a,b)]


def _factors(points, p):
    """Product of (1-zX) on the fixed grid. The constant is exact."""
    one = 1 << p,0
    rows = [[one,(-a,-b)] for a,b in points]
    if not rows:
        return [one]
    while len(rows)>1:
        new = [_mulrow(rows[i-1],rows[i],p) for i in range(1,len(rows),2)]
        if len(rows)&1:
            new.append(rows[-1])
        rows = new
    return rows[0]


def _solve(rhs, f, p):
    """Overwrite rhs by rhs/f mod X^len(rhs), f[0] = 1."""
    def visit(lo, hi):
        if hi-lo<=1:
            return
        mid = (lo+hi)//2
        visit(lo,mid)
        c = convolve(rhs[lo:mid],f[1:hi-lo])
        for j in range(mid,min(hi,lo+1+len(c))):
            u,v = c[j-lo-1]
            x,y = rhs[j]
            rhs[j] = x-(u >> p),y-(v >> p)
        visit(mid,hi)

    if len(f)>1:
        visit(0,len(rhs))
    return rhs


def _powers(z, k, p):
    """One batch of up to k points. Positive power sums from -F'/F."""
    f = _factors(z,p)
    rhs = [(mul(-j,x),mul(-j,y)) for j,(x,y) in enumerate(f[1:],1)]
    rhs.extend([ZERO]*(k-len(z)))
    return [(len(z) << p,0)]+_solve(rhs,f,p)


def _substitute(row, a, b, p, *, extra=False):
    """Taylor coefficients of H(A/B) or H(A/B)/B through deg H.

    A = a[0]+a[1] X. B = 1+b X. Use homogeneous substitution so
    all intermediate rows have short entries and B(0) stays exact.
    """
    one = 1 << p,0
    ap = {0:[one],1:list(a)}
    bp = {0:[one],1:[one,b]}

    def power(memo, n):
        if n not in memo:
            mid = n//2
            memo[n] = _mulrow(power(memo,mid),power(memo,n-mid),p)
        return memo[n]

    def homogeneous(lo, hi):
        if hi==lo+1:
            return [row[lo]]
        mid = (lo+hi)//2
        low = homogeneous(lo,mid)
        high = homogeneous(mid,hi)
        if b!=ZERO:
            low = _mulrow(low,power(bp,hi-mid),p)
        return _add(_mulrow(high,power(ap,mid-lo),p),low)

    out = homogeneous(0,len(row))
    if b!=ZERO:
        _solve(out,power(bp,len(row) if extra else len(row)-1),p)
    return out


def _remainder(h, points, p):
    """Reduce H modulo the monic panel polynomial by reversed division."""
    if len(h)<=len(points):
        return h
    f = _factors(points,p)
    top = _solve(h[:len(points)-1:-1],f,p)
    prod = _mulrow(top[::-1],f[::-1],p)
    return [_difference(z,v) for z,v in zip(h[:len(points)],prod)]


def _evaluate(row, z, p):
    a = row[-1]
    for j in range(len(row)-2,-1,-1):
        x,y = times(a,z,p)
        a = x+row[j][0],y+row[j][1]
    return a


def _key(z, p):
    """Quantized monotone direction in [0,4), starting at the real axis."""
    x,y = z
    if not y:
        return 0 if x>=0 else 2 << p
    if y>0:
        if x>0:
            return div(y << p,x+y)
        return (1 << p)+div(-x << p,y-x)
    if x<0:
        return (2 << p)+div(-y << p,-x-y)
    return (3 << p)+div(x << p,x-y)


def _scaled_product(a, b, p):
    x,e = a
    y,f = b
    return _normalize(product(x,y),e+f-2*p,p)


def _scaled_power(z, count, p):
    """z^count. Each occurrence pays for at most one expanded roundoff."""
    cur = _normalize(z,-p,p)
    out = (1 << p,0),0
    while count:
        if count&1:
            out = _scaled_product(out,cur,p)
        count >>= 1
        if count:
            cur = _scaled_product(cur,cur,p)
    return out


class _Exponential:
    """Evaluate exp on the p-grid using one scaled product per digit.

    There is no range or complex branch assumption. Keep separate
    real/imaginary and positive/negative bases, building on first use.
    """
    def __init__(self, p):
        self.p = p
        self.guard = 2*p+8
        self.width = max(1,p.bit_length()//2)
        self.tables = {}

    def _lookup(self, axis, sign, i, digit):
        g = self.guard
        key = axis,sign
        if key not in self.tables:
            x = sign << (g-self.p)
            u = 1 << g
            seed = (u,x) if axis else (u+x,0)
            self.tables[key] = [[((u,0),0),(seed,0)]]
        rows = self.tables[key]
        while len(rows)<=i:
            v = rows[-1][1]
            for _ in range(self.width):
                v = _scaled_product(v,v,g)
            rows.append([rows[-1][0],v])
        row = rows[i]
        while len(row)<=digit:
            row.append(_scaled_product(row[-1],row[1],g))
        return row[digit]

    def __call__(self, value):
        g = self.guard
        out = (1 << g,0),0
        for axis,x in enumerate(value):
            sign = -1 if x<0 else 1
            x = abs(x)
            i = 0
            while x:
                digit = x&((1 << self.width)-1)
                if digit:
                    out = _scaled_product(out,self._lookup(axis,sign,i,digit),g)
                i += 1
                x >>= self.width
        return _normalize(out[0],out[1]-g,self.p)


class _BitGrid(_Panels):
    """Bit-efficient two-tree check. A leaf has O(K/log K) targets."""

    def _precision(self):
        return 10*self.k+8*self.t+10*self.k.bit_length()+100

    def __init__(self,n,t,tau,b):
        super().__init__(n,t,tau,b)
        d = self.k.bit_length()
        self.small = self.source_cutoff = (self.k+d-1)//d
        self.cache_from = self.k
        self.exp = _Exponential(self.p)
        self.keys = [_key(z,self.p) for z in self.w]
        self.ordered = []
        self.direct = self.pairs = self.unbatched = self.translations = 0

    def _sector(self, z):
        """Quantized search, one exact comparison resolves a tied key."""
        key = _key(z,self.p)
        i = bisect_left(self.keys,key)
        if i==self.m or self.keys[i]!=key:
            return i-1
        x,y = self.w[i]
        return i if mul(x,z[1])>=mul(y,z[0]) else i-1

    @staticmethod
    def _outside(delta, half_shift):
        """An octagon inside |v|<1/2 containing |v|<=0.42."""
        x,y = abs(delta[0]),abs(delta[1])
        radius = 2 << half_shift
        return 50*max(x,y)>21*radius or 5*(x+y)>3*radius

    def _batches(self, points):
        out = [ZERO]*(self.k+1)
        for j in range(0,len(points),self.k):
            _add(out,_powers(points[j:j+self.k],self.k,self.p))
        return out

    def _moments(self, block, offset):
        # Do not retain K numbers in every small panel or pass all of its
        # points down as separate copies. There are only O(log log K)
        # such levels, with O(1) panel interactions per point per level.
        if block.moments is not None:
            return block.moments
        if (self.m >> (offset+3)) < self.cache_from:
            return self._batches([rescale(_difference(self.ordered[i],block.center),offset)
                                  for i in range(block.first,block.end)])
        local = [rescale(_difference(self.ordered[i],block.center),offset)
                 for i in range(block.ungrouped,block.end)]
        out = self._batches(local)
        del local
        half = self.unit >> 1,0
        for child in block.children:
            a,b = rescale(_difference(child.center,block.center),offset)
            row = self._moments(child,offset+1)
            part = _substitute(row,[ZERO,half],(-a,-b),self.p,extra=True)
            _add(out,part)
            self.translations += 1
        block.moments = out
        return block.moments

    def _across(self, block, w, offset):
        """d log(1+wX) - sum M_r/r * (w/(1+wX))^r, including X^0."""
        moments = self._moments(block,offset)
        source = [ZERO]+[(div(-x,j),div(-y,j))
                         for j,(x,y) in enumerate(moments[1:],1)]
        out = _substitute(source,[w,ZERO],w,self.p)
        d = block.end-block.first
        v = self.unit,0
        for j in range(1,self.k+1):
            v = times(w,v,self.p)
            r = j if j&1 else -j
            x,y = out[j]
            out[j] = x+div(mul(d,v[0]),r),y+div(mul(d,v[1]),r)
        return out

    def _leaf(self, first, length, c, offset, h, base, points):
        self.direct += length*len(points)
        if h is not None:
            t = [rescale(_difference(z,c),offset)
                 for z in self.w[first:first+length]]
            row = _remainder(h,t,self.p)
        for i in range(length):
            val = base
            if h is not None:
                e = self.exp(_evaluate(row,t[i],self.p))
                val = _scaled_product(val,e,self.p)
            for z in points:
                val = _multiply(val,_difference(self.w[first+i],z),self.p)
            v,f = val
            if f>self.limit:
                raise _Large
            self.values[first+i] = rescale(v,f)

    def _target(self, first, length, offset, base, h, groups, raw):
        p = self.p
        c = self.w[first+length//2]
        if length<=self.small:
            points = list(raw)
            for block in groups:
                points.extend(self.ordered[block.first:block.end])
            self._leaf(first,length,c,offset,h,base,points)
            return
        subgroups,near,individual = [],[],[]
        radius = 1 << (p-offset),0
        for z in raw:
            delta = _difference(c,z)
            if not _far(delta,p-offset+1):
                near.append(z)
                continue
            base = _multiply(base,delta,p)
            individual.append(quotient(radius,delta,p))
            self.unbatched += 1
        if individual:
            if h is None:
                h = [ZERO]*(self.k+1)
            for j,(x,y) in enumerate(self._batches(individual)[1:],1):
                r = j if j&1 else -j
                h[j] = h[j][0]+div(x,r),h[j][1]+div(y,r)
            individual.clear()
        for block in groups:
            delta = _difference(c,block.center)
            if not _far(delta,p-offset+2):
                subgroups.extend(block.children)
                near.extend(self.ordered[block.ungrouped:block.end])
                continue
            self.pairs += 1
            power = _scaled_power(delta,block.end-block.first,p)
            base = _scaled_product(base,power,p)
            row = self._across(block,quotient(radius,delta,p),offset)
            h = row if h is None else _add(h,row)
        half = length//2
        for i in (first,first+half):
            child = None
            if h is not None:
                a = rescale(_difference(self.w[i+half//2],c),offset)
                child = _substitute(h,[a,(self.unit >> 1,0)],ZERO,p)
            self._target(i,half,offset+1,base,child,subgroups,near)

    def _transform(self, conjugate):
        return grouped_fourier(self.values.copy(),conjugate,self.p,self.k)
