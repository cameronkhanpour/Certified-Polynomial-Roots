"""Independent integer audit using two trees on the Fourier grid.

Every far interaction uses a single table of translated power sums.
A fixed root order or a separation condition on the input is unnecessary.

"""
from __future__ import annotations

from dataclasses import dataclass

from dyadic_arithmetic import ZERO, div, mul, quotient, rescale, times
from dyadic_logarithm import _Grid


def _difference(z, u):
    return z[0]-u[0], z[1]-u[1]


def _far(v, shift):
    """Return |v| >= 2**shift, with no square root."""
    x,y = v
    return mul(x,x)+mul(y,y) >= 1 << (2*shift)


def _add_powers(out, v, p):
    """Accumulate positive powers of a grid point. Entry zero is separate."""
    a = v
    for j in range(1,len(out)):
        if j>1:
            a = times(a,v,p)
        x,y = out[j]
        out[j] = x+a[0], y+a[1]


def _up(out, source, delta, p):
    """Moments about a child center to those about its parent.

    Row j is (delta+X/2)^j. Rounding occurs in the recurrence, not
    in the definition of the points or in their angular assignment.
    """
    n = len(source)
    row = [(1<<p,0)]+[ZERO]*(n-1)
    for j in range(1,n):
        x,y = out[j]
        for r in range(j,-1,-1):
            a,b = times(row[r],delta,p)
            if r:
                a += row[r-1][0] >> 1
                b += row[r-1][1] >> 1
            row[r] = (a,b)
            u,v = times(row[r],source[r],p)
            x += u
            y += v
        out[j] = (x,y)


def _across(out, source, w, p):
    """Add sums of (R/(c-z))^j from a separated source group.

    binom(j+r-1,r)*w^(j+r) is generated with a contractive Pascal
    recurrence. No factorials, high powers or packed integers are needed.
    """
    row = [(1<<p,0)]+[ZERO]*(len(source)-1)
    for j in range(1,len(out)):
        x,y = out[j]
        for r,z in enumerate(source):
            a,b = row[r]
            if r:
                a += row[r-1][0]
                b += row[r-1][1]
            row[r] = times((a,b),w,p)
            u,v = times(row[r],z,p)
            x += u
            y += v
        out[j] = x,y


def _down(source, delta, p):
    """Compose the target expansion with delta+X/2 by Horner."""
    out = [source[-1]]+[ZERO]*(len(source)-1)
    for j in range(1,len(source)):
        for r in range(j,0,-1):
            x,y = times(out[r],delta,p)
            out[r] = x+(out[r-1][0]>>1), y+(out[r-1][1]>>1)
        x,y = times(out[0],delta,p)
        a,b = source[-1-j]
        out[0] = x+a,y+b
    return out


@dataclass(slots=True)
class _Block:
    center: tuple[int,int]
    first: int
    ungrouped: int
    end: int
    children: list
    moments: list | None = None


class _Panels(_Grid):
    """Partition the sources and follow matching panels in two trees."""

    _outside = staticmethod(_far)

    def _source(self, first, length, offset, points):
        """Keep near-unit sources in their unique angular sector.

        The points not enclosed by this disk are returned to the parent.
        All members of a block occupy one consecutive slice of ordered.
        """
        c = self.w[first+length//2]
        start = len(self.ordered)
        left, right, outside, children = [],[],[],[]
        for j,z in points:
            if self._outside(_difference(z,c),self.p-offset-1):
                outside.append(z)
            else:
                (left if j<first+length//2 else right).append((j,z))
        # Ownership transfers once. Release the parent before descent
        # so coincident sources do not need one list per level.
        points.clear()
        if not left and not right:
            return None,outside
        raw = []
        if length <= self.source_cutoff:
            raw.extend(z for _,z in left)
            raw.extend(z for _,z in right)
        else:
            for i,items in ((first,left),(first+length//2,right)):
                if items:
                    block,direct = self._source(i,length//2,offset+1,items)
                    if block is not None:
                        children.append(block)
                    raw.extend(direct)
        own = len(self.ordered)
        self.ordered.extend(raw)
        return _Block(c,start,own,len(self.ordered),children),outside

    def visit(self, first, length, base, h, sources):
        self.ordered.clear()
        tags = [(self._sector(z),z) for z in sources]
        block,raw = self._source(first,length,-3,tags)
        self._target(first,length,-3,base,h,[] if block is None else [block],raw)


class _Moments(_Panels):
    """No long convolution. K terms, O(n/K) target and source groups."""

    def _precision(self):
        # Stable triangular recurrences on disks. In particular the
        # inverse of a full batch product never has to be formed.
        return self.budget+4*self.t+4*self.k.bit_length()+24

    def __init__(self,n,t,tau,b, *, native=True):
        super().__init__(n,t,tau,b)
        self.small = self.k
        self.ordered = []
        self.pairs = 0
        self.translations = 0
        self.unbatched = 0
        self.direct = 0
        self.group_floor = max(2,self.k//4)
        self.accelerator = None
        if native:
            import dyadic_pascal
            if dyadic_pascal.kernels() is not None:
                self.accelerator = dyadic_pascal
        self.native_calls = 0

    @property
    def source_cutoff(self):
        return self.small

    def _series(self, op, data, out=None):
        """Disjoint contributions are added exactly on the common grid."""
        if self.accelerator is not None:
            result = self.accelerator.series(op,data,self.k,self.p)
            if result is not None:
                self.native_calls += 1
                if op==3:
                    return result
                for j,(a,b) in enumerate(result):
                    x,y = out[j]
                    out[j] = x+a,y+b
                return
        if op==0:
            for z in data:
                _add_powers(out,z,self.p)
        elif op==1:
            _up(out,data[1:],data[0],self.p)
        elif op==2:
            _across(out,data[1:],data[0],self.p)
        elif op==3:
            return _down(data[1:],data[0],self.p)
        else:
            raise ValueError("unknown moment recurrence")

    def _sector(self,z):
        """Bracket the angle on the actual grid using integer cross products."""
        x,y = z
        lo,hi = (0,self.m//2) if y>=0 else (self.m//2,self.m)
        if not y:
            return 0 if x>=0 else self.m//2
        while lo+1<hi:
            j = (lo+hi)//2
            a,b = self.w[j]
            if mul(a,y)>=mul(b,x):
                lo = j
            else:
                hi = j
        return lo

    def _moments(self, block, offset):
        """Build the source expansion once, on first use."""
        if block.moments is None:
            out = [ZERO]*(self.k+1)
            out[0] = (block.end-block.first)<<self.p,0
            if block.ungrouped<block.end:
                local = [rescale(_difference(self.ordered[i],block.center),offset)
                         for i in range(block.ungrouped,block.end)]
                self._series(0,local,out)
                del local
            for child in block.children:
                delta = rescale(_difference(child.center,block.center),offset)
                self._series(1,[delta]+self._moments(child,offset+1),out)
                self.translations += 1
            block.moments = out
        return block.moments

    def _target(self, first, length, offset, base, h, groups, raw):
        from dyadic_logarithm import _multiply
        p = self.p
        c = self.w[first+length//2]
        if length<=self.small:
            points = list(raw)
            for block in groups:
                points.extend(self.ordered[block.first:block.end])
            self.direct += length*len(points)
            if self.accelerator is not None:
                result = self.accelerator.leaf(self,first,length,c,offset,h,base,points)
                if result is not None:
                    self.values[first:first+length] = result
                    self.native_calls += 1
                    return
            for j in range(first,first+length):
                self._value(j,c,offset,h,base,points)
            return
        subgroups, near = [],[]
        radius = (1 << (p-offset),0)
        out = None
        individual = []
        for z in raw:
            delta = _difference(c,z)
            if not _far(delta,p-offset+1):
                near.append(z)
                continue
            base = _multiply(base,delta,p)
            individual.append(quotient(radius,delta,p))
            self.unbatched += 1
        for block in groups:
            delta = _difference(c,block.center)
            if not _far(delta,p-offset+2):
                subgroups.extend(block.children)
                near.extend(self.ordered[block.ungrouped:block.end])
                continue
            if out is None:
                out = [ZERO]*(self.k+1)
            batch = block.end-block.first>=self.group_floor
            for i in range(block.first,block.end):
                d = _difference(c,self.ordered[i])
                base = _multiply(base,d,p)
                if not batch:
                    individual.append(quotient(radius,d,p))
                    self.unbatched += 1
            if batch:
                self.pairs += 1
                w = quotient(radius,delta,p)
                self._series(2,[w]+self._moments(block,offset),out)
        if individual:
            if out is None:
                out = [ZERO]*(self.k+1)
            self._series(0,individual,out)
            individual.clear()
        if out is not None:
            h = [ZERO]*(self.k+1) if h is None else h
            for j in range(1,self.k+1):
                sign = j if (j&1) else -j
                x,y = out[j]
                h[j] = h[j][0]+div(x,sign), h[j][1]+div(y,sign)
        half = length//2
        for i in (first,first+half):
            child = None
            if h is not None:
                delta = rescale(_difference(self.w[i+half//2],c),offset)
                child = self._series(3,[delta]+h)
            self._target(i,half,offset+1,base,child,subgroups,near)
