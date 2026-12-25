"""An inexpensive exact-integer attempt before the subdivision restart.

On a full chart, n = O(L), so a bounded number of all-pairs sweeps fits
the bit bound. Success is decided by n separate root-existence inequalities
and disjointness in the original plane. Iteration need not converge.
"""
from __future__ import annotations

import ctypes as ct
from bisect import bisect_left
from functools import lru_cache
import math
from pathlib import Path

from dyadic_arithmetic import ZERO, div, mul, norm, peak, quotient, times, twiddles


def _start(c, bits):
    """One deterministic starting polygon per segment of the integer hull."""
    hull = []
    for k, z in enumerate(c):
        y = peak(z).bit_length()
        if not y:
            continue
        while len(hull) >= 2:
            j, b = hull[-1]
            i, a = hull[-2]
            if mul(b-a, k-j) > mul(y-b, j-i):
                break
            hull.pop()
        hull.append((k,y))
    width = max(j-i for (i,_), (j,_) in zip(hull,hull[1:]))
    grid = 8 << (width-1).bit_length()
    table = twiddles(grid, bits)
    unit = 1 << bits
    points = []
    for h, ((i,a), (j,b)) in enumerate(zip(hull,hull[1:])):
        n = j-i
        # Piecewise linear interpolation of 2**(-x) on [0,1].
        # Both the direct and reciprocal seeds lie on the smaller side.
        e, r = divmod(abs(a-b), n)
        radius = (unit-div(unit*r,2*n)) >> e
        radius -= max(2,div(radius,16*n))
        if radius <= 0:
            return None
        phase = 2+(5*h)%7
        for k in range(n):
            idx = ((16*k+phase)*grid)//(16*n)
            x, y = table[idx]
            points.append((a > b, (mul(x,radius) >> bits, mul(y,radius) >> bits)))
    return points


def _evaluate(c, z, bits):
    """Simultaneous Horner. Inputs are integer pairs, |z| <= 1 exactly."""
    # A small, ordinary Python product avoids call overhead. The large
    # variant routes through the same integer library as the chart code.
    x, y = z
    a, b = c[-1]
    u = v = 0
    if bits <= 512:
        for k in range(len(c)-2,-1,-1):
            s, t = c[k]
            u, v = a+((x*u-y*v) >> bits), b+((x*v+y*u) >> bits)
            a, b = s+((x*a-y*b) >> bits), t+((x*b+y*a) >> bits)
    else:
        for k in range(len(c)-2,-1,-1):
            s, t = c[k]
            r, i = times((u,v),z,bits)
            u, v = a+r, b+i
            r, i = times((a,b),z,bits)
            a, b = s+r, t+i
    return (a,b), (u,v)


def _step(i, points, value, slope, bits):
    """EA step in the point's chart. Other centers can use either chart."""
    inverse, (x,y) = points[i]
    unit = 1 << bits
    a = b = 0
    for j, (rev, (u,v)) in enumerate(points):
        if i == j:
            continue
        if inverse == rev:
            dx, dy = x-u, y-v
            den = mul(dx,dx)+mul(dy,dy)
            if not den:
                return None
            a += div(dx << (2*bits),den)
            b -= div(dy << (2*bits),den)
        else:
            # 1/(z-1/w) = w/(zw-1). Rounding is harmless for proposals.
            dx, dy = times((x,y),(u,v),bits)
            if dx == unit and dy == 0:
                return None
            r, s = quotient((u,v),(dx-unit,dy),bits)
            a += r
            b += s
    dx, dy = times(value,(a,b),bits)
    d = slope[0]-dx, slope[1]-dy
    if d == ZERO:
        return None
    dx, dy = quotient(value,d,bits)
    x, y = x-dx, y-dy
    if mul(x,x)+mul(y,y) > 1 << (2*bits):
        inverse = not inverse
        x, y = quotient((unit,0),(x,y),bits)
        # A floor just across the unit circle is possible.
        if mul(x,x)+mul(y,y) > 1 << (2*bits):
            x, y = x-(x>0)+(x<0), y-(y>0)+(y<0)
    return inverse, (x,y)


def _certified(z, v, d, n, bits, target):
    # Each complex Horner floor costs <2 units. Since |z|<=1, n
    # additions of this loss suffice in value and n^2 in derivative.
    return (peak(z) > 0 and
            (n*(norm(v)+2*n) << (target+bits)) < mul(peak(z),peak(d)-2*n*n))


def _distinct(centers, target):
    """Disjoint closed squares with half-width 4*2**(-target)*peak."""
    if len(centers) > 32:
        return _sweep(centers, target)
    for j, (x,y) in enumerate(centers):
        r = max(abs(x),abs(y))
        for i in range(j):
            u, v = centers[i]
            if max(abs(x-u),abs(y-v)) << (target-2) <= r+max(abs(u),abs(v)):
                return False
    return True


def _sweep(centers, target):
    """Sweep closed dyadic boxes in O(n log n) exact comparisons.

    An interval [a,b] hits an active interval iff more active intervals
    start at or below b than end strictly below a. Use two Fenwick trees
    for these counts. At equal abscissas insertions precede removals.
    """
    events = []
    ys = []
    for x,y in centers:
        r = max(abs(x),abs(y))
        x <<= target-2
        y <<= target-2
        events.extend(((x-r,0,y-r,y+r),(x+r,1,y-r,y+r)))
        ys.extend((y-r,y+r))
    ys.sort()
    start = [0]*(len(ys)+1)
    end = [0]*len(start)

    def count(tree, i):
        total = 0
        while i:
            total += tree[i]
            i &= i-1
        return total

    def update(tree, i, delta):
        while i < len(tree):
            tree[i] += delta
            i += i & -i

    for _,remove,lo,hi in sorted(events):
        i = bisect_left(ys,lo)+1
        j = bisect_left(ys,hi)+1
        if not remove and count(start,j) > count(end,i-1):
            return False
        delta = -1 if remove else 1
        update(start,i,delta)
        update(end,j,delta)
    return True


@lru_cache(maxsize=1)
def _library():
    import sys
    ext = "dll" if sys.platform == "win32" else "dylib" if sys.platform == "darwin" else "so"
    path = Path(__file__).resolve().parents[1] / "build" / ("libpolyroots_check."+ext)
    try:
        return ct.CDLL(str(path))
    except OSError:
        return None


@lru_cache(maxsize=2)
def _kernel(newton=False):
    """The portable Python recurrence remains available without a build."""
    try:
        lib = _library()
        fn = lib.polyroots_integer_newton if newton else lib.polyroots_integer_disks
    except AttributeError:
        return None
    fn.argtypes = ([ct.c_int]*5 + [ct.c_void_p]*3 + [ct.POINTER(ct.c_int)]
                   + ([ct.c_int] if newton else []))
    fn.restype = ct.c_int
    return fn


def _native(fn, c, points, bits, target, stats, reflect=None):
    """Batch all integer operations, including the root-existence test."""
    n = len(c)-1
    m = len(points)
    size = (max(bits+1, max(map(peak,c)).bit_length())+7)//8
    stride = size+1

    def encode(row):
        return b"".join(abs(x).to_bytes(size,"little")+bytes([x < 0])
                        for pair in row for x in pair)

    coeff = encode(c)
    packed = ct.create_string_buffer(encode(z for _,z in points))
    rev = (ct.c_ubyte*m)(*(b for b,_ in points))
    count = ct.c_int()
    rounds = 48+4*bits.bit_length() if reflect is None else 3+bits.bit_length()
    rc = fn(n,bits,target,stride,rounds,coeff,packed,rev,ct.byref(count),
            *((m,) if reflect is not None else ()))
    stats.sweeps += count.value
    if rc:
        return None
    raw = packed.raw

    def component(j):
        i = j*stride
        v = int.from_bytes(raw[i:i+size],"little")
        return -v if raw[i+size] else v

    centers = []
    for i in range(m):
        z = component(2*i),component(2*i+1)
        x, y = quotient((1 << bits,0),z,bits) if rev[i] else z
        centers.append((x,y))
        if reflect is not None and reflect[i]:
            centers.append((x,-y))
    if len(centers) != n or not _distinct(centers,target):
        return None
    stats.disks = n
    return centers,bits


def _seed(z, bits, correction=0j):
    """Represent a finite nonzero binary64 guess in the smaller chart."""
    unit = 1 << bits
    def fixed(value):
        x, den = value.as_integer_ratio()
        return (x << bits) // den

    x = fixed(z.real)-fixed(correction.real)
    y = fixed(z.imag)-fixed(correction.imag)
    reverse = x*x+y*y > unit*unit
    if reverse:
        x, y = quotient((unit,0),(x,y),bits)
        if x*x+y*y > unit*unit:
            x, y = x-(x>0)+(x<0), y-(y>0)+(y<0)
    return reverse,(x,y)


def _can_batch():
    """The loaded integer kernel decides which vector operations exist."""
    fn = getattr(_library(),"polyroots_integer_has_ifma",None)
    if fn is None:
        return False
    fn.argtypes = []
    fn.restype = ct.c_int
    return bool(fn())


def _parameters(row,bits):
    """Grid for the point and an independent exact common coefficient scale."""
    t = (len(row)-1).bit_length()
    height = max(map(peak,row)).bit_length()
    tau = height-min(peak(row[0]),peak(row[-1])).bit_length()+3
    target = bits+2*t+10
    # The top limb has room for 16 extra bits of input and for
    # the full n^2 derivative growth. Never truncate an input bit.
    width = max(104,target+tau+5,height-16)
    aligned = 52*((width+51)//52)
    if aligned<=312 and _can_batch():
        return target,aligned,aligned+16-height,True
    p = target+t+tau+54
    return target,p,p,False


def refine(a, guesses, bits, corrections=None, *, select=False):
    """Try validated Newton disks for the original polynomial.

    Accept only a complete set of disjoint enclosures. A real input
    permits reflecting a proven disk, including when the native roots
    themselves are not exactly conjugate. This is an optional accelerator.
    """
    from dyadic_restart import _integers
    a = list(map(complex,a))
    if not a or not a[-1] or any(not math.isfinite(u) for z in a for u in (z.real,z.imag)):
        return None
    offset = next(i for i,x in enumerate(a) if x)
    method = select_row if select else _refine_row
    return method(_integers(a[offset:]), guesses, bits, offset,
                  source=a[offset:], corrections=corrections)


def select_row(row, guesses, bits, offset, *, source=None, corrections=None):
    """Use short all-point scans only on degrees O(b + log n + 1)."""
    n = len(row)-1
    if n<1 or not 1<=bits<=1074:
        return None
    if n<=min(4096,16*(bits+128+n.bit_length())):
        params = _parameters(row,bits)
        if n<=1152 or params[-1]:
            answer = _refine_row(row,guesses,bits,offset,source=source,
                                 corrections=corrections,parameters=params)
            if answer is not None or n<16 or (n<=1152 and not params[-1]):
                return answer
    from dyadic_modes import _refine_row as modes
    return modes(row,guesses,bits,offset,source=source,corrections=corrections)


def _refine_row(row, guesses, bits, offset, *, source=None, corrections=None,
                parameters=None):
    """Disks for one exact Gaussian integer row, independent of seed data."""
    from dyadic_restart import _finish, RestartStats
    fn = _kernel(True)
    n = len(row)-1
    if (fn is None or guesses is None or not 1 <= bits <= 1074 or
            not 1 <= n <= 8192):
        return None
    target,p,scale,_ = parameters or _parameters(row,bits)
    real = all(y == 0 for _,y in row)
    seeds = [complex(x) for x in guesses if x]
    if len(seeds)!=n or not all(math.isfinite(v) for x in seeds for v in (x.real,x.imag)):
        return None
    delta = None if corrections is None else corrections(source, seeds)
    if delta is None or len(delta)!=n or not all(
            math.isfinite(u) for z in delta for u in (z.real,z.imag)):
        delta = [0j]*n
    reflect = [False]*n
    if real:
        upper, steps = [], []
        for z,step in zip(seeds,delta,strict=True):
            if abs(z.imag) <= abs(z.real)*2.**-38:
                upper.append(complex(z.real))
                steps.append(complex(step.real))
            elif z.imag > 0:
                upper.append(z)
                steps.append(step)
        mirrors = [bool(z.imag) for z in upper]
        if len(upper)+sum(mirrors) == n:
            seeds, reflect, delta = upper, mirrors, steps
    points = [_seed(z,p,complex(d)) for z,d in zip(seeds,delta,strict=True)]
    c = [(x << scale,y << scale) for x,y in row]
    stats = RestartStats()
    result = _native(fn,c,points,p,target,stats,reflect)
    if result is None:
        return None
    centers, p = result
    return _finish(centers,-p,offset,bits,stats,"integer-newton")


def try_disks(row, work, stats, *, native=True):
    """Return (exact integer pairs, number of fractional bits) or None."""
    n = len(row)-1
    target = work.target+2*work.t+10
    bits = 2*target+work.tau+40
    unit = 1 << bits
    # q changes only the two endpoints. Restoring the original leading
    # coefficient changes every input coefficient relatively by <=2^-b-8.
    step = unit >> (work.target+10)
    c = [(x << bits, y << bits) for x,y in row]
    for k, delta in ((0,4*step), (n,step)):
        x, y = row[k]
        c[k] = mul(x,unit+delta), mul(y,unit+delta)
    oriented = (c,c[::-1])
    points = _start(c,bits)
    if not points:
        return None
    if native and n <= 8192 and bits <= 8192:
        fn = _kernel()
        if fn is not None:
            return _native(fn,c,points,bits,target,stats)
    frozen = [None]*n
    for _ in range(48+4*bits.bit_length()):
        stats.sweeps += 1
        updated = points.copy()
        for i, (rev,z) in enumerate(points):
            if frozen[i] is not None:
                continue
            x, y = z
            if z == ZERO or mul(x,x)+mul(y,y) > unit << bits:
                return None
            v, d = _evaluate(oriented[rev],z,bits)
            if _certified(z,v,d,n,bits,target):
                frozen[i] = quotient((unit,0),z,bits) if rev else z
                continue
            new = _step(i,points,v,d,bits)
            if new is None:
                return None
            updated[i] = new
        if all(frozen):
            if not _distinct(frozen,target):
                return None
            stats.disks = n
            return frozen,bits
        if points == updated:
            break
        points = updated
    return None
