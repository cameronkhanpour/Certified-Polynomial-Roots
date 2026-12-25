"""Fixed-grid Fourier–Taylor refinement for a seeded, simple root set.

The angular FFT and every local Newton disk use exact integers with
explicit floor operations. Failed attempts never change the coefficients
or the seeds of the next recovery method.
"""
from dataclasses import dataclass
import ctypes as ct
import math

from dyadic_arithmetic import peak, product, quotient, rescale, twiddles
from dyadic_disks import _distinct, _library
from dyadic_restart import RestartStats, _finish, _integers


@dataclass(frozen=True, slots=True)
class ModePlan:
    stop: int            # highest retained frequency
    order: int           # angular transform size, zero for a direct slice
    radial: int          # radius times order
    degree: int          # local polynomial degree
    precision: int       # grid bits
    accuracy: int        # uniform absolute function error 2^-accuracy
    radius: int          # absolute inclusion radius 2^-radius
    guard: int           # direct disk margin 2^-guard or 0 for no margin


def _degree(n, order, central, accuracy, t):
    """Bound the omitted binomial modes on the entire unit disk."""
    # For each term k, binom(k,j) H^j <= (4*n/order)^j/j!.
    # Beyond a ratio of 1/2, twice the first omitted bound suffices.
    # On interior rings summing first over k also gives a (2/3)^j bound.
    end = n if central else min(n,2*(accuracy+t+8))
    tail = 1 << (accuracy+t+7)
    for j in range(1,end+1):
        den = order*j
        tail = (tail*4*n+den-1)//den
        if tail <= 1 and den >= 8*n:
            return max(1,j-1)
    return end


def _plan(n, tau, bits, scale, central, count, *, force_fft=False):
    """Choose full, short or transformed models for one orientation."""
    t = n.bit_length()
    radius = bits+2*t+10+tau+5
    accuracy = radius+t+58
    stop = n if central else min(n,(7*(accuracy+t+6)*scale+9)//10)
    order = scale if central else 2*scale
    radial = order if central else order-6
    degree = _degree(stop,order,central,accuracy,t)
    price = degree*(stop+order*order.bit_length())
    # Direct points are profitable on sparsely occupied interior rings.
    # Always meter the work. For band scales s the sum of retained
    # frequencies is O(n), and each degree is O(b+tau+log(n)).
    if not central and (scale < 8 or (not force_fft and count*stop*8 <= price)):
        return ModePlan(stop,0,0,stop,accuracy+2*t+16,accuracy,radius,
                        scale.bit_length()-1 if stop<n else 0)
    inflation = (6*stop+radial-1)//radial
    return ModePlan(stop,order,radial,degree,accuracy+2*t+16+inflation,
                    accuracy,radius,0)


def _modes_kernel():
    try:
        func = _library().polyroots_integer_modes
    except AttributeError:
        return None
    func.argtypes = [ct.c_void_p]*7
    func.restype = ct.c_int
    return func


def _bytes(row, size):
    return b"".join(abs(x).to_bytes(size,"little")+bytes([x<0]) for z in row for x in z)


def _decode(data, size):
    step = size+1

    def read(i):
        v = int.from_bytes(data[i:i+size],"little")
        return -v if data[i+size] else v

    return [(read(i),read(i+step)) for i in range(0,len(data),2*step)]


def _evaluate(fn, plan, coeff, table, sectors, guesses, *, trace=False):
    """The native kernel accepts ascending occupied sectors."""
    m, p, d = plan.order,plan.precision,plan.degree
    if len(coeff) != plan.stop+1 or len(table) != m or len(guesses)!=len(sectors):
        raise ValueError("invalid mode buffer lengths")
    # Normally only coefficients, points and unit directions are encoded.
    # Trace mode exports the larger internal coefficients for tests.
    size = (p+(p-plan.accuracy if trace else 0)+15)//8
    params = (ct.c_int*11)(plan.stop,p,size+1,m,plan.radial,d,plan.radius,
                            plan.accuracy,plan.guard,3+p.bit_length(),len(sectors))
    data = ct.create_string_buffer(_bytes(guesses,size))
    debug = None
    if trace:
        debug = ct.create_string_buffer(2*(size+1)*(d+1)*len(set(sectors)))
    steps = ct.c_int()
    rc = fn(params,_bytes(coeff,size),_bytes(table,size),
            (ct.c_int*len(sectors))(*sectors),data,ct.byref(steps),debug)
    if rc:
        if rc == -1:
            raise MemoryError("integer mode allocation failed")
        return None
    if trace:
        return _decode(debug.raw,size)
    return _decode(data.raw[:-1],size),steps.value


def _coordinates(z, m):
    """A possibly inaccurate sector and seed, never used as a bound."""
    phase = math.atan2(z.imag,z.real)
    q = round(phase*m/math.tau) % m
    return q


def _collect(guesses, n, real, top, source, corrections):
    seeds = [complex(z) for z in guesses if z]
    if len(seeds) != n or not all(math.isfinite(abs(z)) and 2.**-250 <= abs(z) <= 2.**250
                                 for z in seeds):
        return None
    steps = None if corrections is None else corrections(source,seeds)
    if steps is None or len(steps)!=n or any(not math.isfinite(abs(complex(q))) for q in steps):
        steps = [0j]*n
    mirror = False
    if real:
        upper = [complex(z.real) if abs(z.imag) <= abs(z.real)*2.**-38 else z
                 for z in seeds]
        if sum(z.imag > 0 for z in upper) == sum(z.imag < 0 for z in upper):
            steps = [q if z.imag else complex(q.real) for z,q in zip(upper,steps,strict=True)
                     if z.imag>=0]
            seeds = [z for z in upper if z.imag>=0]
            mirror = True

    bands = {}
    for z,q in zip(seeds,steps,strict=True):
        r = abs(z)
        central = abs(r-1)*top <= 2
        reverse = not central and r > 1.
        w = 1/z if reverse else z
        scale = top
        if not central:
            while scale>4 and (1-abs(w))*scale > 4:
                scale //= 2
        records = bands.setdefault((scale,central,reverse),[])
        records.append((z,complex(q),mirror and z.imag!=0))
    return bands


def _process(fn, row, height, plan, records, reverse, precision, stats):
    m, p = plan.order,plan.precision
    if p > 16384 or m > (1<<20):
        return None
    coeff = [rescale(row[-k-1 if reverse else k],p-height) for k in range(plan.stop+1)]
    table = twiddles(m,p) if m else []
    work = []

    def fixed(x):
        num,den = x.as_integer_ratio()
        return (num<<p)//den

    for z,delta,mirror in records:
        k = _coordinates(1/z if reverse else z,m) if m else 0
        # Compute the local center without a second binary64 rounding.
        # The proposed correction contributes low bits if it is accurate.
        v = fixed(z.real)-fixed(delta.real),fixed(z.imag)-fixed(delta.imag)
        if reverse:
            if not peak(v):
                return None
            v = quotient((1<<p,0),v,p)
        if m:
            x,y = table[k]
            q,h = rescale(product(v,(x,-y)),m.bit_length()-1-p)
            v = (q-(plan.radial<<p))>>2,h>>2
        if peak(v) > 1<<p:
            return None
        work.append((k,v,mirror))
    work.sort(key=lambda v:v[0])
    sectors, guesses, _ = zip(*work,strict=True)
    result = _evaluate(fn,plan,coeff,table,sectors,guesses)
    if result is None:
        return None
    points, rounds = result
    stats.sweeps = max(stats.sweeps,rounds)
    stats.models += 1+sum(x!=y for x,y in zip(sectors,sectors[1:]))
    out = []
    for (x,y),(k,_,mirror) in zip(points,work,strict=True):
        if m:
            # z = omega * (radial + 4*v) / m
            u = product(table[k],((plan.radial<<p)+4*x,4*y))
            x,y = rescale(u,-p-(m.bit_length()-1))
        if not (x or y):
            return None
        if reverse:
            a,b = quotient((1<<p,0),(x,y),precision)
        else:
            a,b = rescale((x,y),precision-p)
        out.append((a,b))
        if mirror:
            out.append((a,-b))
    return out


def refine(a, guesses, bits, *, corrections=None, frequency=None, force_fft=False):
    """Try original-input disks using shared angular Taylor models.

    Accept any full list of guesses. Missing, inaccurate or duplicate
    guesses may cause a refusal. An optional frequency parameter changes
    the permitted terms per angular grid point, within the linear budget.
    """
    a = list(map(complex,a))
    if not a or not a[-1] or any(not math.isfinite(v) for z in a for v in (z.real,z.imag)):
        return None
    offset = next(i for i,x in enumerate(a) if x)
    return _refine_row(_integers(a[offset:]), guesses, bits, offset,
                       source=a[offset:], corrections=corrections,
                       frequency=frequency, force_fft=force_fft)


def _refine_row(row, guesses, bits, offset, *, source=None, corrections=None,
                frequency=None, force_fft=False):
    """Disks for one exact Gaussian integer row, independent of seed data."""
    fn = _modes_kernel()
    n = len(row)-1
    if (fn is None or guesses is None or not 1 <= bits <= 1074 or
            not 16 <= n <= (1<<20)):
        return None
    height = max(map(peak,row)).bit_length()
    tau = height-min(peak(row[0]),peak(row[-1])).bit_length()+3
    t = n.bit_length()
    target = bits+2*t+10
    precision = target+tau+24
    length = bits+tau+t+16
    if frequency is None:
        # Limit the number of independent expansions. The Cauchy bound
        # on the central band lets several nearby roots share one model.
        frequency = max(length//128, min(length,8 if n < 8192 else 16))
    if not max(1,length//128) <= frequency <= length:
        raise ValueError("frequency outside the angular budget")
    top = 1 << max(5,((n-1)//frequency).bit_length())
    bands = _collect(guesses,n,all(y==0 for _,y in row),top,source,corrections)
    if bands is None:
        return None
    stats = RestartStats()
    centers = []
    for (scale,central,reverse),records in bands.items():
        plan = _plan(n,tau,bits,scale,central,len(records),force_fft=force_fft)
        found = _process(fn,row,height,plan,records,reverse,precision,stats)
        if found is None:
            return None
        centers.extend(found)
    if len(centers)!=n or not _distinct(centers,target):
        return None
    stats.disks = n
    return _finish(centers,-precision,offset,bits,stats,"integer-modes")
