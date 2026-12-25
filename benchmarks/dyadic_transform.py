"""Exact convolutions on short signed Gaussian integer vectors.

All operands have O(L) bits in the multiscale search. No assumption of
a prime modulus, precomputed table, or unit-cost long packed multiply.

"""
from __future__ import annotations

from dyadic_arithmetic import ZERO, div, mul, peak, product


def _fft(a, bits, inverse=False):
    """In-place radix-two DFT modulo 2^bits+1, inputs reduced.

    A twiddle multiplies by a power of two. The inverse scales each
    result by the inverse of the transform length via the same identity.
    """
    m = len(a)
    base = 1 << bits
    modulus,mask = base+1, base-1
    j = 0
    for i in range(1,m):
        h = m//2
        while j & h:
            j ^= h
            h //= 2
        j ^= h
        if i<j:
            a[i],a[j] = a[j],a[i]
    h = 1
    while h < m:
        step = bits//h
        for i in range(0,m,2*h):
            for j in range(h):
                u,v = a[i+j],a[i+j+h]
                if j:
                    shift = j*step
                    if inverse:
                        t = v << (bits-shift)
                        v = (t >> bits)-(t & mask)
                    else:
                        t = v << shift
                        v = (t & mask)-(t >> bits)
                    if v<0:
                        v += modulus
                x,y = u+v,u-v
                a[i+j] = x-modulus if x>=modulus else x
                a[i+j+h] = y+modulus if y<0 else y
        h *= 2
    if inverse:
        k = m.bit_length()-1
        for j,t in enumerate(a):
            v = (t>>k)-((t & (m-1)) << (bits-k))
            if v<0:
                v += modulus
            a[j] = v-modulus if v>base//2 else v


def _transform(a, m, bits):
    modulus = (1 << bits)+1
    x,y = [0]*m,[0]*m
    for j,(u,v) in enumerate(a):
        x[j] = u+modulus if u<0 else u
        y[j] = v+modulus if v<0 else v
    _fft(x,bits)
    _fft(y,bits)
    return x,y


def convolve(a, b):
    """Exact convolution in O(k log(k+1)) short operations."""
    if not a or not b:
        return []
    length = len(a)+len(b)-1
    if min(len(a),len(b))<=8:
        out = [ZERO]*length
        for j,z in enumerate(a):
            if z == ZERO:
                continue
            for i,w in enumerate(b):
                u,v = product(z,w)
                x,y = out[j+i]
                out[j+i] = x+u,y+v
        return out
    m = 1 << (length-1).bit_length()
    high = max(map(peak,a)).bit_length()
    other = high if a is b else max(map(peak,b)).bit_length()
    width = high+other+min(len(a),len(b)).bit_length()+4
    bits = m*((width+m-1)//m)
    mask = (1 << bits)-1
    modulus = mask+2
    x,y = _transform(a,m,bits)
    s,t = (x,y) if a is b else _transform(b,m,bits)
    for i in range(m):
        u,v = product((x[i],y[i]),(s[i],t[i]))
        x[i] = ((u & mask)-(u >> bits)) % modulus
        y[i] = ((v & mask)-(v >> bits)) % modulus
    _fft(x,bits,True)
    _fft(y,bits,True)
    return list(zip(x[:length],y[:length]))


def _corner(z, sx, sy):
    a,b = z
    return sx*a-sy*b, sy*a+sx*b


def step(v, sx, sy, keep, multiply=convolve):
    """Translate by (sx+i sy+128 X)/256 and floor once per coefficient."""
    d = len(v)-1
    if d<=16:
        out = [v[-1]]
        for i in range(d-1,-1,-1):
            x,y = v[i]
            n = 8*(d-i)
            a,b = x<<n,y<<n
            row = []
            for z in out:
                x,y = _corner(z,sx,sy)
                row.append((a+x,b+y))
                a,b = z[0]<<7,z[1]<<7
            if len(row)<keep:
                row.append((a,b))
            out = row
    else:
        # Clear 256^d first. A merge then just multiplies the upper
        # half by a power of (sx+i sy+128 X) and adds the lower half.
        blocks = [[(x << (8*(d-j)),y << (8*(d-j)))] for j,(x,y) in enumerate(v)]
        power = [(sx,sy),(128,0)]
        while len(blocks)>1:
            next_blocks = []
            for i in range(0,len(blocks)-1,2):
                a = blocks[i]
                b = multiply(power,blocks[i+1])[:keep]
                for j,(x,y) in enumerate(a):
                    u,w = b[j]
                    b[j] = u+x,w+y
                next_blocks.append(b)
            if len(blocks)&1:
                next_blocks.append(blocks[-1])
            blocks = next_blocks
            if len(blocks)>1:
                power = convolve(power,power)[:keep]
        out = blocks[0]
    return [(x >> (8*d),y >> (8*d)) for x,y in out[:keep]]


def jump(v, x, y, depth, keep, multiply=convolve):
    """Translate to a descendant by (x+i y)/2^(depth+7)+X/2^depth.

    The depth schedule ensures that d*depth and log2(d!) are O(L).
    """
    d = len(v)-1
    fac = [1]
    for j in range(1,d+1):
        fac.append(mul(fac[-1],j))
    a = [(mul(z[0],f),mul(z[1],f)) for z,f in zip(v,fac)]
    b = []
    u = 1,0
    for j in range(d+1):
        ratio = div(fac[d],fac[j]) << ((depth+7)*(d-j))
        b.append((mul(ratio,u[0]),mul(ratio,u[1])))
        u = product(u,(x,y))
    raw = multiply(a[::-1],b)
    result = []
    for i in range(keep):
        den = mul(fac[i],fac[-1]) << ((depth+7)*d+depth*i)
        u,w = raw[d-i]
        result.append((div(u,den),div(w,den)))
    return result
