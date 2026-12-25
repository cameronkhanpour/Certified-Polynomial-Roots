#ifndef POLYROOTS_WIDE_THIRD_H
#define POLYROOTS_WIDE_THIRD_H
/* A short third component for the early products. The entire expression
 * for h and l uses error-free additions. Only the final correction is
 * rounded in a running sum. Use this path when componentwise error
 * propagation across many product levels would hide a valid list. */
typedef struct {
    ArcV h, l, t;
} WideTriple;

static inline WideTriple wide_accumulate(WideTriple s, WideTriple a, WideTriple b) {
    ArcV p = a.h * b.h, q = a.h * b.l, r = a.l * b.h;
    ArcPair hi = arc_sum(s.h, p);
    ArcPair mid = arc_sum(hi.l, arc_fma(a.h, b.h, -p));
    ArcPair cross = arc_sum(q, r);
    ArcPair parts = arc_sum(mid.h, cross.h);
    ArcPair lo = arc_sum(s.l, parts.h);
    ArcV tail = arc_fma(a.h, b.t, arc_fma(a.l, b.l, a.t * b.h));
    tail += arc_fma(a.h, b.l, -q) + arc_fma(a.l, b.h, -r);
    tail += (mid.l + cross.l) + (parts.l + lo.l);
    return (WideTriple){hi.h, lo.h, s.t + tail};
}

static inline ArcPair wide_compress(WideTriple x, double *rest) {
    ArcPair a = arc_sum(x.h, x.l);
    ArcPair b = arc_sum(a.l, x.t);
    ArcPair c = arc_sum(a.h, b.h);
    ArcPair d = arc_sum(c.l, b.l);
    arc_store(rest, d.l);
    return arc_sum(c.h, d.h);
}

static void wide_precise(WideRow v, WideRow a, WideRow b, int k, int first, int last, int cut) {
    ArcV exponent = arc_load(v.scale + k);
    WideTriple real = {0}, imag = {0};
    ArcV prop = arc_broadcast(0.), sum = arc_broadcast(0.);
    for (int i = first; i <= last; ++i) {
        int j = k - i;
        ArcV f = wide_power(arc_broadcast(a.scale[i]) + arc_load(b.scale + j) - exponent);
        WideTriple ar = {arc_broadcast(a.c.rh[i]), arc_broadcast(a.c.rl[i]),
                         arc_broadcast(a.tr[i])};
        WideTriple ai = {arc_broadcast(a.c.ih[i]), arc_broadcast(a.c.il[i]),
                         arc_broadcast(a.ti[i])};
        WideTriple br = {f * arc_load(b.c.rh + j), f * arc_load(b.c.rl + j),
                         f * arc_load(b.tr + j)};
        WideTriple bi = {f * arc_load(b.c.ih + j), f * arc_load(b.c.il + j),
                         f * arc_load(b.ti + j)};
        WideTriple minus = {-ai.h, -ai.l, -ai.t};
        real = wide_accumulate(wide_accumulate(real, ar, br), minus, bi);
        imag = wide_accumulate(wide_accumulate(imag, ar, bi), ai, br);
        ArcV ma = arc_broadcast(a.mass[i]), ea = arc_broadcast(a.error[i]);
        ArcV mb = arc_load(b.mass + j), eb = arc_load(b.error + j);
        prop += f * ((ma + ea) * eb + ea * mb);
        sum += f * (ma * mb);
    }
    double t = 2 * (last - first + 1) + 8;
    ArcV e = prop + sum * arc_broadcast((512 * 0x1p-159) * t * t * t) +
             arc_broadcast(cut ? WIDE_SLACK : 0x1p-420);
    ArcPair u = wide_compress(real, v.tr + k);
    ArcPair w = wide_compress(imag, v.ti + k);
    arc_put(v.c, k, (ArcVec){u, w});
    arc_store(v.error + k, e);
    arc_store(v.scale + k, exponent);
}
#endif
