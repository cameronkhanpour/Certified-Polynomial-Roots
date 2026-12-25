#ifndef POLYROOTS_ARC_FFT_H
#define POLYROOTS_ARC_FFT_H

/* Used only inside arc_check.h with the guards from short_check.h.
 * DIT, positive sign, input in bit-reversed order. Inside an FFT
 * pairs satisfy the relaxed overlap bound.
 * All products have an explicit FMA residual. */
#include "arc_steps.h"
#include "arc_vector.h"
static inline void arc_set(ArcArray a, int i, Coeff v) {
    a.rh[i] = v.re.h; a.rl[i] = v.re.l;
    a.ih[i] = v.im.h; a.il[i] = v.im.l;
}

static inline Coeff arc_at(ArcArray a, int i) {
    return (Coeff){{a.rh[i],a.rl[i]}, {a.ih[i],a.il[i]}};
}

/* w[h+j] is the j-th power at length 2h. Each odd power inherits
 * at most one extra multiplication per level, never a long recurrence. */
static int arc_plan(ArcPlan *p, int base, int rate, int reuse) {
    int length = base*rate;
    p->length = length;
    p->rate = rate;
    /* Very large products sample the intermediate circles twice as
     * densely while retaining the original grid for the final join. */
#if defined(POLYROOTS_TIGHT)
    int extra = rate > 1 || base >= (1<<17) ? length : 0;
#else
    int extra = rate > 1 || base >= (1<<21) ? length : 0;
#endif
#ifdef POLYROOTS_NO_SPECTRAL_REUSE
    reuse = 0;
#endif
    int half = reuse && base >= 512 ? base/2 : 0;
    int space = 12*base+4*length+128+extra;
    p->data = malloc((size_t)(space+(half ? 4*half+128 : 0)) * sizeof(double));
    p->reverse = malloc((size_t)length * sizeof(int));
    if (!p->data || !p->reverse) {
        free(p->data);
        free(p->reverse);
        return 0;
    }
    p->x = arc_array(p->data, base);
    p->y = arc_array(p->data+4*base, base);
    p->z = arc_array(p->data+8*base, base);
    p->w = arc_array(p->data+12*base, length+32);
    p->samples = p->data+12*base+4*length+128;
    p->reverse[0] = 0;
    for (int i = 1; i < length; ++i)
        p->reverse[i] = (p->reverse[i/2]>>1) + (i&1)*(length/2);
    Coeff unit = {{1,0},{0,0}}, imag = {{0,0},{1,0}};
    arc_set(p->w,1,unit);
    arc_set(p->w,2,unit);
    arc_set(p->w,3,imag);
    for (int h = 4, k = 0; h < length; h *= 2, ++k) {
        for (int j = 0; j < h; j += 2) {
            Coeff v = arc_at(p->w,(h+j)/2);
            Coeff w = {{0,0},{0,0}};
            accumulate(&w, v, arc_steps[k]);
            w.re = two_sum(w.re.h,w.re.l);
            w.im = two_sum(w.im.h,w.im.l);
            arc_set(p->w,h+j,v);
            arc_set(p->w,h+j+1,w);
        }
    }
    /* Half-step transforms have odd powers of the next finer grid
     * at every layer. Pack them contiguously once per complete tree. */
    if (half) {
        p->odd = arc_array(p->data+space,half+32);
        for (int h = 1; h < half; h *= 2)
            for (int j = 0; j < h; ++j)
                arc_set(p->odd,h+j,arc_at(p->w,2*(h+j)+1));
    }
#if ARC_LANES > 1
    /* For the first layers the high and low outputs share a vector. */
    for (int h = 1; h < ARC_LANES; h *= 2) {
        for (int k = 0; k < ARC_LANES; ++k) {
            for (int i = 0; i <= (half>0); ++i) {
                ArcArray table = i ? p->odd : p->w;
                int off = i ? half : length;
                Coeff v = arc_at(table,h+(k%h));
                if (k & h) {
                    v.re.h = -v.re.h; v.re.l = -v.re.l;
                    v.im.h = -v.im.h; v.im.l = -v.im.l;
                }
                arc_set(table,off+(h-1)*ARC_LANES+k,v);
            }
        }
    }
#endif
    return 1;
}

/* Avoid repeated renormalization between stages. The low limbs are
 * bounded in norm, with one TwoSum before the next external use. */
static inline ArcPair arc_lazy(ArcPair a, ArcPair b) {
    ArcPair t = arc_sum(a.h, b.h);
    return (ArcPair){t.h, (a.l + b.l) + t.l};
}

static inline ArcVec arc_rotate(ArcVec a, ArcVec b) {
    return (ArcVec){arc_lazy(arc_mul(a.r, b.r), arc_neg(arc_mul(a.i, b.i))),
                    arc_lazy(arc_mul(a.r, b.i), arc_mul(a.i, b.r))};
}
static void arc_half_layers(ArcArray w, ArcArray x, int n) {
#if defined(POLYROOTS_PRODUCT)
    if (vi_split(n) && vi_layers(w, x, n, VI_ODD, 0.)) return;
#endif
    for (int h = ARC_LANES; h < n; h *= 2)
        for (int j = 0; j < n; j += 2 * h)
            for (int k = 0; k < h; k += ARC_LANES) {
                ArcVec a = arc_get(x, j + k);
                ArcVec b = arc_rotate(arc_get(x, j + k + h), arc_get(w, h + k));
                arc_put(x, j + k, (ArcVec){arc_lazy(a.r, b.r), arc_lazy(a.i, b.i)});
                arc_put(x, j + k + h,
                        (ArcVec){arc_lazy(a.r, arc_neg(b.r)), arc_lazy(a.i, arc_neg(b.i))});
            }
}

/* Evaluate at exp(pi*i*(2j+1)/n). Only the first layer has exact
 * quarter turns, so the other small butterflies use both limbs. */
static void arc_odd_fft(const ArcPlan *p, ArcArray x, int n) {
#if ARC_LANES > 1
    int base = p->length / (2 * p->rate);
    ArcV sign = arc_get(p->odd, base).i.h;
    for (int i = 0; i < n; i += ARC_LANES) {
        ArcVec v = arc_get(x, i);
        ArcVec a = arc_side(v, 1, 0), b = arc_side(v, 1, 1);
        ArcPair r = {-sign * b.i.h, -sign * b.i.l}, s = {sign * b.r.h, sign * b.r.l};
        arc_put(x, i, (ArcVec){arc_lazy(a.r, r), arc_lazy(a.i, s)});
    }
    for (int h = 2; h < ARC_LANES; h *= 2) {
        ArcVec w = arc_get(p->odd, base + (h - 1) * ARC_LANES);
        for (int i = 0; i < n; i += ARC_LANES) {
            ArcVec v = arc_get(x, i);
            ArcVec a = arc_side(v, h, 0), b = arc_rotate(arc_side(v, h, h), w);
            arc_put(x, i, (ArcVec){arc_lazy(a.r, b.r), arc_lazy(a.i, b.i)});
        }
    }
#endif
    arc_half_layers(p->odd, x, n);
    for (int j = 0; j < n; j += ARC_LANES) {
        ArcVec v = arc_get(x, j);
        arc_put(x, j, (ArcVec){arc_sum(v.r.h, v.r.l), arc_sum(v.i.h, v.i.l)});
    }
}
#endif
