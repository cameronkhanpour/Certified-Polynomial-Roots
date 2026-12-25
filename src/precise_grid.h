#ifndef POLYROOTS_PRECISE_GRID_H
#define POLYROOTS_PRECISE_GRID_H

#if defined(__AVX2__) && defined(__FMA__) && defined(__GNUC__) && \
    !defined(POLYROOTS_PROPOSAL_SCALAR) && !defined(POLYROOTS_ARC_SCALAR)
#define POLYROOTS_PRECISE_GRID 1
#if defined(__clang__)
#pragma clang fp contract(off)
#else
#pragma GCC push_options
#pragma GCC optimize ("fp-contract=off")
#endif
#include "arc_vector.h"

static inline void pg_put(ArcArray t, int k, DDC z) {
    t.rh[k] = z.re.hi; t.rl[k] = z.re.lo;
    t.ih[k] = z.im.hi; t.il[k] = z.im.lo;
}

static inline DDC pg_get(ArcArray t, int k) {
    return (DDC){{t.rh[k],t.rl[k]},{t.ih[k],t.il[k]}};
}

static void pg_init(ArcPlan *p, int n, const DDC *w, int shift) {
    for (int h = 1; h < n; h *= 2) {
        int step = n/(2*h);
        for (int k = 0; k < h; ++k)
            pg_put(p->w,h+k,w[k*step]);
        if (h >= ARC_LANES) continue;
        for (int k = 0; k < ARC_LANES; ++k) {
            int index = n+(h-1)*ARC_LANES+k;
            pg_put(p->w,index,w[(k*step)&(n-1)]);
        }
    }
    p->reverse[0] = 0;
    for (int k = 1; k < n; ++k)
        p->reverse[k] = (p->reverse[k/2]>>1)+(k&1)*(n/2);
    for (int k = 0; k < n; ++k) p->reverse[k] = (p->reverse[k]+shift)&(n-1);
}

static inline ArcPair pg_factor(DD inv, ArcV scale) {
    ArcPair u = {arc_broadcast(inv.hi),arc_broadcast(inv.lo)};
    return arc_mul(u,(ArcPair){scale,arc_broadcast(0.)});
}

/* Pack a real pair of moments or a single complex moment. The next
 * coefficient is the present one times (dk-m)/(half length*(m+1)).
 * Fold the aliases while each vector is in registers. */
static void pg_fold(ArcArray input, int L, int n, int m, int real, ArcArray folded) {
    DD inv = dd_inv(0.5*L*(m+1)), inv2 = dd_inv(0.5*L*(m+2));
    double x[ARC_LANES];
    for (int i = 0; i < ARC_LANES; ++i) x[i] = i-L/2-m;
    ArcV base = arc_load(x);
    for (int j = 0; j < n; j += ARC_LANES) {
        ArcVec sum = {0};
        for (int k = j; k < L; k += n) {
            ArcV dj = base+arc_broadcast((double)k);
            ArcPair c = pg_factor(inv,dj);
            ArcVec z = arc_get(input,k);
            ArcPair t = arc_mul(z.r,c);
            if (real) {
                z.i = t;
                t = arc_mul(t,pg_factor(inv2,dj-arc_broadcast(1.)));
                arc_store(input.rh+k,t.h);
                arc_store(input.rl+k,t.l);
            } else {
                arc_put(input,k,(ArcVec){t,arc_mul(z.i,c)});
            }
            if (k == j) sum = z;
            else sum = (ArcVec){arc_add(sum.r,z.r),arc_add(sum.i,z.i)};
        }
        arc_put(folded,j,sum);
    }
}

static int precise_grid(PreciseSlice *s, int L) {
    int n = s->N, len = (L+ARC_LANES-1)&-ARC_LANES;
    ArcPlan p = {0};
    p.length = n;
    p.data = malloc(((size_t)12*n+4*len+128)*sizeof(double));
    p.reverse = malloc((size_t)n*sizeof(int));
    if (!p.data || !p.reverse) {
        free(p.data); free(p.reverse);
        return 0;
    }
    p.x = arc_array(p.data,n);
    p.y = arc_array(p.data+4*n,n);
    p.w = arc_array(p.data+8*n,n+32);
    ArcArray input = arc_array(p.data+12*n+128,len);
    pg_init(&p,n,s->w,L/2);
    for (int k = 0; k < L; ++k) pg_put(input,k,s->b[k]);
    for (int k = L; k < len; ++k) pg_put(input,k,(DDC){0});
    for (int m = 0; m < precise_orders(s); m += s->real ? 2 : 1) {
        DDC *out = s->grid+(size_t)m*s->stride;
        pg_fold(input,L,n,m,s->real,p.y);
        for (int k = 0; k < n; ++k) pg_put(p.x,k,pg_get(p.y,p.reverse[k]));
        arc_fft(&p,p.x,n);
        if (s->real) {
            DDC *h = out+s->stride;
            for (int q = 0; q <= n/2; ++q) {
                int id = s->slots ? s->slots[q] : q;
                if (id < 0) continue;
                int j = -q&(n-1);
                DDC u = pg_get(p.x,q), v = pg_get(p.x,j);
                DDC a = {dd_add(u.re,v.re),dd_sub(u.im,v.im)};
                DDC b = {dd_add(u.im,v.im),dd_sub(v.re,u.re)};
                out[id] = dd_cscale(a,0.5);
                h[id] = dd_cscale(b,0.5);
                if (!s->slots && q != j) {
                    out[j] = (DDC){out[id].re,dd_neg(out[id].im)};
                    h[j] = (DDC){h[id].re,dd_neg(h[id].im)};
                }
            }
        } else {
            for (int q = 0; q < n; ++q) {
                int id = s->slots ? s->slots[q] : q;
                if (id >= 0) out[id] = pg_get(p.x,q);
            }
        }
    }
    free(p.data); free(p.reverse);
    return 1;
}

#if defined(__clang__)
#pragma clang fp contract(on)
#else
#pragma GCC pop_options
#endif
#endif
#endif
