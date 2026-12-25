#ifndef POLYROOTS_FORWARD_VECTOR_H
#define POLYROOTS_FORWARD_VECTOR_H

/* Ordinary EA proposals cannot accept a root. Lanes close to convergence
 * use the same compensated recurrences and checks as compensated.c. */
#include "proposal_vector.h"

typedef struct {
    cpx w, p, d;
    double error, weight;
    int index, inverse, speculative;
} ForwardJob;

#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
typedef struct { ProposalVec x, y, u, v; } ForwardPair;

/* On Win64, GCC 13 can outline these helpers under instrumentation
 * and use aligned moves into under-aligned outgoing argument slots.
 * Keep the vector operands inside the calling function. */
static inline __attribute__((always_inline)) ProposalVec forward_sum(ProposalVec x, ProposalVec y, ProposalVec *err) {
    ProposalVec a = x+y, b = a-x;
    *err = (x-(a-b))+(y-b);
    return a;
}

/* Compensate a vector of independent Horner evaluations. The input
 * coefficient is multiplied by k on derivative steps only. */
static inline __attribute__((always_inline)) void forward_step(
    ForwardPair *h, ProposalVec x, ProposalVec y,
    ProposalVec ar, ProposalVec ai, ProposalVec k) {
    ProposalVec xx = h->x*x, yy = h->y*y, xy = h->x*y, yx = h->y*x;
    ProposalVec rx, ix, ry, iy;
    ProposalVec a = forward_sum(xx,-yy,&rx), b = forward_sum(xy,yx,&ix);
    ProposalVec real = ar*k, imag = ai*k;
    ProposalVec er = prop_fms(h->x,x,xx)-prop_fms(h->y,y,yy);
    ProposalVec ei = prop_fms(h->x,y,xy)+prop_fms(h->y,x,yx);
    h->x = forward_sum(a,real,&ry);
    h->y = forward_sum(b,imag,&iy);
    er = ((er+rx)+ry)+prop_fms(ar,k,real);
    ei = ((ei+ix)+iy)+prop_fms(ai,k,imag);
    ProposalVec t = (h->u*x-h->v*y)+er;
    h->v = (h->u*y+h->v*x)+ei;
    h->u = t;
}

static inline __attribute__((always_inline)) ProposalVec forward_abs(ProposalVec x) {
#if PROPOSAL_WIDTH == 8
    return _mm512_abs_pd(x);
#else
    return _mm256_andnot_pd(prop_fill(-0.),x);
#endif
}

/* Group all points needing accuracy before starting full jet evaluation.
 * All other points remain ineligible until a later sweep. */
static int forward_scout(int n, const cpx *a, ForwardJob *job, int count) {
    int needed = 0;
    for (int off = 0; off < count; off += PROPOSAL_WIDTH) {
        int k = count-off < PROPOSAL_WIDTH ? count-off : PROPOSAL_WIDTH;
        double re[PROPOSAL_WIDTH] = {0}, im[PROPOSAL_WIDTH] = {0};
        for (int i = 0; i < k; ++i) {
            re[i] = job[off+i].w.re;
            im[i] = job[off+i].w.im;
        }
        ProposalVec x = prop_load(re), y = prop_load(im);
        ProposalVec r = prop_fma(x,x,y*y);
#if PROPOSAL_WIDTH == 8
        r = _mm512_sqrt_pd(r);
#else
        r = _mm256_sqrt_pd(r);
#endif
        ProposalVec u = prop_fill(0.), v = u, du = u, dv = u, weight = u;
        for (int j = n; j >= 0; --j) {
            ProposalVec ar = prop_fill(a[j].re), ai = prop_fill(a[j].im);
            ProposalVec h = prop_fill(j);
            weight = prop_fma(weight,r,prop_fill(fabs(a[j].re)+fabs(a[j].im)));
            ProposalVec t = prop_fma(x,u,prop_fma(-y,v,ar));
            v = prop_fma(y,u,prop_fma(x,v,ai));
            u = t;
            t = prop_fma(x,du,prop_fma(-y,dv,ar*h));
            dv = prop_fma(y,du,prop_fma(x,dv,ai*h));
            du = t;
        }
        for (int i = 0; i < k; ++i) {
            ForwardJob *e = job+off+i;
            e->p = (cpx){u[i],v[i]};
            e->d = (cpx){du[i],dv[i]};
            if (magnitude(e->p) > 0x1p-24*weight[i]) {
                e->speculative = 1;
            } else {
                ForwardJob tmp = *e;
                *e = job[needed];
                job[needed++] = tmp;
            }
        }
    }
    return needed;
}

static void forward_compensate(int n, const cpx *a, ForwardJob *job, int count) {
    for (int off = 0; off < count; off += PROPOSAL_WIDTH) {
        int k = count-off < PROPOSAL_WIDTH ? count-off : PROPOSAL_WIDTH;
        double re[PROPOSAL_WIDTH] = {0}, im[PROPOSAL_WIDTH] = {0};
        for (int i = 0; i < k; ++i) {
            re[i] = job[off+i].w.re;
            im[i] = job[off+i].w.im;
        }
        ProposalVec x = prop_load(re), y = prop_load(im);
        ProposalVec rr = x*x+y*y, r;
#if PROPOSAL_WIDTH == 8
        r = _mm512_sqrt_pd(rr);
#else
        r = _mm256_sqrt_pd(rr);
#endif
        r *= prop_fill(1.+0x1p-44);
        ForwardPair p = {0}, d = {0};
        ProposalVec weight = prop_fill(0.), low = weight, inv = prop_fill(1./(n+1));
        for (int j = n; j >= 0; --j) {
            ProposalVec u = prop_fill(a[j].re), v = prop_fill(a[j].im);
            weight = weight*r+prop_fill((fabs(a[j].re)+fabs(a[j].im))+0x1p-850);
            forward_step(&p,x,y,u,v,prop_fill(1.));
            forward_step(&d,x,y,u,v,prop_fill(j));
            ProposalVec sum = (forward_abs(p.u)+forward_abs(p.v)) +
                               inv*(forward_abs(d.u)+forward_abs(d.v));
            low = r*low+(sum+prop_fill(0x1p-850));
        }
        for (int i = 0; i < k; ++i) {
            ForwardJob *e = job+off+i;
            /* Failed checks leave error=0 and request the scalar jet. */
            if (!(0x1p-700 < rr[i] && rr[i] < 0x1p700 &&
                  r[i]*r[i] > rr[i]*(1.+0x1p-46) &&
                  weight[i] > 0 && weight[i] < DBL_MAX/4 &&
                  low[i] > 0 && low[i] < DBL_MAX/4)) continue;
            e->p = (cpx){p.x[i]+p.u[i],p.y[i]+p.v[i]};
            e->d = (cpx){d.x[i]+d.u[i],d.y[i]+d.v[i]};
            e->error = (n+1)*0x1p-95*(2*weight[i])+0x1p-48*(2*low[i])+0x1p-800;
            e->weight = 2*weight[i];
        }
    }
}

static void forward_batch(int n, const cpx *a, ForwardJob *job, int count) {
    count = forward_scout(n,a,job,count);
    if (count >= 3) forward_compensate(n,a,job,count);
}
#endif
#endif
