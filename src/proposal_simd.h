#ifndef POLYROOTS_PROPOSAL_SIMD_H
#define POLYROOTS_PROPOSAL_SIMD_H

#include "proposal_vector.h"
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
/* Visit a list of points in a lightly used annulus. One lane per point.
 * Replace each consumed link by -1-shell to distinguish these points
 * without losing the scale needed for the derivative test. */
static void proposal_horner(const CoverShell *sh, int shell, int head, const int *active,
                            int *links, const cpx *z, cpx *pv, cpx *dp) {
    double scale = exp(-sh->s0);
    int len = sh->kmax-sh->kmin+1;
    while (head >= 0) {
        int ids[PROPOSAL_WIDTH], count = 0;
        double re[PROPOSAL_WIDTH] = {0}, im[PROPOSAL_WIDTH] = {0};
        while (head >= 0 && count < PROPOSAL_WIDTH) {
            int i = active[head];
            ids[count] = i;
            re[count] = scale*z[i].re;
            im[count] = scale*z[i].im;
            int next = -2-links[head];
            links[head] = -1-shell;
            head = next;
            ++count;
        }
        ProposalVec x = prop_load(re), y = prop_load(im);
        ProposalVec u = prop_fill(sh->b[len-1].re), v = prop_fill(sh->b[len-1].im);
        ProposalVec du = prop_fill(0), dv = du;
        for (int k = len-2; k >= 0; --k) {
            ProposalVec w = du*x-dv*y+u;
            dv = du*y+dv*x+v;
            du = w;
            w = u*x-v*y+prop_fill(sh->b[k].re);
            v = u*y+v*x+prop_fill(sh->b[k].im);
            u = w;
        }
        ProposalVec ru = du*x-dv*y+prop_fill(sh->kmin)*u;
        ProposalVec rv = du*y+dv*x+prop_fill(sh->kmin)*v;
        double dre[PROPOSAL_WIDTH], dim[PROPOSAL_WIDTH];
        prop_store(re,u); prop_store(im,v);
        prop_store(dre,ru); prop_store(dim,rv);
        for (int k = 0; k < count; ++k) {
            pv[ids[k]] = (cpx){re[k],im[k]};
            dp[ids[k]] = (cpx){dre[k],dim[k]};
        }
    }
}

/* A rare ill-conditioned evaluation should not require a whole grid of
 * double-double FFTs. Split the input into residue classes mod w. Each
 * lane evaluates one polynomial in z^w and its derivative. Keep both
 * product residuals and both sum residuals in a separate recurrence. */
#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif
typedef struct { ProposalVec h, l; } PropPair;
typedef struct { PropPair x, y; } PropComplex;

static inline PropPair prop_two_sum(ProposalVec a, ProposalVec b) {
    ProposalVec c = a+b, d = c-a;
    return (PropPair){c, (a-(c-d))+(b-d)};
}

static inline PropPair prop_dot(PropPair x, PropPair u, PropPair y, PropPair v,
                                ProposalVec hi, ProposalVec lo) {
    ProposalVec r = x.h*u.h, t = y.h*v.h;
    PropPair s = prop_two_sum(r,t), p = prop_two_sum(s.h,hi);
    ProposalVec low = prop_fms(x.h,u.h,r)+prop_fms(y.h,v.h,t);
    low = prop_fma(x.h,u.l,low);
    low = prop_fma(y.h,v.l,low);
    low = prop_fma(x.l,u.h,low);
    low = prop_fma(y.l,v.h,low);
    p.l += low+s.l+lo;
    return p;
}

static inline PropComplex prop_step(PropComplex v, PropComplex u, PropComplex a) {
    PropPair neg = {-u.y.h,-u.y.l};
    return (PropComplex){prop_dot(v.x,u.x,v.y,neg,a.x.h,a.x.l),
                         prop_dot(v.x,u.y,v.y,u.x,a.y.h,a.y.l)};
}

static inline PropPair prop_dd(DD v) {
    return (PropPair){prop_fill(v.hi),prop_fill(v.lo)};
}

static inline PropComplex prop_coefficients(const cpx *a) {
    ProposalVec ab = prop_load((const double *)a);
    ProposalVec cd = prop_load((const double *)(a+PROPOSAL_WIDTH/2));
#if PROPOSAL_WIDTH == 8
    ProposalVec x = _mm512_permutex2var_pd(ab,_mm512_set_epi64(14,12,10,8,6,4,2,0),cd);
    ProposalVec y = _mm512_permutex2var_pd(ab,_mm512_set_epi64(15,13,11,9,7,5,3,1),cd);
#else
    ProposalVec x = _mm256_permute4x64_pd(_mm256_unpacklo_pd(ab,cd),0xd8);
    ProposalVec y = _mm256_permute4x64_pd(_mm256_unpackhi_pd(ab,cd),0xd8);
#endif
    return (PropComplex){{x,prop_fill(0)},{y,prop_fill(0)}};
}

static void proposal_compensated(int len, int start, const cpx *a, cpx z,
                                 cpx *p, cpx *dp) {
    DDC dz = dd_z(z), power = dz;
    for (int i = 1; i < PROPOSAL_WIDTH; i *= 2) power = dd_times(power,power);
    PropComplex u = {prop_dd(power.re),prop_dd(power.im)};
    int top = (len-1) & -PROPOSAL_WIDTH;
    cpx last[PROPOSAL_WIDTH] = {{0,0}};
    for (int i = 0; top+i < len; ++i) last[i] = a[top+i];
    PropComplex v = prop_coefficients(last), d = {0};
    for (int k = top-PROPOSAL_WIDTH; k >= 0; k -= PROPOSAL_WIDTH) {
        d = prop_step(d,u,v);
        v = prop_step(v,u,prop_coefficients(a+k));
    }

    /* For each lane j the scaled derivative term is
     * (start+j) P_j(z^w) + w z^w P'_j(z^w). The omitted common
     * power z^start cancels in the Newton quotient. */
    DDC val = {0}, slope = {0};
    for (int j = PROPOSAL_WIDTH-1; j >= 0; --j) {
        DDC c = {{v.x.h[j],v.x.l[j]}, {v.y.h[j],v.y.l[j]}};
        DDC e = {{d.x.h[j],d.x.l[j]}, {d.y.h[j],d.y.l[j]}};
        DDC term = dd_plus(dd_cscale(dd_times(power,e),PROPOSAL_WIDTH),
                           dd_cscale(c,start+j));
        slope = dd_plus(dd_times(slope,dz),term);
        val = dd_plus(dd_times(val,dz),c);
    }
    *p = dd_hi(val);
    *dp = dd_hi(slope);
}
#if defined(__clang__)
#pragma clang fp contract(on)
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif

#endif
#endif
