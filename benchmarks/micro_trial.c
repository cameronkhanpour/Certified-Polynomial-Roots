/* A fixed-size proposal for small polynomials. Public solves require a
 * separate all-coefficient certificate. No claim depends on the accuracy
 * of the approximate reciprocal used in the repulsion sum. */
#include "packed_check.h"
#include <math.h>
#include <string.h>
#include <stdlib.h>
#include "power.h"

enum { TINY_MAX = 384 };

#if defined(__AVX512F__) && !defined(__FAST_MATH__)
#include <immintrin.h>

typedef __m512d V;
#define BROAD _mm512_set1_pd
#define SUB _mm512_sub_pd
#define ADD _mm512_add_pd
#define MUL _mm512_mul_pd
#define FMA _mm512_fmadd_pd
#define FMS _mm512_fmsub_pd
#define FNMA _mm512_fnmadd_pd

#include "micro_product.h"
#include "micro_short.h"

/* A real polynomial whose nonzero coefficients have constant or
 * alternating signs and are strictly log concave is often a product
 * with graded real zeros. This hint cannot certify real-rootedness.
 * Take short Halley steps from zero on the deflated row. Synthetic
 * division makes each local error concentrate in the constant term. */
static int graded(int n, const cpx *a, cpx *z) {
    if (n<3 || a[0].im || a[1].im || !a[0].re || !a[1].re) return 0;
    int negative=a[0].re<0., alternate=(a[1].re<0.)!=negative;
    double c[TINY_MAX+1];
    for (int j=0;j<=n;++j) {
        c[j]=a[j].re;
        if (a[j].im || (c[j]<0.)!=(negative^(alternate&(j&1))) ||
            !(fabs(c[j])>=0x1p-400 && fabs(c[j])<=0x1p800)) return 0;
        if (j>1 && !(fabs(c[j]/c[j-1])<fabs(c[j-1]/c[j-2]))) return 0;
    }
    for (int d=n;d>=2;--d) {
        double s=-c[0]/c[1];
        if (!(fabs(s)>0. && fabs(s)<=0x1p190)) return 0;
        int it=0;
        for (;it<12;++it) {
            double r=c[d], g=0., h=0.;
            for (int j=d-1;j>=0;--j) {
                h=fma(h,s,g);
                g=fma(g,s,r);
                r=fma(r,s,c[j]);
            }
            if (fabs(r)<=0x1p-47*fabs(c[0])) break;
            double ratio=r/g;
            double den=1.-ratio*(h/g);
            if (!(den>0.1 && den<2.)) return 0;
            double v=s-ratio/den;
            if (v==s) break;
            s=v;
        }
        if (it==12 || !(fabs(s)>0. && fabs(s)<=0x1p190)) return 0;
        z[n-d]=(cpx){s,0.};
        double t=c[d];
        for (int j=d-1;j>=0;--j) {
            double v=c[j];
            c[j]=t;
            t=fma(s,t,v);
        }
    }
    double last=-c[0]/c[1];
    if (!isfinite(last)) return 0;
    z[n-1]=(cpx){last,0.};
    return 1;
}

static int seed(int n, const cpx *a, cpx *b, double *rx, double *ry, int *scale, int *pivot) {
    const double pi = 3.14159265358979323846;
    double y[TINY_MAX+1], high = -INFINITY;
    int hull[TINY_MAX+1], k = 0;
    for (int j=0;j<=n;++j) {
        double u = fabs(a[j].re), v = fabs(a[j].im);
        if (!(u<=0x1p1023 && v<=0x1p1023)) return 0;
        double r = u>v ? u : v;
        if (!r) continue;
        y[j] = log2(r);
        while (k>=2) {
            int l = hull[k-2], h = hull[k-1];
            if ((y[h]-y[l])*(j-h)>(y[j]-y[h])*(h-l)) break;
            --k;
        }
        hull[k++] = j;
    }
    if (k<2 || hull[0] || hull[k-1]!=n) return 0;
    int s = (int)nearbyint((y[0]-y[n])/n);
    for (int i=0;i<k;++i) {
        int j = hull[i];
        y[j] += (double)(j*s);
        if (y[j] > high) high = y[j];
    }
    double l = (y[0]-y[hull[1]])/hull[1];
    double r = (y[hull[k-2]]-y[n])/(n-hull[k-2]);
    if (!(l>-190 && r<190 && high-fmin(y[0],y[n])<760)) return 0;
    *pivot = n;
    *scale = s;
    int peak = (int)(0.5*(high+fmin(y[0],y[n])));
    if (s || peak>32 || peak< -32) {
        for (int j=0;j<=n;++j) {
            b[j].re = scalbn(a[j].re,s*j-peak);
            b[j].im = scalbn(a[j].im,s*j-peak);
        }
    } else memcpy(b,a,(size_t)(n+1)*sizeof(*a));

    for (int i=1;i<k;++i) {
        int l0 = hull[i-1], h = hull[i];
        while (i+1<k) {
            int e = hull[i+1];
            double jump = (y[h]-y[e])/(e-h)-(y[l0]-y[h])/(h-l0);
            if (jump*(e-l0)>1.35) break;
            ++i;
            h = e;
        }
        int m = h-l0;
        double rho = (y[l0]-y[h])/m;
        if (rho*n>(n<=128 ? 200 : 16) && *pivot==n) *pivot=l0;
        double rad = exp2(rho);
        double theta = (pi+atan2(b[l0].im,b[l0].re)-atan2(b[h].im,b[h].re)
                       + ((i&1)?1.:-1.)*(m==1 && fabs(rho)>2.?0.21:0.89))/m;
        double cr = rad*cos(theta), ci = rad*sin(theta);
        double step = 2*pi/m, c = cos(step), d = sin(step);
        for (int j=l0;j<h;++j) {
            rx[j]=cr; ry[j]=ci;
            double t = cr*c-ci*d;
            ci = ci*c+cr*d;
            cr = t;
        }
    }
    return 1;
}

/* Simultaneous inside an eight-point packet, with the newest available
 * values of the other packets. Freeze individual converged points, and
 * gather the remaining points into dense packets for the next sweep. */
static int iterate(int n,const cpx *a,cpx *out,int *steps,int refine) {
    double x[TINY_MAX], y[TINY_MAX];
    cpx b[TINY_MAX+1];
    int index[TINY_MAX+8], active=n, packets=0, s=0, pivot=n;
    if (n<=3 && micro_short(n,a,out)) return 1;
    if (graded(n,a,out)) {
#ifdef HAVE_MICRO_PRODUCT
        if (n<=MICRO_CAP) return micro_real_correct(n,a,out);
#endif
        return 1;
    }
    if (n<=8 && micro_ratios(n,a,x,y)) {
        memcpy(b,a,(size_t)(n+1)*sizeof(*a));
    } else if (!seed(n,a,b,x,y,&s,&pivot)) return 0;
    cpx rev[TINY_MAX+1];
    if (pivot<n) for (int j=0;j<=n;++j) rev[j]=b[n-j];
    for (int i=0;i<n;++i) index[i]=i;
    for (int i=n;i<n+8;++i) index[i]=0;
    int front=pivot;
    for (int it=0;it<(refine ? 28 : n<=128 ? 16 : 24) && active;++it) {
        if (it>=10 && n>128 && active>n/3) return 0;
        int live = 0, newfront=0;
        for (int start=0;start<active;) {
            int outer=start>=front, side=outer;
            int left = (outer?active:front)-start;
            const cpx *coeff=outer?rev:b;
            __mmask8 valid = left<8 ? (1u<<left)-1u : 255;
            __m256i id = _mm256_loadu_si256((const __m256i *)(index+start));
            V u = _mm512_i32gather_pd(id,x,8), v = _mm512_i32gather_pd(id,y,8);
            V rr0=FMA(u,u,MUL(v,v));
            if (n>128 && outer && !(_mm512_cmp_pd_mask(rr0,BROAD(2.),_CMP_GT_OQ)&valid)) {
                outer=0;
                coeff=b;
            }
            V sr = BROAD(0.), si = BROAD(0.);
            V pr=BROAD(coeff[n].re), pi=BROAD(coeff[n].im), dr=BROAD(0.), di=BROAD(0.);
            V ur=u, vi=v;
            if (outer) {
                V rec=_mm512_div_pd(BROAD(1.),FMA(u,u,MUL(v,v)));
                ur=MUL(u,rec); vi=FNMA(v,rec,BROAD(0.));
            }
#ifdef HAVE_MICRO_PRODUCT
            int deep=(refine && it>=6);
            if (n>128 && !deep) {
                __mmask8 risk=outer ? _mm512_cmp_pd_mask(rr0,BROAD(.25),_CMP_LT_OQ)
                                    : _mm512_cmp_pd_mask(rr0,BROAD(4.),_CMP_GT_OQ);
                deep=(risk&valid)!=0;
            }
            if (deep) {
                for (int j=n-1;j>=0;--j) {
                    V dx=SUB(u,BROAD(x[j])), dy=SUB(v,BROAD(y[j]));
                    V rr=FMA(dx,dx,MUL(dy,dy));
                    V inv=_mm512_rcp14_pd(_mm512_max_pd(rr,BROAD(0x1p-500)));
                    sr=FMA(dx,inv,sr); si=FNMA(dy,inv,si);
                }
            } else
#endif
            for (int j=n-1;j>=0;--j) {
                V dx = SUB(u,BROAD(x[j])), dy = SUB(v,BROAD(y[j]));
                V rr = FMA(dx,dx,MUL(dy,dy));
                V inv = _mm512_rcp14_pd(_mm512_max_pd(rr,BROAD(0x1p-500)));
                sr = FMA(dx,inv,sr); si = FNMA(dy,inv,si);
                V tr = FNMA(vi,di,FMA(ur,dr,pr));
                di = FMA(vi,dr,FMA(ur,di,pi));
                dr = tr;
                tr = FNMA(vi,pi,FMA(ur,pr,BROAD(coeff[j].re)));
                pi = FMA(vi,pr,FMA(ur,pi,BROAD(coeff[j].im)));
                pr = tr;
            }
            if (outer) {
                /* Q(t)=t^n P(1/t). Use z Q and n Q - t Q' as
                 * the Newton numerator and denominator at t=1/z. */
                V tr=FMA(vi,di,FNMA(ur,dr,MUL(BROAD(n),pr)));
                di=FNMA(vi,dr,FNMA(ur,di,MUL(BROAD(n),pi)));
                dr=tr;
                tr=FMS(u,pr,MUL(v,pi));
                pi=FMA(u,pi,MUL(v,pr));
                pr=tr;
            }
#ifdef HAVE_MICRO_PRODUCT
            /* An ordinary sweep can stall on a few low derivatives.
             * Compensate only late packets. The two derivative values
             * are in different units, so restore one factor of 2^e. */
            if (deep) {
                MicroPoint jet[4];
                V e=micro_scale(_mm512_sqrt_pd(rr0));
                micro_jet(n,b,u,v,e,BROAD(0.),jet);
                pr=_mm512_scalef_pd(jet[0].re,e);
                pi=_mm512_scalef_pd(jet[0].im,e);
                dr=jet[1].re;
                di=jet[1].im;
            }
#endif
            dr = FMA(si,pi,FNMA(sr,pr,dr));
            di = FNMA(si,pr,FNMA(sr,pi,di));
            V q = FMA(dr,dr,MUL(di,di));
            V inv = _mm512_div_pd(BROAD(1.),q);
            V dx = MUL(FMA(pr,dr,MUL(pi,di)),inv);
            V dy = MUL(FMS(pi,dr,MUL(pr,di)),inv);
            V r = rr0;
            V corr = FMA(dx,dx,MUL(dy,dy));
            __mmask8 wide = _mm512_cmp_pd_mask(corr,MUL(r,BROAD(.25)),_CMP_GT_OQ);
            if (n>128 && (wide&valid)) {
                V scale=MUL(BROAD(.5),_mm512_sqrt_pd(_mm512_div_pd(r,corr)));
                dx=_mm512_mask_mul_pd(dx,wide,dx,scale);
                dy=_mm512_mask_mul_pd(dy,wide,dy,scale);
            }
            __mmask8 next = _mm512_cmp_pd_mask(corr,MUL(r,BROAD(n<=128 ? 0x1p-98 : 0x1p-90)),_CMP_GT_OQ) & valid;
            _mm512_mask_i32scatter_pd(x,valid,id,SUB(u,dx),8);
            _mm512_mask_i32scatter_pd(y,valid,id,SUB(v,dy),8);
            _mm512_mask_compressstoreu_epi32(index+live,next,_mm512_castsi256_si512(id));
            live += __builtin_popcount((unsigned)next);
            if (!side) newfront=live;
            start+=left<8 ? left : 8;
            ++packets;
        }
        active = live;
        front = newfront;
    }
    if (steps) *steps = packets;
    if (active) return 0;
    for (int j=0;j<n;++j) {
        double t = s ? scalbn(x[j],s) : x[j];
        double v = s ? scalbn(y[j],s) : y[j];
        if (!isfinite(t) || !isfinite(v)) return 0;
        out[j] = (cpx){t,v};
    }
    return 1;
}

static int propose(int n,const cpx *a,cpx *z,int *steps) {
    return iterate(n,a,z,steps,0);
}
#endif

int polyroots_micro_candidate(int n, const cpx *a, cpx *z, int *packets) {
    if (packets) *packets = 0;
    if (!a || !z || n<1 || n>TINY_MAX) return POLYROOTS_BAD_INPUT;
#if defined(__AVX512F__) && !defined(__FAST_MATH__)
    return propose(n,a,z,packets) ? 0 : POLYROOTS_UNRESOLVED;
#else
    return POLYROOTS_UNRESOLVED;
#endif
}

int polyroots_micro_check(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *bounds) {
    if (!(tol>0 && tol<1.) || !a || !z || n<1 || n>TINY_MAX) return POLYROOTS_BAD_INPUT;
#ifdef HAVE_MICRO_PRODUCT
    if (micro_check(n,a,z,tol,bounds)) return 0;
#else
    (void)bounds;
#endif
    return POLYROOTS_NOT_VERIFIED;
}

static int micro_interpolate(int n,const cpx *a,const cpx *z,double *joint) {
    if (!a || !z || n<1 || n>TINY_MAX) return POLYROOTS_BAD_INPUT;
#ifdef HAVE_MICRO_PRODUCT
    if (_mm_getcsr()&0xe040u) return POLYROOTS_NOT_VERIFIED;
    for (int i=0;i<=n;++i)
        if (!(fabs(a[i].re)<=0x1p850 && fabs(a[i].im)<=0x1p850)) return POLYROOTS_NOT_VERIFIED;
    double h=fmax(fabs(a[n].re),fabs(a[n].im));
    if (h>=0x1p-760 && micro_locations(n,a,z,NULL,h,joint)) return 0;
#else
    (void)joint;
#endif
    return POLYROOTS_NOT_VERIFIED;
}

int polyroots_micro_location(int n,const cpx *a,const cpx *z) {
    return micro_interpolate(n,a,z,NULL);
}

int polyroots_micro_joint(int n,const cpx *a,const cpx *z,double tol,PolyRootsBounds *bounds) {
    double bound;
    if (!(tol>0 && tol<1.)) return POLYROOTS_BAD_INPUT;
    int rc=micro_interpolate(n,a,z,&bound);
    if (rc) return rc;
    if (!(bound<=tol)) return POLYROOTS_NOT_VERIFIED;
    if (bounds) *bounds=(PolyRootsBounds){bound,bound,-13,-15};
    return 0;
}

#ifndef POLYROOTS_MICRO_STANDALONE
#ifdef HAVE_MICRO_PRODUCT
#include "micro_groups.h"

/* If evaluation at either real unit endpoint shows strong
 * cancellation, use compensated arithmetic for late packets. */
static int micro_try(int n,const cpx *a,cpx *z) {
    double x=0.,y=0.,u=0.,v=0.,mass=0.;
    for (int i=0;i<=n;++i) {
        x+=a[i].re; y+=a[i].im;
        u=a[i].re-u; v=a[i].im-v;
        mass+=fabs(a[i].re)+fabs(a[i].im);
    }
    if (!(mass<0x1p800)) return 0;
    if (fmin(fabs(x)+fabs(y),fabs(u)+fabs(v))<0x1p-41*mass)
        return iterate(n,a,z,NULL,1);
    if (n<64 && !(n&1)) {
        cpx q[32];
        if (micro_small_square(n,a,q)) return propose(n/2,q,z,NULL) && micro_pairs(n,a,z);
    }
    if (n>=64 && !(n&1)) {
        int power=0;
        cpx *q=polyroots_power_factor(n,NULL,a,&power);
        if (q) {
            int ok=power==2 && propose(n/2,q,z,NULL);
            free(q);
            return ok && micro_pairs(n,a,z);
        }
    }
    return propose(n,a,z,NULL);
}
#endif

static int micro_simple(int n,const cpx *a,cpx *z,double tol,PolyRootsBounds *bounds) {
    if (!(tol>0 && tol<1.) || !a || !z || n<1 || n>TINY_MAX) return POLYROOTS_BAD_INPUT;
#ifdef HAVE_MICRO_PRODUCT
    if (_mm_getcsr()&0xe040u) return POLYROOTS_UNRESOLVED;
    if (!(n<8 ? propose(n,a,z,NULL) : micro_try(n,a,z))) return POLYROOTS_UNRESOLVED;
    PolyRootsBounds b;
    if (n<=MICRO_CAP && micro_check(n,a,z,tol,&b)) {
        if (b.first_bits!=-13) return POLYROOTS_NOT_VERIFIED;
    } else {
        double bound;
        if (micro_interpolate(n,a,z,&bound)) return POLYROOTS_NOT_VERIFIED;
        if (bound<=tol)
            b=(PolyRootsBounds){bound,bound,-13,-15};
        else {
            if (polyroots_check_candidate_accelerated(n,a,z,tol,&b)) return POLYROOTS_NOT_VERIFIED;
            b.first_bits=-13;
            b.last_bits=-14;
        }
    }
    if (bounds) *bounds=b;
    return 0;
#else
    (void)bounds;
    return POLYROOTS_UNRESOLVED;
#endif
}

int polyroots_micro(int n,const cpx *a,cpx *z,double tol,PolyRootsBounds *bounds) {
    int rc=micro_simple(n,a,z,tol,bounds);
#ifdef HAVE_MICRO_PRODUCT
    if (rc && rc!=POLYROOTS_BAD_INPUT && !(_mm_getcsr()&0xe040u) && micro_groups(n,a,z)) {
        PolyRootsBounds b;
        if (micro_check(n,a,z,tol,&b) || !polyroots_check_candidate_accelerated(n,a,z,tol,&b)) {
            if (bounds) *bounds=(PolyRootsBounds){b.normwise,b.envelope,-13,-16};
            return 0;
        }
    }
#endif
    return rc;
}
#endif
