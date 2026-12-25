/* Fixed workspace certified product. Include only with binary64 AVX-512.
 */
#ifndef SOLVER_MICRO_PRODUCT_H
#define SOLVER_MICRO_PRODUCT_H

#include <float.h>
#include <fenv.h>
#if FLT_EVAL_METHOD == 0 && FLT_RADIX == 2 && DBL_MANT_DIG == 53 && \
    DBL_MIN_EXP == -1021 && DBL_MAX_EXP == 1024 && defined(__OPTIMIZE__) && \
    (defined(__GNUC__) || defined(__clang__)) && !defined(__FAST_MATH__)
#define HAVE_MICRO_PRODUCT 1

#ifdef __clang__
#pragma clang fp contract(off)
#else
#pragma GCC optimize ("fp-contract=off")
#endif

enum { MICRO_CAP = 128, MICRO_LEAF = 23, MICRO_PAD = 8 };
#define MICRO_GUARD (1.+0x1p-30)
#define MICRO_FLOOR 0x1p-900
#define MICRO_UNIT 0x1p-82
#define MICRO_LIMIT 0x1p900

typedef struct { double *x,*y,*u,*v,*r,*m; } MicroPoly;
typedef struct { V h,l; } MicroVec;

static inline MicroPoly micro_storage(double *base,int n) {
    int cap=n+MICRO_PAD;
    return (MicroPoly){base,base+cap,base+2*cap,base+3*cap,base+4*cap,base+5*cap};
}

static inline MicroVec micro_sum(V x,V y) {
    V z = ADD(x,y), u=SUB(z,x);
    return (MicroVec){z,ADD(SUB(x,SUB(z,u)),SUB(y,u))};
}

static inline MicroVec micro_term(MicroVec c, V a, V b, V tail) {
    V p = MUL(a,b), e = FMS(a,b,p);
    MicroVec s = micro_sum(c.h,p);
    s.l = ADD(c.l,ADD(ADD(s.l,e),tail));
    return s;
}

/* Descending coefficients. Multiplication by 1-z*t acting on the
 * reversed product. The top coefficient is already in cell zero. */
static void micro_leaf(MicroPoly p, int n, const cpx *z, int stride, cpx lead) {
    p.r[0] = fabs(lead.re)+fabs(lead.im)+MICRO_FLOOR;
    p.x[0] = lead.re;
    p.y[0] = lead.im;
    for (int d=0;d<n;++d) {
        double xr = -z[d*stride].re, yi = -z[d*stride].im;
        V rabs=BROAD(fabs(xr)+fabs(yi));
        V a=BROAD(xr), c=BROAD(yi), nc=BROAD(-yi);
        for (int k=d&~7;k>=0;k-=8) {
            int j=k+1;
            V bound=FMA(rabs,_mm512_loadu_pd(p.r+k),_mm512_loadu_pd(p.r+j));
            _mm512_storeu_pd(p.r+j,ADD(bound,BROAD(MICRO_FLOOR)));
            V x=_mm512_loadu_pd(p.x+k), y=_mm512_loadu_pd(p.y+k);
            V u=_mm512_loadu_pd(p.u+k), v=_mm512_loadu_pd(p.v+k);
            MicroVec r={_mm512_loadu_pd(p.x+j),_mm512_loadu_pd(p.u+j)};
            MicroVec i={_mm512_loadu_pd(p.y+j),_mm512_loadu_pd(p.v+j)};
            r=micro_term(r,a,x,MUL(a,u));
            i=micro_term(i,c,x,MUL(c,u));
            r=micro_term(r,nc,y,MUL(nc,v));
            i=micro_term(i,a,y,MUL(a,v));
            _mm512_storeu_pd(p.x+j,r.h);
            _mm512_storeu_pd(p.y+j,i.h);
            _mm512_storeu_pd(p.u+j,r.l);
            _mm512_storeu_pd(p.v+j,i.l);
        }
    }
}

/* Normalized children. Products of the two low parts are absorbed by
 * the local error allowance. Each output lane adds terms in order. */
static void micro_mul(MicroPoly p, MicroPoly a, MicroPoly b, int l, int r) {
    for (int k=0;k<=r;++k) {
        V ar=BROAD(b.x[k]), ai=BROAD(b.y[k]), nai=BROAD(-b.y[k]);
        V cr=BROAD(b.u[k]), ci=BROAD(b.v[k]), nci=BROAD(-b.v[k]);
        V bm=BROAD(b.m[k]), br=BROAD(b.m[k]+b.r[k]);
        for (int j=0;j<=l;j+=8) {
            int t=j+k;
            V er=FMA(bm,_mm512_loadu_pd(a.r+j),_mm512_loadu_pd(p.r+t));
            er=FMA(br,_mm512_loadu_pd(a.m+j),er);
            _mm512_storeu_pd(p.r+t,er);
            V x=_mm512_loadu_pd(a.x+j), y=_mm512_loadu_pd(a.y+j);
            V u=_mm512_loadu_pd(a.u+j), v=_mm512_loadu_pd(a.v+j);
            MicroVec re={_mm512_loadu_pd(p.x+t),_mm512_loadu_pd(p.u+t)};
            MicroVec im={_mm512_loadu_pd(p.y+t),_mm512_loadu_pd(p.v+t)};
            re=micro_term(re,ar,x,FMA(cr,x,MUL(ar,u)));
            im=micro_term(im,ai,x,FMA(ci,x,MUL(ai,u)));
            re=micro_term(re,nai,y,FMA(nci,y,MUL(nai,v)));
            im=micro_term(im,ar,y,FMA(cr,y,MUL(ar,v)));
            _mm512_storeu_pd(p.x+t,re.h);
            _mm512_storeu_pd(p.y+t,im.h);
            _mm512_storeu_pd(p.u+t,re.l);
            _mm512_storeu_pd(p.v+t,im.l);
        }
    }
}

static int micro_tree(double *base, int n, const cpx *z, int stride, cpx lead) {
    MicroPoly p=micro_storage(base,n);
    memset(base,0,5*(size_t)(n+MICRO_PAD)*sizeof(*base));
    if (n<=MICRO_LEAF) {
        micro_leaf(p,n,z,stride,lead);
    } else {
        int l=(n+1)/2, r=n/2;
        double *a=base+6*(n+MICRO_PAD), *b=a+6*(l+MICRO_PAD);
        /* Compute the left child first. Its scratch can be reused by
         * the right child, including the child's own output array. */
        if (!micro_tree(a,l,z,2*stride,lead) ||
            !micro_tree(b,r,z+stride,2*stride,(cpx){1.,0.})) return 0;
        micro_mul(p,micro_storage(a,l),micro_storage(b,r),l,r);
    }
    __mmask8 good=0xff;
    for (int k=0;k<=n;k+=8) {
        MicroVec r=micro_sum(_mm512_loadu_pd(p.x+k),_mm512_loadu_pd(p.u+k));
        MicroVec i=micro_sum(_mm512_loadu_pd(p.y+k),_mm512_loadu_pd(p.v+k));
        _mm512_storeu_pd(p.x+k,r.h);
        _mm512_storeu_pd(p.y+k,i.h);
        _mm512_storeu_pd(p.u+k,r.l);
        _mm512_storeu_pd(p.v+k,i.l);
        V s=ADD(_mm512_abs_pd(r.h),_mm512_abs_pd(i.h));
        V t=ADD(_mm512_abs_pd(r.l),_mm512_abs_pd(i.l));
        V bound=ADD(_mm512_loadu_pd(p.r+k),BROAD(MICRO_FLOOR));
        bound=MUL(BROAD(MICRO_GUARD),bound);
        V size=MUL(BROAD(MICRO_GUARD),FMA(bound,BROAD(MICRO_UNIT),ADD(s,t)));
        _mm512_storeu_pd(p.m+k,size);
        _mm512_storeu_pd(p.r+k,bound);
        good &= _mm512_cmp_pd_mask(bound,BROAD(MICRO_LIMIT),_CMP_LE_OQ);
        good &= _mm512_cmp_pd_mask(size,BROAD(MICRO_LIMIT),_CMP_LE_OQ);
    }
    return good==0xff;
}

/* Integer lower approximations to log2 of the envelope. Between any
 * two nonzero coefficients their chord is a lower bound. Work in
 * descending order so that the result follows the product buffer. */
static void micro_floor(int n, const cpx *a, double *low) {
    int id[MICRO_CAP+1], e[MICRO_CAP+1], top=0;
    for (int k=0;k<=n;++k) {
        double r=fabs(a[n-k].re), i=fabs(a[n-k].im), x=r>i?r:i;
        if (!x) continue;
        e[k]=ilogb(x);
        while (top>=2) {
            int l=id[top-2], h=id[top-1];
            if ((e[h]-e[l])*(k-h)>(e[k]-e[h])*(h-l)) break;
            --top;
        }
        id[top++]=k;
    }
    for (int j=1;j<top;++j) {
        int l=id[j-1], h=id[j], d=h-l;
        for (int k=l;k<h;++k) {
            int num=e[l]*(h-k)+e[h]*(k-l);
            low[k]=ldexp(1.,(num<0 ? num-d+1:num)/d);
        }
    }
    low[n]=ldexp(1.,e[n]);
}

#include "micro_jet.h"

/* Rouché disks from a coefficient error, or from compensated
 * interpolation at the proposed points. In the latter case we can
 * obtain a simultaneous global all-scales bound at very little cost.
 * A miss is inconclusive. */
static int micro_locations(int n,const cpx *a0,const cpx *z,const double *error,
                           double lead,double *joint) {
    V total=BROAD(0.);
    double x[TINY_MAX+8],y[TINY_MAX+8];
    for (int j=0;j<n;++j) {
        if (!(fabs(z[j].re)<=0x1p220 && fabs(z[j].im)<=0x1p220) ||
            !(fabs(z[j].re)>=0x1p-220 || fabs(z[j].im)>=0x1p-220)) return 0;
        x[j]=z[j].re; y[j]=z[j].im;
    }
    V one=BROAD(1.);
    for (int i=0;i<n;i+=8) {
        int left=n-i;
        __mmask8 valid=left>=8?0xff:(1u<<left)-1u;
        V a=_mm512_mask_loadu_pd(one,valid,x+i);
        V b=_mm512_maskz_loadu_pd(valid,y+i);
        V rr=FMA(a,a,MUL(b,b)), r=_mm512_sqrt_pd(rr);
        __mmask8 outer=_mm512_cmp_pd_mask(r,one,_CMP_GT_OQ);
        V inv=_mm512_div_pd(one,r);
        V slope=_mm512_mask_blend_pd(outer,r,inv);
        V scale=_mm512_mask_blend_pd(outer,one,MUL(inv,inv));
        V rad=_mm512_min_pd(one,r);
        V mass;
        if (error) {
            mass=_mm512_mask_blend_pd(outer,BROAD(error[0]),BROAD(error[n]));
        } else {
            V s=micro_scale(r);
            V neg=SUB(BROAD(0.),s);
            rad=_mm512_scalef_pd(r,neg);
            scale=_mm512_scalef_pd(one,ADD(neg,neg));
            mass=micro_jet(n,a0,a,b,s,rad,NULL);
        }
        V prod=one, exponent=BROAD(0.), gap=BROAD(DBL_MAX);
        for (int j=0;j<n;++j) {
            if (error) {
                V c=_mm512_mask_blend_pd(outer,BROAD(error[j+1]),BROAD(error[n-j-1]));
                mass=FMA(mass,slope,c);
            }
            V dx=SUB(a,BROAD(x[j])), dy=SUB(b,BROAD(y[j]));
            V d=FMA(dx,dx,MUL(dy,dy));
            unsigned k=(unsigned)(j-i);
            __mmask8 use=k<8 ? (__mmask8)~(1u<<k) : 0xff;
            gap=_mm512_mask_min_pd(gap,use,gap,d);
            V w=_mm512_mask_mul_pd(one,use,d,scale);
            prod=MUL(prod,w);
            /* On a separated list 2^-501 < w < 2^444. Normalize
             * every two terms, keeping the exponent sum exactly. */
            if (j&1) {
                exponent=ADD(exponent,_mm512_getexp_pd(prod));
                prod=_mm512_getmant_pd(prod,_MM_MANT_NORM_1_2,_MM_MANT_SIGN_src);
            }
        }
        exponent=ADD(exponent,_mm512_getexp_pd(prod));
        /* Shrink disks to the actual nearest-neighbour gap. In the
         * interpolation proof the gap controls the influence of all
         * the other points. No uniform lower gap of order n*h is needed. */
        V gap2=MUL(gap,scale);
        V local=MUL(_mm512_sqrt_pd(gap2),BROAD(1./n));
        V radius=_mm512_min_pd(local,MUL(rad,BROAD(0x1p-34)));
        V before=MUL(radius,BROAD(lead*0x1p-3));
        V lower=FMA(BROAD(2.),_mm512_getexp_pd(before),exponent);
        V upper=ADD(_mm512_getexp_pd(ADD(mass,BROAD(0x1p-875))),one);
        __mmask8 accept=_mm512_cmp_pd_mask(gap2,BROAD(0x1p-500),_CMP_GT_OQ)
            & _mm512_cmp_pd_mask(before,BROAD(DBL_MIN),_CMP_GE_OQ)
            & _mm512_cmp_pd_mask(ADD(upper,upper),lower,_CMP_LE_OQ);
        if ((accept&valid)!=valid) return 0;
        if (joint) {
            /* Upper bound on |p(z_i)| / |z_i P'(z_i)|, where P is the
             * exact polynomial of the proposed list. Exponent arithmetic
             * avoids overflowing intermediate quotients. */
            V k=_mm512_floor_pd(MUL(exponent,BROAD(.5)));
            V m=_mm512_getmant_pd(prod,_MM_MANT_NORM_1_2,_MM_MANT_SIGN_src);
            __mmask8 odd=_mm512_cmp_pd_mask(ADD(k,k),exponent,_CMP_LT_OQ);
            V den=MUL(MUL(BROAD(lead),rad),_mm512_sqrt_pd(_mm512_mask_add_pd(m,odd,m,m)));
            V num=ADD(mass,BROAD(0x1p-875));
            V ex=SUB(SUB(_mm512_getexp_pd(num),_mm512_getexp_pd(den)),k);
            V u=_mm512_getmant_pd(num,_MM_MANT_NORM_1_2,_MM_MANT_SIGN_src);
            V v=_mm512_getmant_pd(den,_MM_MANT_NORM_1_2,_MM_MANT_SIGN_src);
            V ratio=_mm512_scalef_pd(_mm512_div_pd(u,v),ex);
            total=_mm512_mask_add_pd(total,valid,total,ratio);
        }
    }
    if (joint) {
        double b=MICRO_GUARD*(n+1)*_mm512_reduce_add_pd(total)+0x1p-985;
        *joint=b<.5 ? MICRO_GUARD*b/(1.-b) : INFINITY;
    }
    return 1;
}

/* Evaluate a real row, or its reversal, with compensated Horner.
 * Only the signs of the value are used for a certificate. The optional
 * derivative is a proposal for a Newton correction. */
static inline MicroVec micro_horner(MicroVec a, V x, V c, V d) {
    V p=MUL(a.h,x), e=FMS(a.h,x,p);
    MicroVec s=micro_sum(p,c);
    s.l=FMA(a.l,x,ADD(ADD(e,s.l),d));
    return s;
}

static inline V micro_real_jet(int n,const cpx *a,__mmask8 outer,V x,V *der,V *mass) {
    V zero=BROAD(0.);
    V top=_mm512_mask_blend_pd(outer,BROAD(a[n].re),BROAD(a[0].re));
    MicroVec f={top,zero}, g={zero,zero};
    V total=_mm512_abs_pd(top), r=_mm512_abs_pd(x);
    for (int k=1;k<=n;++k) {
        V c=_mm512_mask_blend_pd(outer,BROAD(a[n-k].re),BROAD(a[k].re));
        if (der) g=micro_horner(g,x,f.h,f.l);
        if (mass) total=FMA(total,r,_mm512_abs_pd(c));
        f=micro_horner(f,x,c,zero);
    }
    if (der) *der=ADD(g.h,g.l);
    if (mass) *mass=total;
    return ADD(f.h,f.l);
}

static int micro_real_correct(int n,const cpx *a,cpx *z) {
    V one=BROAD(1.);
    for (int i=0;i<n;i+=8) {
        double point[8]={1.,1.,1.,1.,1.,1.,1.,1.};
        int m=n-i<8?n-i:8;
        for (int j=0;j<m;++j) point[j]=z[i+j].re;
        V x=_mm512_loadu_pd(point);
        __mmask8 outer=_mm512_cmp_pd_mask(_mm512_abs_pd(x),one,_CMP_GT_OQ);
        x=_mm512_mask_div_pd(x,outer,one,x);
        for (int it=0;it<5;++it) {
            V g;
            V y=micro_real_jet(n,a,outer,x,&g,NULL);
            V delta=_mm512_div_pd(y,g);
            x=SUB(x,delta);
            if (!(_mm512_cmp_pd_mask(_mm512_abs_pd(delta),
                     MUL(_mm512_abs_pd(x),BROAD(0x1p-49)),_CMP_GT_OQ)&((1u<<m)-1u))) break;
        }
        x=_mm512_mask_div_pd(x,outer,one,x);
        _mm512_storeu_pd(point,x);
        for (int j=0;j<m;++j) {
            if (!(fabs(point[j])>=0x1p-220 && fabs(point[j])<=0x1p220)) return 0;
            z[i+j].re=point[j];
        }
    }
    return 1;
}

/* A sign change in each of n disjoint real intervals certifies a
 * bijection even when first-order coefficient bounds are too loose.
 * Every input to these sign computations is an exact binary64 number. */
static int micro_brackets(int n,const cpx *a,const cpx *z) {
    for (int k=0;k<=n;++k)
        if (a[k].im || !(fabs(a[k].re)>=0x1p-400 && fabs(a[k].re)<=0x1p800)) return 0;
    double prev=0.;
    for (int k=0;k<n;++k) {
        double r=fabs(z[k].re);
        if (z[k].im || !(r>=0x1p-220 && r<=0x1p220 && r>(1.+0x1p-32)*prev)) return 0;
        prev=r;
    }
    V one=BROAD(1.);
    for (int i=0;i<n;i+=8) {
        double point[8]={1.,1.,1.,1.,1.,1.,1.,1.};
        int m=n-i<8?n-i:8;
        for (int j=0;j<m;++j) point[j]=z[i+j].re;
        V x=_mm512_loadu_pd(point);
        __mmask8 outer=_mm512_cmp_pd_mask(_mm512_abs_pd(x),one,_CMP_GT_OQ);
        x=_mm512_mask_div_pd(x,outer,one,x);
        V p,q;
        V y=micro_real_jet(n,a,outer,MUL(x,BROAD(1.-0x1p-35)),NULL,&p);
        V w=micro_real_jet(n,a,outer,MUL(x,BROAD(1.+0x1p-35)),NULL,&q);
        __mmask8 opposite=_mm512_cmp_pd_mask(y,BROAD(0.),_CMP_LT_OQ)
                         ^_mm512_cmp_pd_mask(w,BROAD(0.),_CMP_LT_OQ);
        opposite &= _mm512_cmp_pd_mask(_mm512_abs_pd(y),MUL(p,BROAD(0x1p-84)),_CMP_GT_OQ);
        opposite &= _mm512_cmp_pd_mask(_mm512_abs_pd(w),MUL(q,BROAD(0x1p-84)),_CMP_GT_OQ);
        if ((opposite&((1u<<m)-1u))!=((1u<<m)-1u)) return 0;
    }
    return 1;
}


static int micro_check(int n,const cpx *a,const cpx *z,double tol,PolyRootsBounds *bounds) {
    /* Check round-to-nearest and gradual underflow directly in MXCSR. */
    if ((_mm_getcsr()&0xe040u) || !(tol>0. && tol<1.) || n<1 || n>MICRO_CAP) return 0;
    double m=fmax(fabs(a[0].re),fabs(a[0].im));
    double h=fmax(fabs(a[n].re),fabs(a[n].im));
    double anchor=fmin(m,h);
    if (!(anchor>=0x1p-760)) return 0;
    for (int k=0;k<n;++k)
        if (!(fabs(z[k].re)<=0x1p220 && fabs(z[k].im)<=0x1p220)) return 0;
    for (int k=0;k<=n;++k)
        if (!(fabs(a[k].re)<=0x1p850 && fabs(a[k].im)<=0x1p850)) return 0;
    /* At each internal node the two children occupy n+16 cells per
     * channel, with common scratch. Depth is at most three. */
    double work[6*(3*MICRO_CAP+64)], low[MICRO_CAP+1];
    if (!micro_tree(work,n,z,1,a[n])) return 0;
    MicroPoly p=micro_storage(work,n);
    int have_floor=0;
    double total=0.,peak=0.,largest=0.;
    for (int k=0;k<=n;++k) {
        cpx c=a[n-k];
        double w=fmax(fabs(c.re),fabs(c.im));
        double e=fabs(p.x[k]-c.re)+fabs(p.y[k]-c.im)+fabs(p.u[k])+fabs(p.v[k]);
        e+=MICRO_UNIT*p.r[k];
        p.m[k]=e;
        total+=e;
        if (w>largest) largest=w;
        double floor=w>anchor?w:anchor;
        double v=e/floor;
        if (v>tol) {
            if (!have_floor) {
                micro_floor(n,a,low);
                have_floor=1;
            }
            if (low[k]>floor) v=e/low[k];
            if (v>tol) return 0;
        }
        if (v>peak) peak=v;
    }
    double bn=MICRO_GUARD*(total/largest)+0x1p-1000;
    double be=MICRO_GUARD*peak+0x1p-1000;
    if (!(bn<=tol && be<=tol)) return 0;
    if (bounds) {
        int match=micro_locations(n,a,z,p.m,h,NULL) || micro_brackets(n,a,z) ||
                  micro_locations(n,a,z,NULL,h,NULL);
        *bounds=(PolyRootsBounds){bn,be,match ? -13 : -12,-12};
    }
    return 1;
}
#undef MICRO_LIMIT
#undef MICRO_UNIT
#undef MICRO_FLOOR
#undef MICRO_GUARD
#endif
#endif
