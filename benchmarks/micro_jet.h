/* Small-degree compensated Horner. Point residuals can certify locations
 * through polynomial interpolation. Higher derivatives are proposals only.
 * Included by micro_product.h under the same arithmetic assumptions. */
#ifndef SOLVER_MICRO_JET_H
#define SOLVER_MICRO_JET_H

typedef struct { MicroVec re,im; } MicroComplex;
typedef struct { V re,im; } MicroPoint;

static inline MicroComplex micro_axpy(MicroComplex c, MicroComplex w, V x, V y) {
    V ny=SUB(BROAD(0.),y);
    c.re=micro_term(c.re,w.re.h,x,MUL(w.re.l,x));
    c.im=micro_term(c.im,w.re.h,y,MUL(w.re.l,y));
    c.re=micro_term(c.re,w.im.h,ny,MUL(w.im.l,ny));
    c.im=micro_term(c.im,w.im.h,x,MUL(w.im.l,x));
    c.re=micro_sum(c.re.h,c.re.l);
    c.im=micro_sum(c.im.h,c.im.l);
    return c;
}

static inline MicroPoint micro_step(MicroPoint c, MicroPoint v, V x, V y) {
    return (MicroPoint){FNMA(v.im,y,FMA(v.re,x,c.re)),FMA(v.re,y,FMA(v.im,x,c.im))};
}

/* Value, first derivative and second and third Taylor coefficients
 * of p(2^s X)/2^(ns). Each lane's s is an independent nonnegative
 * integer. The argument of the scaled polynomial has modulus <= 1
 * up to the rounding of the magnitude used to choose that integer. */
static inline V micro_jet(int n,const cpx *a,V xr,V xi,V s,V r,MicroPoint *coeff) {
    V zero=BROAD(0.);
    V x=_mm512_scalef_pd(xr,SUB(zero,s)), y=_mm512_scalef_pd(xi,SUB(zero,s));
    MicroComplex f={{BROAD(a[n].re),zero},{BROAD(a[n].im),zero}};
    MicroComplex g={{zero,zero},{zero,zero}};
    MicroPoint h={zero,zero}, t={zero,zero};
    V mass=BROAD(fabs(a[n].re)+fabs(a[n].im));
    V e=zero;
    for (int j=n-1;j>=0;--j) {
        e=SUB(e,s);
        V ar=_mm512_scalef_pd(BROAD(a[j].re),e);
        V ai=_mm512_scalef_pd(BROAD(a[j].im),e);
        if (coeff) {
            t=micro_step(h,t,x,y);
            h=micro_step((MicroPoint){g.re.h,g.im.h},h,x,y);
            g=micro_axpy(f,g,x,y);
        } else {
            V weight=ADD(_mm512_abs_pd(ar),_mm512_abs_pd(ai));
            mass=FMA(mass,r,weight);
        }
        f=micro_axpy((MicroComplex){{ar,zero},{ai,zero}},f,x,y);
    }
    if (coeff) {
        coeff[0]=(MicroPoint){f.re.h,f.im.h};
        coeff[1]=(MicroPoint){g.re.h,g.im.h};
        coeff[2]=h;
        coeff[3]=t;
        return zero;
    }
    V size=ADD(_mm512_abs_pd(f.re.h),_mm512_abs_pd(f.im.h));
    return FMA(BROAD(n*0x1p-96),mass,size);
}

static inline V micro_scale(V r) {
    return _mm512_max_pd(BROAD(0.),ADD(_mm512_getexp_pd(r),BROAD(1.)));
}

#ifndef POLYROOTS_MICRO_STANDALONE
/* The nearest two zeros at a proposed square root of the polynomial
 * are approximated using the common cubic shift. All branches must
 * subsequently pass both the global test and the location check. */
static inline cpx micro_ratio(cpx x,cpx y) {
    double t=1./(y.re*y.re+y.im*y.im);
    return (cpx){(x.re*y.re+x.im*y.im)*t,(x.im*y.re-x.re*y.im)*t};
}

/* A two-sided square proposal below the FFT power filter's cutoff.
 * Compute each end independently, align the two branches by the
 * middle coefficient of the full row and check every coefficient.
 * The residual threshold is a hint only. */
static inline cpx micro_mul_pair(cpx x,cpx y) {
    return (cpx){x.re*y.re-x.im*y.im,x.re*y.im+x.im*y.re};
}
static inline double micro_size(cpx x) { return fabs(x.re)+fabs(x.im); }

static int micro_half(int d,const cpx *a,cpx *q,int step) {
    double x=sqrt(.5*(hypot(a[0].re,a[0].im)+fabs(a[0].re)));
    if (!(x>=0x1p-100 && x<=0x1p100)) return 0;
    double y=.5*a[0].im/x;
    q[0]=a[0].re>=0 ? (cpx){x,y} : (cpx){fabs(y),copysign(x,a[0].im)};
    cpx inv=micro_ratio((cpx){.5,0.},q[0]);
    for (int i=1;i<=d;++i) {
        cpx t=a[i*step];
        for (int j=1;j<i;++j) {
            cpx h=micro_mul_pair(q[j*step],q[(i-j)*step]);
            t.re-=h.re; t.im-=h.im;
        }
        q[i*step]=micro_mul_pair(t,inv);
        if (!(micro_size(q[i*step])<=0x1p120)) return 0;
    }
    return 1;
}
static int micro_small_square(int n,const cpx *a,cpx *q) {
    int d=n/2,k=d/2;
    if (!micro_half(k,a,q,1) || !micro_half(d-k-1,a+n,q+d,-1)) return 0;
    cpx t=a[d], s={0.,0.};
    if (!(d&1)) {
        cpx v=micro_mul_pair(q[k],q[k]);
        t.re-=v.re; t.im-=v.im;
    }
    for (int i=0;i<d-i;++i) {
        cpx v=micro_mul_pair(q[i],q[d-i]);
        s.re+=2.*v.re; s.im+=2.*v.im;
    }
    if (t.re*s.re+t.im*s.im<0.)
        for (int i=k+1;i<=d;++i) { q[i].re=-q[i].re; q[i].im=-q[i].im; }
    double peak=0;
    for (int i=0;i<=n;++i) peak=fmax(peak,micro_size(a[i]));
    for (int i=k+1;i<=d+k;++i) {
        cpx v=a[i];
        int l=i>d?i-d:0, r=i<d?i:d;
        for (int j=l;j<=r;++j) {
            cpx u=micro_mul_pair(q[j],q[i-j]);
            v.re-=u.re; v.im-=u.im;
        }
        if (!(micro_size(v)<=0x1p-24*peak)) return 0;
    }
    return 1;
}


static int micro_pairs(int n,const cpx *a,cpx *z) {
    int d=n/2;
    for (int i=0;i<d;i+=8) {
        double rx[8]={1.,1.,1.,1.,1.,1.,1.,1.},ry[8]={0.};
        int len=d-i<8?d-i:8;
        for (int j=0;j<len;++j) {
            rx[j]=z[i+j].re;
            ry[j]=z[i+j].im;
        }
        V x=_mm512_loadu_pd(rx), y=_mm512_loadu_pd(ry);
        V r=_mm512_sqrt_pd(FMA(x,x,MUL(y,y)));
        V s=micro_scale(r);
        MicroPoint row[4];
        micro_jet(n,a,x,y,s,BROAD(0.),row);
        double v[4][8],w[4][8],scale[8];
        for (int k=0;k<4;++k) {
            _mm512_storeu_pd(v[k],row[k].re);
            _mm512_storeu_pd(w[k],row[k].im);
        }
        _mm512_storeu_pd(scale,_mm512_scalef_pd(BROAD(1.),s));
        for (int j=0;j<len;++j) {
            cpx h={v[2][j],w[2][j]};
            cpx b=micro_ratio((cpx){-.5*v[1][j],-.5*w[1][j]},h);
            cpx c=micro_ratio((cpx){v[0][j],w[0][j]},h);
            cpx k=micro_ratio((cpx){-.5*v[3][j],-.5*w[3][j]},h);
            cpx q={(b.re*b.re-b.im*b.im)-c.re,2.*b.re*b.im-c.im};
            double t=sqrt(.5*(hypot(q.re,q.im)+fabs(q.re)));
            if (!(t>0. && t<.001)) return 0;
            double u=.5*q.im/t;
            cpx step=q.re>=0. ? (cpx){t,u} : (cpx){fabs(u),copysign(t,q.im)};
            b.re+=k.re*q.re-k.im*q.im;
            b.im+=k.re*q.im+k.im*q.re;
            double m=scale[j];
            z[i+j]=(cpx){rx[j]+m*(b.re-step.re),ry[j]+m*(b.im-step.im)};
            z[d+i+j]=(cpx){rx[j]+m*(b.re+step.re),ry[j]+m*(b.im+step.im)};
        }
    }
    return 1;
}
#endif
#endif
