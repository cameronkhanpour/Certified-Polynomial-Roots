/* Proposals only. A successful analytic formula does not bypass either
 * certificate. Include within the vector solver. */
#ifndef SOLVER_MICRO_SHORT_H
#define SOLVER_MICRO_SHORT_H

static int micro_quadratic(double a,double b,double c,cpx *out) {
    if (!a || !c) return 0;
    double prod=4.*a*c;
    double d=fma(b,b,-prod)-fma(4.*a,c,-prod);
    if (d>=0.) {
        double q=-.5*(b+copysign(sqrt(d),b));
        if (!q) return 0;
        out[0]=(cpx){c/q,0.};
        out[1]=(cpx){q/a,0.};
    } else {
        double scale=.5/a;
        out[0]=(cpx){-b*scale,sqrt(-d)*scale};
        out[1]=(cpx){out[0].re,-out[0].im};
    }
    return isfinite(out[0].re) && isfinite(out[0].im) && isfinite(out[1].re);
}

static int micro_cubic(const cpx *a,cpx *out) {
    /* Peel a separated real zero at either end, then solve the
     * remaining quadratic. Prefer exact factors (X-s)(c X^2+d). */
    double b=a[0].re, c=a[1].re, d=a[2].re, e=a[3].re;
    if (!b || !e) return 0;
    if (c && fabs(b)==fabs(c) && (b==c ? d==e : d==-e)) {
        out[0]=(cpx){b==c ? -1. : 1.,0.};
        return micro_quadratic(e,0.,c,out+1);
    }
    int reverse=fabs(d*d*b)>fabs(c*c*e);
    if (reverse) {
        double u=b; b=e; e=u;
        u=c; c=d; d=u;
    }
    if (!c) return 0;
    double s=-b/c;
    for (int iter=0;iter<6;++iter) {
        double h=fma(s,e,d);
        double q=fma(s,h,c);
        double f=fma(s,q,b);
        if (fabs(f)<=0x1p-49*fabs(b)) break;
        double r=h+s*e;
        double g=fma(s,r,q);
        double v=f/g;
        s-=v/(1.-v*((r+s*e)/g));
    }
    if (!(fabs(s)>0. && isfinite(s))) return 0;
    /* The quotient's constant coefficient comes from the other end. */
    double u=fma(s,e,d);
    out[0]=(cpx){reverse?1./s:s,0.};
    return reverse?micro_quadratic(-b/s,u,e,out+1):micro_quadratic(e,u,-b/s,out+1);
}

static int micro_short(int n,const cpx *a,cpx *z) {
    int real=1;
    for (int j=0;j<=n;++j) {
        if (a[j].im) real=0;
        if (!(fabs(a[j].re)<=0x1p330 && fabs(a[j].im)<=0x1p330)) return 0;
    }
    if (n==1) {
        double t=1./(a[1].re*a[1].re+a[1].im*a[1].im);
        *z=(cpx){-(a[0].re*a[1].re+a[0].im*a[1].im)*t,
                  (a[0].re*a[1].im-a[0].im*a[1].re)*t};
        return isfinite(z->re) && isfinite(z->im);
    }
    if (real && n==2) return micro_quadratic(a[2].re,a[1].re,a[0].re,z);
    if (real && n==3) return micro_cubic(a,z);
    return 0;
}

/* Strictly separated adjacent radii give direct binomial starts.
 * These hints avoid elementary functions on strongly graded inputs. */
static int micro_ratios(int n,const cpx *a,double *rx,double *ry) {
    double prev=0.;
    for (int i=0;i<n;++i) {
        cpx u=a[i], v=a[i+1];
        double t=1./(v.re*v.re+v.im*v.im);
        if (!(t>=0x1p-700 && t<=0x1p700)) return 0;
        double x=-(u.re*v.re+u.im*v.im)*t;
        double y=(u.re*v.im-u.im*v.re)*t;
        double rad=x*x+y*y;
        if (!(rad>4.*prev && rad>=0x1p-200 && rad<=0x1p200)) return 0;
        prev=rad;
        rx[i]=x; ry[i]=y;
    }
    return 1;
}
#endif
