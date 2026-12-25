/* A local expansion for a rounded cube. This is strictly a candidate
 * generator.
 * A failed split must leave the input centers unchanged. */
#ifndef SOLVER_TRIPLE_TRIAL_H
#define SOLVER_TRIPLE_TRIAL_H

static inline cpx triple_scale(cpx x,double c) {
    return (cpx){c*x.re,c*x.im};
}

/* Recover E = A - Q^3 before evaluation. The ordinary polynomial is
 * the normalized input used in power.c. Take an FFT longer than n to
 * avoid wrapping the leading coefficient into the constant term. */
static int cube_residual(int n,const double *real,const cpx *a,const cpx *q,
                         cpx *e,cpx *third) {
    int m=8;
    while (m<=n) m*=2;
    DDC *w=malloc((size_t)m*sizeof(*w)), *g=calloc((size_t)m,sizeof(*g));
    if (!w || !g) {free(w); free(g); return 0;}
    double peak=0.;
    for (int k=0;k<=n;++k)
        peak=fmax(peak,fmax(fabs(a[k].re),fabs(a[k].im)));
    int shift=-3*(ilogb(peak)/3), sign=real && real[0]<0 ? -1:1;
    for (int k=0;k<=n/3;++k) g[k]=dd_z(q[k]);
    precise_twiddles(w,m);
    precise_fft(g,w,m);
    for (int j=0;j<m;++j) {
        g[j]=dd_times(dd_times(g[j],g[j]),g[j]);
        g[j].im=dd_neg(g[j].im);
    }
    precise_fft(g,w,m);
    double top=0.;
    for (int k=0;k<=n;++k) {
        DDC v=dd_cscale(g[k],1./m);
        v.im=dd_neg(v.im);
        cpx x={sign*ldexp(a[k].re,shift),sign*ldexp(a[k].im,shift)};
        e[k]=dd_hi(dd_minus(dd_z(x),v));
        if (real) e[k].im=0.;
        top=fmax(top,fc_abs(e[k]));
        third[k]=triple_scale(x,((double)k*(k-1)*(k-2))/6.);
    }
    free(g);
    free(w);
    return top>1.e-23 && top<1.e-9;
}

/* Delta = u + A u^2 + B u^3. Compute the common displacement B u^3
 * without dividing by the small value of E. The two angular components
 * are stored so that their sums vanish also in working precision. */
static int triple_offsets(cpx e0,cpx e1,cpx e2,cpx d3,cpx d4,cpx d5,
                          DDC center,cpx *hi,cpx *lo,int stride) {
    if (!(fc_abs(d3)>0.)) return 0;
    cpx h=fc_div(d4,d3), k=fc_div(d5,d3);
    cpx r=triple_scale(fc_div(e0,d3),-1.);
    double theta=atan2(r.im,r.re)/3., mag=cbrt(fc_abs(r));
    if (!(mag>0. && mag<1.e-3)) return 0;
    cpx u={mag*cos(theta),mag*sin(theta)};
    cpx v0=fc_sub(e1,fc_mul(h,e0));
    cpx v=triple_scale(fc_div(fc_div(v0,d3),u),-1./3.);
    cpx t0=fc_sub(fc_sub(e2,fc_mul(h,v0)),fc_mul(k,e0));
    cpx t=triple_scale(fc_div(t0,d3),-1./3.);
    if (!(fc_abs(v)<.1*mag && fc_abs(t)<.01*mag)) return 0;
    DDC mid=dd_plus(center,dd_times(center,dd_z(t)));
    DDC x=dd_times(center,dd_z(u)), y=dd_times(center,dd_z(v));
    DDC rho={{-.5,0.},{0.8660254037844386,5.0175421109034514e-17}};
    DDC bar={rho.re,dd_neg(rho.im)};
    DDC a=dd_plus(x,y);
    DDC b=dd_plus(dd_times(rho,x),dd_times(bar,y));
    write_point(dd_plus(mid,a),hi,lo);
    write_point(dd_plus(mid,b),hi+stride,lo+stride);
    write_point(dd_minus(mid,dd_plus(a,b)),hi+2*stride,lo+2*stride);
    return 1;
}

static int separate_cube(int n,const double *real,const cpx *a,const cpx *q,
                         cpx *hi,cpx *lo) {
    int d=n/3, ok=0, hull[2]={0,n};
    cpx *work=malloc((size_t)(4*n+2)*sizeof(*work));
    double *flat=calloc((size_t)(2*n+1),sizeof(*flat));
    int *all=malloc((size_t)d*sizeof(*all));
    AnnularCover cover={0};
    if (!work || !flat || !all) goto end;
    cpx *e=work, *h=e+n+1;
    cpx *e0=h+n+1, *e1=e0+d, *e2=e1+d, *d3=e2+d, *d4=d3+d, *d5=d4+d;
    double *s=flat+n+1;
    if (!cube_residual(n,real,a,q,e,h) || !cover_build(&cover,n,flat,2,hull,0,1))
        goto end;
    for (int j=0;j<d;++j) {
        double r=fc_abs(hi[j]);
        if (!(r>0.) || !isfinite(r) || cover.shells[cover_find_shell(&cover,log(r))].is_gap)
            goto end;
        all[j]=j;
    }
    /* Use a fresh cover for each row. A materialized grid contains
     * coefficients, so equal geometry alone does not allow reusing it. */
    for (int pass=0;pass<4;++pass) {
        if (pass) {
            cover_free(&cover);
            cover=(AnnularCover){0};
            if (!cover_build(&cover,n,flat,2,hull,0,1)) goto end;
        }
        if (pass==1) for (int j=0;j<=n;++j) e[j]=triple_scale(e[j],.5*j*(j-1));
        if (pass==3) for (int j=0;j<=n;++j) h[j]=triple_scale(h[j],.25*(j-3));
        cpx *src=pass<2?e:h;
        cpx *vals[4]={e0,e2,d3,d4};
        cpx *derivs[4]={e1,d5,d4,d5};
        if (!eval_active_cover(n,src,flat,&cover,d,all,hi,24,vals[pass],derivs[pass],s,s+d))
            goto end;
    }
    for (int j=0;j<d;++j) {
        DDC center=dd_plus(dd_z(hi[j]),dd_z(lo[j]));
        cpx k=triple_scale(fc_sub(d5[j],triple_scale(d4[j],4.)),.2);
        if (!triple_offsets(e0[j],e1[j],e2[j],d3[j],d4[j],k,center,e+j,h+j,d))
            goto end;
    }
    memcpy(hi,e,(size_t)n*sizeof(*hi));
    memcpy(lo,h,(size_t)n*sizeof(*lo));
    ok=1;
end:
    cover_free(&cover);
    free(all); free(flat); free(work);
    return ok;
}
#endif
