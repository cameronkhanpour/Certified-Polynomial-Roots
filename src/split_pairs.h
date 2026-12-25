#ifndef POLYROOTS_SPLIT_PAIRS_H
#define POLYROOTS_SPLIT_PAIRS_H

/* First-order splitting of an approximate square. All results here are
 * numerical proposals. The complete
 * output must pass an independent product check on the input polynomial.
 *
 * Write the normalized input as A=Q^2+E. Form the small E in two-limb
 * arithmetic. The determinant of the local quadratic no longer needs
 * a high precision evaluation of A at each approximate zero of Q. */
static int pair_residual(int n, const double *real, const cpx *a, const cpx *q,
                         cpx *error, cpx *curvature) {
    int m = 8;
    while (m < n) m *= 2;
    DDC *g = calloc((size_t)m,sizeof(*g)), *w = malloc((size_t)m*sizeof(*w));
    if (!g || !w) { free(g); free(w); return 0; }
    double peak = 0.;
    for (int i = 0; i <= n; ++i) {
        double t = real ? fabs(real[i]) : fmax(fabs(a[i].re),fabs(a[i].im));
        peak = fmax(peak,t);
    }
    /* Same binary multiplier and sign as the power filter. */
    int shift = -2*(ilogb(peak)/2), sign = real && real[0] < 0 ? -1 : 1;
    for (int j = 0; j <= n/2; ++j) g[j] = dd_z(q[j]);
    precise_twiddles(w,m);
    precise_fft(g,w,m);
    for (int j = 0; j < m; ++j) {
        g[j] = dd_times(g[j],g[j]);
        g[j].im = dd_neg(g[j].im);
    }
    precise_fft(g,w,m);
    free(w);
    DDC last = dd_times(dd_z(q[n/2]),dd_z(q[n/2]));
    double maximum = 0.;
    for (int k = 0; k <= n; ++k) {
        DDC v = last;
        if (k < m) {
            v = dd_cscale(g[k],1./m);
            v.im = dd_neg(v.im);
            if (!k && m == n) v = dd_minus(v,last);
        }
        cpx u = real ? (cpx){real[k],0.} : a[k];
        u = (cpx){sign*ldexp(u.re,shift),sign*ldexp(u.im,shift)};
        error[k] = dd_hi(dd_minus(dd_z(u),v));
        if (real) error[k].im = 0.;
        maximum = fmax(maximum,fc_abs(error[k]));
        double c = 0.5*k*(k-1);
        curvature[k] = (cpx){c*u.re,c*u.im};
    }
    free(g);
    /* Do not introduce spurious splits in exact small-integer powers. */
    return maximum > 1.e-23 && maximum < 1.e-10;
}

/* Evaluate E, XE', D=X^2 A''/2 and XD' using one common geometry.
 * The same log weights give identical shell choices, rotations and
 * scalings on both calls. Thus ratios cancel the working scale. */
static int pair_values(int n, const cpx *a, const cpx *z, const int *all,
                       const double *flat, cpx *v, cpx *dv, double *scratch) {
    AnnularCover cov = {0};
    int hull[2] = {0,n};
    int ok = cover_build(&cov,n,flat,2,hull,0,1);
    for (int k = 0; ok && k < n/2; ++k) {
        double r = fc_abs(z[k]);
        if (!(r > 0 && isfinite(r)) ||
            cov.shells[cover_find_shell(&cov,log(r))].is_gap) ok = 0;
    }
    if (ok)
        ok = eval_active_cover(n,a,flat,&cov,n/2,all,z,24,v,dv,scratch,scratch+n/2);
    cover_free(&cov);
    return ok;
}

int fast_ea_split_pairs(int n, const double *real, const cpx *a, const cpx *q, cpx *z) {
    if (n < 64 || n%2 || n > (1<<20) || (!real && !a) || !q || !z) return 0;
    int d = n/2, ok = 0;
    cpx *work = malloc((size_t)(4*n+2)*sizeof(*work));
    double *flat = calloc((size_t)(2*n+1),sizeof(*flat));
    int *all = malloc((size_t)d*sizeof(*all));
    if (!work || !flat || !all) goto done;
    cpx *e = work, *h = e+n+1, *v = h+n+1, *dv = v+d, *w = dv+d, *dw = w+d;
    if (!pair_residual(n,real,a,q,e,h)) goto done;
    for (int k = 0; k < d; ++k) all[k] = k;
    if (!pair_values(n,e,z,all,flat,v,dv,flat+n+1) ||
        !pair_values(n,h,z,all,flat,w,dw,flat+n+1)) goto done;
    /* At an exact Q-root c, let t=(X-c)/c and use the expansion
     * E(c) + c E'(c)t + D(c)t^2 + (c D'(c)-2D(c))t^3/3 + ...
     * The midpoint correction includes the common cubic displacement. */
    for (int k = 0; k < d; ++k) {
        if (!(fc_abs(w[k]) > 0.)) goto done;
        cpx f = fc_div(v[k],w[k]), t2 = {-f.re,-f.im};
        double x = sqrt(0.5*(fc_abs(t2)+fabs(t2.re)));
        if (!(x <= 1.e-5)) goto done;
        double y = x ? 0.5*t2.im/x : 0.;
        cpx t = t2.re >= 0 ? (cpx){x,y} : (cpx){fabs(y),copysign(x,t2.im)};
        cpx third = fc_sub(dw[k],fc_add(w[k],w[k]));
        cpx corr = fc_mul(third,t2);
        cpx shift = fc_div(fc_add(dv[k],(cpx){corr.re/3.,corr.im/3.}),w[k]);
        if (!(fc_abs(shift) < 1.e-10)) goto done;
        cpx center = {-0.5*shift.re,-0.5*shift.im};
        e[k] = fc_add(z[k],fc_mul(z[k],fc_sub(center,t)));
        e[k+d] = fc_add(z[k],fc_mul(z[k],fc_add(center,t)));
        if (!isfinite(fc_abs(e[k])) || !isfinite(fc_abs(e[k+d]))) goto done;
    }
    memcpy(z,e,(size_t)n*sizeof(*z));
    ok = 1;
done:
    free(all);
    free(flat);
    free(work);
    return ok;
}

#endif
