/* Two-limb proposals for approximate powers. This optional build uses
 * the same internal evaluation and convolution routines as the ordinary
 * generator. It does not replace the library or certify any answer. */
#include "fast_ea_fmm.c"
#include "power.h"

enum { POWER_MAX = 32768 };

static void write_point(DDC v, cpx *hi, cpx *lo) {
    *hi = dd_hi(v);
    *lo = (cpx){v.re.lo, v.im.lo};
}

#include "triple_trial.h"

/* Work about each zero c of Q. Set X=c(1+t). The two small roots
 * have squared leading displacement -E(c)/D(c), D=X^2 A''/2. Retain
 * their common translation including the cubic term. Preserve the low
 * bits of the center, the translation and the two opposite shifts.
 * A failure leaves the quotient points unchanged. */
static int separate(int n, const double *real, const cpx *a, const cpx *q,
                    cpx *hi, cpx *lo) {
    int d = n/2, ok = 0;
    cpx *work = malloc((size_t)(4*n+2)*sizeof(*work));
    double *flat = calloc((size_t)(2*n+1),sizeof(*flat));
    int *all = malloc((size_t)d*sizeof(*all));
    if (!work || !flat || !all) goto done;
    cpx *e = work, *h = e+n+1, *v = h+n+1, *dv = v+d, *w = dv+d, *dw = w+d;
    if (!pair_residual(n,real,a,q,e,h)) goto done;
    for (int k = 0; k < d; ++k) all[k] = k;
    if (!pair_values(n,e,hi,all,flat,v,dv,flat+n+1) ||
        !pair_values(n,h,hi,all,flat,w,dw,flat+n+1)) goto done;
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
        /* Do not add the common displacement to the much larger
         * signed split in one limb. This could shift both points. */
        DDC center = dd_plus(dd_z(hi[k]),dd_z(lo[k]));
        DDC mid = dd_minus(center,dd_cscale(dd_times(center,dd_z(shift)),0.5));
        DDC offset = dd_times(center,dd_z(t));
        write_point(dd_minus(mid,offset),e+k,h+k);
        write_point(dd_plus(mid,offset),e+d+k,h+d+k);
    }
    memcpy(hi,e,(size_t)n*sizeof(*hi));
    memcpy(lo,h,(size_t)n*sizeof(*lo));
    ok = 1;
done:
    free(all);
    free(flat);
    free(work);
    return ok;
}

/* 0 declines, 2/3 duplicates, 4 proposes pairs, 5 proposes triples.
 * The caller must verify hi+lo against the ORIGINAL input, including
 * all repeated factors. The optional correction replaces (rather than
 * accumulates on) the low component since it is computed at hi. */
int polyroots_power_points(int n, const cpx *a, cpx *hi, cpx *lo,
                      int correct, int pairs) {
    if (n < 64 || n > POWER_MAX || (n%2 && n%3) || !a || !hi || !lo ||
        (!a[0].re && !a[0].im) || (!a[n].re && !a[n].im)) return 0;
    int is_real = 1, power = 0;
    for (int j = 0; j <= n; ++j) {
        if (!isfinite(a[j].re) || !isfinite(a[j].im)) return 0;
        if (a[j].im) is_real = 0;
    }
    double *real = NULL;
    if (is_real) {
        real = malloc((size_t)(n+1)*sizeof(*real));
        if (!real) return 0;
        for (int j = 0; j <= n; ++j) real[j] = a[j].re;
    }
    cpx *q = polyroots_power_factor(n,real,a,&power);
    int result = 0;
    if (!q || (power != 2 && power != 3) || n%power) goto done;
    int d = n/power;
    if (fast_ea_accelerated_extra(d,q,hi,lo)) goto done;
    if (correct && !fast_ea_accelerated_corrections(d,q,hi,lo+d)) {
        for (int j = 0; j < d; ++j) lo[j] = (cpx){-lo[d+j].re,-lo[d+j].im};
    }
    if (pairs && power == 2 && separate(n,real,a,q,hi,lo)) {
        result = 4;
    } else if (pairs && power == 3 && separate_cube(n,real,a,q,hi,lo)) {
        result = 5;
    } else {
        for (int k = 1; k < power; ++k) {
            memcpy(hi+d*k,hi,(size_t)d*sizeof(*hi));
            memcpy(lo+d*k,lo,(size_t)d*sizeof(*lo));
        }
        result = power;
    }
    for (int j = 0; j < n; ++j)
        if (!isfinite(hi[j].re) || !isfinite(hi[j].im) ||
            !isfinite(lo[j].re) || !isfinite(lo[j].im)) result = 0;
done:
    free(q);
    free(real);
    return result;
}

/* A quotient from a rounded integer grid, or from projected moments.
 * A row of equal coefficients has the nontrivial roots of unity. */
int polyroots_quotient_points(int n, const cpx *q, cpx *hi, cpx *lo, int correct) {
    if (n<1 || n>POWER_MAX || !q || !hi || !lo ||
        (!q[0].re && !q[0].im) || (!q[n].re && !q[n].im)) return 0;
    int geometric=1;
    for (int j=0;j<=n;++j) {
        if (!isfinite(q[j].re) || !isfinite(q[j].im)) return 0;
        if (q[j].re!=q[0].re || q[j].im!=q[0].im) geometric=0;
    }
    if (geometric && n>=3 && !(n&(n+1))) {
        DDC *w=malloc((size_t)(n+1)*sizeof(*w));
        if (!w) return 0;
        precise_twiddles(w,n+1);
        for (int k=0;k<n;++k) write_point(w[k+1],hi+k,lo+k);
        free(w);
        return 1;
    }
    if (fast_ea_accelerated_extra(n,q,hi,lo)) return 0;
    if (correct) {
        cpx *temp=malloc((size_t)n*sizeof(*temp));
        if (!temp) return 0;
        if (!fast_ea_accelerated_corrections(n,q,hi,temp)) {
            for (int j=0;j<n;++j) lo[j]=(cpx){-temp[j].re,-temp[j].im};
        }
        free(temp);
    }
    for (int j=0;j<n;++j)
        if (!isfinite(hi[j].re) || !isfinite(hi[j].im) ||
            !isfinite(lo[j].re) || !isfinite(lo[j].im)) return 0;
    return 1;
}

/* Orthogonal projection in the interior coefficient positions.
 * At stage k, W_i is proportional to binom(i+k,k) binom(d-i+k,k).
 * A change along X (X-1)^k W(X) fixes the current moment without
 * changing lower moments or either endpoint. The caller always checks
 * the resulting point set against a, even for tiny projections. */
static DD beta_weight(int i, int d, int k) {
    DD w={1.,0.};
    for (int t=1;t<=k;++t) w=dd_scale(w,(double)(i+t)*(double)(d-i+t));
    return w;
}

int polyroots_quotient_project(int n, const cpx *a, cpx *q, double til, int limit) {
    if (n<32 || n>POWER_MAX || !a || !q || (!a[0].re && !a[0].im) ||
        (!a[n].re && !a[n].im) || !(til>0. && til<1.) || limit<2 || limit>12) return 0;
    cpx sum={0}, neg={0};
    double peak=0.;
    for (int j=0;j<=n;++j) {
        if (!isfinite(a[j].re) || !isfinite(a[j].im)) return 0;
        peak=fmax(peak,fabs(a[j].re)+fabs(a[j].im));
        sum=fc_add(sum,a[j]);
        neg=(j&1) ? fc_sub(neg,a[j]) : fc_add(neg,a[j]);
    }
    if (!(peak>=0x1p-360 && peak<=0x1p360)) return 0;
    int sign=fc_abs(sum)<=fc_abs(neg) ? 1 : -1;
    if (fc_abs(sign>0?sum:neg)>peak*(n*0x1p-33)) return 0;
    DDC *v=malloc((size_t)(n+1)*sizeof(*v));
    if (!v) return 0;
    double energy=0.;
    for (int j=0;j<=n;++j) {
        energy+=a[j].re*a[j].re+a[j].im*a[j].im;
        v[j]=dd_z(a[j]);
        if ((j&1) && sign<0) v[j]=dd_cscale(v[j],-1.);
    }
    double bin=1.;
    int k=0;
    for (;k<limit;++k) {
        int m=n-k, d=m-2;
        DDC r=v[0];
        for (int i=1;i<=m;++i) r=dd_plus(r,v[i]);
        if (k) bin=bin*(2*k)*(2*k-1)/(k*k);
        DD eta={bin*(2*k+1),0.};
        for (int j=1;j<=2*k+1;++j) eta=dd_mul(eta,dd_inv((double)(d+j)));
        DDC e=dd_real_mul(r,eta);
        double delta=fc_abs(dd_hi(dd_real_mul(e,beta_weight(0,d,k))));
        if (!(delta<=0.25*til*peak)) break;
        DDC acc=dd_cscale(v[0],-1.);
        v[0]=acc;
        for (int j=1;j<m-1;++j) {
            DDC part=dd_minus(v[j],dd_real_mul(e,beta_weight(j-1,d,k)));
            acc=dd_minus(acc,part);
            v[j]=acc;
        }
        v[m-1]=v[m];
        /* Once a factor has disappeared, another division can turn
         * a small residual into a large, slowly varying quotient. Keep
         * the last row before this growth. */
        double next=0.;
        for (int j=0;j<m;++j)
            next+=v[j].re.hi*v[j].re.hi+v[j].im.hi*v[j].im.hi;
        if (!(next<=4.*energy)) break;
        energy=next;
        if (k>=1) for (int j=0;j<m;++j) q[j]=dd_hi(v[j]);
    }
    free(v);
    return k>=2 ? k*sign : 0;
}

#include "packet_refine.h"
