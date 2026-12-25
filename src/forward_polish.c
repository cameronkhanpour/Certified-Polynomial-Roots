/* Optional small-block polishing on the original coefficients.
 * The EA update is a proposal. An accepted list has n disjoint root
 * inclusion disks and a new whole-product certificate. */
#include "product_internal.h"
#include "power.h"
#include <float.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

#define FORWARD_MAX 1024

#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC optimize ("fp-contract=off")
#endif

static double magnitude(cpx z) {
    return fmax(fabs(z.re),fabs(z.im));
}

#include "forward_vector.h"

static cpx add(cpx a, cpx b) {
    return (cpx){a.re+b.re,a.im+b.im};
}

static cpx sub(cpx a, cpx b) {
    return (cpx){a.re-b.re,a.im-b.im};
}

static cpx times(cpx a, cpx b) {
    return (cpx){a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re};
}

static cpx divide(cpx a, cpx b) {
    double peak = magnitude(b);
    if (peak < 0x1p-450 || peak > 0x1p450) {
        if (!(peak > 0.) || !isfinite(peak)) return (cpx){NAN,NAN};
        int e;
        frexp(peak,&e);
        a = (cpx){ldexp(a.re,-e),ldexp(a.im,-e)};
        b = (cpx){ldexp(b.re,-e),ldexp(b.im,-e)};
    }
    double d = b.re*b.re+b.im*b.im;
    return (cpx){(a.re*b.re+a.im*b.im)/d,(a.im*b.re-a.re*b.im)/d};
}

static int usable(cpx z) {
    return isfinite(z.re) && isfinite(z.im) &&
           magnitude(z) >= 0x1p-120 && magnitude(z) <= 0x1p120;
}

/* Accurate sum for the step. Return an absolute majorant for the check.
 * Two successive error-free sums preserve cancellations in a deep jet. */
static double sum_parts(double x, double y, double z, double *value) {
    double a = x+y, b = a-x, lo = (x-(a-b))+(y-b);
    double h = a+z, c = h-a, t = (a-(h-c))+(z-c);
    *value = h+(lo+t);
    return fabs(h)+fabs(t)+fabs(lo);
}

/* At the represented point w compute f(w) and w f'(w). The old jet
 * routine supplies absolute errors for both, even at a near-zero value.
 * A third component is used for cancellation in the numerator. */
static int evaluate(int n, const cpx *a, cpx w, cpx *p, cpx *d, double e, double *rel,
                    double *interval) {
    cpx v[4];
    if (e == 0.) {
        double b[2];
        if (polyroots_compensated_jet(n+1,a,w.re,w.im,v,b)) return 0;
        if (interval) interval[2] = b[0];
        *d = add(v[2],v[3]);
        *p = add(v[0],v[1]);
        e = (n+1)*0x1p-95*b[0]+0x1p-48*b[1]+0x1p-800;
    }
    if (!isfinite(d->re) || !isfinite(d->im)) return 0;
    double lower = magnitude(*d)*(1.-0x1p-40) - (n+1)*e*(1.+0x1p-40);
    double mass = fabs(p->re)+fabs(p->im);
    if (e > fmax(mass*0x1p-10,magnitude(*d)*0x1p-56)) {
        double deep;
        if (polyroots_jet_deep(n+1,a,w.re,w.im,v,&deep)) return 0;
        mass = sum_parts(v[0].re,v[1].re,v[2].re,&p->re) +
               sum_parts(v[0].im,v[1].im,v[2].im,&p->im);
        e = 0x1p-46*deep+0x1p-800;
    }
    if (!isfinite(mass) || !isfinite(e) || !isfinite(lower)) return 0;
    *rel = lower > 0x1p-800 ? (1.+0x1p-36)*n*(mass+e)/lower : INFINITY;
    if (interval) {
        interval[0] = (mass+e)*(1.+0x1p-36)+0x1p-800;
        interval[1] = lower;
    }
    return 1;
}

/* The large-degree matching check occasionally needs a sharper
 * pointwise bound. Compare f(w exp(t)) to its linear term on a
 * small circle. A geometric tail bound covers any omitted terms.
 * Here n is the retained degree. */
static int match_disk(int n, const cpx *a, cpx z, int reversed, double target,
                      ForwardJob job, double tail) {
    cpx w = job.w, p = job.p, d = job.d;
    double rel, interval[3] = {0.,0.,job.weight};
    if (!usable(z) || !usable(w) ||
        !evaluate(n,a,w,&p,&d,job.error,&rel,interval)) return 0;
    cpx defect = reversed ? sub(times(z,w),(cpx){1.,0.}) : (cpx){0.,0.};
    double gap = fabs(defect.re) + fabs(defect.im) + 0x1p-49;
    if (!(gap <= 0.125*target)) return 0;
    if (!tail && (2.*rel+gap)*(1.+0x1p-36) <= target) return 1;
    double total = interval[0]+tail;
    if (!(interval[1] > 0.)) return 0;
    /* For a tiny residual a smaller circle sharply reduces the
     * cost of the Taylor remainder and the moment errors. */
    double h = fmin(0.375*target,fmax(0x1p-96,4.*total/interval[1]));
    double lower = h*interval[1];
    if (!(total < lower)) return 0;
    double count = n+1.;
    double mass = interval[2];
    if (!(mass > 0.)) return 0;
    double power = n*h;
    double moment_error = 0x1p-47*count*count*mass;
    double factor = h;
    for (int k = 2; k <= 7; ++k) {
        power *= n*h;
        if ((1.+0x1p-30)*(total+power*mass+0x1p-400) < lower) return 1;
        if (k == 7) break;
        cpx moment;
        if (polyroots_jet_moment(n+1,a,w.re,w.im,k,&moment)) return 0;
        moment_error *= count;
        factor *= h/k;
        total += factor*(fabs(moment.re)+fabs(moment.im)+moment_error);
    }
    return 0;
}

#include "forward_fixed.h"

int polyroots_forward_disks(int n, const cpx *a, const cpx *z, int reversed,
                       const PolyRootsMatchPoint *points, int count, double tail,
                       int full, int *left) {
    /* Fixed-size tiles also bound the temporary storage. */
    ForwardJob jobs[64];
    while (count > 0) {
        int size = count < 64 ? count : 64;
        for (int k = 0; k < size; ++k) jobs[k] = (ForwardJob){.w=points[k].w};
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
        if (size >= 4) forward_compensate(n,a,jobs,size);
#endif
        for (int k = 0; k < size; ++k)
            if (!match_disk(n,a,z[points[k].index],reversed,points[k].target,jobs[k],tail)) {
                if (*left<=0) return 0;
                --*left;
                if (!forward_fixed(full,a,points[k].w,points[k].target)) return 0;
            }
        points += size;
        count -= size;
    }
    return 1;
}

/* A Jacobi sweep at the current centers. In the reciprocal coordinate
 * w=1/z the scaled interaction is (n-1)-sum z/(z-z_j). No divisions or
 * roundoff estimates from the interaction kernel enter a certificate. */
static int polish(int n, const cpx *a, const cpx *reverse, cpx *z, cpx *next,
                  ForwardJob *jobs, unsigned char *fixed, double target, double *radius) {
    const cpx one = {1.,0.};
    double largest = 0.;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    double x[FORWARD_MAX+PROPOSAL_WIDTH] = {0}, y[FORWARD_MAX+PROPOSAL_WIDTH] = {0};
#endif
    for (int it = 1; it <= 48; ++it) {
        int active = 0, l = 0, r = n;
        for (int i = 0; i < n; ++i) {
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
            x[i] = z[i].re;
            y[i] = z[i].im;
#endif
            if (fixed[i]) continue;
            if (!usable(z[i])) return 0;
            int rev = z[i].re*z[i].re + z[i].im*z[i].im > 1.;
            jobs[rev ? --r : l++] = (ForwardJob){.index=i,.inverse=rev,
                .w=rev ? divide(one,z[i]) : z[i]};
        }
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
        if (l >= 4) forward_batch(n,a,jobs,l);
        if (n-r >= 4) forward_batch(n,reverse,jobs+r,n-r);
#endif
        for (int k = 0; k < l+n-r; ++k) {
            ForwardJob *job = jobs+(k < l ? k : r+k-l);
            int i = job->index, rev = job->inverse;
            cpx w = job->w, p = job->p, d = job->d;
            double rel = INFINITY;
            if (!job->speculative &&
                !evaluate(n,rev ? reverse : a,w,&p,&d,job->error,&rel,NULL)) return 0;
            /* If reciprocal, charge the defect of the actual stored
             * product z*w versus one. Each component product is small. */
            double defect = 0.;
            if (rev) {
                cpx t = sub(times(z[i],w),one);
                defect = fabs(t.re)+fabs(t.im)+0x1p-49;
            }
            double bound = (2.*rel + defect)*(1.+0x1p-36) + 0x1p-500;
            if (bound <= target && rel <= (n*0x1p-49)) {
                fixed[i] = 1;
                next[i] = z[i];
                largest = fmax(largest,bound);
                continue;
            }
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
            cpx s = times(z[i],proposal_near(n,x,y,z[i]));
#else
            cpx s = {0.,0.};
            for (int j = 0; j < n; ++j) {
                if (i != j) s = add(s,divide(z[i],sub(z[i],z[j])));
            }
#endif
            if (rev) s = sub((cpx){n-1.,0.},s);
            cpx u = divide(p,sub(d,times(s,p)));
            /* Leave exact symmetry if a real pair is trapped, or a
             * conjugate pair is approaching two distinct real roots. */
            if ((it==3 || it==11 || it==19) && magnitude(u)>1.e-13)
                u = times(u,(cpx){1.,0.125});
            cpx v = times(w,sub(one,u));
            next[i] = rev ? divide(one,v) : v;
            if (!usable(next[i])) return 0;
            ++active;
        }
        if (!active) {
            for (int i = 1; i < n; ++i)
                for (int j = 0; j < i; ++j) {
                    double r = 4.*largest*(magnitude(z[i])+magnitude(z[j]));
                    if (!(magnitude(sub(z[i],z[j])) > r)) return 0;
                }
            *radius = largest;
            return it;
        }
        memcpy(z,next,(size_t)n*sizeof(*z));
    }
    return 0;
}

/* Integer component log hull, with a deterministic phase offset per
 * segment. Seed quality has no bearing on either final certificate. */
static int initialize(int n, const cpx *a, cpx *out) {
    if (n == 1) {
        out[0] = divide((cpx){-a[0].re,-a[0].im},a[1]);
        return 1;
    }
    int index[FORWARD_MAX+1], height[FORWARD_MAX+1], h = 0;
    for (int k = 0; k <= n; ++k) {
        if (!magnitude(a[k])) continue;
        int y;
        frexp(magnitude(a[k]),&y);
        while (h >= 2) {
            int i = index[h-2], j = index[h-1], b = height[h-1];
            if ((b-height[h-2])*(k-j) > (y-b)*(j-i)) break;
            --h;
        }
        index[h] = k;
        height[h++] = y;
    }
    int grid = 8;
    for (int j = 1; j < h; ++j)
        while (grid < 8*(index[j]-index[j-1])) grid *= 2;
    for (int j = 1; j < h; ++j) {
        int width = index[j]-index[j-1], d = height[j-1]-height[j];
        int e = abs(d)/width, r = abs(d)%width;
        if (e > 118) return 0;
        double size = ldexp((1.-r/(2.*width))*(1.-1./(16.*width)),-e);
        if (d > 0) size = 1./size;
        int phase = 2+5*(j-1)%7;
        for (int k = 0; k < width; ++k) {
            int q = ((16*k+phase)*grid)/(16*width);
            double angle = 6.28318530717958647693*q/grid;
            out[index[j-1]+k] = (cpx){size*cos(angle),size*sin(d > 0 ? -angle : angle)};
        }
    }
    return 1;
}

/* A rounded square usually has pairs of distinct roots. A factor
 * detected by the power filter only proposes centers. In each chart
 * seed the two nearby roots by solving the local quadratic of the
 * original polynomial, then perform the ordinary inclusion tests.
 * No Taylor remainder estimate is needed for these guesses. */
static int paired_seeds(int n, const cpx *a, const cpx *reverse, cpx *out,
                        cpx *tmp, ForwardJob *jobs, unsigned char *fixed) {
    if (n < 64 || n%2) return 0;
    int power, d = n/2;
    cpx *q = polyroots_power_factor(n,NULL,a,&power);
    if (!q) return 0;
    if (power != 2 || !initialize(d,q,out)) { free(q); return 0; }
    /* tmp has n slots. The reverse factor uses d+1 and the second half
     * of the final output buffer can serve as d temporary points. */
    for (int i = 0; i <= d; ++i) tmp[i] = q[d-i];
    double radius;
    int ok = polish(d,q,tmp,out,out+d,jobs,fixed,1.e-10,&radius);
    free(q);
    memset(fixed,0,(size_t)d);
    if (!ok) return 0;
    const cpx one = {1.,0.};
    int l = 0, r = d;
    for (int i = 0; i < d; ++i) {
        cpx z = out[i];
        int rev = z.re*z.re+z.im*z.im > 1.;
        jobs[rev ? --r : l++] = (ForwardJob){.index=i,.inverse=rev,
                                             .w=rev ? divide(one,z) : z};
    }
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    forward_compensate(n,a,jobs,l);
    forward_compensate(n,reverse,jobs+l,d-l);
#endif
    for (int k = 0; k < d; ++k) {
        ForwardJob *job = jobs+k;
        const cpx *f = job->inverse ? reverse : a;
        cpx w = job->w, p = job->p, slope = job->d, h = {0.,0.};
        if (!job->error && !evaluate(n,f,w,&p,&slope,0.,&radius,NULL)) return 0;
        for (int j = n; j >= 2; --j) {
            double c = 0.5*j*(j-1);
            h = add(times(h,w),(cpx){c*f[j].re,c*f[j].im});
        }
        h = times(h,times(w,w));
        cpx v = divide(slope,h);
        cpx mid = {-0.5*v.re,-0.5*v.im};
        cpx disc = sub(times(mid,mid),divide(p,h));
        double x = sqrt(0.5*(hypot(disc.re,disc.im)+fabs(disc.re)));
        if (!(x > 0 && x < 0.01)) return 0;
        double y = 0.5*disc.im/x;
        cpx t = disc.re >= 0 ? (cpx){x,y} : (cpx){fabs(y),copysign(x,disc.im)};
        cpx base = times(w,add(one,mid)), delta = times(w,t);
        cpx u = sub(base,delta), v2 = add(base,delta);
        out[k] = job->inverse ? divide(one,u) : u;
        out[k+d] = job->inverse ? divide(one,v2) : v2;
        if (!usable(out[k]) || !usable(out[k+d]) ||
            (out[k].re == out[k+d].re && out[k].im == out[k+d].im)) return 0;
    }
    return 1;
}

int polyroots_polish_accelerated(int n, const cpx *a, const cpx *start, cpx *out,
                      double tolerance, double target, PolyRootsBounds *bounds, double *relative) {
    if (n < 1 || n > FORWARD_MAX || !a || !out || !relative ||
        !(0 < tolerance && tolerance < 1) || !(0 < target && target <= 1.e-6))
        return POLYROOTS_BAD_INPUT;
    *relative = INFINITY;
    if (!magnitude(a[0]) || !magnitude(a[n]) || !polyroots_jet_ready()) return POLYROOTS_NOT_VERIFIED;
    for (int i = 0; i <= n; ++i)
        if (!isfinite(a[i].re) || !isfinite(a[i].im) || magnitude(a[i])>0x1p440)
            return POLYROOTS_NOT_VERIFIED;
    cpx *work = malloc((size_t)(2*n+1)*sizeof(*work));
    unsigned char *fixed = calloc((size_t)n,1);
    ForwardJob *jobs = malloc((size_t)n*sizeof(*jobs));
    if (!work || !fixed || !jobs) { free(work); free(fixed); free(jobs); return -1; }
    for (int i = 0; i <= n; ++i) work[i] = a[n-i];
    double radius;
    if (start) memcpy(out,start,(size_t)n*sizeof(*out));
    int ready = start || paired_seeds(n,a,work,out,work+n+1,jobs,fixed) || initialize(n,a,out);
    int ok = ready && polish(n,a,work,out,work+n+1,jobs,fixed,target,&radius);
    free(jobs);
    free(work);
    free(fixed);
    if (!ok) return POLYROOTS_NOT_VERIFIED;
    int rc = polyroots_check_candidate_accelerated(n,a,out,tolerance,bounds);
    if (!rc) *relative = radius;
    return rc;
}

/* Use the direct kernel at short degrees, then only for high-contrast
 * profiles. The geometric mean of the endpoints makes the screen
 * symmetric under reversing the polynomial. */
int polyroots_try_forward(int n, const cpx *a, cpx *out, double tolerance, PolyRootsBounds *bounds) {
    if (n < 2 || n > FORWARD_MAX || !a || !out ||
        tolerance < 0x1p-48 || !magnitude(a[0]) || !magnitude(a[n])) return 0;
    int first, last, peak_exponent, integers = 1;
    double peak = 0;
    for (int i = 0; i <= n; ++i) {
        if (!isfinite(a[i].re) || !isfinite(a[i].im)) return 0;
        if (integers && (a[i].re != trunc(a[i].re) || a[i].im != trunc(a[i].im)))
            integers = 0;
        peak = fmax(peak,magnitude(a[i]));
    }
    frexp(peak,&peak_exponent);
    frexp(magnitude(a[0]),&first);
    frexp(magnitude(a[n]),&last);
    if (((n > 160 || (integers && peak > 1.)) && 2*peak_exponent-first-last < 20) ||
        first < -720 || last < -720) return 0;
    double relative;
    PolyRootsBounds b;
    if (polyroots_polish_accelerated(n,a,NULL,out,tolerance,1.e-10,&b,&relative)) return 0;
    b.first_bits = -5;
    if (bounds) *bounds = b;
    return 1;
}
