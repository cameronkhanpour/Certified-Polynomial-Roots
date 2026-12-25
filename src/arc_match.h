#ifndef POLYROOTS_ARC_MATCH_H
#define POLYROOTS_ARC_MATCH_H

/* Optional forward certificate for a complete, globally verified list.
 * Included from checked.c to share the ordinary FFT and its certified
 * unit roots. No value, derivative or condition estimate from the
 * proposal stage is used. */
#include <stdint.h>
#include <string.h>

#ifdef POLYROOTS_HAVE_ARC
typedef struct {
    int64_t x, y;
    int level, id;
} MatchCell;

static int match_less(MatchCell a, MatchCell b) {
    if (a.level != b.level) return a.level < b.level;
    return a.x < b.x || (a.x == b.x && a.y < b.y);
}

static void match_sort(MatchCell *v, MatchCell *tmp, int n) {
    if (n < 2) return;
    int m = n/2;
    match_sort(v,tmp,m);
    match_sort(v+m,tmp,n-m);
    for (int i = 0, j = m, k = 0; k < n; ++k)
        tmp[k] = j == n || (i < m && match_less(v[i],v[j])) ? v[i++] : v[j++];
    memcpy(v,tmp,(size_t)n*sizeof(*v));
}

/* A pair that might overlap has adjacent exponents and neighboring
 * cells on the common coarser grid. Shrink just those neighborhoods.
 * Any point already isolated stays separated when others shrink. */
typedef struct {
    cpx w, t, power, slope;
    double target;
    int next, index;
} MatchPoint;

static int match_separate(int n, const cpx *z, double target, MatchPoint *jobs) {
    MatchCell *v = malloc((size_t)4*n*sizeof(*v));
    if (!v) return 0;
    for (int i = 0; i < n; ++i) {
        double a = arc_peak(z[i]);
        if (!(a >= 0x1p-96 && a <= 0x1p96)) { free(v); return 0; }
        jobs[i].target = target;
    }
    for (; target >= 0x1p-44; target *= 0.5) {
        int e, count = 0;
        frexp(target,&e);
        for (int i = 0; i < n; ++i) {
            if (jobs[i].target != target) continue;
            int k;
            frexp(arc_peak(z[i]),&k);
            for (int j = 0; j < 2; ++j) {
                int level = k-1-j, shift = -level-e-3;
                v[count++] = (MatchCell){
                    (int64_t)floor(ldexp(z[i].re,shift)),
                    (int64_t)floor(ldexp(z[i].im,shift)),level,i};
            }
        }
        int cursor[2] = {0,0}, ok = 1;
        match_sort(v,v+count,count);
        for (int j = 0; j < count; ++j) {
            MatchCell a = v[j];
            if (j+1 < count && a.level == v[j+1].level &&
                a.x == v[j+1].x && v[j+1].y <= a.y+1) {
                jobs[a.id].target = jobs[v[j+1].id].target = target*0.5;
                ok = 0;
            }
            for (int k = 0; k < 2; ++k) {
                MatchCell b = {a.x+2*k-1,a.y-1,a.level,0};
                int t = cursor[k];
                while (t < count && match_less(v[t],b)) ++t;
                cursor[k] = t;
                if (t < count && v[t].level == a.level &&
                    v[t].x == b.x && v[t].y <= a.y+1) {
                    jobs[a.id].target = target*0.5;
                    ok = 0;
                }
            }
        }
        if (ok) { free(v); return 1; }
    }
    free(v);
    return 0;
}

static cpx match_times(cpx a, cpx b) {
    return (cpx){a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re};
}

/* Decimation in frequency leaves the output in bit-reversed order.
 * Each target's address is used in every mode. Moving the permutation
 * there gives a contiguous pass over the folded inputs. */
static void match_transform(const double *restrict wr, const double *restrict wi,
                            double *restrict x, double *restrict y, int m) {
    for (int h = m/2; h; h /= 2)
        for (int i = 0; i < m; i += 2*h)
            for (int j = 0; j < h; ++j) {
                int u = i+j, v = u+h;
                double a = x[u], b = y[u], c = x[v], d = y[v];
                x[u] = a+c;
                y[u] = b+d;
                x[v] = (a-c)*wr[h+j]-(b-d)*wi[h+j];
                y[v] = (a-c)*wi[h+j]+(b-d)*wr[h+j];
            }
}

static void match_fold(int j, int m, int stop, double factor, const cpx *restrict a,
                       double *restrict weights, double *restrict x, double *restrict y) {
    for (int first = 0; first < stop; first += m) {
        int length = m < stop-first ? m : stop-first;
        int begin = j < first ? 0 : j-first;
        for (int k = begin; k < length; ++k) {
            int t = first+k;
            double w = weights[t];
            x[k] += a[t+1].re*w;
            y[k] += a[t+1].im*w;
            weights[t] = w*((t-j)*factor);
        }
    }
}

/* For the selected dyadic radius r and scale H, evaluate
 *   f'(omega*(r+H*t)) = sum_j b_j(omega) t^j
 * by folding the coefficients modulo the angular grid size and
 * taking one ordinary FFT per Taylor order. Only a lower bound on
 * the modulus of the derivative is needed. */
#define MATCH_ORDERS 26
#define MATCH_DIRECT 1280
#include "fine_check.h"

typedef struct {
    int begin, end, keep, reverse;
    double tail;
} MatchBand;

static int match_band(const ArcPlan *plan, int n, const cpx *a,
                      int reverse, int s, int outer, int first, MatchPoint *jobs,
                      double peak, double value,
                      PolyRootsMatchPoint *weak, int *used, MatchBand *band) {
    int m = (outer ? 1 : 2)*s;
    int stop = outer || n < 8*s ? n : 8*s;
    double r = 1.-(outer ? 4. : 6.)/s;
    double width = (outer ? 10.5 : 5.5)/s;
    double *x = plan->z.rh, *y = plan->z.ih, *weights = plan->x.rh;
    for (int i = first; i >= 0; i = jobs[i].next) {
        MatchPoint *u = jobs+i;
        cpx w = u->w;
        double index = atan2(w.im,w.re)*(m/6.28318530717958647693);
        if (!(fabs(index) <= m)) return 0;
        int q = (int)floor(index+0.5) & (m-1);
        int j = m/2+(q & (m/2-1));
        double sign = q < m/2 ? 1. : -1.;
        cpx inverse = {sign*plan->w.rh[j],-sign*plan->w.ih[j]};
        cpx v = match_times(w,inverse);
        double limit = 1.-3.75/s;
        if (!outer && w.re*w.re+w.im*w.im > limit*limit) return 0;
        u->t = (cpx){(v.re-r)/width,v.im/width};
        /* Even a badly rounded phase can only cause a rejection. */
        if (!(u->t.re*u->t.re+u->t.im*u->t.im <= 0.249)) return 0;
        u->power = (cpx){1.,0.};
        u->slope = (cpx){0.,0.};
        u->index = plan->reverse[q*(plan->length/m)];
    }
    double power = 1., cap = 0., capterm = 1.;
    for (int k = 0; k < stop; ++k) {
        weights[k] = (k+1)*power;
        power *= r;
        if (outer) {
            cap += (k+1)*capterm*(fabs(a[k+1].re)+fabs(a[k+1].im));
            capterm *= r+width;
        }
    }
    for (int j = 0; j < MATCH_ORDERS && j < stop; ++j) {
        memset(x,0,(size_t)m*sizeof(*x));
        memset(y,0,(size_t)m*sizeof(*y));
        double factor = width/((j+1)*r);
        match_fold(j,m,stop,factor,a,weights,x,y);
        match_transform(plan->w.rh,plan->w.ih,x,y,m);
        for (int i = first; i >= 0; i = jobs[i].next) {
            MatchPoint *u = jobs+i;
            cpx v = match_times(u->power,(cpx){x[u->index],y[u->index]});
            u->slope.re += v.re;
            u->slope.im += v.im;
            u->power = match_times(u->power,u->t);
        }
    }
    /* Upper bounds on the (scaled) coefficient sum, the derivative
     * error and half the second derivative on the comparison disk. */
    double k = outer ? n : s;
    double mass = outer ? cap*ARC_PAD+0x1p-400 : 4.*k*k*peak;

    double curvature = 0.03*k*k*k*peak;
    if (outer) {
        curvature = 0;
        for (int j = 2; j <= n; ++j)
            curvature += (double)j*(j-1)*(fabs(a[j].re)+fabs(a[j].im));
        curvature = 0.52*curvature + 0x1p-400;
    }
    double residual = value*sqrt(outer ? n+1. : s+1.);
    int count = *used;
    for (int i = first; i >= 0; i = jobs[i].next) {
        MatchPoint *u = jobs+i;
        double h = 0.5*u->target*arc_peak(u->w);
        if (h*h*curvature > residual) h = sqrt(residual/curvature);
        double d = arc_peak(u->slope);
        double tail_allow = u->t.re*u->t.re+u->t.im*u->t.im < 0.16 ? 0x1p-33 : 0x1p-25;
        double error = (tail_allow+0x1p-46*s + 0x1p-37)*mass + 0x1p-400;
        if (isfinite(d) && d*h > ARC_PAD*(residual+h*(error+h*curvature))) continue;
        weak[count++] = (PolyRootsMatchPoint){u->w,i,u->target};
    }
    int keep = outer || n <= 32*s ? n : 32*s;
    double tail = keep == n ? 0. : 0x1p-150*s*peak;
    *band = (MatchBand){*used,count,keep,reverse,tail};
    *used = count;
    return 1;
}

static int match_list(int n, const cpx *a, const cpx *z, double normwise,
                      double target) {
    if (!polyroots_jet_ready()) return 0;
    int level = 3;
    while ((1<<level) < n) ++level;
    double peak = 0., norm = 0.;
    for (int k = 0; k <= n; ++k) {
        peak = fmax(peak,fabs(a[k].re)+fabs(a[k].im));
        norm += a[k].re*a[k].re+a[k].im*a[k].im;
    }
    if (!(peak >= 0x1p-96 && peak <= 0x1p96)) return 0;
    double value = normwise*sqrt(norm)*(1.+0x1p-26) + 0x1p-400;
    int heads[2][21];
    for (int k = 0; k <= level; ++k) heads[0][k] = heads[1][k] = -1;
    MatchPoint *jobs = malloc((size_t)n*sizeof(*jobs));
    PolyRootsMatchPoint *weak = malloc((size_t)n*sizeof(*weak));
    cpx *back = malloc((size_t)(n+1)*sizeof(*back));
    ArcPlan plan = {0};
    if (!jobs || !weak || !back || !match_separate(n,z,target,jobs) ||
        !arc_plan(&plan,1<<level,1,0)) {
        free(jobs); free(weak); free(back);
        return 0;
    }
    for (int k = 0; k <= n; ++k) back[k] = a[n-k];
    for (int i = 0; i < n; ++i) {
        double d = z[i].re*z[i].re + z[i].im*z[i].im;
        int rev = d > 1.;
        cpx w = rev ? (cpx){z[i].re/d,-z[i].im/d} : z[i];
        double r = sqrt(w.re*w.re+w.im*w.im);
        int k = level;
        while (k > 3 && r < 1.-8./(1<<k)) --k;
        jobs[i].w = w;
        jobs[i].next = heads[rev][k];
        heads[rev][k] = i;
    }
    int64_t budget = (int64_t)MATCH_DIRECT*n*level;
    MatchBand groups[40];
    int ok = 1, used = 0, count = 0, hard = 64;
    for (int rev = 0; rev < 2 && ok; ++rev)
        for (int k = level; k >= 3 && ok; --k)
            if (heads[rev][k] >= 0)
                ok = match_band(&plan,n,rev ? back : a,rev,1<<k,k==level,
                                heads[rev][k],jobs,peak,value,weak,&used,groups+count++);
    if (ok) fine_check(&plan,n,a,z,weak,used);
    for (int j=0; j<count && ok; ++j) {
        MatchBand b = groups[j];
        int last = b.begin;
        for (int k=b.begin; k<b.end; ++k)
            if (weak[k].index>=0) weak[last++] = weak[k];
        int size = last-b.begin;
        if (!size) continue;
        budget -= (int64_t)b.keep*size;
        ok = budget>=0 && polyroots_forward_disks(b.keep,b.reverse ? back : a,z,b.reverse,
                                            weak+b.begin,size,b.tail,n,&hard);
    }
    free(plan.data);
    free(plan.reverse);
    free(jobs);
    free(weak);
    free(back);
    return ok;
}
#endif

int polyroots_match_accelerated(int n, const cpx *a, const cpx *roots, double tolerance,
                     double target, PolyRootsBounds *bounds) {
    reset(bounds);
    if (n < 8 || n > (1<<20) || !a || !roots || !(0 < tolerance && tolerance < 1) ||
        !(0x1p-44 <= target && target <= 0x1p-26) ||
        (!a[0].re && !a[0].im)) return POLYROOTS_BAD_INPUT;
#ifdef POLYROOTS_HAVE_ARC
    PolyRootsBounds b;
    int status = check_candidate(n,a,roots,tolerance,&b,1);
    if (status) return status;
    if (match_list(n,a,roots,b.normwise,target)) {
        if (bounds) *bounds = b;
        return 0;
    }
#endif
    return POLYROOTS_NOT_VERIFIED;
}
#endif
