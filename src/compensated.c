/* Shared evaluation kernel for the Python and native forward checks.
 *
 * All products used by an FMA residual must also be rounded separately. */
#include "fast_ea_fmm.h"
#include <float.h>
#include <fenv.h>
#include <math.h>

#if FLT_EVAL_METHOD == 0 && FLT_RADIX == 2 && DBL_MANT_DIG == 53 && \
    DBL_MIN_EXP == -1021 && DBL_MAX_EXP == 1024 && !defined(__FAST_MATH__) && \
    !defined(POLYROOTS_DEKKER) && defined(__OPTIMIZE__) && \
    (defined(__FMA__) || defined(__ARM_FEATURE_FMA)) && defined(__GNUC__)
#define HAVE_STRICT_JET 1
#ifdef __clang__
#pragma clang fp contract(off)
#else
#pragma GCC optimize ("fp-contract=off")
#endif

/* Knuth TwoSum. The returned sum and *err add up exactly. */
static inline double pair_sum(double a, double b, double *err) {
    double s = a+b, x = s-a;
    *err = (a-(s-x))+(b-x);
    return s;
}

static inline void step_pair(cpx *hi, cpx *lo, double x, double y, cpx a, double k) {
    double fr = hi->re*x, gi = hi->im*y, fi = hi->re*y, gr = hi->im*x;
    double er = fma(hi->re, x, -fr) - fma(hi->im, y, -gi);
    double ei = fma(hi->re, y, -fi) + fma(hi->im, x, -gr);
    double rx, ix, ry, iy;
    double u = pair_sum(fr, -gi, &rx), v = pair_sum(fi, gr, &ix);
    double ar = a.re*k, ai = a.im*k;
    hi->re = pair_sum(u, ar, &ry);
    hi->im = pair_sum(v, ai, &iy);
    er = ((er+rx)+ry)+fma(a.re, k, -ar);
    ei = ((ei+ix)+iy)+fma(a.im, k, -ai);
    double tmp = (lo->re*x-lo->im*y)+er;
    lo->im = (lo->re*y+lo->im*x)+ei;
    lo->re = tmp;
}

/* A third component only for severe cancellation in the value.
 * Push the four high-part residuals through TwoSum again. Bound
 * rounding in the remaining seven-term sum from its absolute mass. */
static inline double deep_part(double x, double y, double a, double b, double add,
                               double l, double t, double *low, double *rest,
                               double *weight) {
    double p = x*a, q = y*b, f = l*a, g = t*b, u, v, h;
    double hi = pair_sum(p, q, &u);
    hi = pair_sum(hi, add, &v);
    double lo = pair_sum(f, g, &h);
    double dp = fma(l, a, -f), dq = fma(t, b, -g);
    double tail = (dp+dq)+h;
    double sum = fabs(dp)+fabs(dq)+fabs(h);
    double parts[] = {fma(x, a, -p), fma(y, b, -q), u, v};
    for (int k = 0; k < 4; ++k) {
        double err;
        lo = pair_sum(lo, parts[k], &err);
        tail += err;
        sum += fabs(err);
    }
    *weight += sum;
    *low = lo;
    *rest = tail;
    return hi;
}

static inline int in_range(cpx z) {
    return isfinite(z.re) && isfinite(z.im);
}
#endif

int polyroots_jet_ready(void) {
#ifdef HAVE_STRICT_JET
    /* Refuse FTZ and DAZ. The two uses cover both producer and consumer. */
    volatile double tiny = 0x1p-1022;
    volatile double sub = tiny*0.5;
    return fegetround() == FE_TONEAREST && sub*2 == tiny;
#else
    return 0;
#endif
}

int polyroots_compensated_jet(int count, const cpx *a, double x, double y, cpx *parts, double *bounds) {
#ifdef HAVE_STRICT_JET
    if (count <= 0 || count > (1 << 24) || !a || !parts || !bounds ||
        !polyroots_jet_ready()) return -1;
    double d = x*x+y*y;
    if (!(0x1p-700 < d && d < 0x1p700)) return -1;
    double r = sqrt(d)*(1.0+0x1p-44);
    /* Check the proposed majorant, without depending on sqrt accuracy. */
    if (!(r > 0.0 && r*r > d*(1.0+0x1p-46))) return -1;
    double weight = 0, low = 0, inv = 1.0/count;
    cpx v = {0}, vv = {0}, u = {0}, uu = {0};
    for (int j = count-1; j >= 0; --j) {
        weight = r*weight+((fabs(a[j].re)+fabs(a[j].im))+0x1p-850);
        step_pair(&v, &vv, x, y, a[j], 1.0);
        step_pair(&u, &uu, x, y, a[j], (double)j);
        /* Sum both low parts, allowing one derivative to cost count
         * times the coefficient mass. A posteriori accounting avoids
         * an extra worst-case factor of count on the total error. */
        double sum = (fabs(vv.re)+fabs(vv.im)) + inv*(fabs(uu.re)+fabs(uu.im));
        low = r*low+(sum+0x1p-850);
    }
    if (!(weight > 0 && weight < DBL_MAX/4) || !(low > 0 && low < DBL_MAX/4) ||
        !in_range(v) || !in_range(vv) || !in_range(u) || !in_range(uu)) return -1;
    parts[0] = v; parts[1] = vv;
    parts[2] = u; parts[3] = uu;
    bounds[0] = 2*weight;
    bounds[1] = 2*low;
    return 0;
#else
    (void)count; (void)a; (void)x; (void)y; (void)parts; (void)bounds;
    return -1;
#endif
}

/* Higher moments are multiplied by powers of a small disk radius.
 * An ordinary Horner error bound is usually enough for these terms. */
int polyroots_jet_moment(int count, const cpx *a, double x, double y, int order, cpx *value) {
#ifdef HAVE_STRICT_JET
    if (count <= 0 || count > (1 << 24) || !a || !value ||
        order < 2 || order > 8 || fegetround() != FE_TONEAREST) return -1;
    cpx h = {0};
    for (int j = count-1; j >= 0; --j) {
        double k = j;
        for (int i = 1; i < order; ++i) k *= j;
        double t = h.re*x-h.im*y+k*a[j].re;
        h.im = h.re*y+h.im*x+k*a[j].im;
        h.re = t;
    }
    if (!in_range(h)) return -1;
    *value = h;
    return 0;
#else
    (void)count; (void)a; (void)x; (void)y; (void)order; (void)value;
    return -1;
#endif
}

/* Call with the same data and arithmetic as a successful compensated
 * jet. This kernel sharpens the value, retaining the earlier derivative. */
int polyroots_jet_deep(int count, const cpx *a, double x, double y, cpx *parts, double *bound) {
#ifdef HAVE_STRICT_JET
    if (count <= 0 || count > (1 << 24) || !a || !parts || !bound ||
        fegetround() != FE_TONEAREST) return -1;
    double d = x*x+y*y;
    if (!(0x1p-700 < d && d < 0x1p700)) return -1;
    double r = sqrt(d)*(1.0+0x1p-44);
    if (!(r > 0.0 && r*r > d*(1.0+0x1p-46))) return -1;
    cpx v = {0}, l = {0}, t = {0};
    double weight = 0;
    for (int j = count-1; j >= 0; --j) {
        double sum = 0;
        cpx u, w, b;
        u.re = deep_part(v.re, v.im, x, -y, a[j].re, l.re, l.im, &w.re, &b.re, &sum);
        u.im = deep_part(v.re, v.im, y,  x, a[j].im, l.re, l.im, &w.im, &b.im, &sum);
        v = u;
        l = w;
        t = (cpx){t.re*x-t.im*y+b.re, t.re*y+t.im*x+b.im};
        weight = r*weight + ((sum + fabs(t.re) + fabs(t.im)) + 0x1p-1000);
    }
    if (!(weight > 0 && weight < DBL_MAX/4) ||
        !in_range(v) || !in_range(l) || !in_range(t)) return -1;
    parts[0] = v; parts[1] = l; parts[2] = t;
    *bound = 2*weight;
    return 0;
#else
    (void)count; (void)a; (void)x; (void)y; (void)parts; (void)bound;
    return -1;
#endif
}
