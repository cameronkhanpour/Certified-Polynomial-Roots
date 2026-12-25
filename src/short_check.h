#ifndef POLYROOTS_SHORT_CHECK_H
#define POLYROOTS_SHORT_CHECK_H

#include "packed_check.h"
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdlib.h>

/* Optional early exit in the checked library. No changes to x87 control
 * or caller rounding modes. */
#if !defined(POLYROOTS_NO_SHORT_CHECK) && FLT_EVAL_METHOD == 0 && FLT_RADIX == 2 && \
    DBL_MANT_DIG == 53 && DBL_MIN_EXP == -1021 && DBL_MAX_EXP == 1024 && \
    !defined(__FAST_MATH__) && defined(__OPTIMIZE__) && defined(__GNUC__) && \
    (defined(__FMA__) || defined(__ARM_FEATURE_FMA))
#define POLYROOTS_HAVE_SHORT 1

#ifdef __clang__
#pragma clang fp contract(off)
#else
#pragma GCC optimize ("fp-contract=off")
#endif

#define SHORT_PAD (1. + 0x1p-32)
#define SHORT_MAX 1024

/* Absolute sum error relative to the product of component norms,
 * excluding the tiny additive allowance for gradual underflow.
 * k scalar products per output component. */
static inline double local_factor(int k) {
    return (24*0x1p-106)*(k+6)*(k+6);
}

typedef struct { double h, l; } Pair;
typedef struct { Pair re, im; } Coeff;

/* Knuth TwoSum. The result is an exact sum even near cancellation. */
static inline Pair two_sum(double a, double b) {
    double s = a + b, u = s-a;
    return (Pair){s, (a-(s-u))+(b-u)};
}

/* Add a*b to a high sum with a running correction. Only the inputs
 * a and b need be normalized. Normalize the sum once at the end. */
static inline void add_product(Pair *s, Pair a, Pair b) {
    double p = a.h*b.h;
    double e = fma(a.h, b.h, -p);
    Pair t = two_sum(s->h, p);
    s->h = t.h;
    s->l += (t.l+e) + (a.h*b.l + a.l*b.h);
}

static inline void accumulate(Coeff *s, Coeff a, Coeff b) {
    add_product(&s->re, a.re, b.re);
    add_product(&s->re, (Pair){-a.im.h, -a.im.l}, b.im);
    add_product(&s->im, a.re, b.im);
    add_product(&s->im, a.im, b.re);
}

static inline double size1(Coeff z) {
    return (fabs(z.re.h) + fabs(z.re.l)) + (fabs(z.im.h) + fabs(z.im.l));
}

static int short_product(const cpx *z, const cpx *lo, int n, int step, Coeff *p, Coeff *work,
                         double *norm, double *err) {
    if (n == 1) {
        if (lo) p[0] = (Coeff){two_sum(-z->re,-lo->re),two_sum(-z->im,-lo->im)};
        else p[0] = (Coeff){{-z->re, 0}, {-z->im, 0}};
        p[1] = (Coeff){{1, 0}, {0, 0}};
        *norm = SHORT_PAD*(size1(p[0])+1);
        *err = 0;
        return 1;
    }
    int l = (n+1)/2, r = n/2;
    Coeff *a = work, *b = a+l+1, *rest = b+r+1;
    double na, nb, ea, eb;
    if (!short_product(z, lo, l, 2*step, a, rest, &na, &ea) ||
        !short_product(z+step, lo ? lo+step : NULL, r, 2*step, b, rest, &nb, &eb)) return 0;
    for (int i = 0; i <= n; ++i) p[i] = (Coeff){{0, 0}, {0, 0}};
    for (int i = 0; i <= l; ++i)
        for (int j = 0; j <= r; ++j) accumulate(p+i+j, a[i], b[j]);

    double sum = 0;
    for (int i = 0; i <= n; ++i) {
        p[i].re = two_sum(p[i].re.h, p[i].re.l);
        p[i].im = two_sum(p[i].im.h, p[i].im.l);
        sum += size1(p[i]);
    }
    *norm = SHORT_PAD*sum;
    *err = SHORT_PAD*(na*eb + nb*ea + ea*eb + local_factor(2*(r+1))*na*nb + 0x1p-800);
    return *norm <= 0x1p400 && *err <= 0x1p400;
}

static int in_range(double x) {
    return fabs(x) <= 0x1p96;
}

static int short_check(int n, const cpx *a, const cpx *z, double tolerance, PolyRootsBounds *out) {
    if (n < 1 || n > SHORT_MAX || fegetround() != FE_TONEAREST) return 0;
    volatile double tiny = 0x1p-1022;
    volatile double sub = tiny*0.5;
    if (sub*2 != tiny) return 0;
    double anchor = fmin(fmax(fabs(a[0].re), fabs(a[0].im)),
                         fmax(fabs(a[n].re), fabs(a[n].im)));
    if (anchor < 0x1p-128) return 0;
    for (int k = 0; k <= n; ++k) {
        if (!in_range(a[k].re) || !in_range(a[k].im)) return 0;
        if (k < n && (!in_range(z[k].re) || !in_range(z[k].im) ||
                      (z[k].re == 0 && z[k].im == 0))) return 0;
    }
    /* Root storage n+1, scratch at most 2*n + 3*ceil(log2(n)). */
    Coeff *p = malloc((size_t)(3*n+32)*sizeof(*p));
    if (!p) return 0;
    double norm, err;
    if (!short_product(z, NULL, n, 1, p, p+n+1, &norm, &err)) {
        free(p);
        return 0;
    }
    Coeff h = {{a[n].re, 0}, {a[n].im, 0}};
    double total = 0, peak = 0, largest = 0;
    double extra = SHORT_PAD*(size1(h)*err + local_factor(2)*(size1(h)*norm) + 0x1p-800);
    for (int k = 0; k <= n; ++k) {
        double w = fmax(fabs(a[k].re), fabs(a[k].im));
        Coeff t = {{0, 0}, {0, 0}};
        accumulate(&t, h, p[k]);
        Pair x = two_sum(t.re.h, -a[k].re), y = two_sum(t.im.h, -a[k].im);
        double v = (fabs(x.h)+fabs(x.l)+fabs(t.re.l)) + (fabs(y.h)+fabs(y.l)+fabs(t.im.l));
        total += v;
        if (w > largest) largest = w;
        double e = (v+extra)/fmax(w, anchor);
        if (e > peak) peak = e;
    }
    free(p);
    double nb = SHORT_PAD*(total+extra)/largest;
    double eb = SHORT_PAD*peak;
    if (!(nb <= tolerance && eb <= tolerance)) return 0;
    *out = (PolyRootsBounds){nb, eb, 0, 0};
    return 1;
}

#undef SHORT_PAD
#undef SHORT_MAX
#endif
#endif
