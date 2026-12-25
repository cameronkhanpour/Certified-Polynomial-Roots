/* Find a proposal on a rounded real coefficient grid. This file cannot
 * accept a solution. The full product is checked against the input by
 * structured_roots.py, including every occurrence of a recovered factor. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>

enum { LIMIT = 32768, MAX_POWER = 48 };
#define CAP (INT64_C(1) << 52)

/* Exact division of integer coefficients by X^step-sign. Use a second
 * buffer, leaving the last successful quotient untouched after a miss. */
static int divide(int n, int step, int sign, const int64_t *a, int64_t *q) {
    if (n <= step) return 0;
    for (int j = n; j >= step; --j) {
        int64_t v = a[j] + (j <= n-step ? sign*q[j] : 0);
        if (v > CAP || v < -CAP) return 0;
        q[j-step] = v;
    }
    for (int j = 0; j < step; ++j)
        if (a[j] + (j <= n-step ? sign*q[j] : 0)) return 0;
    return 1;
}

/* Return removed degree, with *code equal to 1, -1, 2 or -2 for
 * X-1, X+1, X^2-1 or X^2+1 respectively. The output row has an
 * irrelevant common power of two removed. All degrees are positive. */
int polyroots_unit_grid(int n, const double *a, double *out, int *code) {
    if (n < 4 || n > LIMIT || !a || !out || !code || !a[0] || !a[n]) return 0;
    double peak = 0.;
    for (int i = 0; i <= n; ++i) {
        if (!isfinite(a[i])) return 0;
        if (fabs(a[i]) > peak) peak = fabs(a[i]);
    }
    int exponent;
    frexp(peak, &exponent);
    if (exponent < -896 || exponent > 896) return 0;

    const int digits[] = {46,40,32};
    const int factors[] = {2,1,-1,-2};
    int64_t *v = malloc(3*(size_t)(n+1)*sizeof(*v));
    if (!v) return 0;
    int removed = 0;
    for (int t = 0; t < 3 && !removed; ++t) {
        int64_t m[4] = {0};
        double scale = ldexp(1.,digits[t]-exponent);
        for (int i = 0; i <= n; ++i) {
            v[i] = (int64_t)nearbyint(a[i]*scale);
            m[i&3] += v[i];
        }
        if (!v[0] || !v[n]) continue;
        /* All four sums together have absolute mass <2^62. */
        int64_t positive = m[0]+m[2]+m[1]+m[3];
        int64_t negative = m[0]+m[2]-m[1]-m[3];
        for (int j = 0; j < 4; ++j) {
            int which = factors[j], h = abs(which), s = which/h;
            if ((which == 2 && (positive || negative)) ||
                (which == 1 && positive) || (which == -1 && negative) ||
                (which == -2 && (m[0] != m[2] || m[1] != m[3]))) continue;
            int d = n;
            int64_t *src = v;
            for (int k = 0; k < MAX_POWER; ++k) {
                int64_t *dst = v + (1+(k&1))*(n+1);
                if (!divide(d,h,s,src,dst)) break;
                d -= h;
                src = dst;
            }
            if (n-d < 2*h) continue;
            removed = n-d;
            *code = which;
            for (int i = 0; i <= d; ++i) out[i] = (double)src[i];
            break;
        }
    }
    free(v);
    return removed;
}
