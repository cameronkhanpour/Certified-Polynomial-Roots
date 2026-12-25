#ifndef POLYROOTS_WIDE_RANGES_H
#define POLYROOTS_WIDE_RANGES_H

/* Concave upper bounds for a max-plus convolution. The hull slopes
 * are rounded UP on a common binary lattice. This preserves concavity
 * and raises each exponent by less than 1/64 bit. The sorted union of
 * two slope sequences gives the maximum for each output diagonal.
 */
#include <stdint.h>

#define WIDE_UNIT ((int64_t)1 << 20)
#define WIDE_CUTOFF (160 * WIDE_UNIT)
#define WIDE_SLACK 0x1p-136
#ifdef POLYROOTS_DIRECT_WIDE
/* Same degree guard, ordering, pair kernel and norms for the control. */
#define POLYROOTS_WIDE_MIN 32769
#elif !defined(POLYROOTS_WIDE_MIN)
#define POLYROOTS_WIDE_MIN 256
#endif

typedef struct {
    int64_t *a, *b;
    int l, r, pivot, first, last;
} WideRange;

static void wide_majorant(int64_t *out, int *h, const double *e, int n) {
    int m = 0;
    for (int k = 0; k <= n; ++k) {
        while (m > 1) {
            int i = h[m - 2], j = h[m - 1];
            if ((e[j] - e[i]) * (k - j) > (e[k] - e[j]) * (j - i)) break;
            --m;
        }
        h[m++] = k;
    }
    int64_t v = (int64_t)e[0] * WIDE_UNIT;
    out[0] = v;
    for (int k = 1; k < m; ++k) {
        int i = h[k - 1], j = h[k];
        int64_t t = (int64_t)(e[j] - e[i]) * WIDE_UNIT;
        int64_t step = (t > 0 ? t + (j - i) - 1 : t) / (j - i);
        for (int q = i + 1; q <= j; ++q) out[q] = (v += step);
    }
}

/* Call in increasing order of k. The upper and lower ends of the
 * window of potentially significant terms both move to the right. */
static inline double wide_cut(WideRange *w, int k) {
    const int64_t *a = w->a, *b = w->b;
    int i = w->pivot, j = k - i;
    if (j && (j > w->r || (i < w->l && a[i + 1] - a[i] >= b[j] - b[j - 1]))) {
        w->pivot = ++i;
        --j;
    }
    int64_t peak = a[i] + b[j], floor = peak - WIDE_CUTOFF;
    int lo = w->first, hi = w->last;
    if (lo < k - w->r) lo = k - w->r;
    while (lo < i && a[lo] + b[k - lo] < floor) ++lo;
    if (hi < i) hi = i;
    while (hi < k && hi < w->l && a[hi + 1] + b[k - hi - 1] >= floor) ++hi;
    w->first = lo;
    w->last = hi;
    return (double)((peak > 0 ? peak + WIDE_UNIT - 1 : peak) / WIDE_UNIT);
}
#endif
