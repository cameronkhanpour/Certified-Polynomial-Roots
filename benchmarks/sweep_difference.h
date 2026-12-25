#ifndef POLYROOTS_SWEEP_DIFFERENCE_H
#define POLYROOTS_SWEEP_DIFFERENCE_H

/* A high-order difference suppresses the smooth part of an aligned
 * coefficient sequence. Take q=(1-w z)^m p. The Newton quotient uses
 * z p'/p = z q'/q + m w z/(1-w z). We choose w near the common phase
 * divided by the radius. This can reduce cancellation far from 1/w.
 *
 * Prepare a window in two-limb arithmetic once per log-radius zone.
 * Allow an extra fine bucket on the high side and m predecessors on
 * the low side. Extend the last binary exponent step past the leading
 * term. Reuse the window for ordinary SIMD Horner. Reject missing
 * windows, leave the sector near 1/w to the original polynomial, and
 * polish using only original coefficients. No bound on the quality of
 * this heuristic is needed for the final whole-list certificate. */
#define CURVED_ZONES 256
typedef struct {
    double r, i, d;
} FilteredTerm;
typedef struct {
    int low, high;
    FilteredTerm *b;
    cpx w;
} FilteredWindow;
typedef struct {
    int order;
    cpx direction;
    FilteredWindow slot[CURVED_ZONES];
    int budget;
} CurvedFilter;
static int curved_filter_build(int n, const CurvedTerm *b, const double *g, int j,
                               CurvedFilter *f) {
    FilteredWindow *r = f->slot + j;
    if (r->b) return 1;
    int lo = 0, hi = 0, skip;
    int m = f->order;
    double s = 64. * j / CURVED_ZONES - 32.;
    active_interval_logn(g, 0, n, s, 76., &lo, &skip, NULL);
    active_interval_logn(g, 0, n, s + 64. / CURVED_ZONES + 64. / n, 76., &skip, &hi, NULL);
    int start = lo < m ? 0 : lo - m;
    int len = hi - start + 1 + m;
    if ((f->budget -= len) < 0) return 0;
    r->low = start;
    r->high = hi + m;
    double rad = exp(-s - 32. / CURVED_ZONES);
    r->w = (cpx){rad * f->direction.re, rad * f->direction.im};
    DDC *v = calloc((size_t)2 * len, sizeof(*v));
    if (!v) return 0;
    DDC *weight = v + len;
    r->b = malloc((size_t)len * sizeof(*r->b));
    if (!r->b) {
        free(v);
        return 0;
    }
    for (int i = 0; i < len; ++i) {
        int k = start + i;
        double scale = b[k < n ? k : n - 1].step;
        r->b[i].d = scale;
        weight[i] = dd_z((cpx){r->w.re / scale, r->w.im / scale});
        if (k <= hi) v[i] = dd_z((cpx){b[k].re, b[k].im});
    }
    for (int t = 0; t < m; ++t) {
        for (int k = len - 1; k > 0; --k) {
            v[k] = dd_minus(v[k], dd_times(v[k - 1], weight[k - 1]));
        }
    }
    for (int i = 0; i < len; ++i) {
        r->b[i].r = v[i].re.hi;
        r->b[i].i = v[i].im.hi;
    }
    free(v);
    return 1;
}
static inline void curved_filter_batch(const FilteredWindow *r, int m, int lo, int hi, int count,
                                       const int *ids, const cpx *z, cpx *pv, cpx *dp) {
    double xr[PROPOSAL_WIDTH] = {0}, xi[PROPOSAL_WIDTH] = {0};
    for (int j = 0; j < count; ++j) {
        xr[j] = z[ids[j]].re;
        xi[j] = z[ids[j]].im;
    }
    ProposalVec x = prop_load(xr), y = prop_load(xi);
    ProposalVec v = prop_fill(0), w = v, p = v, q = v;
    lo -= r->low;
    hi += m - r->low;
    const FilteredTerm *a = r->b;
    for (int k = hi; k >= lo; --k) {
        ProposalVec scale = prop_fill(a[k].d);
        ProposalVec rx = x * scale, ry = y * scale;
        ProposalVec s = prop_fill(a[k].r), t = prop_fill(a[k].i), l = prop_fill(k + r->low);
        ProposalVec vs = prop_fma(-w, ry, prop_fma(v, rx, s));
        w = prop_fma(v, ry, prop_fma(w, rx, t));
        v = vs;
        ProposalVec ps = prop_fma(-q, ry, prop_fma(p, rx, l * s));
        q = prop_fma(p, ry, prop_fma(q, rx, l * t));
        p = ps;
    }
    for (int j = 0; j < count; ++j) {
        int i = ids[j];
        pv[i] = (cpx){v[j], w[j]};
        cpx u = fc_mul(r->w, z[i]), t = fc_div(u, (cpx){1. - u.re, -u.im});
        dp[i] = fc_add((cpx){p[j], q[j]}, fc_mul(pv[i], (cpx){m * t.re, m * t.im}));
    }
}
#endif
