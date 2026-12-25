#ifndef POLYROOTS_SWEEP_SLABS_H
#define POLYROOTS_SWEEP_SLABS_H

/* Approximate Cauchy sums on broad annuli. Group in log radius, use
 * geometric expansions on either side and direct summation within
 * the band. For a target t and u=1/t, the inner sum is
 * u * (#inner + sum_{k>=1} u^k sum_inner z^k) and the outer sum is
 * -sum_{k>=0} t^k sum_outer z^(-1-k). Prefix and suffix sums supply
 * both in constant work at fixed order. These are proposal values
 * only. A charged direct band can include the whole list at small n. */
#define SLAB_P 8
#define SLAB_RATE 6
#define SLAB_PAD 1
#define SLAB_COUNT (64 * SLAB_RATE)
typedef struct {
    int first, count;
    cpx partial[SLAB_P], outer[SLAB_P];
} Slab;
static inline cpx slab_rec(cpx z) {
    double inv = 1. / fc_abs2(z);
    return (cpx){z.re * inv, -z.im * inv};
}
static int slab_sum(int n, const cpx *z, int count, const int *ids, cpx *sums) {
    /* Keep the direct work bounded independently of the quality of
       the starting points. Large inputs use the regular FMM. */
    if (n > 5120) return 0;
    int cap = n + PROPOSAL_WIDTH;
    double *x = calloc((size_t)2 * cap, sizeof(*x));
    if (!x) return 0;
    double *y = x + cap;
    if (n <= 768 || count <= 64) {
        for (int j = 0; j < n; ++j) {
            x[j] = z[j].re;
            y[j] = z[j].im;
        }
        for (int j = 0; j < count; ++j) sums[ids[j]] = proposal_near(n, x, y, z[ids[j]]);
        free(x);
        return 1;
    }
    Slab *bins = calloc(SLAB_COUNT + 2, sizeof(*bins));
    int *where = malloc((size_t)n * sizeof(*where));
    if (!bins || !where) {
        free(bins);
        free(where);
        free(x);
        return 0;
    }
    bins++;
    int left = SLAB_COUNT - 1, right = 0;
    for (int i = 0; i < n; ++i) {
        double s = .5 * log(fc_abs2(z[i]));
        if (!(fabs(s) < 31.)) {
            free(bins - 1);
            free(where);
            free(x);
            return 0;
        }
        int b = (int)((s + 32.) * SLAB_RATE);
        where[i] = b;
        if (b < left) left = b;
        if (b > right) right = b;
        Slab *t = bins + b;
        t->count++;
        cpx v = z[i], u = slab_rec(v), w = u;
        for (int k = 0; k < SLAB_P; ++k) {
            t->partial[k] = fc_add(t->partial[k], v);
            t->outer[k] = fc_add(t->outer[k], w);
            v = fc_mul(v, z[i]);
            w = fc_mul(w, u);
        }
    }
    int base = 0;
    for (int j = left; j <= right; ++j) {
        bins[j].first = base;
        base += bins[j].count;
        bins[j].count = 0;
        for (int k = 0; k < SLAB_P; ++k) {
            bins[j].partial[k] = fc_add(bins[j].partial[k], bins[j - 1].partial[k]);
            int h = left + right - j;
            bins[h].outer[k] = fc_add(bins[h].outer[k], bins[h + 1].outer[k]);
        }
    }
    bins[right + 1].first = n;
    for (int i = 0; i < n; ++i) {
        Slab *t = bins + where[i];
        int j = t->first + t->count++;
        x[j] = z[i].re;
        y[j] = z[i].im;
    }
    for (int j = 0; j < count; ++j) {
        int i = ids[j], b = where[i];
        int lo = b - SLAB_PAD < left ? left : b - SLAB_PAD;
        int hi = b + SLAB_PAD > right ? right : b + SLAB_PAD;
        int l = bins[lo].first, r = bins[hi + 1].first;
        cpx t = z[i], u = slab_rec(t);
        cpx v = {0}, w = {0};
        for (int k = SLAB_P - 1; k >= 0; --k) {
            v = fc_add(bins[lo - 1].partial[k], fc_mul(v, u));
            w = fc_add(bins[hi + 1].outer[k], fc_mul(w, t));
        }
        v = fc_mul(u, v);
        v.re += l;
        v = fc_sub(fc_mul(u, v), w);
        sums[i] = fc_add(v, proposal_near(r - l, x + l, y + l, t));
    }
    free(bins - 1);
    free(where);
    free(x);
    return 1;
}
#endif
