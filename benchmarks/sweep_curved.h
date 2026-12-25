/* Wide, curved coefficient profiles. A numerical proposal only.
 * All iterates share one scale per coefficient, irrespective of shell.
 * For h_k near the log2 envelope put b_k = a_k * 2^(-h_k). Then
 * v_k = b_k + z*2^(h_(k+1)-h_k) v_(k+1) evaluates a window in
 * a common scale. Apply the same recurrence to k*b_k to get z*p'.
 * The window is a heuristic. An independent product test is mandatory. */
#ifndef POLYROOTS_SWEEP_CURVED_H
#define POLYROOTS_SWEEP_CURVED_H

#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif

typedef struct {
    double re, im, step;
    double dr, di, er, ei;
} CurvedTerm;

typedef struct {
    int head, next;
    int lower, upper;
} CurvedBucket;

static inline PropPair curved_dot(PropPair a, ProposalVec x, PropPair b, ProposalVec y, double c,
                                  double e) {
    ProposalVec u = a.h * x, v = b.h * y;
    PropPair s = prop_two_sum(u, v);
    PropPair r = prop_two_sum(s.h, prop_fill(c));
    ProposalVec low = prop_fms(a.h, x, u) + prop_fms(b.h, y, v);
    low = prop_fma(a.l, x, low);
    low = prop_fma(b.l, y, low);
    r.l += low + s.l + prop_fill(e);
    return r;
}

static inline PropComplex curved_step(PropComplex a, ProposalVec x, ProposalVec y, double r,
                                      double i, double er, double ei) {
    return (PropComplex){curved_dot(a.x, x, a.y, -y, r, er), curved_dot(a.x, y, a.y, x, i, ei)};
}

static void curved_batch(const CurvedTerm *b, int lo, int hi, int count, const int *ids,
                         const cpx *z, cpx *pv, cpx *dp) {
    double xr[PROPOSAL_WIDTH] = {0}, xi[PROPOSAL_WIDTH] = {0};
    for (int j = 0; j < count; ++j) {
        xr[j] = z[ids[j]].re;
        xi[j] = z[ids[j]].im;
    }
    ProposalVec x = prop_load(xr), y = prop_load(xi);
    PropComplex v = {0}, d = {0};
    for (int k = hi; k >= lo; --k) {
        ProposalVec scale = prop_fill(b[k].step);
        ProposalVec r = x * scale, i = y * scale;
        v = curved_step(v, r, i, b[k].re, b[k].im, 0., 0.);
        d = curved_step(d, r, i, b[k].dr, b[k].di, b[k].er, b[k].ei);
    }
    ProposalVec vr = v.x.h + v.x.l, vi = v.y.h + v.y.l;
    ProposalVec dr = d.x.h + d.x.l, di = d.y.h + d.y.l;
    for (int j = 0; j < count; ++j) {
        pv[ids[j]] = (cpx){vr[j], vi[j]};
        dp[ids[j]] = (cpx){dr[j], di[j]};
    }
}

#include "sweep_difference.h"
#include "sweep_slabs.h"

typedef struct {
    int n, fuel;
    CurvedBucket *bins;
    CurvedTerm *terms;
    const double *logs;
    cpx *values, *slopes;
    CurvedFilter filter;
} CurvedSweep;

static int curved_packet(CurvedSweep *ctx, int first, int last, int zone, int used, const int *pack,
                         const cpx *z) {
    int lo = ctx->bins[first].lower, hi = ctx->bins[last].upper;
    if (lo < 0 || lo > hi || hi > ctx->n || (ctx->fuel -= hi - lo + 1) < 0) return 0;
    if (zone < 0) {
        curved_batch(ctx->terms, lo, hi, used, pack, z, ctx->values, ctx->slopes);
    } else {
        CurvedFilter *f = &ctx->filter;
        if (!curved_filter_build(ctx->n, ctx->terms, ctx->logs, zone, f)) return 0;
        FilteredWindow *w = f->slot + zone;
        if (lo < w->low || hi + f->order > w->high) return 0;
        curved_filter_batch(w, f->order, lo, hi, used, pack, z, ctx->values, ctx->slopes);
    }
    return 1;
}

/* Each bucket has width at most 64/n in log radius. The union of
 * the extreme windows covers the intervening radii by monotonicity.
 * Also allow a pack to cross one bin boundary to reduce wasted lanes. */
static int curved_eval(CurvedSweep *ctx, int count, const int *ids, const cpx *z, int filter) {
    CurvedBucket *buckets = ctx->bins;
    int n = ctx->n;
    for (int j = 0; j < n; ++j) buckets[j].head = -1;
    double delta = 64. / n;
    int bottom = n, top = -1;
    for (int j = 0; j < count; ++j) {
        int i = ids[j];
        double s = .5 * log(fc_abs2(z[i]));
        if (!(fabs(s) < 31.)) return 0;
        int h = (int)((s + 32.) / delta);
        if (h < bottom) bottom = h;
        if (h > top) top = h;
        buckets[i].next = buckets[h].head;
        buckets[h].head = i;
    }
    int pack[PROPOSAL_WIDTH], used = 0, first = 0, last = 0, zone = -1;
    for (int j = bottom; j <= top; ++j) {
        CurvedBucket *slot = buckets + j;
        if (slot->head < 0) continue;
        if (slot->lower < 0) {
            double s = -32. + j * delta;
            int skip;
            active_interval_logn(ctx->logs, 0, n, s, 76., &slot->lower, &skip, NULL);
            active_interval_logn(ctx->logs, 0, n, s + delta, 76., &skip, &slot->upper, NULL);
        }
        int h = filter ? j * CURVED_ZONES / n : -1;
        if (used && (zone != h || j > first + 1)) {
            if (!curved_packet(ctx, first, last, zone, used, pack, z)) return 0;
            used = 0;
        }
        for (int i = slot->head; i >= 0; i = buckets[i].next) {
            if (!used) {
                first = j;
                zone = h;
            }
            last = j;
            pack[used++] = i;
            if (used == PROPOSAL_WIDTH) {
                if (!curved_packet(ctx, first, last, zone, used, pack, z)) return 0;
                used = 0;
            }
        }
    }
    return !used || curved_packet(ctx, first, last, zone, used, pack, z);
}

static int curved_pass(CurvedSweep *ctx, int count, const int *ids, const cpx *z, int *order,
                       int filter) {
    if (!filter) return curved_eval(ctx, count, ids, z, 0);
    int mid = 0, end = count;
    for (int j = 0; j < count; ++j) {
        int i = ids[j];
        cpx v = fc_mul(z[i], ctx->filter.direction);
        if (v.re > 0. && v.re * v.re > .982 * .982 * fc_abs2(v)) order[--end] = i;
        else
            order[mid++] = i;
    }
    return (!mid || curved_eval(ctx, mid, order, z, 1)) &&
           (mid == count || curved_eval(ctx, count - mid, order + mid, z, 0));
}

static int curved_coeffs(int n, const cpx *a, double *logs, const int *h, int length, CurvedTerm *b,
                         CurvedBucket *buckets) {
    for (int j = 0; j < length - 1; ++j) {
        int l = h[j], r = h[j + 1];
        double step = (logs[r] - logs[l]) / (r - l);
        if (fabs(step) > 28.) return 0;
        for (int i = l + 1; i < r; ++i) logs[i] = logs[l] + step * (i - l);
    }
    int prev = 0;
    for (int i = n; i >= 0; --i) {
        if (!(fabs(logs[i]) < 800.)) return 0;
        int e = (int)nearbyint(logs[i] * 1.4426950408889634);
        double x = ldexp(a[i].re, -e), y = ldexp(a[i].im, -e);
        double dx = x * i, dy = y * i;
        b[i] = (CurvedTerm){
            x, y, i == n ? 1. : ldexp(1., prev - e), dx, dy, fma(x, i, -dx), fma(y, i, -dy)};
        prev = e;
        if (i < n) buckets[i].lower = -1;
    }
    return 1;
}

#if defined(__clang__)
#pragma clang fp contract(on)
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif

static void curved_initial(cpx *z, int *mate, const double *logs, const int *h, int length) {
    for (int j = 0; j < length - 1; ++j) {
        int lo = h[j], hi = h[j + 1], size = hi - lo;
        double rad = exp((logs[lo] - logs[hi]) / size);
        for (int i = lo; i < hi; ++i) {
            double a = .717682 + 1.61803398875 * j + TWO_PI * (i - lo) / size;
            z[i] = (cpx){rad * cos(a), rad * sin(a)};
        }
    }
    if (!mate) return;
    int n = h[length - 1];
    for (int j = 0; j + 1 < n; j += 2) {
        double r = sqrt(fc_abs(z[j]) * fc_abs(z[j + 1]));
        double a = .718225 + 2.399963229728653 * (j / 2);
        z[j] = (cpx){r * cos(a), r * sin(a)};
        z[j + 1] = (cpx){z[j].re, -z[j].im};
        mate[j] = j + 1;
        mate[j + 1] = PAIR_COPY;
    }
    if (n & 1) {
        z[n - 1] = (cpx){-fc_abs(z[n - 1]), 0.};
        mate[n - 1] = PAIR_REAL;
    }
}

/* A log-quadratic profile with second difference -2*alpha is
 * approximately Gaussian around its maximum. Its Fourier transform
 * decays like exp(-angle^2/(4*alpha)). Map starts from the bright
 * central sector to its edge near exp(-35). The taper at the ends
 * and this whole starting rule are purely heuristic. */
static void curved_align(int n, const double *logs, cpx phase, const int *mate, cpx *z) {
    double height = logs[n / 2] - .5 * (logs[n] + logs[0]);
    double width = 4. * sqrt(35. * height) / n;
    double edge = n * .5 * sqrt(35. / height);
    phase.im = -phase.im;
    for (int j = 0; j < n; ++j) {
        if (mate && mate[j] == PAIR_REAL) continue;
        double theta = atan2(z[j].im, z[j].re);
        double f = fmin(j + 1., n - j) / edge;
        double local = width * (f < 1. ? .35 + .65 * f : 1.);
        if (fabs(theta) < local) {
            double r = fc_abs(z[j]);
            double t = fmin(local, 3.125) * (.962 + .066 * fabs(theta) / local);
            z[j] = (cpx){r * cos(t), r * sin(copysign(t, theta))};
        }
        z[j] = fc_mul(z[j], phase);
    }
}

static int curved_polish(CurvedSweep *ctx, cpx *z, int *ids, double *steps) {
    int count = ctx->n;
    for (int i = 0; i < count; ++i) ids[i] = i;
    for (int pass = 0; pass < 2 && count; ++pass) {
        if (!curved_eval(ctx, count, ids, z, 0)) return 0;
        int next = 0;
        for (int j = 0; j < count; ++j) {
            int i = ids[j];
            if (sweep_step(ctx->n, z + i, ctx->values[i], ctx->slopes[i], (cpx){0}, steps + i, 1) <
                0)
                return 0;
            if (steps[i] * ctx->n > 2.e-9 * fc_abs(z[i])) ids[next++] = i;
        }
        count = next;
    }
    return 1;
}

static int curved_propose(int n, const cpx *a, cpx *z, int real, cpx phase) {
    CurvedSweep ctx = {0};
    ctx.n = n;
    ctx.fuel = n * 8192;
    ctx.filter.order = n >= 6000 ? 8 : n >= 3000 ? 10 : n >= 1680 ? 13 : 16;
    ctx.filter.direction = phase;
    ctx.filter.budget = 128 * n;
    int ok = 0, filter = n >= 1536;
    ctx.terms = malloc((size_t)(n + 1) * sizeof(*ctx.terms));
    ctx.bins = malloc((size_t)n * sizeof(*ctx.bins));
    ctx.values = malloc((size_t)3 * n * sizeof(*ctx.values));
    int *mate = real && n >= 384 ? calloc((size_t)n, sizeof(*mate)) : NULL;
    int *ids = malloc((size_t)2 * n * sizeof(*ids));
    unsigned char *live = malloc((size_t)n);
    double *mem = malloc((size_t)(2 * n + 1) * sizeof(*mem));
    if (!ctx.terms || !ctx.bins || !ids || !live || !mem || !ctx.values) goto done;
    double *logs = mem, *steps = mem + n + 1;
    ctx.logs = logs;
    ctx.slopes = ctx.values + n;
    cpx *sums = ctx.slopes + n;
    int length = log_polygon(n, a, logs, ids);
    if (length < 2 || ids[0] || ids[length - 1] != n ||
        !curved_coeffs(n, a, logs, ids, length, ctx.terms, ctx.bins))
        goto done;
    curved_initial(z, mate, logs, ids, length);
    curved_align(n, logs, phase, mate, z);
    for (int i = 0; i < n; ++i) {
        live[i] = !mate || mate[i] != PAIR_COPY;
        steps[i] = 1.e120;
    }
    for (int iter = 1; iter <= 48; ++iter) {
        int count = 0;
        for (int i = 0; i < n; ++i)
            if (live[i]) ids[count++] = i;
        if (!count) {
            ok = !filter || curved_polish(&ctx, z, ids, steps);
            break;
        }
        int diff = filter && iter < 18 && count >= n / 12;
        if (!curved_pass(&ctx, count, ids, z, ids + n, diff)) break;
        if (!slab_sum(n, z, count, ids, sums) &&
            !fmm_cauchy_sum(n, z, iter < 4 ? 3 : 5, live, NULL, sums, NULL, 1))
            break;
        for (int j = 0; j < count; ++j) {
            int i = ids[j];
            int result = sweep_step(n, z + i, ctx.values[i], ctx.slopes[i], sums[i], steps + i, 1);
            if (result < 0) goto done;
            if (result || (filter && steps[i] * n < 8.e-6 * fc_abs(z[i]))) live[i] = 0;
        }
        if (mate && iter <= PAIR_END)
            paired_update(n, z, NULL, mate, iter, count, ids, live, steps);
    }
done:
    for (int j = 0; j < CURVED_ZONES; ++j) free(ctx.filter.slot[j].b);
    free(ctx.terms);
    free(ctx.bins);
    free(ctx.values);
    free(mate);
    free(ids);
    free(live);
    free(mem);
    return ok;
}

static int curved_eligible(int n, const cpx *a, int *real, cpx *phase) {
    int mid = n / 2;
    double x = fc_abs(a[0]), y = fc_abs(a[n]), w = fc_abs(a[mid]);
    if (!(x > 0. && y > 0. && w > 0. && isfinite(w) && log(w) - .5 * (log(x) + log(y)) > 50.))
        return 0;
    *real = 1;
    cpx sum = {0}, last = {0};
    int count = 0;
    for (int i = 0; i <= n; ++i) {
        double r = fc_abs(a[i]);
        if (a[i].im) *real = 0;
        cpx unit = {0};
        if (r >= DBL_MIN && isfinite(r)) {
            unit = (cpx){a[i].re / r, a[i].im / r};
            if (last.re || last.im) {
                sum.re += unit.re * last.re + unit.im * last.im;
                sum.im += unit.im * last.re - unit.re * last.im;
                ++count;
            }
        }
        last = unit;
    }
    double mag = fc_abs(sum);
    if (count <= n / 2 || mag < .92 * count) return 0;
    *phase = (cpx){sum.re / mag, sum.im / mag};
    return 1;
}
#endif

int polyroots_curved_propose(int n, const cpx *a, cpx *z) {
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    int real;
    cpx phase;
    if (n >= 224 && n <= 12288 && a && z && curved_eligible(n, a, &real, &phase))
        return curved_propose(n, a, z, real, phase);
#else
    (void)n;
    (void)a;
    (void)z;
#endif
    return 0;
}
#endif
