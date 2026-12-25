/* A lattice product on the exact supplied binary64 list. Pair complete
 * reflected subtrees only. Real, repeated and unmatched factors stay
 * interleaved in the same tree and need no special final division. */
#include <omp.h>
#include <float.h>
#include <fenv.h>
#include <stdlib.h>

static _Thread_local int vi_workers, vi_used;
static inline int vi_split(int n) { return n >= 16384 && vi_workers > 1 && !omp_in_parallel(); }

static int select_nearest(void) {
    volatile double tiny = DBL_MIN;
    volatile double sub = tiny * .5;
    return fegetround() == FE_TONEAREST && sub * 2. == tiny;
}

#include "checked.c"
#include "select_lattice.h"
#include "fourier.h"

#ifdef POLYROOTS_HAVE_ARC
/* A lattice subtree can carry both a cyclic product and a folded row.
 * Conjugating the polynomial conjugates its coefficients in place,
 * reverses samples around index zero, and reverses intervals around
 * the seam between the first and last interval. Retain the allowance
 * on any reused sample grid, even if the inverse discarded a tail. */
static ArcNode *lat_reflect(const ArcNode *a) {
    int d = a->n + 1, m = a->len;
    int width = a->folded.rh && m > d ? m : d;
    if (a->intervals != m || a->residual != 0)
        return NULL;
    ArcNode *b = malloc(sizeof(*b));
    if (!b || !arc_node(b, a->n, m, width - d + (a->even.rh ? m : 0))) {
        free(b);
        return NULL;
    }
    b->norm = a->norm;
    b->sum = a->sum;
    b->second = a->second;
    b->discarded = a->discarded;
    b->uniform = a->uniform;
    int start = 0;
    if (a->folded.rh) {
        b->folded = arc_array((double *)b->c, m);
        for (int k = 0; k < m; k++)
            arc_set(b->folded, k, mirror_coeff(arc_at(a->folded, k)));
        start = m;
    }
    for (int k = start; k < d; k++)
        b->c[k] = mirror_coeff(a->c[k]);
    if (a->even.rh) {
        b->even = arc_array((double *)(b->c + width), m);
        for (int k = 0; k < m; k++)
            arc_set(b->even, k, mirror_coeff(arc_at(a->even, (-k) & (m - 1))));
    }
    for (int k = 0; k < m; k++)
        b->error[k] = a->error[m - 1 - k];
    return b;
}
#endif

#include "tree.h"

#ifdef POLYROOTS_HAVE_ARC
#include "edge.h"

/* Produce exactly the residuals of arc_compare, in the same order.
 * NULL selects the original serial loop, including on a worker fault. */
static double *inter_residuals(int n, Coeff h, const Coeff *c, const cpx *a) {
    if (!vi_split(n))
        return NULL;
    double *r = malloc((size_t)(n + 1) * sizeof(*r));
    if (!r)
        return NULL;
    int failed = 0;
#pragma omp parallel num_threads(vi_workers) reduction(| : failed)
    {
        failed = !select_nearest();
#pragma omp for schedule(static)
        for (int j = 0; j <= n; ++j) {
            if (!failed)
                r[j] = arc_residual(h, c[j], a[j], ARC_UPPER);
        }
    }
    if (failed) {
        free(r);
        return NULL;
    }
    return r;
}

/* The angular order affects bound tightness only. A stable scatter by
 * bounded phase bins with insertion sort up to size 32 costs O(n)
 * even if all points have the same phase. The ordinal within a bin
 * includes all preceding contiguous chunks, independently of team size. */
static int inter_order(int n, const cpx *a, const cpx *z, cpx *sorted) {
    int bins = 8;
    while (bins * 6 < n)
        bins *= 2;
    int chunks = vi_workers > 8 ? 8 : vi_workers;
    int *hist = calloc((size_t)bins * chunks, sizeof(*hist));
    int *ends = malloc((size_t)bins * sizeof(*ends));
    int *key = malloc((size_t)n * sizeof(*key));
    Point *points = malloc((size_t)2 * n * sizeof(*points)), *tmp;
    int ok = 0;
    if (!hist || !ends || !key || !points)
        goto finish;
    tmp = points + n;
    double mul = bins * 0.25;
    int failed = 0;
#pragma omp parallel num_threads(chunks) reduction(| : failed)
    {
        int nearest = select_nearest();
#pragma omp for schedule(static)
        for (int i = 0; i < chunks; ++i) {
            if (!nearest) {
                failed = 1;
                continue;
            }
            int *row = hist + bins * i;
            for (int j = i * n / chunks; j < (i + 1) * n / chunks; ++j) {
                if (!in_range(a[j].re) || !in_range(a[j].im) ||
                    !in_range(z[j].re) || !in_range(z[j].im) || !arc_peak(z[j])) {
                    failed = 1;
                    break;
                }
                double theta = cheap_phase(z[j]);
                points[j] = (Point){z[j], theta};
                int k = (int)((theta + 2) * mul);
                key[j] = k < 0 ? 0 : k >= bins ? bins - 1 : k;
                row[key[j]]++;
            }
        }
    }
    if (failed)
        goto finish;
    int end = 0;
    for (int k = 0; k < bins; ++k) {
        for (int i = 0; i < chunks; ++i) {
            int *h = &hist[bins * i + k];
            int count = *h;
            *h = end;
            end += count;
        }
        ends[k] = end;
    }
#pragma omp parallel num_threads(chunks)
    {
#pragma omp for schedule(static)
        for (int i = 0; i < chunks; ++i) {
            int *row = hist + bins * i;
            for (int j = i * n / chunks; j < (i + 1) * n / chunks; ++j)
                tmp[row[key[j]]++] = points[j];
        }
#pragma omp for schedule(static)
        for (int k = 0; k < bins; ++k) {
            int start = k ? ends[k - 1] : 0, stop = ends[k];
            if (stop - start <= 32) {
                for (int j = start + 1; j < stop; ++j) {
                    Point item = tmp[j];
                    int b = j;
                    while (b > start && item.phase < tmp[b - 1].phase) {
                        tmp[b] = tmp[b - 1];
                        --b;
                    }
                    tmp[b] = item;
                }
            }
            for (int j = start; j < stop; ++j)
                sorted[j] = tmp[j].z;
        }
    }
    ok = 1;
finish:
    free(points);
    free(key);
    free(ends);
    free(hist);
    return ok;
}

static int inter_product(int n, const cpx *a, const cpx *z, double tol, int reflect,
                         PolyRootsBounds *out, int *summary) {
    if (!(arc_peak(a[0]) >= 0x1p-96 && arc_peak(a[n]) >= 0x1p-96) ||
        !in_range(a[n].re) || !in_range(a[n].im))
        return 0;
    cpx *sorted = malloc((size_t)n * sizeof(*sorted));
    if (!sorted)
        return 0;
    int ok = 0;
    ArcPlan p = {0};
    Mirror r = {0};
    if (!inter_order(n, a, z, sorted))
        goto done;
    if (reflect && mirror_build(&r, sorted, NULL, n, n < 65536 ? n / 512 : 128)) {
        summary[1] = r.width;
        for (int i = 0; i < r.width; ++i)
            summary[2] += r.share[i + r.width];
    }
    if (arc_plan(&p, arc_length(n), 1, 1)) {
        ArcNode q;
        if (vi_tree(&p, &q, sorted, NULL, n, 1, 1, &r)) {
            ok = arc_compare(&q, a, sorted, NULL, tol, out) == ARC_ACCEPT;
            free(q.c);
        }
        free(p.reverse);
        free(p.data);
    }
    mirror_close(&r, 0);
done:
    free(sorted);
    return ok;
}
#endif

#ifdef _WIN32
__declspec(dllexport)
#endif
int certified_roots_interleave_product(int n, const cpx *a, const cpx *z, double tol, int workers, int reflect,
                              PolyRootsBounds *out, int *summary) {
#ifdef POLYROOTS_HAVE_ARC
    if (!a || !z || !out || !summary || n < 4096 || n > ARC_MAX || !(tol > 0 && tol < 1) ||
        workers < 1 || workers > 64 || vi_workers || omp_in_parallel() || !select_nearest())
        return 0;
    vi_workers = workers;
    vi_used = 1;
    summary[1] = summary[2] = 0;
    int ok = inter_product(n, a, z, tol, reflect, out, summary);
    summary[0] = vi_used;
    vi_workers = 0;
    return ok;
#else
    (void)n;
    (void)a;
    (void)z;
    (void)tol;
    (void)workers;
    (void)reflect;
    (void)out;
    (void)summary;
    return 0;
#endif
}
