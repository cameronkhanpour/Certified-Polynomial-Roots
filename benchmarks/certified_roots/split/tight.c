/* A separate whole-product check for difficult dense proposals.
 * Use the unmodified inputs and points.
 * Build with the tight product flags and -ffp-contract=off. */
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
#include "tree.h"

#ifdef POLYROOTS_HAVE_ARC
#include "edge.h"

static int check_product(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *out) {
    if (n < 4096 || n > ARC_MAX)
        return 0;
    if (!(arc_peak(a[0]) >= 0x1p-96 && arc_peak(a[n]) >= 0x1p-96))
        return 0;
    for (int j = 0; j <= n; j++) {
        if (!in_range(a[j].re) || !in_range(a[j].im))
            return 0;
        if (j < n && (!in_range(z[j].re) || !in_range(z[j].im) || !arc_peak(z[j])))
            return 0;
    }
    int d = n;
    while (two_copies(z, d))
        d /= 2;
    Point *v = malloc(2 * (size_t)d * sizeof(*v));
    cpx *sorted = malloc((size_t)n * sizeof(*sorted));
    if (!v || !sorted) {
        free(v);
        free(sorted);
        return 0;
    }
    for (int j = 0; j < d; ++j)
        v[j] = (Point){z[j], cheap_phase(z[j])};
    Point *u = phase_order(v, d);
    for (int j = 0; j < d; ++j)
        sorted[j] = u[j].z;
    for (int width = d; width < n; width *= 2)
        memcpy(sorted + width, sorted, (size_t)width * sizeof(*sorted));
    free(v);

    ArcPlan p = {0};
    ArcNode q;
    Mirror none = {0};
    int ok = 0;
    if (arc_plan(&p, arc_length(n), 1, 1)) {
        /* Only the final join may convert arc error into a residual.
         * The serial mirror path sets last=1, so use arc_tree for
         * an intermediate subtree if the parallel path is disabled. */
        int ready = d < n && (vi_workers < 2 || d < 4096 || p.length > ARC_MAX)
                        ? arc_tree(&p, &q, sorted, NULL, d, 1, 0)
                        : vi_tree(&p, &q, sorted, NULL, d, d == n, 0, &none);
        for (int width = d; ready && width < n; width *= 2) {
            ArcNode next;
            ready = arc_join(&p, &next, &q, &q, 2 * width == n);
            free(q.c);
            if (ready)
                q = next;
        }
        if (ready) {
            ok = arc_compare(&q, a, sorted, NULL, tol, out) == ARC_ACCEPT;
            free(q.c);
        }
        free(p.reverse);
        free(p.data);
    }
    free(sorted);
    return ok;
}
#endif

#ifdef _WIN32
__declspec(dllexport)
#endif
int certified_roots_tight_product(int n, const cpx *a, const cpx *z, double tol, int workers, PolyRootsBounds *out,
                        int *used) {
#ifdef POLYROOTS_HAVE_ARC
    if (!a || !z || !out || !used || n < 4096 || n > ARC_MAX || !(tol > 0 && tol < 1) ||
        workers < 1 || workers > 64 || vi_workers || omp_in_parallel() || !select_nearest())
        return 0;
    vi_workers = workers;
    vi_used = 1;
    int ok = check_product(n, a, z, tol, out);
    *used = vi_used;
    vi_workers = 0;
    return ok;
#else
    (void)n;
    (void)a;
    (void)z;
    (void)tol;
    (void)workers;
    (void)out;
    (void)used;
    return 0;
#endif
}
