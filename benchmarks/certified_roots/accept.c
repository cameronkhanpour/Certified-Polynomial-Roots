/* The default serial library is separate. These hooks are enabled
 * only for the duration of a particular call on this host thread. */
#include <omp.h>
static _Thread_local int vi_workers, vi_used;
static int select_nearest(void);
static inline int vi_split(int n) {
    return n >= 16384 && vi_workers > 1 && !omp_in_parallel();
}

#include "select_native.c"
#include "fourier.h"
#include "tree.h"

int certified_roots_accept(int n, const cpx *a, cpx *z, double tol, int real, PolyRootsBounds *b) {
    if (!a || !z || !b || n < 4096 || n > (1<<20) || !(0 < tol && tol < 1) ||
        !select_nearest()) return 0;
    return select_checked(n, a, z, tol, real, b);
}

/* A caller verifying its own points must never permit projection.
 * Only success is conclusive. Declines continue with the serial solver
 * or the full serial audit on the original input. */
int certified_roots_product(int n, const cpx *a, cpx *z, double tol, int real, int project,
                  int workers, PolyRootsBounds *b, int *used) {
    if (!a || !z || !b || !used || n < 4096 || n > (1<<20) || workers < 1 ||
        workers > 64 || !(0 < tol && tol < 1) || vi_workers || omp_in_parallel() ||
        !select_nearest()) return 0;
    vi_workers = workers;
    vi_used = 1;
    int ok;
    if (project) {
        ok = select_checked(n, a, z, tol, real, b);
    } else {
        ok = (real && !polyroots_check_half(n, a, z, tol, b)) ||
             !polyroots_check_lattice(n, a, z, tol, b) ||
             !polyroots_check_arcs_accelerated(n, a, z, tol, b);
    }
    *used = vi_used;
    vi_workers = 0;
    return ok;
}
