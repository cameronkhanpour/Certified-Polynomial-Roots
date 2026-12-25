/* This export returns candidate points, never a certificate. */
int certified_roots_propose(int n, const cpx *a, cpx *z, int workers, void *callback, int *grids) {
#if defined(POLYROOTS_HAVE_PROPOSAL_SIMD) && PROPOSAL_WIDTH == 8
    if (n < 4096 || n > (1<<20) || workers < 1 || workers > 64 ||
        !a || !z || !grids || omp_in_parallel() || certified_roots_grid) return 0;
    int old = omp_get_max_threads();
    omp_set_num_threads(workers);
    certified_roots_grid = (BaselineGrid)callback;
    certified_roots_device_grids = 0;
    int ok = sweep_propose(n, a, z, 0);
    *grids = certified_roots_device_grids;
    certified_roots_grid = NULL;
    omp_set_num_threads(old);
    return ok;
#else
    (void)n; (void)a; (void)z; (void)workers; (void)callback; (void)grids;
    return 0;
#endif
}
