/* Included after the private baseline certificate overlay. */
/* Reuse a subtree only for two identical lists of actual binary64 points.
 * No assumption about the input polynomial or about multiplicities. */
static int two_copies(const cpx *z, int n) {
    return n >= 4096 && n % 2 == 0 && memcmp(z, z + n / 2, (size_t)(n / 2) * sizeof(*z)) == 0;
}

/* Partition one edge repair by residue classes. Use precisely the same
 * even and odd subproducts, including the short lane at each odd size.
 * A failure in any subproduct prevents the final comparison. */
static int tight_edge(ArcEdge *edge, const cpx *z, const cpx *lo, int n, int len, int rev) {
    if (!lo && two_copies(z, n)) {
        ArcEdge half[ARC_EDGE];
        return tight_edge(half, z, NULL, n / 2, len, rev) &&
               arc_direct(edge, half, half, n / 2, n / 2, len, ARC_LIMIT, ARC_DUST);
    }
    int workers = vi_workers;
    if (workers < 2 || n < 16384 || omp_in_parallel())
        return arc_edge(edge, z, lo, n, 1, len, rev);
    int width = 1;
    while (width < workers * 4)
        width *= 2;
    ArcEdge(*v)[ARC_EDGE] = malloc((size_t)(2 * width) * sizeof(*v));
    if (!v)
        return 0;
    int bad = 0, actual = 1;
#pragma omp parallel num_threads(workers) reduction(| : bad) shared(actual)
    {
#pragma omp single
        actual = omp_get_num_threads();
        int nearest = select_nearest();
#pragma omp for schedule(static)
        for (int i = 0; i < width; ++i) {
            int count = (n - 1 - i) / width + 1;
            if (!nearest ||
                !arc_edge(v[width + i], z + i, lo ? lo + i : NULL, count, width, len, rev))
                bad = 1;
        }
    }
    if (actual > vi_used)
        vi_used = actual;
    for (int s = width / 2; s && !bad; s /= 2)
        for (int i = 0; i < s && !bad; ++i) {
            int count = (n - 1 - i) / s + 1;
            bad = !arc_direct(v[s + i], v[2 * s + i], v[3 * s + i], (count + 1) / 2, count / 2, len,
                              ARC_LIMIT, ARC_DUST);
        }
    if (!bad)
        memcpy(edge, v[1], (size_t)len * sizeof(*edge));
    free(v);
    return !bad;
}
