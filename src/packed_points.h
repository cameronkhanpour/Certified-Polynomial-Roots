/* Private to packed_check.c. A point enclosure here is a pair of
 * signed little-endian fixed-point integers. Each true coordinate
 * can differ from the recorded value by up to one grid unit. A failed
 * bound is inconclusive. A successful one covers the original points.
 *
 * These leaves differ from the binary64 product only in how their
 * centers and radii are read. All rounding and coefficient comparisons
 * after the first level use the same exact-integer recurrence. */
#ifndef POLYROOTS_PACKED_POINTS_H
#define POLYROOTS_PACKED_POINTS_H

typedef struct {
    Layout layout;
    size_t bytes;
    mpz_t modulus;
    mpz_t lead;
} PointGrid;

static void grid_read(mpz_t z, const unsigned char *v, const PointGrid *g) {
    mpz_import(z, g->bytes, -1, 1, 0, 0, v);
    if (v[g->bytes-1] & 128u) mpz_sub(z, z, g->modulus);
    /* X minus the supplied point. */
    mpz_neg(z, z);
}

static int grid_tree(Node *f, const unsigned char *data, int n, size_t step,
                     const PointGrid *g) {
    const Layout *s = &g->layout;
    if (n == 1) {
        grid_read(f->re, data, g);
        grid_read(f->im, data + g->bytes, g);
        mpz_set_ui(f->err, 2);
        mpz_setbit(f->sum, s->p);
        add_abs(f->sum, f->re);
        add_abs(f->sum, f->im);
        if (too_big(f->sum, s)) return 1;
        mpz_add(f->re, f->re, g->lead);
        return 0;
    }
    Node a, b;
    node_init(&a);
    node_init(&b);
    int wide = grid_tree(&a, data, (n+1)/2, 2*step, g) ||
               grid_tree(&b, data+step, n/2, 2*step, g) ||
               combine(f, &a, &b, n, s, s);
    node_clear(&a);
    node_clear(&b);
    return wide;
}

int polyroots_bound_point_grid(int n, const cpx *a, const unsigned char *data,
                          size_t length, int bits, double *nb, double *eb) {
    if (!a || !data || !nb || !eb || nb == eb || n < 1 || n > 65536 ||
        bits < 64 || bits > POLYROOTS_PACKED_MAX_BITS || bits % 32) return -4;
    *nb = *eb = INFINITY;
    PointGrid g;
    /* Signed (bits+64)-bit coordinates including bits fractional bits. */
    g.bytes = (size_t)bits/8 + 8;
    if (length != 2*g.bytes*(size_t)n) return -4;
    if ((!a[0].re && !a[0].im) || (!a[n].re && !a[n].im)) return -4;
    for (int k = 0; k <= n; ++k)
        if (!isfinite(a[k].re) || !isfinite(a[k].im)) return -4;

    volatile double tiny = 0x1p-1022;
    volatile double sub = tiny*0.5;
    if (fegetround() != FE_TONEAREST || sub*2 != tiny ||
        GMP_NAIL_BITS || (GMP_NUMB_BITS != 64 && GMP_NUMB_BITS != 32)) return 1;
    mp_bitcnt_t width = 2*(mp_bitcnt_t)bits+128;
    /* n <= 65536, width <= 5504. All bit and limb counts, buffer
     * lengths and doubled strides fit 32 bits, including on Win64. */
    g.layout = (Layout){bits, width, (mp_size_t)(width/GMP_NUMB_BITS), 1};
    Vertex *h = malloc(((size_t)n+1)*sizeof(*h));
    if (!h) return -1;
    mpz_inits(g.modulus, g.lead, NULL);
    mpz_setbit(g.modulus, (mp_bitcnt_t)(8*g.bytes));
    mpz_setbit(g.lead, width+bits);
    Node f;
    node_init(&f);
    int rc = grid_tree(&f, data, n, 2*g.bytes, &g);
    if (!rc) rc = compare(&f, a, n, &g.layout, h, nb, eb, 1, 1, NULL);
    node_clear(&f);
    mpz_clears(g.modulus, g.lead, NULL);
    free(h);
    return rc;
}
#endif
