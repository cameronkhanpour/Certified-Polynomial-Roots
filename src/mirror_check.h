#ifndef POLYROOTS_MIRROR_CHECK_H
#define POLYROOTS_MIRROR_CHECK_H

/* Included by band_check.h after both trees are defined. At stride s,
 * the group starting at i contains precisely the indices i (mod s).
 * A potential partner starts at (shift-i) mod s. Record only exact
 * conjugacies. A poor order may waste work, never change an answer.
 *
 * Store one reflected subtree for its second visit, freeing it on
 * consumption or on the error path. Entries below a shared node are
 * never visited. Any one solve uses one type of cached object. */
typedef struct {
    int shift, width;
    unsigned char *share;
    void **saved;
} Mirror;

static int mirror_equal(cpx a, cpx b) {
    return a.re == b.re && a.im == -b.im;
}

static int mirror_axis(cpx z) {
    return fabs(z.im) <= 0x1p-42 * fabs(z.re);
}

/* An ordered list from a real polynomial usually has some real
 * roots at either end. The two nonreal spans then reflect at shift. */
static int mirror_shift(const cpx *z, int n) {
    int i = 0, j = n - 1;
    while (i < n && mirror_axis(z[i])) ++i;
    while (j > i && mirror_axis(z[j])) --j;
    return i + j;
}

static int mirror_build(Mirror *r, const cpx *z, const cpx *lo, int n, int maxwidth) {
#ifdef POLYROOTS_NO_MIRROR
    (void)r;
    (void)z;
    (void)lo;
    (void)n;
    (void)maxwidth;
    return 0;
#else
    if (n < 2048 || maxwidth < 4) return 0;
    int c = mirror_shift(z, n), m = 4;
    if (c < 0 || c >= 2 * n - 1) return 0;
    while (2 * m <= maxwidth && m < 2048) m *= 2;
    unsigned char *use = calloc((size_t)2 * m, 1);
    void **saved = calloc((size_t)2 * m, sizeof(*saved));
    if (!use || !saved) {
        free(use);
        free(saved);
        return 0;
    }
    int matches = 0;
    for (int i = 0; i < m; ++i) {
        int j = (c - i) & (m - 1);
        if (i >= j) continue;
        int count = (n - 1 - i) / m;
        if (count != (n - 1 - j) / m) continue;
        int k = 0;
        for (; k <= count; ++k) {
            int x = i + k * m, y = j + (count - k) * m;
            if (!mirror_equal(z[x], z[y]) || (lo && !mirror_equal(lo[x], lo[y]))) break;
        }
        if (k > count) {
            use[m + i] = use[m + j] = 1;
            ++matches;
        }
    }
    if (!matches) {
        free(use);
        free(saved);
        return 0;
    }
    /* A pair of parent multisets matches whenever both pairs of
     * children match. The residue identity reduces modulo s. */
    for (int s = m / 2; s >= 2; s /= 2)
        for (int i = 0; i < s; ++i)
            use[s + i] = i != ((c - i) & (s - 1)) && use[2 * s + i] && use[3 * s + i];
    *r = (Mirror){c, m, use, saved};
    return 1;
#endif
}

static void mirror_close(Mirror *r, int band) {
    if (!r->saved) return;
    for (int j = 0; j < 2 * r->width; ++j) {
        void *q = r->saved[j];
        if (!q) continue;
        if (band)
            free(((BandRow *)q)->memory);
        else
            free(((ArcNode *)q)->c);
        free(q);
    }
    free(r->saved);
    free(r->share);
    *r = (Mirror){0};
}

static Coeff mirror_coeff(Coeff a) {
    a.im.h = -a.im.h;
    a.im.l = -a.im.l;
    return a;
}

static ArcNode *mirror_arc(const ArcPlan *p, const ArcNode *a) {
    ArcNode *b = malloc(sizeof(*b));
    int m = a->even.rh ? a->len / p->rate : 0;
    if (!b || !arc_node(b, a->n, a->intervals, m)) {
        free(b);
        return NULL;
    }
    /* Nonroot nodes have no coefficient-only residual. Reflect
     * their cached even samples in addition to the coefficients. */
    b->len = a->len;
    b->sum = a->sum;
    b->second = a->second;
    b->norm = a->norm;
    b->discarded = a->discarded;
    for (int j = 0; j <= a->n; ++j) b->c[j] = mirror_coeff(arc_coeff(p, a, j));
    /* Closed arcs, indexed by their left endpoint. */
    for (int j = 0; j < a->intervals; ++j) b->error[j] = a->error[a->intervals - 1 - j];
    if (m) {
        b->even = arc_array((double *)(b->c + a->n + 1), m);
        for (int j = 0; j < m; ++j)
            arc_set(b->even, j, mirror_coeff(arc_at(a->even, -j & (m - 1))));
    }
    return b;
}

static BandRow *mirror_band(const BandRow *a, int m) {
    BandRow *b = malloc(sizeof(*b));
    if (!b || !band_row(b, m)) {
        free(b);
        return NULL;
    }
    /* Individual grid points, including the exact centering phase. */
    for (int j = 0; j < m; ++j) {
        int k = -j & (m - 1);
        arc_set(b->x, j, mirror_coeff(arc_at(a->x, k)));
        b->r[j] = a->r[k];
    }
    b->scale = a->scale;
#ifndef POLYROOTS_BAND_IFMA
    band_wrap(b->x.rh, m);
    band_wrap(b->x.rl, m);
    band_wrap(b->x.ih, m);
    band_wrap(b->x.il, m);
#endif
    band_wrap(b->r, m);
    return b;
}

static int arc_mirror_tree(const ArcPlan *p, ArcNode *v, const cpx *z, const cpx *lo, int n,
                           int stride, int start, Mirror *r) {
    if (!r->saved) return arc_tree(p, v, z, lo, n, stride, 1);
    int id = stride + start;
    if (r->saved[id]) {
        *v = *(ArcNode *)r->saved[id];
        free(r->saved[id]);
        r->saved[id] = NULL;
        return 1;
    }
    if (stride == r->width || r->share[id]) {
        int ok = arc_tree(p, v, z, lo, n, stride, 0);
        if (ok && r->share[id]) {
            int peer = stride + ((r->shift - start) & (stride - 1));
            r->saved[peer] = mirror_arc(p, v);
        }
        return ok;
    }
    ArcNode a, b;
    if (!arc_mirror_tree(p, &a, z, lo, (n + 1) / 2, 2 * stride, start, r)) return 0;
    int ok = arc_mirror_tree(p, &b, z + stride, lo ? lo + stride : NULL, n / 2, 2 * stride,
                             start + stride, r);
    if (ok) {
        ok = arc_join(p, v, &a, &b, stride == 1);
        free(b.c);
    }
    free(a.c);
    return ok;
}

static int band_mirror_tree(const ArcPlan *p, const ArcPlan *small, BandRow *v, const cpx *z,
                            const cpx *lo, int n, int stride, int m, int base, int start,
                            Mirror *r) {
    if (!r->saved) return band_tree(p, small, v, z, lo, n, stride, m, base);
    int id = stride + start;
    if (r->saved[id]) {
        *v = *(BandRow *)r->saved[id];
        free(r->saved[id]);
        r->saved[id] = NULL;
        return 1;
    }
    if (stride == r->width || r->share[id]) {
        int ok = band_tree(p, small, v, z, lo, n, stride, m, base);
        if (ok && r->share[id]) {
            int peer = stride + ((r->shift - start) & (stride - 1));
            r->saved[peer] = mirror_band(v, m);
        }
        return ok;
    }
    BandRow a, b;
    if (!band_mirror_tree(p, small, &a, z, lo, (n + 1) / 2, 2 * stride, m / 2, base, start, r))
        return 0;
    int ok = band_mirror_tree(p, small, &b, z + stride, lo ? lo + stride : NULL, n / 2, 2 * stride,
                              m / 2, base, start + stride, r);
    if (ok) {
        ok = band_join(p, v, &a, &b, m / 2);
        free(b.memory);
    }
    free(a.memory);
    return ok;
}

#endif
