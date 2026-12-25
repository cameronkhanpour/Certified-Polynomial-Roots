#ifndef POLYROOTS_ARC_LEAF_H
#define POLYROOTS_ARC_LEAF_H

/* Use exactly the scalar compensated dot recurrence in each lane.
 * Only zeros are appended to complete a row. The padding is also
 * initialized in the accumulator, even for unaligned partial writes. */
#if ARC_LANES > 1
static inline ArcPair leaf_product(ArcPair s, ArcPair a, ArcPair b) {
    ArcV p = a.h * b.h;
    ArcV e = arc_fma(a.h, b.h, -p);
    ArcPair t = arc_sum(s.h, p);
    t.l = s.l + ((t.l + e) + (a.h * b.l + a.l * b.h));
    return t;
}

static inline ArcPair leaf_broadcast(Pair a) {
    return (ArcPair){arc_broadcast(a.h), arc_broadcast(a.l)};
}

static int leaf_reduce(const cpx *z, int n, int step, ArcArray out, double *work, Coeff *buffer,
                       double *mass, double *error) {
    if (n < 16) {
        if (!short_product(z, NULL, n, step, buffer, buffer + n + 1, mass, error)) return 0;
        for (int k = 0; k <= n; ++k) arc_set(out, k, buffer[k]);
        for (int k = n + 1; k < n + ARC_LANES; ++k) arc_set(out, k, (Coeff){{0, 0}, {0, 0}});
        return 1;
    }
    int l = (n + 1) / 2, r = n / 2;
    ArcArray a = arc_array(work, l + ARC_LANES);
    ArcArray b = arc_array(work + 4 * (l + ARC_LANES), r + ARC_LANES);
    double *rest = work + 4 * (n + 2 * ARC_LANES);
    double na, nb, ea, eb;
    if (!leaf_reduce(z, l, 2 * step, a, rest, buffer, &na, &ea) ||
        !leaf_reduce(z + step, r, 2 * step, b, rest, buffer, &nb, &eb))
        return 0;
    memset(out.rh, 0, (size_t)4 * (n + ARC_LANES) * sizeof(double));
    for (int i = 0; i <= l; ++i) {
        Coeff t = arc_at(a, i);
        ArcPair x = leaf_broadcast(t.re), y = leaf_broadcast(t.im);
        for (int j = 0; j <= r; j += ARC_LANES) {
            ArcVec v = arc_get(b, j), p = arc_get(out, i + j);
            p.r = leaf_product(leaf_product(p.r, x, v.r), arc_neg(y), v.i);
            p.i = leaf_product(leaf_product(p.i, x, v.i), y, v.r);
            arc_put(out, i + j, p);
        }
    }
    for (int i = 0; i <= n; i += ARC_LANES) {
        ArcVec p = arc_get(out, i);
        p.r = arc_sum(p.r.h, p.r.l);
        p.i = arc_sum(p.i.h, p.i.l);
        arc_put(out, i, p);
    }
    double sum = 0;
    for (int i = 0; i <= n; ++i) sum += size1(arc_at(out, i));
    *mass = ARC_PAD * sum;
    *error =
        ARC_PAD * (na * eb + nb * ea + ea * eb + arc_leaf_factor(2 * (r + 1)) * na * nb + 0x1p-800);
    return *mass <= 0x1p400 && *error <= 0x1p400;
}

static int leaf_vector(const cpx *z, int n, int step, Coeff *p, double *mass, double *err) {
    double data[4 * (3 * POLYROOTS_ARC_LEAF + 192)];
    ArcArray root = arc_array(data, n + ARC_LANES);
    if (!leaf_reduce(z, n, step, root, data + 4 * (n + ARC_LANES), p, mass, err)) return 0;
    for (int i = 0; i <= n; ++i) p[i] = arc_at(root, i);
    return 1;
}
#endif

static int arc_leaf(const cpx *z, const cpx *lo, int n, int step, Coeff *p, double *mass,
                    double *err) {
#if ARC_LANES > 1
    if (!lo && n >= 16) return leaf_vector(z, n, step, p, mass, err);
#endif
    return short_product(z, lo, n, step, p, p + n + 1, mass, err);
}
#endif
