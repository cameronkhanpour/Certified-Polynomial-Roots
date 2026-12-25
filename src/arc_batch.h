#ifndef POLYROOTS_ARC_BATCH_H
#define POLYROOTS_ARC_BATCH_H
#if ARC_LANES > 1

/* Work on consecutive interleaved subtrees in the same instruction.
 * The exact leading 1 need not be stored in a vector or multiplied.
 * Each output follows the same compensated dot recurrence as a
 * single leaf. A missing last root is an exact factor X. */
static inline ArcPair batch_linear(ArcPair a, ArcPair b) {
    ArcPair z = arc_sum(a.h, b.h);
    z.l = a.l + (z.l + b.l);
    return z;
}

static inline ArcV batch_mag(ArcVec z) {
    return (arc_unsigned(z.r.h) + arc_unsigned(z.r.l)) +
           (arc_unsigned(z.i.h) + arc_unsigned(z.i.l));
}

static int batch_range(ArcV a) {
#if ARC_LANES == 8
    return _mm512_cmp_pd_mask(a, arc_broadcast(0x1p400), _CMP_LE_OQ) == 255;
#else
    return _mm256_movemask_pd(_mm256_cmp_pd(a, arc_broadcast(0x1p400), _CMP_LE_OQ)) == 15;
#endif
}

/* The recursion stores only the coefficients below the leading one. */
static int batch_product(const cpx *z, const cpx *lo, int n, int stride, int first, int step,
                         int count, ArcArray out, int begin, int work, ArcV *mass, ArcV *error) {
    ArcV zero = arc_broadcast(0.);
    if (count == 1) {
        double a[ARC_LANES], b[ARC_LANES];
        for (int lane = 0; lane < ARC_LANES; ++lane) {
            int index = first + lane;
            cpx u = index < n ? z[index * stride] : (cpx){0., 0.};
            a[lane] = -u.re;
            b[lane] = -u.im;
        }
        ArcVec w = {{arc_load(a), zero}, {arc_load(b), zero}};
        /* A split root is exactly the sum of the two supplied limbs.
         * Normalize it even when their magnitudes are in reverse order. */
        if (lo) {
            for (int lane = 0; lane < ARC_LANES; ++lane) {
                int index = first + lane;
                cpx u = index < n ? lo[index * stride] : (cpx){0., 0.};
                a[lane] = -u.re;
                b[lane] = -u.im;
            }
            w.r = arc_sum(w.r.h, arc_load(a));
            w.i = arc_sum(w.i.h, arc_load(b));
        }
        arc_put(out, begin, w);
        *mass = arc_broadcast(ARC_PAD) * (batch_mag(w) + arc_broadcast(1.));
        *error = zero;
        return 1;
    }
    int l = (count + 1) / 2, r = count / 2, W = ARC_LANES;
    int a = work, b = a + l * W, next = b + r * W;
    ArcV ma, mb, ea, eb;
    if (!batch_product(z, lo, n, stride, first, 2 * step, l, out, a, next, &ma, &ea) ||
        !batch_product(z, lo, n, stride, first + step, 2 * step, r, out, b, next, &mb, &eb))
        return 0;

    for (int k = 0; k < r; ++k) {
        arc_put(out, begin + k * W, (ArcVec){{zero, zero}, {zero, zero}});
    }
    if (l != r) arc_put(out, begin + r * W, arc_get(out, a));
    for (int k = l; k < count; ++k) {
        ArcVec u = arc_get(out, a + (k - r) * W), v = arc_get(out, b + (k - l) * W);
        arc_put(out, begin + k * W, (ArcVec){batch_linear(u.r, v.r), batch_linear(u.i, v.i)});
    }
    for (int i = 0; i < l; ++i) {
        ArcVec x = arc_get(out, a + i * W);
        for (int j = 0; j < r; ++j) {
            ArcVec y = arc_get(out, b + j * W), q = arc_get(out, begin + (i + j) * W);
            q.r = leaf_product(leaf_product(q.r, x.r, y.r), arc_neg(x.i), y.i);
            q.i = leaf_product(leaf_product(q.i, x.r, y.i), x.i, y.r);
            arc_put(out, begin + (i + j) * W, q);
        }
    }
    ArcV sum = arc_broadcast(1.);
    for (int k = 0; k < count; ++k) {
        ArcVec q = arc_get(out, begin + k * W);
        q.r = arc_sum(q.r.h, q.r.l);
        q.i = arc_sum(q.i.h, q.i.l);
        arc_put(out, begin + k * W, q);
        sum += batch_mag(q);
    }
    *mass = arc_broadcast(ARC_PAD) * sum;
    *error = arc_broadcast(ARC_PAD) *
             (ma * eb + mb * ea + ea * eb + arc_broadcast(arc_leaf_factor(2 * (r + 1))) * ma * mb +
              arc_broadcast(0x1p-800));
    return batch_range(*mass) && batch_range(*error);
}

typedef struct {
    ArcArray v;
    double error[ARC_LANES];
    int length;
} LeafBatch;

static int batch_join(const ArcPlan *p, ArcNode *c, const LeafBatch *batch, int n, int lane,
                      int step, int last) {
    if (step == ARC_LANES) {
        if (!arc_node(c, n, 1, 0)) return 0;
        c->error[0] = batch->error[lane];
        int i = lane + ARC_LANES * (batch->length - n);
        for (int k = 0; k < n; ++k, i += ARC_LANES) c->c[k] = arc_at(batch->v, i);
        c->c[n] = (Coeff){{1., 0.}, {0., 0.}};
        if (c->error[0] <= ARC_LIMIT && arc_measure(c)) return 1;
        free(c->c);
        return 0;
    }
    ArcNode a, b;
    if (!batch_join(p, &a, batch, (n + 1) / 2, lane, 2 * step, 0)) return 0;
    int ok = batch_join(p, &b, batch, n / 2, lane + step, 2 * step, 0);
    if (ok) {
        ok = arc_join(p, c, &a, &b, last);
        free(b.c);
    }
    free(a.c);
    return ok;
}

static int arc_batch(const ArcPlan *p, ArcNode *c, const cpx *z, const cpx *lo, int n, int stride,
                     int last) {
    int d = (n + ARC_LANES - 1) / ARC_LANES;
    /* A branch keeps at most d+ceil(d/2)+... <= 2d+log2(d)+1
     * scratch rows in addition to the output vector. */
    int length = ARC_LANES * (3 * d + 16);
    double *data = malloc((size_t)4 * length * sizeof(*data));
    if (!data) return 0;
    LeafBatch batch = {.v = arc_array(data, length), .length = d};
    ArcV mass, err;
    int ok =
        batch_product(z, lo, n, stride, 0, ARC_LANES, d, batch.v, 0, d * ARC_LANES, &mass, &err);
    if (ok) {
        arc_store(batch.error, err);
        ok = batch_join(p, c, &batch, n, 0, 1, last);
    }
    free(data);
    return ok;
}
#endif
#endif
