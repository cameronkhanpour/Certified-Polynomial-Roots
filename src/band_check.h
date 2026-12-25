#ifndef POLYROOTS_BAND_CHECK_H
#define POLYROOTS_BAND_CHECK_H

/* Bounded-size product subtrees supply certified grid samples. Above
 * them every join is a pair of midpoint filters and a pointwise product.
 * Included after arc_compare in arc_check.h. */
#include "band_kernel.h"

#ifndef POLYROOTS_BAND_BASE
#define POLYROOTS_BAND_BASE 4096
#endif

typedef struct {
    double *memory;
    ArcArray x;
    double *r;
    double scale;
} BandRow;

static int band_row(BandRow *v, int m) {
    int stride = m + 2 * BAND_ORDER;
    v->memory = malloc((size_t)5 * stride * sizeof(double));
    if (!v->memory) return 0;
    v->x = arc_array(v->memory + BAND_ORDER, stride);
    v->r = v->x.rh + 4 * stride;
    return 1;
}

static void band_wrap(double *v, int m) {
    memcpy(v - BAND_ORDER, v + m - BAND_ORDER, BAND_ORDER * sizeof(double));
    memcpy(v + m, v, BAND_ORDER * sizeof(double));
}

static int band_seal(BandRow *v, int m) {
    ArcV high = arc_broadcast(1.);
    for (int j = 0; j < m; j += ARC_LANES) {
        ArcVec z = arc_get(v->x, j);
        ArcV peak = arc_maximum(arc_unsigned(z.r.h), arc_unsigned(z.i.h));
        high = arc_maximum(arc_maximum(high, peak), arc_load(v->r + j));
    }
#if ARC_LANES > 1
    double limit = high[0];
    for (int k = 1; k < ARC_LANES; ++k) limit = fmax(high[k], limit);
#else
    double limit = high;
#endif
    if (!(limit <= ARC_LIMIT)) return 0;
    int e;
    frexp(limit, &e);
    v->scale = ldexp(1., e);
#ifndef POLYROOTS_BAND_IFMA
    band_wrap(v->x.rh, m);
    band_wrap(v->x.rl, m);
    band_wrap(v->x.ih, m);
    band_wrap(v->x.il, m);
#endif
    band_wrap(v->r, m);
    return 1;
}

/* Center the spectrum on [-D/2,D/2] for D=m/2, even if the actual
 * degree is smaller than D. On this grid the shift is just (-i)^j. */
static int band_start(const ArcPlan *p, BandRow *v, const cpx *z, const cpx *lo, int n, int stride,
                      int m) {
    ArcNode a;
    if (!arc_tree(p, &a, z, lo, n, stride, 0)) return 0;
    if (!band_row(v, m)) {
        free(a.c);
        return 0;
    }
    ArcArray y = v->x;
    int reused = arc_forward(p, &a, y, m);
    int ratio = m / a.intervals;
    /* Use the actual length and norm in the spectral reuse estimate.
     * A single allowance for the largest grid loses up to 4 digits. */
    int ell = 0;
    for (int t = m; t > 1; t >>= 1) ++ell;
    double gamma = (88 * ell + 40 * (ell - 1) * (ell - 2)) * 0x1p-106;
    double delta =
        reused ? sqrt((double)m) * (6 * gamma + 512 * 0x1p-106) * a.norm : 3 * gamma * a.sum;
    delta += ARC_DUST;
    for (int j = 0; j < m; ++j) {
        v->r[j] = ARC_PAD * (a.error[j / ratio] + delta);
        Coeff c = arc_at(y, j);
        if (j & 1) {
            Pair t = c.im;
            c.im.h = -c.re.h;
            c.im.l = -c.re.l;
            c.re = t;
        }
        double sign = (j & 2) ? -1. : 1.;
        c.re = two_sum(sign * c.re.h, sign * c.re.l);
        c.im = two_sum(sign * c.im.h, sign * c.im.l);
        arc_set(y, j, c);
    }
    free(a.c);
    if (band_seal(v, m)) return 1;
    free(v->memory);
    return 0;
}

static void band_extend(const ArcPlan *p, const BandRow *v, ArcArray out, double *e, int m) {
    band_component(v->x.rh, v->x.rl, out.rh, out.rl, p->z.rh, m, v->scale);
    band_component(v->x.ih, v->x.il, out.ih, out.il, p->z.rh, m, v->scale);
    band_radii(v->r, e, m, v->scale);
}

static inline ArcVec band_centers(ArcVec a, ArcVec b) {
    ArcVec z = arc_times(a, b);
    return (ArcVec){arc_sum(z.r.h, z.r.l), arc_sum(z.i.h, z.i.l)};
}

static inline ArcV band_size(ArcVec x) {
    return arc_square_root(x.r.h * x.r.h + x.i.h * x.i.h) + arc_unsigned(x.r.l) +
           arc_unsigned(x.i.l);
}

static inline ArcV band_bound(ArcVec x, ArcVec y, ArcV a, ArcV b) {
    ArcV u = band_size(x), v = band_size(y);
    return arc_broadcast(ARC_PAD) *
           ((u + a) * b + v * a + arc_broadcast(128 * 0x1p-106) * u * v + arc_broadcast(ARC_DUST));
}

static inline void band_store(double *p, ArcV x, ArcV y) {
#if ARC_LANES == 8
    arc_store(p, _mm512_permutex2var_pd(x, _mm512_set_epi64(11, 3, 10, 2, 9, 1, 8, 0), y));
    arc_store(p + 8, _mm512_permutex2var_pd(x, _mm512_set_epi64(15, 7, 14, 6, 13, 5, 12, 4), y));
#elif ARC_LANES == 4
    ArcV u = _mm256_unpacklo_pd(x, y), v = _mm256_unpackhi_pd(x, y);
    arc_store(p, _mm256_permute2f128_pd(u, v, 0x20));
    arc_store(p + 4, _mm256_permute2f128_pd(u, v, 0x31));
#else
    p[0] = x;
    p[1] = y;
#endif
}

static int band_join(const ArcPlan *p, BandRow *v, const BandRow *a, const BandRow *b, int m) {
    if (!band_row(v, 2 * m)) return 0;
    double *ea = p->x.rh + m, *eb = p->y.rh + m;
    band_extend(p, a, p->x, ea, m);
    band_extend(p, b, p->y, eb, m);
    for (int j = 0; j < m; j += ARC_LANES) {
        ArcVec x = arc_get(a->x, j), y = arc_get(b->x, j);
        ArcV left = band_bound(x, y, arc_load(a->r + j), arc_load(b->r + j));
        ArcVec u = band_centers(x, y);
        x = arc_get(p->x, j);
        y = arc_get(p->y, j);
        ArcV right = band_bound(x, y, arc_load(ea + j), arc_load(eb + j));
        ArcVec w = band_centers(x, y);
        band_store(v->x.rh + 2 * j, u.r.h, w.r.h);
        band_store(v->x.rl + 2 * j, u.r.l, w.r.l);
        band_store(v->x.ih + 2 * j, u.i.h, w.i.h);
        band_store(v->x.il + 2 * j, u.i.l, w.i.l);
        band_store(v->r + 2 * j, left, right);
    }
    if (band_seal(v, 2 * m)) return 1;
    free(v->memory);
    return 0;
}

#include "band_seeds.h"

static int band_tree(const ArcPlan *p, const ArcPlan *small, BandRow *v, const cpx *z,
                     const cpx *lo, int n, int stride, int m, int base) {
    if (m <= 2 * base && base == 128) return band_points(small, v, z, lo, n, stride, m);
    if (m <= 2 * base) return band_start(small, v, z, lo, n, stride, m);
    BandRow a, b;
    if (!band_tree(p, small, &a, z, lo, (n + 1) / 2, 2 * stride, m / 2, base)) return 0;
    int ok = band_tree(p, small, &b, z + stride, lo ? lo + stride : NULL, n / 2, 2 * stride, m / 2,
                       base);
    if (ok) {
        ok = band_join(p, v, &a, &b, m / 2);
        free(b.memory);
    }
    free(a.memory);
    return ok;
}

/* At most one final multiplication. The children's combined shift
 * or the last single row's shift is an exact coefficient permutation. */
static int band_finish(const ArcPlan *p, ArcNode *v, const BandRow *a, const BandRow *b, int n) {
    int m = p->length;
    if (!arc_node(v, n, m, 0)) return 0;
    int offset = b ? m / 2 : 3 * m / 4;
    for (int j = 0; j < m; j += ARC_LANES) {
        ArcVec u = arc_get(a->x, j);
        ArcV e = arc_load(a->r + j);
        if (b) {
            ArcVec y = arc_get(b->x, j);
            e = band_bound(u, y, e, arc_load(b->r + j));
            u = band_centers(u, y);
        }
        u.i = arc_neg(u.i);
        arc_put(p->x, j, u);
        arc_store(v->error + j, e);
        if (!arc_in_range(e)) return 0;
    }
    double peak = arc_transform_peak(p->x, m);
    if (!(peak <= ARC_LIMIT)) return 0;
    v->uniform = v->residual = 0x1p-86 * (1 + peak);
    arc_dif(p, p->x, m);
    double f = 1. / m;
    for (int j = 0; j < n; ++j) {
        Coeff c = arc_at(p->x, p->reverse[(j + offset) & (m - 1)]);
        v->c[j] = (Coeff){two_sum(c.re.h * f, c.re.l * f), two_sum(-c.im.h * f, -c.im.l * f)};
    }
    v->c[n] = (Coeff){{1., 0.}, {0., 0.}};
    if (m == n) v->c[0] = arc_minus(v->c[0], v->c[n]);
    return arc_measure(v);
}

#include "mirror_check.h"

/* The gate is deliberately independent of the number and distribution
 * of occupied phase bins. A bad permutation can only prevent a proof. */
static int band_check(int n, const cpx *a, const cpx *z, const cpx *lo, double tol, PolyRootsBounds *out,
                      int base) {
    if (n < 256 || n > ARC_TREE_MAX || base < 128 || base > 16384 || (base & (base - 1))) return 0;
    int m = 256;
    while (m < n) m *= 2;
    ArcPlan p = {0}, small = {0};
    if (!arc_plan(&p, m, 1, 0)) return 0;
    int status = 0;
    if (arc_plan(&small, m <= 2 * base ? m : 2 * base, 1, 1)) {
        if (base == 128) band_prepare_direct(&small, 256);
        BandRow left, right;
        ArcNode product = {0};
        /* The stencil covers slightly more than half the spectrum.
         * For degrees just above m/2 a single row at the top suffices. */
        int slim = (base >= 512 && m >= 4 * base && n - m / 2 <= m / 512);
        Mirror r = {0};
        mirror_build(&r, z, lo, n, m / (slim ? 2 * base : base));
        if (slim) {
            if (band_mirror_tree(&p, &small, &left, z, lo, n, 1, m, base, 0, &r)) {
                if (band_finish(&p, &product, &left, NULL, n))
                    status = arc_compare(&product, a, z, lo, tol, out);
                free(left.memory);
            }
        } else if (band_mirror_tree(&p, &small, &left, z, lo, (n + 1) / 2, 2, m, base, 0, &r)) {
            if (band_mirror_tree(&p, &small, &right, z + 1, lo ? lo + 1 : NULL, n / 2, 2, m, base,
                                 1, &r)) {
                if (band_finish(&p, &product, &left, &right, n))
                    status = arc_compare(&product, a, z, lo, tol, out);
                free(right.memory);
            }
            free(left.memory);
        }
        mirror_close(&r, 1);
        free(product.c);
        free(small.data);
        free(small.reverse);
    }
    free(p.data);
    free(p.reverse);
    if (status != ARC_UNDECIDED) out->first_bits = out->last_bits = base == 128 ? -11 : -10;
    return status;
}

#endif
