#ifndef POLYROOTS_SELECT_LATTICE_H
#define POLYROOTS_SELECT_LATTICE_H

/* Fixed lattice for the high parts, compensated low parts. This is
 * an optional certificate on the same input as the standard arc tree.
 * Both decline if their enclosures are too wide. */
#ifdef POLYROOTS_HAVE_ARC
#include "select_lattice_fft.h"
#include "select_lattice_leaf.h"

enum {
    LAT_LEAF = POLYROOTS_ARC_LEAF,
    LAT_BLOCK = 128,      /* samples in a local peak reduction */
    LAT_LOCAL_MIN = 1024, /* shortest row with local peaks */
    LAT_TREE_MIN = 8192,  /* smallest plan using those rows */
    LAT_ADAPT_MIN = 8192  /* first inverse with a trial grid */
};

/* Bound on the coefficient 2-norm error of an inverse transform
 * including division by m. For the unscaled forward transform
 * multiply this by sqrt(m) to obtain an RMS error. */
static inline double lat_norm(int m, double S) {
    int levels = 0;
    while (m > 1) {
        m /= 2;
        ++levels;
    }
    return (levels < 8 ? 0x1p-96 : levels < 13 ? 0x1p-97 : 0x1p-98) * S * levels;
}

/* For nonterminal nodes, uniform bounds the RMS discrepancy of
 * any cached multiplication grid from the stored polynomial. */

static double lat_forward(const ArcPlan *p, const ArcNode *a, ArcArray x, int m) {
    double S = 1.125 * a->sum;
    if (a->even.rh && 2 * a->len == m && a->folded.rh) {
        int h = m / 2, step = p->length / h;

        for (int k = 0; k < h; k += ARC_LANES) arc_put(p->z, k, arc_get(a->folded, k));
        for (int k = 0; k + h <= a->n; ++k) {
            int j = p->reverse[k * step];
            arc_set(p->z, j, arc_minus(arc_at(p->z, j), a->c[k + h]));
        }

        lat_dit(p, p->z, h, lat_bias(S), 1);
        arc_interleave(x.rh, a->even.rh, p->z.rh, h);
        arc_interleave(x.rl, a->even.rl, p->z.rl, h);
        arc_interleave(x.ih, a->even.ih, p->z.ih, h);
        arc_interleave(x.il, a->even.il, p->z.il, h);
        double odd = lat_norm(h, S) * sqrt((double)h) + 0x1p-100 * S + ARC_DUST;
        return fmax(odd, a->uniform);
    }
    int step = p->length / m;
    for (int k = 0; k <= a->n; ++k) arc_set(x, p->reverse[k * step], arc_coeff(p, a, k));
    for (int k = a->n + 1; k < m; ++k) arc_set(x, p->reverse[k * step], (Coeff){{0, 0}, {0, 0}});
    lat_dit(p, x, m, lat_bias(S), 0);
    return lat_norm(m, S) * sqrt((double)m) + ARC_DUST;
}

static double lat_inverse(const ArcPlan *p, ArcNode *c, ArcArray a, ArcArray b, const ArcNode *left,
                          const ArcNode *right, double S, double trial) {
    int m = c->len, step = p->length / m;
    double K = lat_bias(trial);
    ArcV bias = arc_broadcast(K);
    for (int i = 0; i < m; i += ARC_LANES) {
        ArcVec z = arc_times(arc_get(a, i), arc_get(b, i));
        if (c->even.rh) arc_put(c->even, i, z);
        z.i = arc_neg(z.i);
        arc_put(a, i, lat_enter(z, bias));
    }
    double scale = 1.0 / m;
    lat_dif(p, a, m, K);
    /* An exact intermediate of the inverse is a phased average
     * of final samples. A crude high-only estimate, valid even
     * on an overly fine trial grid, certifies the peak condition.
     * On a miss use the product saved before digit splitting. */
    if (trial < S) {
        if (arc_transform_peak(a, m) <= 0.875 * trial) S = trial;
        else {
            K = lat_bias(S);
            bias = arc_broadcast(K);
            for (int i = 0; i < m; i += ARC_LANES) {
                ArcVec z = arc_get(c->even, i);
                z.i = arc_neg(z.i);
                arc_put(a, i, lat_enter(z, bias));
            }
            lat_dif(p, a, m, K);
        }
    }
    if (c->even.rh) {
        c->folded = arc_array((double *)c->c, m);
        ArcV w = arc_broadcast(scale);
        for (int j = 0; j < m; j += ARC_LANES) {
            ArcVec v = arc_get(a, j);
            arc_put(c->folded, j,
                    (ArcVec){arc_sum(v.r.h * w, v.r.l * w), arc_sum(-v.i.h * w, -v.i.l * w)});
        }
    } else {
#if defined(POLYROOTS_PRODUCT)
        if (!vi_split(m) || !vi_coefficients(p, c, a, m, scale)) {
            for (int j = 0; j < c->n && j < m; ++j) {
                Coeff v = arc_at(a, p->reverse[j * step]);
                c->c[j] = (Coeff){two_sum(v.re.h * scale, v.re.l * scale),
                                  two_sum(-v.im.h * scale, -v.im.l * scale)};
            }
#else
        for (int j = 0; j < c->n && j < m; ++j) {
            Coeff v = arc_at(a, p->reverse[j * step]);
            c->c[j] = (Coeff){two_sum(v.re.h * scale, v.re.l * scale),
                              two_sum(-v.im.h * scale, -v.im.l * scale)};
#endif
        }
    }
    if (c->folded.rh && c->n < m) {
        double tail = 0.;
        for (int j = c->n; j < m; ++j) {
            int k = p->reverse[j * step];
            Coeff v = arc_at(c->folded, k);
            double r = j == c->n ? 1. : 0.;
            double e = fabs(v.re.h - r) + fabs(v.re.l) + fabs(v.im.h) + fabs(v.im.l);
            tail += e * e;
            arc_set(c->folded, k, (Coeff){{r, 0.}, {0., 0.}});
        }
        c->discarded = sqrt(tail);
    }
    /* The product modulo X^m-1 has the high terms added at the
     * bottom. The very last term is the exact monic coefficient. */
    for (int k = m; k <= c->n; ++k) {
        int j = c->n - k;
        Coeff t = {{0, 0}, {0, 0}};
        if (!j) {
            t.re.h = 1;
        } else {
            for (int i = 0; i <= j; ++i)
                accumulate(&t, arc_coeff(p, left, left->n - i),
                           arc_coeff(p, right, right->n - (j - i)));
            t.re = two_sum(t.re.h, t.re.l);
            t.im = two_sum(t.im.h, t.im.l);
        }
        c->c[k] = t;
        if (c->folded.rh) {
            int j = p->reverse[(k - m) * step];
            arc_set(c->folded, j, arc_minus(arc_at(c->folded, j), t));
        } else {
            c->c[k - m] = arc_minus(c->c[k - m], t);
        }
    }
    if (!c->folded.rh || c->n >= m) c->c[c->n] = (Coeff){{1, 0}, {0, 0}};
    return S;
}

/* Split the interpolation kernel into the current block with
 * both neighbors, and the rest of the circle. The far contribution
 * uses the coefficient 2-norm divided by twice the block width. */
static inline double lat_peaks(ArcArray a, int m, int width, double *out) {
    double high = 0.;
    for (int k = 0; k < m; k += width) {
        ArcArray block = {a.rh + k, a.rl + k, a.ih + k, a.il + k};
        double u = ARC_PAD * arc_transform_peak(block, width) + ARC_DUST;
        if (out) out[k / width] = u;
        if (u > high) high = u;
    }
    return high;
}
static double lat_near(const double *p, int i, int count, double far, double peak) {
    double x = fmax(p[i], fmax(p[(i + 1) & (count - 1)], p[(i - 1) & (count - 1)]));
    return fmin(peak, sqrt(x * x + far * far));
}
static int lat_spread(double *target, int m, int w, const double *xp, const double *yp, double ax,
                      double by, double ea, double eb, double an, double bn) {
    int count = m / w;
    double dim = sqrt((double)m);
    double fa = dim * (an + ea) / (2. * w), fb = dim * (bn + eb) / (2. * w);
    for (int i = 0; i < count; ++i) {
        double x = lat_near(xp, i, count, fa, ax), y = lat_near(yp, i, count, fb, by);
        ArcV add = arc_broadcast(dim * (x * eb + y * ea) + ARC_DUST);
        for (int k = w * i; k < w * (i + 1); k += ARC_LANES) {
            ArcV v = arc_broadcast(ARC_PAD) * (arc_load(target + k) + add);
            if (!arc_in_range(v)) return 0;
            arc_store(target + k, v);
        }
    }
    return 1;
}

/* At a join charge the forward transforms in RMS, measure the
 * sample peaks, and use Cauchy-Schwarz to set the inverse scale.
 * Local errors affect the child arc envelopes only once. */
static int lat_join(const ArcPlan *p, ArcNode *c, const ArcNode *a, const ArcNode *b, int last) {
    int n = a->n + b->n, m = arc_length(n);
    int cache = p->odd.rh && m < p->length && m >= 32 && !last;
    int width = cache && n < m ? m : n + 1;
    if (!arc_node(c, n, m, cache ? m + width - n - 1 : 0)) return 0;
    if (cache) c->even = arc_array((double *)(c->c + width), m);
    ArcArray x = p->x, y = p->y;
    double ea = lat_forward(p, a, x, m), eb = lat_forward(p, b, y, m);
    double dim = sqrt((double)m);
    int spread = !last && m >= LAT_LOCAL_MIN && p->length >= LAT_TREE_MIN;
    int block = spread ? LAT_BLOCK : m;
    /* Interpolation uses p->z.rh[0..m+31] and p->z.ih[0..m+31].
     * The two short rows fit in the gap before the latter. */
    double *xp = spread ? p->z.rl + 2 * ARC_RADIUS : NULL;
    double *yp = spread ? xp + m / block : NULL;
    double ax = lat_peaks(x, m, block, xp);
    double by = lat_peaks(y, m, block, yp);
    double product = dim * ea * eb + 0x1p-98 * ax * by;
    if (!spread) product += ea * by + eb * ax;
    double S = 1.125 * m * (a->norm + ea) * (b->norm + eb);
    /* In a reused cyclic grid the high corrections cancel
     * algebraically. Only the rounded subtraction remains. */
    double unwrap = n < m ? 0. : 0x1p-99 * dim * a->norm * b->norm;
    double wrap = n > m ? unwrap + 16. * local_factor(2 * (n - m + 1)) * a->norm * b->norm : unwrap;
    double inverse = lat_norm(m, S) + wrap + ARC_DUST;
    double local = ARC_PAD * (product + inverse);
    double curvature = 5. / ((double)m * m);
    double allowance = dim * fmax(ea / a->sum, eb / b->sum);
    int tight = p->length >= LAT_TREE_MIN && m >= LAT_LOCAL_MIN && !(last && m >= n);
    /* The fixed interpolation routine scales the endpoint allowance
     * by its derivative remainder. The remainder is above 2^-43.
     * Supply headroom for the norm of the entire stencil. */
    if (tight) allowance *= 0x1p48;
    double da = curvature * a->second + allowance * a->sum + ARC_DUST;
    double db = curvature * b->second + allowance * b->sum + ARC_DUST;
    if (last) {
        c->residual = local;
        c->uniform = ARC_PAD * (ea * b->norm + eb * (a->norm + ea) + 0x1p-98 * ax * by + inverse);
        local = 0.;
    } else
        local *= sqrt((double)n);
    int ok = last && m >= n ? arc_final(c, a, b, x, y, NULL, NULL, allowance)
             : tight        ? arc_interpolate(p, c, a, b, x, y, da, db, local, NULL, NULL)
                            : arc_transport(c, a, b, x, y, NULL, NULL, da, db, local);
    if (ok && spread) ok = lat_spread(c->error, m, block, xp, yp, ax, by, ea, eb, a->norm, b->norm);
    if (!ok) {
        free(c->c);
        return 0;
    }
    double trial = cache && m >= LAT_ADAPT_MIN
                       ? fmax(0x1p-14 * S, fmin(S, 1.625 * m * sqrt(a->norm * b->norm)))
                       : S;
    double actual = lat_inverse(p, c, x, y, a, b, S, trial);
    if (c->folded.rh ? arc_measure_folded(p, c) : arc_measure(c)) {
        if (cache) {
            c->uniform = ARC_PAD * (lat_norm(m, actual) + unwrap + c->discarded + ARC_DUST);
            if (!(c->uniform <= 0x1p-51 * c->norm)) c->even.rh = NULL;
        }
        return 1;
    }
    free(c->c);
    return 0;
}

#if ARC_LANES > 1

static int lat_batch_join(const ArcPlan *p, ArcNode *c, const LeafBatch *batch, int n, int lane,
                          int step, int last) {
    if (step == ARC_LANES) {
        return batch_join(p, c, batch, n, lane, step, last);
    }
    ArcNode a, b;
    if (!lat_batch_join(p, &a, batch, (n + 1) / 2, lane, 2 * step, 0)) return 0;
    int ok = lat_batch_join(p, &b, batch, n / 2, lane + step, 2 * step, 0);
    if (ok) {
        ok = lat_join(p, c, &a, &b, last);
        free(b.c);
    }
    free(a.c);
    return ok;
}

static int lat_batch(const ArcPlan *p, ArcNode *c, const cpx *z, const cpx *lo, int n, int stride,
                     int last) {
    int d = (n + ARC_LANES - 1) / ARC_LANES;
    /* A branch keeps at most d+ceil(d/2)+... <= 2d+log2(d)+1
     * scratch rows in addition to the output vector. */
    int length = ARC_LANES * (3 * d + 16);
    double *data = malloc((size_t)4 * length * sizeof(*data));
    if (!data) return 0;
    LeafBatch batch = {.v = arc_array(data, length), .length = d};
    ArcV mass, err;
    int ok = lat_batch_product(z, lo, n, stride, 0, ARC_LANES, d, batch.v, 0, d * ARC_LANES, &mass,
                               &err);
    if (ok) {
        arc_store(batch.error, err);
        ok = lat_batch_join(p, c, &batch, n, 0, 1, last);
    }
    free(data);
    return ok;
}
#endif

static int lat_tree(const ArcPlan *p, ArcNode *c, const cpx *z, const cpx *lo, int n, int stride,
                    int last) {
#if ARC_LANES > 1
    if (n > LAT_LEAF && n <= ARC_LANES * LAT_LEAF) return lat_batch(p, c, z, lo, n, stride, last);
#endif
    if (n <= LAT_LEAF) return arc_tree(p, c, z, lo, n, stride, last);
    ArcNode a, b;
    if (!lat_tree(p, &a, z, lo, (n + 1) / 2, 2 * stride, 0)) return 0;
    int ok = lat_tree(p, &b, z + stride, lo ? lo + stride : NULL, n / 2, 2 * stride, 0);
    if (ok) {
        ok = lat_join(p, c, &a, &b, last);
        free(b.c);
    }
    free(a.c);
    return ok;
}

/* Only finite, ordinary-scale coefficients and point lists. The
 * caller has already checked the rounding mode and subnormals. */
static int lat_check(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *out) {
    if (n <= LAT_LEAF || n > ARC_MAX || !(tol > 0. && tol < 1.)) return 0;
    if (!(arc_peak(a[0]) >= 0x1p-96 && arc_peak(a[n]) >= 0x1p-96)) return 0;
    for (int j = 0; j <= n; ++j) {
        if (!in_range(a[j].re) || !in_range(a[j].im)) return 0;
        if (j < n && (!in_range(z[j].re) || !in_range(z[j].im) || !arc_peak(z[j]))) return 0;
    }
    Point *v = malloc(2 * (size_t)n * sizeof(*v));
    cpx *sorted = malloc((size_t)n * sizeof(*sorted));
    if (!v || !sorted) {
        free(v);
        free(sorted);
        return 0;
    }
    for (int j = 0; j < n; ++j) v[j] = (Point){z[j], cheap_phase(z[j])};
    Point *u = phase_order(v, n);
    for (int j = 0; j < n; ++j) sorted[j] = u[j].z;
    free(v);
    ArcPlan p = {0};
    ArcNode q;
    int decision = 0;
    if (arc_plan(&p, arc_length(n), 1, 1)) {
#if defined(POLYROOTS_PRODUCT)
        if (vi_tree(&p, &q, sorted, NULL, n, 1, 1, NULL)) {
#else
        if (lat_tree(&p, &q, sorted, NULL, n, 1, 1)) {
#endif
            decision = arc_compare(&q, a, sorted, NULL, tol, out);
            if (decision) out->first_bits = out->last_bits = -23;
            free(q.c);
        }
        free(p.reverse);
        free(p.data);
    }
    free(sorted);
    return decision;
}
#endif
#endif
