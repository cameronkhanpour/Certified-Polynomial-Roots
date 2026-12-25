#ifndef POLYROOTS_ARC_CHECK_H
#define POLYROOTS_ARC_CHECK_H

/* A posteriori whole-list certificate.
 * Checked remains the fallback when this enclosure is too wide. */
#if defined(POLYROOTS_HAVE_SHORT) && !defined(POLYROOTS_NO_ARC_CHECK)
#define POLYROOTS_HAVE_ARC 1
#include "arc_fft.h"

#if ARC_LANES == 8
#define POLYROOTS_ARC_LEAF 96
#else
#define POLYROOTS_ARC_LEAF 128
#endif
#define ARC_PAD (1.0 + 0x1p-26)
#define ARC_DUST 0x1p-400
#define ARC_LIMIT 0x1p120
/* Sampling, powers and wide products have their own smaller domains.
 * The ordinary Fourier tree supports two additional transform layers. */
#define ARC_MAX (1 << 20)
#define ARC_TREE_MAX (1 << 22)
#define ARC_WRAP 16

/* Only ARC_ACCEPT authorizes a list. A definite miss can skip the
 * slower backends for this list, but the solver may still refine it. */
enum { ARC_UNDECIDED = 0, ARC_ACCEPT = 1, ARC_REJECT = 2 };

typedef struct {
    Coeff *c;
    double *error;            /* per closed arc, or per point at the root */
    int n, len;               /* degree and nominal sampling length */
    int intervals;            /* number of error enclosures */
    double sum, norm, second; /* coefficient norms and curvature */
    ArcArray folded;          /* first len coefficients in bit-reversed order */
    ArcArray even;            /* previous pointwise product, if reusable */
    double uniform;           /* extra allowance for any one coefficient */
    double residual;          /* final coefficient 2-norm allowance only */
    double discarded;         /* norm of unused inverse coefficients */
} ArcNode;

/* Each saved high residual is rounded fewer times than the one
 * before it. Count their paths in the correction stream separately.
 */
static inline double arc_leaf_factor(int k) {
    return 0x1p-106 * (k + 6) * (k + 6);
}

#include "arc_leaf.h"
#include "arc_bounds.h"

static int arc_length(int n) {
    /* Repeated lists can become very short after stripping origins. */
    int m = 8;
    while (m < n) m *= 2;
    /* With only a few terms beyond a power of two, remove cyclic
     * aliases explicitly instead of doubling all three FFTs. */
    if (m >= 256 && n - m / 2 <= ARC_WRAP) m /= 2;
    return m;
}

static int arc_node(ArcNode *p, int n, int len, int extra) {
    p->n = n;
    p->len = p->intervals = len;
    p->folded = p->even = (ArcArray){0};
    p->discarded = p->uniform = p->residual = 0.;
    p->c = malloc((size_t)(n + 1 + extra) * sizeof(*p->c) + (size_t)len * sizeof(double));
    if (!p->c) return 0;
    p->error = (double *)(p->c + n + 1 + extra);
    return 1;
}

static int arc_measure(ArcNode *p) {
    double sum = 0, squares = 0, second = 0;
    for (int k = 0; k <= p->n; ++k) {
        Coeff z = p->c[k];
        double v =
            sqrt(z.re.h * z.re.h + z.im.h * z.im.h) + (fabs(z.re.l) + fabs(z.im.l)) + 0x1p-480;
        double d = k - 0.5 * p->n;
        sum += v;
        squares += v * v;
        second += d * d * v;
    }
    p->sum = sum * ARC_PAD;
    p->norm = (sqrt(squares) + ARC_DUST) * ARC_PAD;
    p->second = second * ARC_PAD;
    return p->sum <= ARC_LIMIT;
}

#include "arc_dif.h"

/* The old multiplication grid gives the even samples of a doubled
 * transform. Fold modulo X^h+1 and use a half-step FFT for the rest. */
static int arc_forward(const ArcPlan *p, const ArcNode *a, ArcArray x, int m) {
    if (a->even.rh && 2 * a->len == m * p->rate) {
        int h = m / 2, step = p->length / h;
        if (a->folded.rh) {
            for (int k = 0; k < h; k += ARC_LANES) arc_put(p->z, k, arc_get(a->folded, k));
            for (int k = 0; k + h <= a->n; ++k) {
                int j = p->reverse[k * step];
                arc_set(p->z, j, arc_minus(arc_at(p->z, j), a->c[k + h]));
            }
        } else {
            for (int k = 0; k < h; ++k) {
                Coeff v = k <= a->n ? a->c[k] : (Coeff){{0, 0}, {0, 0}};
                if (k + h <= a->n) v = arc_minus(v, a->c[k + h]);
                arc_set(p->z, p->reverse[k * step], v);
            }
        }
        arc_odd_fft(p, p->z, h);
        arc_interleave(x.rh, a->even.rh, p->z.rh, h);
        arc_interleave(x.rl, a->even.rl, p->z.rl, h);
        arc_interleave(x.ih, a->even.ih, p->z.ih, h);
        arc_interleave(x.il, a->even.il, p->z.il, h);
        return 1;
    }
    int step = p->length / m;
    for (int k = 0; k <= a->n; ++k) arc_set(x, p->reverse[k * step], arc_coeff(p, a, k));
    for (int k = a->n + 1; k < m; ++k) arc_set(x, p->reverse[k * step], (Coeff){{0, 0}, {0, 0}});
    arc_fft(p, x, m);
    return 0;
}

#if defined(POLYROOTS_PRODUCT)
static int vi_coefficients(const ArcPlan *, ArcNode *, ArcArray, int, double);

#endif
static void arc_inverse(const ArcPlan *p, ArcNode *c, ArcArray a, ArcArray b, const ArcNode *left,
                        const ArcNode *right) {
    int m = c->len / p->rate, step = p->length / m;
    for (int i = 0; i < m; i += ARC_LANES) {
        ArcVec z = arc_times(arc_get(a, i), arc_get(b, i));
        if (c->even.rh) arc_put(c->even, i, z);
        z.i = arc_neg(z.i);
        arc_put(a, i, z);
    }
    double scale = 1.0 / m;
    if (c->even.rh && p->rate == 1) {
        c->folded = arc_array((double *)c->c, m);
        arc_dif(p, a, m);
        ArcV w = arc_broadcast(scale);
        for (int j = 0; j < m; j += ARC_LANES) {
            ArcVec v = arc_get(a, j);
            arc_put(c->folded, j,
                    (ArcVec){arc_sum(v.r.h * w, v.r.l * w), arc_sum(-v.i.h * w, -v.i.l * w)});
        }
    } else if (m >= 256 && p->rate == 1) {
        arc_dif(p, a, m);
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
    } else {
        for (int j = 0; j < m; ++j) arc_set(p->z, p->reverse[j * step], arc_at(a, j));
        arc_fft(p, p->z, m);
        for (int j = 0; j < c->n && j < m; ++j) {
            Coeff v = arc_at(p->z, j);
            c->c[j] = (Coeff){two_sum(v.re.h * scale, v.re.l * scale),
                              two_sum(-v.im.h * scale, -v.im.l * scale)};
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
    } else if (c->even.rh && c->n < m) {
        /* Account for replacing the leading coefficient by one and
         * trimming any higher terms before reusing this transform. */
        double tail = 0.;
        for (int j = c->n; j < m; ++j) {
            Coeff v = arc_at(p->z, j);
            double e =
                fabs(v.re.h - (j == c->n ? m : 0)) + fabs(v.re.l) + fabs(v.im.h) + fabs(v.im.l);
            tail += e * e;
        }
        c->discarded = scale * sqrt(tail);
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
}

static inline double arc_abs(ArcArray a, int j) {
    return sqrt(a.rh[j] * a.rh[j] + a.ih[j] * a.ih[j]) + fabs(a.rl[j]) + fabs(a.il[j]);
}

/* A conservative uniform coefficient 2-norm error for this FFT join
 * alone. The two child errors are handled separately on each arc. */
static double arc_local(const ArcNode *a, const ArcNode *b, int m, ArcArray x, ArcArray y,
                        int reused) {
    int levels = 0;
    int extra = a->n + b->n - m;
    double wrap = extra > 0 ? 2 * local_factor(2 * (extra + 1)) + 64 * 0x1p-106 : 0.;
    /* Bound both the exact and the rounded transform max norms.
     * Measured peaks can be much smaller than coefficient 1-norms. */
    double ax = arc_transform_peak(x, m), by = arc_transform_peak(y, m);
    double point = reused ? sqrt((double)m) : 1.;
    while (m > 1) {
        ++levels;
        m /= 2;
    }
    /* Stage j uses twiddles from at most max(0,j-2) multiplications.
     * Sum their individual error budgets before bounding the product. */
    double delta = 0x1p-106 * (88 * levels + 40 * (levels - 1) * (levels - 2));
    /* From length 256, the inverse and half-step transforms may
     * defer renormalization. */
    if (levels >= 8) delta *= 3;
    if (reused) delta = 2 * delta + 512 * 0x1p-106;
    ax = fmin((1 + 0x1p-50) * a->sum, ARC_PAD * (ax + point * delta * a->sum) + ARC_DUST);
    by = fmin((1 + 0x1p-50) * b->sum, ARC_PAD * (by + point * delta * b->sum) + ARC_DUST);
    return (2 * delta + 256 * 0x1p-106) * (ax * b->norm + by * a->norm) +
           wrap * (a->sum * b->norm + b->sum * a->norm) + ARC_DUST;
}

/* A finer grid improves propagation on very long transforms. Only
 * magnitudes are needed here. Use ordinary arithmetic with its own
 * absolute allowance. Both actual products still use the DD FFT. */
static void arc_sample_fft(const ArcPlan *p, double *x, double *y, int n) {
    for (int h = 1; h < n; h *= 2) {
        for (int j = 0; j < n; j += 2 * h) {
            for (int k = 0; k < h; ++k) {
                int u = j + k, v = u + h;
                double c = p->w.rh[h + k], s = p->w.ih[h + k];
                double tr = c * x[v] - s * y[v], ti = s * x[v] + c * y[v];
                x[v] = x[u] - tr;
                y[v] = y[u] - ti;
                x[u] += tr;
                y[u] += ti;
            }
        }
    }
}

/* Reuse the multiplication grid. Only the missing cosets of the
 * oversampled grid need a transform. The inverse scratch is free here. */
static void arc_samples(const ArcPlan *p, const ArcNode *a, ArcArray values, int m, int rate,
                        double *out) {
    int step = p->length / m, half = rate * m / 2;
    double *x = p->z.rh, *y = p->z.ih;
    for (int j = 0; j < m; ++j) out[rate * j] = arc_abs(values, j);
    for (int s = 1; s < rate; ++s) {
        for (int k = 0; k <= a->n; ++k) {
            int i = p->reverse[k * step], idx = half + s * k;
            /* s*k < half since rate <= 8 and a->n <= 9m/16. */
            Coeff coeff = arc_coeff(p, a, k);
            double u = coeff.re.h, v = coeff.im.h;
            double wr = p->w.rh[idx], wi = p->w.ih[idx];
            x[i] = wr * u - wi * v;
            y[i] = wi * u + wr * v;
        }
        for (int k = a->n + 1; k < m; ++k) {
            int i = p->reverse[k * step];
            x[i] = y[i] = 0;
        }
        arc_sample_fft(p, x, y, m);
        for (int j = 0; j < m; ++j) out[rate * j + s] = sqrt(x[j] * x[j] + y[j] * y[j]);
    }
}

/* At the root the monic error has degree < n. On any grid of at
 * least n points its RMS is EXACTLY its coefficient 2-norm, and the
 * mean modulus bounds every coefficient. No interpolation needed.
 * Add the last convolution error in coefficient space. */
static int arc_final(ArcNode *c, const ArcNode *a, const ArcNode *b, ArcArray x, ArcArray y,
                     const double *left, const double *right, double allowance) {
    int grid = c->intervals, ra = grid / a->intervals, rb = grid / b->intervals;
    ArcV da = arc_broadcast(allowance * a->sum + ARC_DUST);
    ArcV db = arc_broadcast(allowance * b->sum + ARC_DUST);
    for (int j = 0; j < grid; j += ARC_LANES) {
        ArcV sa = arc_moduli(x, left, j) + da, sb = arc_moduli(y, right, j) + db;
        ArcV ea = arc_children(a->error, j, ra), eb = arc_children(b->error, j, rb);
        ArcV e = arc_broadcast(ARC_PAD) * ((sa + ea) * eb + sb * ea);
        if (!arc_in_range(e)) return 0;
        arc_store(c->error + j, e);
    }
    return 1;
}

static int arc_join(const ArcPlan *p, ArcNode *c, const ArcNode *a, const ArcNode *b, int last) {
    int n = a->n + b->n, m = arc_length(n), nominal = m * p->rate;
    /* Keep the same product and reuse grids. An extra ordinary FFT
     * supplies the midpoints only for the positive error arithmetic.
     * The next larger grid always contains this finer partition. */
#if defined(POLYROOTS_TIGHT)
    int dense = p->rate == 1 && p->length >= (1 << 17) &&
                m <= p->length / 128 && m >= 128;
#else
    int dense = p->rate == 1 && p->length >= (1 << 21) && m < p->length && m >= 512;
#endif
    int grid = dense ? 2 * m : nominal;
    int cache = p->odd.rh && nominal < p->length && m >= 256;
    int width = cache && nominal == m && n < m ? m : n + 1;
    if (!arc_node(c, n, grid, cache ? m + width - n - 1 : 0)) return 0;
    c->len = nominal;
    if (cache) c->even = arc_array((double *)(c->c + width), m);
    ArcArray x = p->x, y = a == b ? p->x : p->y;
    int reused = arc_forward(p, a, x, m);
    if (a != b) reused |= arc_forward(p, b, y, m);
    /* Temporary storage in the output error row and the sampling buffer. */
    double *left = NULL, *right = NULL;
    if (grid > m) {
        left = c->error;
        right = a == b ? left : p->samples;
        arc_samples(p, a, x, m, grid / m, left);
        if (a != b) arc_samples(p, b, y, m, grid / m, right);
    }
    /* Linear interpolation of exp(-i*d*t/2) f(exp(i*t)). */
    double curvature = 5. / ((double)grid * grid);
    double allowance = grid > m ? 0x1p-38 : 0x1p-78;
    double da = curvature * a->second + allowance * a->sum + ARC_DUST;
    double db = curvature * b->second + allowance * b->sum + ARC_DUST;
    double local = arc_local(a, b, m, x, y, reused);
    if (last) {
        c->residual = c->uniform = local;
        local = 0.;
    } else
        local *= sqrt((double)n);
    int tight = dense || (grid == m && m >= 1024 && p->length >= 16384);
    int ok = last && grid >= n ? arc_final(c, a, b, x, y, left, right, allowance)
             : tight           ? arc_interpolate(p, c, a, b, x, y, da, db, local, left, right)
                               : arc_transport(c, a, b, x, y, left, right, da, db, local);
    if (!ok) {
        free(c->c);
        return 0;
    }
    arc_inverse(p, c, x, y, a, b);
    if (c->folded.rh ? arc_measure_folded(p, c) : arc_measure(c)) {
        if (!(c->discarded <= 0x1p-99 * c->norm)) c->even.rh = NULL;
        return 1;
    }
    free(c->c);
    return 0;
}

#include "arc_batch.h"

static int arc_tree(const ArcPlan *p, ArcNode *c, const cpx *z, const cpx *lo, int n, int stride,
                    int last) {
#if ARC_LANES > 1
    if ((!lo || (p->rate == 1 && p->length >= 1024)) && n > POLYROOTS_ARC_LEAF &&
        n <= ARC_LANES * POLYROOTS_ARC_LEAF)
        return arc_batch(p, c, z, lo, n, stride, last);
#endif
    if (n <= (lo ? 16 : POLYROOTS_ARC_LEAF)) {
        if (!arc_node(c, n, 1, 2 * n + 32)) return 0;
        if (arc_leaf(z, lo, n, stride, c->c, &c->sum, c->error) && c->error[0] <= ARC_LIMIT &&
            arc_measure(c))
            return 1;
        free(c->c);
        return 0;
    }
    ArcNode a, b;
    if (!arc_tree(p, &a, z, lo, (n + 1) / 2, 2 * stride, 0)) return 0;
    int ok = arc_tree(p, &b, z + stride, lo ? lo + stride : NULL, n / 2, 2 * stride, 0);
    if (ok) {
        ok = arc_join(p, c, &a, &b, last);
        free(b.c);
    }
    free(a.c);
    return ok;
}

static inline double arc_peak(cpx a) {
    return fmax(fabs(a.re), fabs(a.im));
}

/* For an unusually small endpoint a uniform absolute error may be
 * sufficient everywhere except the first or last few coefficients.
 * Recompute exactly those prefixes in the truncated polynomial ring,
 * with a separate error for each coefficient. */
#define ARC_EDGE 32
typedef struct {
    Coeff z;
    double mag, err;
} ArcEdge;

/* First len coefficients of a product with a distinct absolute
 * enclosure per coefficient, shared by the endpoint and scaled checks. */
static int arc_direct(ArcEdge *v, const ArcEdge *a, const ArcEdge *b, int l, int r, int len,
                      double limit, double dust) {
    int n = l + r;
    for (int k = 0; k < len && k <= n; ++k) {
        int first = k > r ? k - r : 0, last = k < l ? k : l;
        double fac = local_factor(2 * (last - first + 1)), e = dust;
        Coeff t = {{0, 0}, {0, 0}};
        for (int i = first; i <= last; ++i) {
            int j = k - i;
            accumulate(&t, a[i].z, b[j].z);
            e += (a[i].mag + a[i].err) * b[j].err + a[i].err * b[j].mag +
                 fac * (a[i].mag * b[j].mag);
        }
        t.re = two_sum(t.re.h, t.re.l);
        t.im = two_sum(t.im.h, t.im.l);
        v[k] = (ArcEdge){t, ARC_PAD * size1(t), ARC_PAD * e};
        if (!(v[k].mag <= limit && v[k].err <= limit)) return 0;
    }
    return 1;
}

static int arc_edge(ArcEdge *v, const cpx *z, const cpx *lo, int n, int step, int len,
                    int reverse) {
    if (n == 1) {
        Coeff term = {{-z->re, 0}, {-z->im, 0}};
        if (lo) {
            term.re = two_sum(term.re.h, -lo->re);
            term.im = two_sum(term.im.h, -lo->im);
        }
        v[reverse] = (ArcEdge){term, ARC_PAD * size1(term), 0};
        v[1 - reverse] = (ArcEdge){{{1, 0}, {0, 0}}, 1, 0};
        return 1;
    }
    int l = (n + 1) / 2, r = n / 2;
    ArcEdge a[ARC_EDGE], b[ARC_EDGE];
    if (!arc_edge(a, z, lo, l, 2 * step, len, reverse) ||
        !arc_edge(b, z + step, lo ? lo + step : NULL, r, 2 * step, len, reverse))
        return 0;
    return arc_direct(v, a, b, l, r, len, ARC_LIMIT, ARC_DUST);
}

enum { ARC_UPPER, ARC_WIDE, ARC_LOWER };

static inline double arc_residual(Coeff h, Coeff c, cpx a, int mode) {
    Coeff v = {{0, 0}, {0, 0}};
    accumulate(&v, h, c);
    Pair x = two_sum(v.re.h, -a.re), y = two_sum(v.im.h, -a.im);
    /* Preserve cancellation against the low limb. On a split output
     * the target may be much smaller than one ulp of a component. */
    Pair s = two_sum(x.h, v.re.l), t = two_sum(y.h, v.im.l);
    if (mode != ARC_WIDE) {
        /* The standard path can square these components safely. The
         * normal floor dominates possible underflow in both squares.
         * ARC_PAD covers rounding the norm and the final additions. */
        double high = sqrt(s.h * s.h + t.h * t.h + 0x1p-960);
        double tail = (fabs(s.l) + fabs(x.l)) + (fabs(t.l) + fabs(y.l));
        if (mode == ARC_LOWER) {
            /* Remove the norm floor, and allow for rounding before
             * using the reverse triangle inequality. */
            double r = (1. - 0x1p-42) * high - (1. + 0x1p-42) * (tail + 0x1p-475);
            return r > 0 ? r : 0;
        }
        return high + tail;
    }
    return (fabs(s.h) + fabs(s.l) + fabs(x.l)) + (fabs(t.h) + fabs(t.l) + fabs(y.l));
}

/* For the bounded-range product only. Avoid any loss of a lower
 * bound from underflow when both components are extremely small. */
static inline double arc_modulus_lower(cpx a) {
    double square = a.re * a.re + a.im * a.im;
    return square >= 0x1p-200 ? sqrt(square) * (1. - 0x1p-46) : arc_peak(a);
}

/* The same direct recurrence can verify a short high-dynamic-range
 * product. Scale all coefficients by one exact binary factor and
 * distribute the corresponding shift over the monic terms. */
#define ARC_WIDE_MAX 2048
#define ARC_WIDE_LIMIT 0x1p960
#define ARC_WIDE_DUST 0x1p-840

static int arc_scaled(cpx z, int e, cpx *out) {
    *out = (cpx){ldexp(z.re, e), ldexp(z.im, e)};
    return arc_peak(*out) <= ARC_WIDE_LIMIT && ldexp(out->re, -e) == z.re &&
           ldexp(out->im, -e) == z.im;
}

/* Reserve some scale at a single huge root before distributing the
 * balance. Otherwise that leaf can overflow even when the final product
 * easily fits, for example with a tiny leading input coefficient. */
static int arc_reserve(cpx z) {
    int exponent;
    frexp(arc_peak(z), &exponent);
    return exponent > 600 ? exponent - 600 : 0;
}

static int arc_wide_tree(ArcEdge *v, ArcEdge *work, const cpx *z, int n, int stride, int shift) {
    if (n == 1) {
        cpx t;
        shift += arc_reserve(*z);
        if (shift > 720 || shift < -720) return 0;
        if (!arc_scaled(*z, -shift, &t)) return 0;
        double lead = ldexp(1., -shift);
        v[0] = (ArcEdge){{{-t.re, 0}, {-t.im, 0}}, ARC_PAD * (fabs(t.re) + fabs(t.im)), 0};
        v[1] = (ArcEdge){{{lead, 0}, {0, 0}}, lead, 0};
        return 1;
    }
    int l = (n + 1) / 2, r = n / 2, first = (int)((int64_t)shift * l / n);
    ArcEdge *a = work, *b = a + l + 1, *temp = b + r + 1;
    if (!arc_wide_tree(a, temp, z, l, 2 * stride, first) ||
        !arc_wide_tree(b, temp, z + stride, r, 2 * stride, shift - first))
        return 0;
    double mx = 0, my = 0;
    for (int i = 0; i <= l; ++i) mx = fmax(mx, a[i].mag + a[i].err);
    for (int i = 0; i <= r; ++i) my = fmax(my, b[i].mag + b[i].err);
    if (mx > 1 && my > 0x1p980 / mx) return 0;
    return arc_direct(v, a, b, l, r, n + 1, ARC_WIDE_LIMIT, ARC_WIDE_DUST);
}

/* Group nearby radii, then interleave the phases inside each group.
 * This ordering is only an efficiency choice. */
static int arc_order(int n, const cpx *z, cpx *sorted) {
    Point *v = malloc((size_t)(2 * n) * sizeof(*v));
    if (!v) return 0;
    for (int i = 0; i < n; ++i) v[i] = (Point){z[i], hypot(z[i].re, z[i].im)};
    by_phase(v, v + n, n);
    /* Fine radial bins can put nearly parallel leaves in every small
     * subtree. Use at most four strata to preserve angular balance. */
    int bins = n > 64 ? 4 : n > 16 ? 2 : 1;
    for (int j = 0; j < bins; ++j) {
        int lo = j * n / bins, hi = (j + 1) * n / bins;
        for (int i = lo; i < hi; ++i) v[i].phase = atan2(v[i].z.im, v[i].z.re);
        by_phase(v + lo, v + n, hi - lo);
    }
    for (int i = 0; i < n; ++i) sorted[i] = v[i].z;
    free(v);
    return 1;
}

#include "wide_product.h"

static int arc_wide(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *out) {
    if (n > ARC_MAX) return ARC_UNDECIDED;
    int decision = wide_product(n, a, z, tol, out);
    if (decision != ARC_UNDECIDED) return decision;
    if (n > ARC_WIDE_MAX) return 0;
    double peak = 0;
    int top, lead, bottom;
    for (int k = 0; k <= n; ++k) peak = fmax(peak, arc_peak(a[k]));
    frexp(peak, &top);
    frexp(arc_peak(a[n]), &lead);
    frexp(arc_peak(a[0]), &bottom);
    int shift = top - lead > 650 ? top - lead - 650 : 0;
    /* A very small constant term benefits from scaling the entire
     * product up, provided the largest component still has headroom. */
    if (bottom - lead < -700 && !shift) {
        shift = bottom - lead + 700;
        if (shift < top - lead - 650) shift = top - lead - 650;
    }
    if (shift > 720) return 0;
    int scale = -lead - shift;
    cpx t;
    if (!arc_scaled(a[n], -lead, &t)) return 0;
    Coeff h = {{t.re, 0}, {t.im, 0}};
    if (!arc_scaled(a[0], scale, &t) || arc_peak(t) < 0x1p-720) return 0;
    ArcEdge *v = malloc((size_t)(3 * n + 48) * sizeof(*v));
    cpx *sorted = malloc((size_t)n * sizeof(*sorted));
    int *ex = malloc((size_t)(n + 1) * sizeof(int));
    int balance = shift;
    for (int k = 0; k < n; ++k) balance -= arc_reserve(z[k]);
    if (!v || !sorted || !ex || !arc_order(n, z, sorted) || !polyroots_hull_floors(n, a, ex) ||
        !arc_wide_tree(v, v + n + 1, sorted, n, 1, balance)) {
        free(v);
        free(sorted);
        free(ex);
        return 0;
    }
    free(sorted);
    peak = ldexp(peak, scale);
    double worst = 0, largest = 0;
    for (int k = 0; k <= n; ++k) {
        if (!arc_scaled(a[k], scale, &t)) {
            free(v);
            free(ex);
            return 0;
        }
        double r = arc_residual(h, v[k].z, t, ARC_WIDE);
        double e = r + size1(h) * (v[k].err + local_factor(2) * v[k].mag) + ARC_WIDE_DUST;
        double lower = fmax(ldexp(1., ex[k] + scale), arc_peak(t));
        largest = fmax(largest, e);
        worst = fmax(worst, e / lower);
    }
    free(v);
    free(ex);
    double nb = ARC_PAD * sqrt(n + 1.) * largest / peak, eb = ARC_PAD * worst;
    /* Do not let a positive upper bound round down to zero on an
     * extreme common scale. Comparisons preserve a NaN as a failure. */
    if (nb < DBL_MIN) nb = DBL_MIN;
    if (eb < DBL_MIN) eb = DBL_MIN;
    if (!(nb <= tol && eb <= tol)) return 0;
    *out = (PolyRootsBounds){nb, eb, -3, -3};
    return 1;
}

#if defined(POLYROOTS_TIGHT)
static int tight_edge(ArcEdge *, const cpx *, const cpx *, int, int, int);

#elif defined(POLYROOTS_INTERLEAVE)
static int tight_edge(ArcEdge *, const cpx *, const cpx *, int, int, int);
static double *inter_residuals(int, Coeff, const Coeff *, const cpx *);

#endif
static int arc_compare(const ArcNode *p, const cpx *a, const cpx *z, const cpx *lo,
                       double tolerance, PolyRootsBounds *out) {
    int n = p->n;
    double l1 = 0, l2 = 0;
    for (int i = 0; i < p->len; ++i) {
        double x = p->error[i];
        l1 += x;
        l2 += x * x;
    }
    Coeff h = {{a[n].re, 0}, {a[n].im, 0}};
    /* Use continuous or discrete Parseval as appropriate. Add the
     * final coefficient-domain allowances after taking the norms. */
    double final = local_factor(2) * size1(h) * p->sum + ARC_DUST;
    double unit = (size1(h) * (l1 / p->len + p->uniform) + final) * ARC_PAD;
    double all = (size1(h) * (sqrt(l2 / p->len) + p->residual) + final) * ARC_PAD;
    double *right = malloc((size_t)(n + 1) * sizeof(*right));
    if (!right) return 0;
#if defined(POLYROOTS_INTERLEAVE)
    double *residuals = inter_residuals(n, h, p->c, a);
#endif
    double peak = 0;
    for (int k = n; k >= 0; --k) right[k] = peak = fmax(peak, arc_modulus_lower(a[k]));
    double left = 0, worst = 0, pending = 0, den = 0, num = 0;
    int redo[] = {0, 0};
    for (int k = 0; k <= n; ++k) {
#if defined(POLYROOTS_INTERLEAVE)
        double r = residuals ? residuals[k] : arc_residual(h, p->c[k], a[k], ARC_UPPER);
#else
        double r = arc_residual(h, p->c[k], a[k], ARC_UPPER);
#endif
        left = fmax(left, arc_modulus_lower(a[k]));
        /* Any chord of the log hull supplies a lower bound. */
        right[k] = fmin(left, right[k]);
        double e = (r + unit) / right[k];
        if (z && ARC_PAD * e > tolerance && (k < ARC_EDGE || n - k < ARC_EDGE)) {
            if (e > pending) pending = e;
            int rev = k > n - k, len = (rev ? n - k : k) + 1;
            if (len > redo[rev]) redo[rev] = len;
        } else if (e > worst)
            worst = e;
        num += r * r;
        den += a[k].re * a[k].re + a[k].im * a[k].im;
    }
#if defined(POLYROOTS_INTERLEAVE)
    free(residuals);
#endif
    double nb = ARC_PAD * (sqrt(num) + all) / sqrt(den);
    if (nb <= tolerance && worst <= tolerance) {
        for (int rev = 0; rev < 2; ++rev) {
            ArcEdge v[ARC_EDGE];
            if (!redo[rev]) continue;
#if defined(POLYROOTS_ORDER_ONLY)
            if (!tight_edge(v, z, lo, n, redo[rev], rev)) {
#else
            if (!arc_edge(v, z, lo, n, 1, redo[rev], rev)) {
#endif
                free(right);
                return 0;
            }
            for (int j = 0; j < redo[rev]; ++j) {
                int k = rev ? n - j : j;
                double r = arc_residual(h, v[j].z, a[k], ARC_UPPER);
                double e =
                    (r + size1(h) * (v[j].err + local_factor(2) * v[j].mag) + ARC_DUST) / right[k];
                if (e > worst) worst = e;
            }
        }
    }
    free(right);
    double eb = ARC_PAD * worst;
    if (nb <= tolerance && eb <= tolerance) {
        *out = (PolyRootsBounds){nb, eb, -2, -2};
        return ARC_ACCEPT;
    }
#ifndef POLYROOTS_NO_ARC_REJECTION
    /* A failed upper bound alone says nothing about the true errors.
     * Use the same enclosure in reverse. The envelope cannot exceed
     * the global peak, and is exact at both ends. ARC_PAD covers the
     * small downward bias of arc_modulus_lower at these three values
     * (all at least 2^-96) as well as the positive reductions. */
    double low = 0;
    for (int k = 0; k <= n; ++k) {
        double r = arc_residual(h, p->c[k], a[k], ARC_LOWER);
        double upper = k == 0 || k == n ? arc_modulus_lower(a[k]) : peak;
        if (r > ARC_PAD * (tolerance * upper + unit + ARC_DUST)) {
            low = INFINITY;
            break;
        }
        low += r * r;
    }
    if (sqrt(low) > ARC_PAD * (tolerance * sqrt(den) + all + ARC_DUST)) {
        *out = (PolyRootsBounds){nb, ARC_PAD * fmax(worst, pending), -2, -2};
        return ARC_REJECT;
    }
#endif
    return ARC_UNDECIDED;
}

#include "arc_power.h"
#include "sample_check.h"
#include "band_check.h"
#if defined(POLYROOTS_PRODUCT)
static int vi_tree(const ArcPlan *, ArcNode *, const cpx *, const cpx *,
                   int, int, int, Mirror *);
#endif

enum { ARC_AUTO, ARC_FOURIER_ONLY, ARC_BAND_ONLY };

static int arc_prefer_band(int n) {
#if defined(POLYROOTS_BAND_IFMA) && !defined(POLYROOTS_NO_BAND)
    return n > (1 << 20);
#else
    (void)n;
    return 0;
#endif
}

static int arc_standard(int n, const cpx *a, const cpx *z, const cpx *lo, int copies,
                        double tolerance, PolyRootsBounds *out, int mode) {
    if (mode == ARC_BAND_ONLY) return band_check(n, a, z, lo, tolerance, out, POLYROOTS_BAND_BASE);
    ArcPlan p = {0};
    int square = copies == 2;
    int repeat = 1;
#ifndef POLYROOTS_NO_ARC_EXTENSIONS
    if (mode == ARC_AUTO && !lo && n > POLYROOTS_ARC_LEAF && n <= ARC_MAX)
        repeat = arc_repetitions(z, n);
#endif
    square |= repeat == 2;
    if (mode == ARC_AUTO && copies == 1 && repeat == 1 &&
        ((!lo && arc_prefer_band(n)) || (lo && n >= 4096 && tolerance >= 0x1p-54))) {
        int base = lo ? 512 : POLYROOTS_BAND_BASE;
        if (lo && n >= (1 << 18) && tolerance <= 0x1p-42) base = 128;
        int decision = band_check(n, a, z, lo, tolerance, out, base);
        if (decision != ARC_UNDECIDED) return decision;
    }
    int length = arc_length(n);
    if (repeat >= 3 && length < n) length *= 2;
    int rate = lo ? (n > 4096 ? 8 : n > 512 ? 4 : 1) : 1;
    int limit = n > ARC_MAX ? ARC_TREE_MAX : ARC_MAX;
    if (length > limit) return ARC_UNDECIDED;
    while (rate * length > limit) rate /= 2;
    if ((square || n > (lo ? 16 : POLYROOTS_ARC_LEAF)) && !arc_plan(&p, length, rate, repeat < 3))
        return 0;
    ArcNode product, base;
    int ok;
    if (repeat >= 3) {
        ok = repeat >= 16 ? sample_base(&base, z, n / repeat, repeat)
                          : arc_tree(&p, &base, z, NULL, n / repeat, repeat, 0);
        if (ok) {
            ok = arc_node(&product, n, length, 0);
            if (ok && !arc_power_grid(&p, &product, &base, repeat)) {
                free(product.c);
                ok = 0;
            }
            free(base.c);
        }
    } else if (square) {
        ok = arc_tree(&p, &base, z, NULL, n / 2, 2, 0);
        if (ok) {
            ok = arc_join(&p, &product, &base, &base, 1);
            free(base.c);
        }
    } else {
        Mirror r = {0};
        mirror_build(&r, z, lo, n, n / 512);
#if defined(POLYROOTS_PRODUCT)
        ok = vi_tree(&p, &product, z, lo, n, 1, 0, &r);
#else
        ok = arc_mirror_tree(&p, &product, z, lo, n, 1, 0, &r);
#endif
        mirror_close(&r, 0);
    }
    free(p.data);
    free(p.reverse);
    if (ok) {
        ok = arc_compare(&product, a, z, lo, tolerance, out);
        if (ok != ARC_UNDECIDED && repeat >= 3) out->first_bits = out->last_bits = -7;
        free(product.c);
    }
    return ok;
}

/* All zero roots have already been removed, and copies have already
 * been checked by exact equality and interleaved after phase sorting. */
static int arc_check(int n, const cpx *a, const cpx *z, int copies, double tolerance,
                     PolyRootsBounds *out, int mode) {
    if (n < 1 || n > ARC_TREE_MAX || fegetround() != FE_TONEAREST) return 0;
    volatile double tiny = 0x1p-1022;
    volatile double sub = tiny * 0.5;
    if (sub * 2 != tiny) return 0;
    double high = arc_peak(a[n]), low = fmin(arc_peak(a[0]), high), root = 0;
    for (int k = 0; k < n; ++k) {
        if (!arc_peak(z[k])) return 0;
        root = fmax(root, arc_peak(z[k]));
        high = fmax(high, arc_peak(a[k]));
    }
    if (root > 0x1p96) return mode == ARC_AUTO ? arc_wide(n, a, z, tolerance, out) : 0;
    if (high <= 0x1p96 && low >= 0x1p-96) {
        int decision = arc_standard(n, a, z, NULL, copies, tolerance, out, mode);
        if (decision != ARC_UNDECIDED || mode != ARC_AUTO) return decision;
        return arc_wide(n, a, z, tolerance, out);
    }

    /* A common binary exponent is free in both relative metrics. Require
     * exact reversibility for all input components including interior ones. */
    int top, bottom;
    frexp(high, &top);
    frexp(low, &bottom);
    int shift = -top;
    if (bottom + shift < -95) shift = -95 - bottom;
    if (top + shift <= 96) {
        cpx *v = malloc((size_t)(n + 1) * sizeof(*v));
        if (v) {
            int k = 0;
            while (k <= n && arc_scaled(a[k], shift, v + k)) ++k;
            int decision =
                k > n ? arc_standard(n, v, z, NULL, copies, tolerance, out, mode) : ARC_UNDECIDED;
            free(v);
            if (decision != ARC_UNDECIDED) return decision;
        }
    }
    return mode == ARC_AUTO ? arc_wide(n, a, z, tolerance, out) : ARC_UNDECIDED;
}

#endif
#endif
