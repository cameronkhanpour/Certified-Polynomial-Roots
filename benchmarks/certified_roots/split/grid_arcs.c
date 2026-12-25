/* Root proposals from retained, positive angular grids. No coefficient
 * pointer is present in this interface. The independent disk verifier is
 * deliberately in a separate library with strictly rounded arithmetic. */
#define CERTIFIED_ROOTS_SHORT_SWEEP
#include "tiles.c"

enum { ARC_TERMS = 32, ARC_TAPS = 96 };

typedef struct {
    const Z *y;
    const double *weights;
    int length, half, mirror, reach, centre, step, recenter;
    Z rotation[ARC_TAPS + 1];
} ArcGrid;

/* A real polynomial supplies only the nonnegative frequencies. A reversed
 * complex polynomial reads the opposite angle, without conjugation. */
static inline Z fetch(const ArcGrid *q, int i) {
    if (i < 0)
        i += q->length;
    if (i >= q->length)
        i -= q->length;
    if (q->mirror && i != 0)
        i = q->length - i;
    if (q->half && 2 * i > q->length) {
        Z z = q->y[q->length - i];
        return (Z){z.x, -z.y};
    }
    return q->y[i];
}

/* y stores frequencies k-c. Recentring at c' only changes the common
 * phase and the relative phases exp(2 pi i (c-c') l / length). */
static inline void pair_values(const ArcGrid *q, int center, int l, Z *even, Z *odd) {
    Z t = q->rotation[l];
    Z p = mul(fetch(q, center + l), t);
    Z b = mul(fetch(q, center - l), (Z){t.x, -t.y});
    *even = scale(add(p, b), .5);
    *odd = (Z){.5 * (p.y - b.y), .5 * (b.x - p.x)};
}

static void arc_series(const ArcGrid *q, int j, Z *g) {
    Z e[ARC_TAPS + 1], o[ARC_TAPS + 1];
    int center = j * q->step;
    e[0] = fetch(q, center);
    for (int l = 1; l <= q->reach; l++)
        pair_values(q, center, l, e + l, o + l);
    const int pitch = q->reach + 1;
    for (int d = 0; d < ARC_TERMS; d++) {
        const double *w = q->weights + 2 * d * pitch;
        Z v = scale(e[0], w[0]);
        for (int l = 1; l < pitch; l++) {
            v = add(v, scale(e[l], w[l]));
            v = add(v, scale(o[l], w[pitch + l]));
        }
        g[d] = v;
    }
}

#ifdef SWEEP_BATCH
static inline C8 arc_dot(C8 a, C8 b, double w) {
    return add8(a, scale8(b, cn8(w)));
}

/* Each lane is a distinct arc. The offsets at the centre are either even
 * or odd, so exactly one of the two dot products survives for each order. */
/* Reuse a strip of grid samples across up to 32 adjacent charts.
 * Store each residue mod step in a separate row. Consecutive columns
 * within that row are consecutive arcs at the same offset. */
enum { ARC_BATCH = 32, PITCH = ARC_BATCH + 24, STRIDE = 24 };
typedef struct {
    double re[STRIDE][PITCH], im[STRIDE][PITCH];
    int begin, end, pad;
} ArcWindow;

static void share_samples(const ArcGrid *q, int first, int limit, ArcWindow *t, uint64_t *reads) {
    const int stride = q->step;
    t->begin = first;
    t->end = first + ARC_BATCH < limit ? first + ARC_BATCH : limit - limit % 8;
    t->pad = (q->reach + stride - 1) / stride;
    const int top = t->end - first - 1;
    for (int h = -t->pad; h <= top + t->pad; h++) {
        int lo = -q->reach - h * stride;
        int hi = (top - h) * stride + q->reach + 1;
        if (lo < 0)
            lo = 0;
        if (hi > stride)
            hi = stride;
        for (int s = lo; s < hi; s++) {
            Z u = fetch(q, (first + h) * stride + s);
            t->re[s][h + t->pad] = u.x;
            t->im[s][h + t->pad] = u.y;
        }
    }
    *reads += (uint64_t)top * stride + 2 * q->reach + 1;
}

static inline C8 load_strip(const ArcWindow *t, int s, int k) {
    return (C8){_mm512_loadu_pd(t->re[s] + k), _mm512_loadu_pd(t->im[s] + k)};
}

static void arc_eight(const ArcGrid *q, const ArcWindow *t, int j, C8 *g) {
    C8 e[ARC_TAPS + 1], o[ARC_TAPS + 1];
    int center = j - t->begin + t->pad;
    e[0] = load_strip(t, 0, center);
    int pos = 0, block = 0;
    for (int l = 1; l <= q->reach; l++) {
        if (++pos == q->step) {
            pos = 0;
            block++;
        }
        C8 p = load_strip(t, pos, center + block);
        C8 b = load_strip(t, pos ? q->step - pos : 0, center - block - !!pos);
        if (q->recenter) {
            C8 w = {cn8(q->rotation[l].x), cn8(q->rotation[l].y)};
            p = mul8(p, w);
            w.y = -w.y;
            b = mul8(b, w);
        }
        e[l] = scale8(add8(p, b), cn8(.5));
        o[l] = (C8){.5 * (p.y - b.y), .5 * (b.x - p.x)};
    }
    const int pitch = q->reach + 1;
    for (int d = 0; d < ARC_TERMS; d += 4) {
        const double *w = q->weights + 2 * d * pitch;
        C8 a = scale8(e[0], cn8(w[0]));
        C8 b = scale8(e[0], cn8(w[2 * pitch]));
        C8 c = scale8(e[0], cn8(w[4 * pitch]));
        C8 v = scale8(e[0], cn8(w[6 * pitch]));
        if (q->centre) {
            for (int l = 1; l < pitch; l++) {
                a = arc_dot(a, e[l], w[l]);
                b = arc_dot(b, o[l], w[l + 3 * pitch]);
                c = arc_dot(c, e[l], w[l + 4 * pitch]);
                v = arc_dot(v, o[l], w[l + 7 * pitch]);
            }
        } else {
            for (int l = 1; l < pitch; l++) {
                a = arc_dot(arc_dot(a, e[l], w[l]), o[l], w[l + pitch]);
                b = arc_dot(arc_dot(b, e[l], w[l + 2 * pitch]), o[l], w[l + 3 * pitch]);
                c = arc_dot(arc_dot(c, e[l], w[l + 4 * pitch]), o[l], w[l + 5 * pitch]);
                v = arc_dot(arc_dot(v, e[l], w[l + 6 * pitch]), o[l], w[l + 7 * pitch]);
            }
        }
        g[d] = a;
        g[d + 1] = b;
        g[d + 2] = c;
        g[d + 3] = v;
    }
}

/* For the two central bands, f_low(x) = (-1)^d f_high(-x)
 * at order d. Fold the reflected low samples into the high ones
 * before the dot products. No full-circle values are synthesized. */
static void dual_centre(const ArcGrid *other, const ArcWindow *low, const ArcWindow *high,
                        int j, C8 *g) {
    C8 even[2][ARC_TAPS + 1], odd[2][ARC_TAPS + 1];
    int center = j - low->begin + low->pad;
    const int step = other->step;
    C8 a = load_strip(low, 0, center), b = load_strip(high, 0, center);
    even[0][0] = add8(b, a);
    even[1][0] = sub8(b, a);
    int block = 0, pos = 0;
    for (int l = 1; l <= other->reach; l++) {
        if (++pos == step) {
            pos = 0;
            block++;
        }
        int back = center - block - !!pos;
        int col = pos ? step-pos : 0;
        C8 l0 = load_strip(low, pos, center + block);
        C8 l1 = load_strip(low, col, back);
        C8 h0 = load_strip(high, pos, center + block);
        C8 h1 = load_strip(high, col, back);
        for (int t = 0; t < 2; t++) {
            C8 p = t ? sub8(h0, l1) : add8(h0, l1);
            C8 q = t ? sub8(h1, l0) : add8(h1, l0);
            even[t][l] = scale8(add8(p, q), cn8(.5));
            odd[t][l] = (C8){.5*(p.y-q.y), .5*(q.x-p.x)};
        }
    }
    int pitch = other->reach + 1;
    for (int d = 0; d < ARC_TERMS; d += 4) {
        const double *w = other->weights + 2*d*pitch;
        C8 p = scale8(even[0][0], cn8(w[0]));
        C8 q = scale8(even[1][0], cn8(w[2*pitch]));
        C8 u = scale8(even[0][0], cn8(w[4*pitch]));
        C8 v = scale8(even[1][0], cn8(w[6*pitch]));
        for (int l = 1; l < pitch; l++) {
            p = arc_dot(arc_dot(p, even[0][l], w[l]), odd[0][l], w[l + pitch]);
            q = arc_dot(arc_dot(q, even[1][l], w[l+2*pitch]), odd[1][l], w[l+3*pitch]);
            u = arc_dot(arc_dot(u, even[0][l], w[l+4*pitch]), odd[0][l], w[l+5*pitch]);
            v = arc_dot(arc_dot(v, even[1][l], w[l+6*pitch]), odd[1][l], w[l+7*pitch]);
        }
        g[d] = p;
        g[d+1] = q;
        g[d+2] = u;
        g[d+3] = v;
    }
}
#endif

static int setup_arc(ArcGrid *q, const Z *y, const double *w, int reach, int length, int m,
                     int real, int mirror, int delta, int centre) {
    if (!y || !w || m < 4 || m > (1 << 18) || (m & (m - 1)) ||
        length < m || length > (1 << 23) || length % m ||
        reach < 1 || reach > ARC_TAPS || reach > length / 2 ||
        real < 0 || real > 1 || mirror < 0 || mirror > 1 ||
        delta < -length || delta > length)
        return 0;
    q->y = y;
    q->weights = w;
    q->length = length;
    q->reach = reach;
    q->step = length / m;
    q->half = real;
    q->mirror = mirror;
    q->centre = centre;
    q->recenter = delta != 0;
    for (int l = 1; l <= reach; l++) {
        double theta = TURN * delta * l / length;
        q->rotation[l] = (Z){cos(theta), sin(theta)};
    }
    return 1;
}

/* One-series interface for testing against direct, independent models. */
API int certified_roots_arc_series(const Z *y, const double *w, int reach, int length, int m, int real,
                         int mirror, int delta, int j, Z *g) {
    ArcGrid q;
    if (!g || j < 0 || j >= m ||
        !setup_arc(&q, y, w, reach, length, m, real, mirror, delta, 0))
        return -1;
    arc_series(&q, j, g);
    return 0;
}

static int polar_point(int j, int m, int rev, int real, double a, double R,
                       double r, Z local, double left, double right, Z *out) {
    Z v = scale(local, R);
    if (a)
        v = scale(divide(add((Z){1, 0}, v), sub((Z){1, 0}, v)), -a);
    if (!(v.y >= left && v.y < right))
        return 0;
    if (a ? !(v.x <= -r && v.x > -SWEEP_GROW*r) : !(fabs(v.x) < r))
        return 0;
    double theta = ((double)j)/m + v.y/TURN;
    if (real && (j == 0 || j == m/2) && fabs(v.y) < 1.e-15)
        theta = ((double)j)/m;
    *out = rev ? (Z){-v.x, -theta} : (Z){v.x, theta};
    return 1;
}

static int read_impl(const Z *y, const double *weights, int reach, int length, int m,
                     int real, int mirror, int delta, int rev, double r, double a, double R,
                     int v, Z *out, int extent, uint64_t *stats, const Z *models,
                     int model_count, const Z *high, const double *high_weights, int high_reach, int polar) {
    ArcGrid q, other;
    if (!stats || !out || extent < 0 || extent > (1 << 20) + 2 ||
        rev < 0 || rev > 1 || !(a >= 0 && a < 40 && R > 0 && r > 0) ||
        v < KSUM || v >= ARC_TERMS ||
        (models && (a != 0. || model_count != (real ? m / 2 + 1 : m))) ||
        !setup_arc(&q, y, weights, reach, length, m, real, mirror, delta, !high && a == 0.) ||
        (high && !setup_arc(&other, high, high_weights, high_reach, length, m, real, mirror, 0, 0)))
        return -3;
    Z *w = NULL;
    unsigned short saved = set_x87();
    if (!polar) {
        w = malloc((size_t)2 * m * sizeof(Z));
        if (!w) {
            restore_x87(saved);
            return -1;
        }
        angles(w, w + m, m);
    }
    int limit = real ? m / 2 + 1 : m;
    int total = 0;
    stats[7] += limit;
    stats[8] = 1;
    if (!models) {
        int extra = high ? 2 * high_reach + 1 : 0;
        stats[9] += (uint64_t)(2 * reach + 1 + extra) * limit;
        int width = 1 + reach * (q.centre ? 1 : 2) + (a ? extra : 0);
        stats[10] += (uint64_t)width * ARC_TERMS * limit;
    }
#ifdef SWEEP_BATCH
    ArcWindow strip, second;
    strip.end = 0;
#endif
    for (int j = 0; j < limit;) {
        int width = 1, len[8] = {0};
        Z roots[8][SWEEP_CENTER];
        unsigned replay = 1;
#ifdef SWEEP_BATCH
        C8 jets[SWEEP_CENTER];
        if (j + 8 <= limit && q.step >= 4 && q.step <= STRIDE && q.reach <= 12 * q.step) {
            width = 8;
            if (models) {
                for (int t = 0; t < ARC_TERMS; t++)
                    for (int k = 0; k < 8; k++) {
                        Z u = models[(size_t)(j + k) * ARC_TERMS + t];
                        jets[t].x[k] = u.x;
                        jets[t].y[k] = u.y;
                    }
            } else {
                if (j == strip.end) {
                    share_samples(&q, j, limit, &strip, stats + 11);
                    if (high)
                        share_samples(&other, j, limit, &second, stats + 11);
                }
                if (high && !a)
                    dual_centre(&other, &strip, &second, j, jets);
                else
                    arc_eight(&q, &strip, j, jets);
                if (high && a) {
                    C8 additions[ARC_TERMS];
                    arc_eight(&other, &second, j, additions);
                    for (int h = 0; h < ARC_TERMS; h++)
                        jets[h] = add8(jets[h], additions[h]);
                }
            }
            replay = sweep_models(jets, m, v, R, r, a, ARC_TERMS, stats, roots, len);
        }
#endif
        for (int k = 0; k < width; k++) {
            int index = j + k;
            if (replay & (1u << k)) {
                Z g[ARC_TERMS];
#ifdef SWEEP_BATCH
                if (width == 8) {
                    for (int h = 0; h < ARC_TERMS; h++)
                        g[h] = (Z){jets[h].x[k], jets[h].y[k]};
                    stats[4]++;
                } else
#endif
                if (models)
                    memcpy(g, models + (size_t)index * ARC_TERMS, sizeof(g));
                else {
                    stats[11] += 2 * reach + 1;
                    arc_series(&q, index, g);
                    if (high) {
                        Z additions[ARC_TERMS];
                        stats[11] += 2 * high_reach + 1;
                        arc_series(&other, index, additions);
                        for (int h = 0; h < ARC_TERMS; h++)
                            g[h] = add(g[h], additions[h]);
                    }
                }
                len[k] = sweep_scan(g, ARC_TERMS - 1, v, roots[k], stats, r, TURN * .5 / m, a, R);
            }
            /* Shift ties slightly toward the next centre. At the two
             * self-conjugate directions both boundary decisions must agree. */
            double half = TURN * .5 / m, slip = 2.e-6 / m;
            double left = -half + (real && index == 0 ? slip : -slip);
            double right = half + (real && index == m / 2 ? slip : -slip);
            for (int i = 0; i < len[k]; i++) {
                Z z;
                int keep = polar
                    ? polar_point(index, m, rev, real, a, R, r, roots[k][i], left, right, &z)
                    : chart_point(1, w, w + m, m, index, m, rev, a, R, r, roots[k][i], &z,
                                  left, right);
                if (!keep)
                    continue;
                int pair = real && index != 0 && index != m / 2;
                if (!polar && real && !pair && fabs(z.y) <= 1.e-15 * fabs(z.x))
                    z.y = 0.;
                if (total < extent)
                    out[total] = z;
                total++;
                if (pair) {
                    if (total < extent)
                        out[total] = (Z){z.x, -z.y};
                    total++;
                }
            }
        }
        j += width;
    }
    restore_x87(saved);
    free(w);
    return total;
}


API int certified_roots_arc_read(const Z *y, const double *weights, int reach, int length, int m,
                       int real, int mirror, int delta, int rev, double r, double a, double R,
                       int v, Z *out, int extent, uint64_t *stats, const Z *models,
                       int model_count) {
    return read_impl(y, weights, reach, length, m, real, mirror, delta, rev, r, a, R,
                     v, out, extent, stats, models, model_count, NULL, NULL, 0, 0);
}

API int certified_roots_arc_polar(const Z *y, const double *weights, int reach, int length, int m,
                        int real, int mirror, int delta, int rev, double r, double a, double R,
                        int v, Z *out, int extent, uint64_t *stats, const Z *models,
                        int model_count) {
    if (models || model_count)
        return -3;
    return read_impl(y, weights, reach, length, m, real, mirror, delta, rev, r, a, R,
                     v, out, extent, stats, NULL, 0, NULL, NULL, 0, 1);
}

/* Each chart receives two retained angular grids. Their origins differ
 * by an integer number of angular strides, so the common centre phase
 * cancels. Only the low grid needs an offset correction on side charts. */
API int certified_roots_arc_dual(const Z *y, const double *weights, int reach, int length, int m,
                       int real, int mirror, int delta, int rev, double r, double a, double R,
                       int v, Z *out, int extent, uint64_t *stats, const Z *high,
                       const double *high_weights, int high_reach) {
    if (!high || !high_weights || high_reach > reach ||
        (!a && (delta || high_reach != reach)) || m < 4 || m > (1 << 18) || length % (4*m))
        return -3;
    return read_impl(y, weights, reach, length, m, real, mirror, delta, rev, r, a, R,
                     v, out, extent, stats, NULL, 0, high, high_weights, high_reach, 0);
}

API int certified_roots_arc_dual_series(const Z *y, const double *weights, int reach, int length, int m,
                              int real, int mirror, int delta, int j, Z *g, const Z *high,
                              const double *high_weights, int high_reach) {
    ArcGrid q, other;
    if (!g || j < 0 || j >= m ||
        !setup_arc(&q, y, weights, reach, length, m, real, mirror, delta, 0) ||
        !setup_arc(&other, high, high_weights, high_reach, length, m, real, mirror, 0, 0))
        return -1;
    Z extra[ARC_TERMS];
    arc_series(&q, j, g);
    arc_series(&other, j, extra);
    for (int h = 0; h < ARC_TERMS; h++)
        g[h] = add(g[h], extra[h]);
    return 0;
}

#include "arc_symmetry.h"
#include "arc_mini.h"
