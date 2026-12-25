#ifndef POLYROOTS_PRECISE_H
#define POLYROOTS_PRECISE_H

#include "amvw_baseline.h"
#include "product_error.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>

/* Restricted double-double arithmetic for the difficult evaluations.
 * Requires round-to-nearest binary64. Do not use fast-math.
 * Every series is normalized on a shell to keep intermediates bounded. */
typedef struct { double hi, lo; } DD;
typedef struct { DD re, im; } DDC;

static inline DD dd_norm(double hi, double lo) {
    double s = hi + lo;
    return (DD){s, lo - (s - hi)};
}

static inline DD dd_add(DD a, DD b) {
    double s = a.hi + b.hi, u = s - a.hi;
    double r = (a.hi - (s - u)) + (b.hi - u);
    return dd_norm(s, r + (a.lo + b.lo));
}

static inline DD dd_neg(DD a) { return (DD){-a.hi, -a.lo}; }
static inline DD dd_sub(DD a, DD b) { return dd_add(a, dd_neg(b)); }

static inline DD dd_mul(DD a, DD b) {
    double p = a.hi * b.hi;
    double r = polyroots_product_error(a.hi, b.hi, p);
    return dd_norm(p, r + (a.hi * b.lo + a.lo * b.hi));
}

static inline DD dd_scale(DD a, double b) {
    double p = a.hi * b;
    return dd_norm(p, polyroots_product_error(a.hi, b, p) + a.lo * b);
}

static inline DD dd_inv(double x) {
    double q = 1.0 / x;
    return dd_norm(q, -polyroots_product_difference(q, x, 1.0) * q);
}

static inline DDC dd_z(cpx x) { return (DDC){{x.re, 0}, {x.im, 0}}; }
static inline cpx dd_hi(DDC a) { return (cpx){a.re.hi, a.im.hi}; }
static inline DDC dd_plus(DDC a, DDC b) {
    return (DDC){dd_add(a.re, b.re), dd_add(a.im, b.im)};
}
static inline DDC dd_minus(DDC a, DDC b) {
    return (DDC){dd_sub(a.re, b.re), dd_sub(a.im, b.im)};
}
static inline DDC dd_times(DDC a, DDC b) {
    return (DDC){dd_sub(dd_mul(a.re, b.re), dd_mul(a.im, b.im)),
                 dd_add(dd_mul(a.re, b.im), dd_mul(a.im, b.re))};
}
static inline DDC dd_real_mul(DDC a, DD b) {
    return (DDC){dd_mul(a.re, b), dd_mul(a.im, b)};
}
static inline DDC dd_cscale(DDC a, double b) {
    return (DDC){dd_scale(a.re, b), dd_scale(a.im, b)};
}

typedef struct {
    DDC *b, *w, *grid;
    int N, stride, misses;
    int *slots;
    DD inv_radius;
    double norm1;
    int hits, real, batch, extra;
} PreciseSlice;

static void precise_free(PreciseSlice *s) {
    free(s->b);
    free(s->w);
    free(s->grid);
    free(s->slots);
}

/* Scale b_j = a_{l+j} R^j 2^-e. R is the actual rounded radius.
 * No subtraction of nearly equal logarithms enters any coefficient.
 * The powers use a separate exponent to avoid overflow/underflow. */
static int precise_prepare(PreciseSlice *s, int L, const cpx *a, double log_radius) {
    double R = exp(log_radius);
    if (!(R >= 1e-290 && R <= 1e290)) return 0;
    s->b = calloc((size_t)L, sizeof(*s->b));
    if (!s->b) return 0;
    s->inv_radius = dd_inv(R);
    int e = 0;
    double top = -INFINITY;
    for (int j = 0; j < L; j++) {
        double x = fmax(fabs(a[j].re), fabs(a[j].im));
        if (x > 0.0) top = fmax(top, log2(x) + j * (log_radius / 0.6931471805599453));
    }
    if (!(top > -2e9 && top < 2e9)) return 0;
    e = (int)floor(top);
    DD power = {1, 0};
    s->real = 1;
    int ep = 0, er;
    double mr = frexp(R, &er);
    for (int j = 0; j < L; j++) {
        double x = ldexp(a[j].re, ep - e);
        double y = ldexp(a[j].im, ep - e);
        if (y != 0.0) s->real = 0;
        s->b[j] = (DDC){dd_scale(power, x), dd_scale(power, y)};
        s->norm1 += fabs(s->b[j].re.hi) + fabs(s->b[j].im.hi);
        power = dd_scale(power, mr);
        ep += er;
        if (power.hi < 0.5) {
            power.hi *= 2.0;
            power.lo *= 2.0;
            ep--;
        }
    }
    return s->norm1 > 0 && isfinite(s->norm1);
}

/* Construct unit roots in double-double, without a trigonometric
 * library with more than 53 bits. The half-angle recurrence only takes
 * square roots of numbers in [1/2,1]. Fill odd sites using their even
 * neighbors, so an entry inherits O(log N) rounding errors. */
static void precise_twiddles(DDC *w, int N) {
    DDC unit = {{1, 0}, {0, 0}}, step = {{0, 0}, {1, 0}};
    w[0] = unit;
    w[N / 4] = step;
    for (int k = N / 8; k; k /= 2) {
        DD v = dd_scale(dd_add(unit.re, step.re), 0.5);
        double x = sqrt(v.hi);
        DD c = dd_norm(x, (v.lo - polyroots_product_difference(x, x, v.hi)) / (2.0 * x));
        double y = step.im.hi / (2.0 * c.hi);
        DD rem = dd_sub(step.im, dd_scale(c, 2.0 * y));
        DD s = dd_norm(y, rem.hi / (2.0 * c.hi));
        step = (DDC){c, s};
        for (int j = k; j < N / 4; j += 2 * k) w[j] = dd_times(w[j - k], step);
    }
    for (int j = 0; j < N / 4; j++) {
        DD x = w[j].re, y = w[j].im;
        w[j + N / 4] = (DDC){dd_neg(y), x};
        w[j + N / 2] = (DDC){dd_neg(x), dd_neg(y)};
        w[j + 3 * N / 4] = (DDC){y, dd_neg(x)};
    }
}

static void precise_fft(DDC *g, const DDC *w, int N) {
    for (int i = 1, j = 0; i < N; i++) {
        int bit = N / 2;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            DDC t = g[i]; g[i] = g[j]; g[j] = t;
        }
    }
    for (int h = 1; h < N; h *= 2) {
        int stride = N / (2 * h);
        for (int j = 0; j < N; j += 2 * h) {
            for (int k = 0; k < h; k++) {
                DDC u = g[j + k], v = dd_times(g[j + k + h], w[k * stride]);
                g[j + k] = dd_plus(u, v);
                g[j + k + h] = dd_minus(u, v);
            }
        }
    }
}

/* Relative local coordinate t = (L/2) (z/(R*w_q)-1). Unlike taking
 * log and arg in binary64, this keeps the evaluation coherent down to
 * the scale of the perturbation. Binomial coefficients include negative
 * exponents from centering the Laurent polynomial. */
/* On the standard grid with L <= 3N the half-grid angle gives |t| < 5.4 even at L=256.
 * The first omitted generalized binomial coefficient times |t|^56
 * is < 8e-30. Roundoff in preparation, FFT and evaluation remains.
 * A wider numerical proposal can request extra orders. Its values
 * are never used in the standard error estimates. */
static inline int precise_orders(const PreciseSlice *s) {
    return 56 + s->extra;
}

/* The wider proposal has many more Taylor orders. It can fold
 * more modes per angle, reducing the cost of filling the grid.
 * The ordinary solver uses the original grid and order. */
static int precise_grid_size(int L, const PreciseSlice *s) {
    int N = 8;
    while (N * (s->batch && s->extra ? 9 : 3) < L) N *= 2;
    return N;
}

static int precise_index(int N, double angle) {
    return (int)floor(angle * (N / 6.28318530717958647693) + 0.5) & (N - 1);
}

#include "precise_grid.h"

static int precise_materialize(PreciseSlice *s, int L) {
    int N = precise_grid_size(L,s);
    s->N = N;
    if (!s->slots) s->stride = N + 2;
    free(s->grid);
    s->grid = malloc((size_t)s->stride * precise_orders(s) * sizeof(*s->grid));
    if (!s->w) {
        s->w = malloc((size_t)N * sizeof(*s->w));
        if (!s->w) return 0;
        precise_twiddles(s->w, N);
    }
    if (!s->grid) return 0;
#ifdef POLYROOTS_PRECISE_GRID
    if (s->batch && N>=128) return precise_grid(s,L);
#endif
    DDC *scratch = s->slots ? malloc((size_t)N * sizeof(*scratch)) : NULL;
    DD *weight = malloc((size_t)L * sizeof(*weight));
    if (!weight || (s->slots && !scratch)) { free(scratch); free(weight); return 0; }
    for (int j = 0; j < L; j++) weight[j] = (DD){1, 0};
    for (int m = 0; m < precise_orders(s); m += s->real ? 2 : 1) {
        DDC *out = s->grid + (size_t)m * s->stride;
        DDC *g = s->slots ? scratch : out;
        memset(g, 0, (size_t)N * sizeof(*g));
        DD c = dd_inv(0.5 * L * (m + 1));
        if (s->real) {
            DD next = dd_inv(0.5 * L * (m + 2));
            for (int j = 0; j < L; j++) {
                int dk = j - L / 2, q = dk & (N - 1);
                g[q].re = dd_add(g[q].re, dd_mul(s->b[j].re, weight[j]));
                weight[j] = dd_mul(weight[j], dd_scale(c, dk - m));
                g[q].im = dd_add(g[q].im, dd_mul(s->b[j].re, weight[j]));
                weight[j] = dd_mul(weight[j], dd_scale(next, dk - m - 1));
            }
            precise_fft(g, s->w, N);
            DDC *h = out + s->stride;
            for (int q = 0; q <= N / 2; q++) {
                int id = s->slots ? s->slots[q] : q;
                if (id < 0) continue;
                int j = (-q) & (N - 1);
                DDC u = g[q], v = g[j];
                DDC x = {dd_add(u.re, v.re), dd_sub(u.im, v.im)};
                DDC y = {dd_add(u.im, v.im), dd_sub(v.re, u.re)};
                x = dd_cscale(x, 0.5);
                y = dd_cscale(y, 0.5);
                out[id] = x;
                h[id] = y;
                if (!s->slots) {
                    out[j] = (DDC){x.re, dd_neg(x.im)};
                    h[j] = (DDC){y.re, dd_neg(y.im)};
                }
            }
        } else {
            for (int j = 0; j < L; j++) {
                int dk = j - L / 2, q = dk & (N - 1);
                g[q] = dd_plus(g[q], dd_real_mul(s->b[j], weight[j]));
                weight[j] = dd_mul(weight[j], dd_scale(c, dk - m));
            }
            precise_fft(g, s->w, N);
            if (s->slots) {
                for (int q = 0; q < N; q++)
                    if (s->slots[q] >= 0) out[s->slots[q]] = g[q];
            }
        }
    }
    free(weight);
    free(scratch);
    return 1;
}

/* Store just the requested columns and a small angular neighborhood,
 * preserving the full FFT in scratch space. A few future off-grid requests
 * can use Horner. Rebuild at most once per sweep on a burst of misses. */
static int precise_batch(PreciseSlice *s, int L, const cpx *a, double log_radius,
                         int count, int first, const int *next, const double *angles) {
    if (L <= 255 || (!s->grid && s->hits + count < 48)) return 1;
    if (!s->b && !precise_prepare(s, L, a, log_radius)) return 0;
    if (L < 2048) return s->grid || precise_materialize(s, L);
    int N = precise_grid_size(L,s);
    if (s->grid) {
        for (int j = first; j >= 0; j = next[j]) {
            int q = precise_index(N, angles[j]);
            s->misses += s->slots[q] < 0;
        }
        if (s->misses < 48) return 1;
    }
    if (!s->slots) {
        s->slots = malloc((size_t)N * sizeof(*s->slots));
        if (!s->slots) return 0;
        for (int i = 0; i < N; i++) s->slots[i] = -1;
    }
    for (int j = first; j >= 0; j = next[j]) {
        int center = precise_index(N, angles[j]);
        int reach = s->extra ? 12 : 3;
        for (int k = -reach; k <= reach; k++) {
            int q = (center + k) & (N - 1);
            if (s->real && q > N/2) q = N-q;
            s->slots[q] = 0;
        }
    }
    int used = 0;
    for (int q = 0; q < N; q++) {
        if (s->real && q > N/2) s->slots[q] = s->slots[N-q];
        else if (s->slots[q] >= 0) s->slots[q] = used++;
    }
    s->stride = used + 2;
    s->misses = 0;
    return precise_materialize(s, L);
}

static void precise_local(const PreciseSlice *s, int L, int l, const DDC *w, double th,
                          cpx *p, cpx *zdp) {
    int N = s->N;
    int q = precise_index(N, th);
    int reflected = s->slots && s->real && q > N/2;
    const DDC *g = s->grid + (s->slots ? s->slots[q] : q);
    DDC a = s->w[q], conj_a = {a.re, dd_neg(a.im)};
    DDC t = dd_cscale(dd_times(dd_minus(*w, a), conj_a), 0.5 * L);
    if (reflected) t.im = dd_neg(t.im);
    DDC v = g[(size_t)(precise_orders(s) - 1) * s->stride], d = {0};
    for (int j = precise_orders(s) - 2; j >= 0; j--) {
        d = dd_plus(dd_times(d, t), v);
        v = dd_plus(dd_times(v, t), g[(size_t)j * s->stride]);
    }
    *p = dd_hi(v);
    t.re = dd_add(t.re, (DD){0.5 * L, 0});
    *zdp = dd_hi(dd_plus(dd_times(t, d), dd_cscale(v, l + L / 2)));
    if (reflected) { p->im = -p->im; zdp->im = -zdp->im; }
}

static int precise_eval(PreciseSlice *s, int L, int l, const cpx *a,
                        double log_radius, cpx z, double th, cpx *p, cpx *zdp,
                        double *error, double *derror, int n) {
    if (!s->b && !precise_prepare(s, L, a, log_radius)) return 0;
    s->hits++;
    DDC w = dd_real_mul(dd_z(z), s->inv_radius);
    if (L > 255 && (s->hits >= 48 || s->grid) &&
        (!s->slots || s->slots[precise_index(s->N, th)] >= 0)) {
        if (!s->grid && !precise_materialize(s, L)) return 0;
        precise_local(s, L, l, &w, th, p, zdp);
    } else {
        DDC v = s->b[L - 1], d = {0};
        for (int j = L - 2; j >= 0; j--) {
            d = dd_plus(dd_times(d, w), v);
            v = dd_plus(dd_times(v, w), s->b[j]);
        }
        *p = dd_hi(v);
        *zdp = dd_hi(dd_plus(dd_times(w, d), dd_cscale(v, l)));
    }
    double t = (L - 1) * log(hypot(w.re.hi, w.im.hi));
    *error = ((2e-31 * L + 1e-27) * s->norm1 + (n + 1.0) * 7e-39) * exp(fmax(t, 0.0));
    *derror = (n + 1.0) * *error;
    return 1;
}

#endif
