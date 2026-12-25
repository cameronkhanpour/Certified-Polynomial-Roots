/* Bounded local root proposals for the baseline.
 *
 * No conclusion about roots, multiplicities or errors follows from the
 * return count. tiles.py separately certifies every accepted product
 * against the original input, including its exact leading coefficient.
 */
#ifdef _OPENMP
#include <omp.h>
#endif
#define LIMIT 64
#define CHUNK 32
#define TURN 6.28318530717958647692528676655900577

#include <math.h>
#ifdef __AVX512F__
#include <immintrin.h>
#endif
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef struct {
    double x, y;
} Z;
static inline Z add(Z a, Z b) { return (Z){a.x + b.x, a.y + b.y}; }
static inline Z sub(Z a, Z b) { return (Z){a.x - b.x, a.y - b.y}; }
static inline Z mul(Z a, Z b) { return (Z){a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x}; }
static inline Z scale(Z a, double s) { return (Z){a.x * s, a.y * s}; }
static inline double sq(Z a) { return a.x * a.x + a.y * a.y; }
static inline Z divide(Z a, Z b) {
    double k = 1 / sq(b);
    return (Z){(a.x * b.x + a.y * b.y) * k, (a.y * b.x - a.x * b.y) * k};
}
static inline Z square_root(Z a) {
    double h = sqrt(.5 * (sqrt(sq(a)) + fabs(a.x)));
    if (h == 0)
        return (Z){0, 0};
    return a.x >= 0 ? (Z){h, a.y / (2 * h)} : (Z){a.y / (2 * h), h};
}
/* lag = 0 selects Newton, 1 Laguerre and 2 Halley with a Laguerre safeguard.
   With scaled derivatives the returned step must be multiplied by z. */
static inline Z correction(Z v, Z a, Z b, int lag, int d) {
    if (sq(v) == 0)
        return (Z){0, 0};
    if (!lag)
        return divide(v, a);
    if (lag == 2) {
        Z av = mul(a, a), vb = mul(v, b);
        if (sq(av) > 3 * sq(vb))
            return divide(mul(v, a), sub(av, vb));
    }
    double c = 1. - 1. / d;
    Z t = square_root(sub(scale(mul(a, a), c * c), scale(mul(v, b), 2 * c)));
    Z h = scale(a, 1. / d);
    return divide(v, h.x * t.x + h.y * t.y >= 0 ? add(h, t) : sub(h, t));
}
#ifdef __AVX512F__
static inline Z reduce4(const Z *p, Z z) {
    return add(add(p[0], mul(p[1], z)), mul(mul(z, z), add(p[2], mul(z, p[3]))));
}
#endif
static inline Z step(const Z *f, int d, Z z, int lag) {
    Z v = f[d], a = {0, 0}, b = {0, 0};
#ifdef __AVX512F__
    /* Four interleaved Horner evaluations in z^4 for P, zP', z^2 P''.
         Near the origin use unscaled derivatives below. */
    if (sq(z) > 1.e-14 && d >= 12) {
        Z t = mul(z, z);
        t = mul(t, t);
        __m512d vx = _mm512_set1_pd(t.x),
                vy = _mm512_setr_pd(-t.y, t.y, -t.y, t.y, -t.y, t.y, -t.y, t.y);
        int k = d & ~3;
        __m512d c = _mm512_maskz_loadu_pd((1u << (2 * (d - k + 1))) - 1, &f[k]);
        __m512d idx = _mm512_add_pd(_mm512_set1_pd(k), _mm512_setr_pd(0, 0, 1, 1, 2, 2, 3, 3));
        __m512d val = c, der = _mm512_mul_pd(c, idx);
        __m512d sec = _mm512_mul_pd(der, _mm512_sub_pd(idx, _mm512_set1_pd(1)));
        for (k -= 4; k >= 0; k -= 4) {
            c = _mm512_loadu_pd(&f[k]);
            idx = _mm512_sub_pd(idx, _mm512_set1_pd(4));
            __m512d a1 = _mm512_mul_pd(c, idx);
#define CMADD(U, T) _mm512_fmadd_pd(vy, _mm512_permute_pd(U, 0x55), _mm512_fmadd_pd(vx, U, T))
            if (lag)
                sec = CMADD(sec, _mm512_mul_pd(a1, _mm512_sub_pd(idx, _mm512_set1_pd(1))));
            der = CMADD(der, a1);
            val = CMADD(val, c);
#undef CMADD
        }
        Z V[4], A[4], B[4];
        _mm512_storeu_pd(V, val);
        _mm512_storeu_pd(A, der);
        if (lag)
            _mm512_storeu_pd(B, sec);
        v = reduce4(V, z);
        a = reduce4(A, z);
        if (lag)
            b = scale(reduce4(B, z), .5);
        return mul(z, correction(v, a, b, lag, d));
    }
#endif
    for (int j = d - 1; j >= 0; j--) {
        if (lag)
            b = add(mul(z, b), a);
        a = add(mul(z, a), v);
        v = add(mul(z, v), f[j]);
    }
    return correction(v, a, b, lag, d);
}

#include "sweep.h"

/* Coefficients of -x P'(x)/P(x) give inverse power sums. A dominant
   nearest zero makes two consecutive sums a useful ratio. The cutoff
   can miss roots and is never part of an acceptance proof. */
static inline int skip_disk(const Z *f, int d, Z *start, double *rad) {
    enum { k = 10 };
    const double cutoff = .55 * .55;
    *rad = 0.2;
    *start = (Z){0, 0};
    if (sq(f[0]) < 1e-180)
        return 0;
    Z inv = divide((Z){1, 0}, f[0]), a[k + 1];
    for (int j = 1; j <= k; j++) {
        Z u = j <= d ? scale(f[j], -j) : (Z){0, 0};
        for (int i = 1; i < j && i <= d; i++)
            u = sub(u, mul(f[i], a[j - i]));
        a[j] = mul(u, inv);
        if (sq(a[j]) > 1e110)
            return 0;
    }
    double p = 0;
    int deg = k;
    for (int j = k / 2; j <= k; j++)
        if (sq(a[j]) > p) {
            p = sq(a[j]);
            deg = j;
        }
    if (p < cutoff)
        return 1;
    *start = divide(a[deg - 1], a[deg]);
    *rad = pow(p, -.5 / deg);
    if (!(sq(*start) < 1.6 * (*rad) * (*rad)))
        *start = (Z){0, 0};
    return 0;
}

/* With MinGW, libm can use x87 operations even for math.h double.
   The caller and an OpenMP worker may start at different precisions.
   Match them for the proposal only, leaving all exception masks alone. */
#if defined(_WIN32) && defined(__GNUC__) && (defined(__i386__) || defined(__x86_64__))
static inline unsigned short set_x87(void) {
    unsigned short old;
    __asm__ volatile("fnstcw %0" : "=m"(old));
    unsigned short ext = old | 0x300;
    __asm__ volatile("fldcw %0" ::"m"(ext));
    return old;
}
static inline void restore_x87(unsigned short old) { __asm__ volatile("fldcw %0" ::"m"(old)); }
#else
static inline unsigned short set_x87(void) { return 0; }
static inline void restore_x87(unsigned short old) { (void)old; }
#endif
/* Four neighboring Taylor orders share a butterfly. In the real case
   a second group of four is carried in the imaginary lanes. */
typedef struct {
    double x[4], y[4];
} Batch;
/* Fold terms with equal coefficient index modulo m. The central
   strip uses an exponential series centered at n/2. In the two ends
   the recurrence is for exp(-ai) R^l L_l^(-1)(2ai). */
static inline void deposit(int sweep, int ref, Batch *grid, const Z *coeff, int n, int N, int m,
                           int j, int rev, int stride, int h, double R, double a) {
    double ar[LIMIT][CHUNK] = {0}, ai[LIMIT][CHUNK] = {0};
    double vr[CHUNK], vi[CHUNK], w[CHUNK], s[CHUNK], x[CHUNK];
    int end = j + CHUNK <= m ? CHUNK : m - j;
    double inv[LIMIT + 1];
    for (int l = 1; l <= h; l++)
        inv[l] = (a ? R : 1) / l;
    /* Fixed-width columns for the sweep. Share one exponential per block. */
    double ew[CHUNK];
    if (sweep) {
        ew[0] = 1.;
        double phase = a ? exp(-a) : 1.;
        for (int t = 1; t < CHUNK; t++)
            ew[t] = ew[t - 1] * phase;
    }
    for (int b = j; b < N; b += m) {
        int r = b + end <= N ? end : N - b;
        double origin = sweep && a ? exp(-a * b) : 1.;
        if (sweep)
            for (int t = r; t < CHUNK; t++)
                vr[t] = vi[t] = w[t] = s[t] = x[t] = 0;
        for (int t = 0; t < r; t++) {
            int i = b + t;
            vr[t] = coeff[rev ? n - i : i].x;
            if (!ref)
                vi[t] = coeff[rev ? n - i : i].y;
            x[t] = a ? 2 * a * i : R * (i - 0.5 * n);
            w[t] = sweep ? origin * ew[t] : (a ? exp(-a * i) : 1);
            s[t] = 0;
        }
        if (sweep)
            r = CHUNK;
        if (!a) {
            for (int l = 0; l < h; l++) {
                double fac = inv[l + 1];
                for (int t = 0; t < r; t++) {
                    ar[l][t] += w[t] * vr[t];
                    if (!ref)
                        ai[l][t] += w[t] * vi[t];
                    w[t] *= x[t] * fac;
                }
            }
        } else {
            for (int l = 0; l < h; l++) {
                double fac = inv[l + 1], q = R * (l - 1);
                for (int t = 0; t < r; t++) {
                    double u = w[t];
                    ar[l][t] += u * vr[t];
                    if (!ref)
                        ai[l][t] += u * vi[t];
                    w[t] = ((2. * l - x[t]) * u - q * s[t]) * fac;
                    s[t] = u;
                }
            }
        }
    }
    if (ref) {
        for (int l = 0; l < h; l += 8) {
            Batch *g = grid + (size_t)(l / 8) * stride + j;
            for (int i = 0; i < end; i++) {
                for (int u = 0; u < 4; u++) {
                    g[i].x[u] = ar[l + u][i];
                    g[i].y[u] = ar[l + 4 + u][i];
                }
            }
        }
        return;
    }
    for (int l = 0; l < h; l += 4) {
        Batch *g = grid + (size_t)(l / 4) * stride + j;
        for (int i = 0; i < end; i++) {
            for (int u = 0; u < 4; u++) {
                g[i].x[u] = ar[l + u][i];
                g[i].y[u] = ai[l + u][i];
            }
        }
    }
}
static inline void butterfly(Batch *restrict a, Batch *restrict b, Z z) {
    for (int j = 0; j < 4; j++) {
        double x = a->x[j], y = a->y[j], u = b->x[j], v = b->y[j];
        a->x[j] = x + u;
        a->y[j] = y + v;
        b->x[j] = (x - u) * z.x - (y - v) * z.y;
        b->y[j] = (x - u) * z.y + (y - v) * z.x;
    }
}

static inline void radix4(Batch *restrict a, Batch *restrict b, Batch *restrict c,
                          Batch *restrict d, Z u, Z v, Z w, int phase) {
    for (int j = 0; j < 4; j++) {
        double ax = a->x[j] + c->x[j], ay = a->y[j] + c->y[j];
        double bx = b->x[j] + d->x[j], by = b->y[j] + d->y[j];
        double cx = a->x[j] - c->x[j], cy = a->y[j] - c->y[j];
        double dx = d->y[j] - b->y[j], dy = b->x[j] - d->x[j];
        Z t = {ax - bx, ay - by}, r = {cx + dx, cy + dy}, s = {cx - dx, cy - dy};
        if (phase) {
            t = mul(t, v);
            r = mul(r, u);
            s = mul(s, w);
        }
        a->x[j] = ax + bx;
        a->y[j] = ay + by;
        b->x[j] = t.x;
        b->y[j] = t.y;
        c->x[j] = r.x;
        c->y[j] = r.y;
        d->x[j] = s.x;
        d->y[j] = s.y;
    }
}

/* Positive-sign decimation in frequency, leaving bit-reversed order.
   Recurse on large subarrays to keep the later stages in cache. */
static void fft(Batch *restrict a, int m, const Z *restrict w, int full) {
    int l = m;
    for (; l >= 4; l /= 4) {
        int h = l / 4, s = full / l;
        for (int b = 0; b < m; b += l) {
            Batch *r = a + b;
            if (l == 4) {
                Z one = {1, 0};
                radix4(r, r + 1, r + 2, r + 3, one, one, one, 0);
                continue;
            }
            for (int j = 0; j < h; j++, r++)
                radix4(r, r + h, r + 2 * h, r + 3 * h, w[s * j], w[2 * s * j], w[3 * s * j], 1);
        }
        if (l >= 4096) {
            for (int b = 0; b < m; b += h)
                fft(a + b, h, w, full);
            return;
        }
    }
    if (l > 1)
        for (int b = 0; b < m; b += 2)
            butterfly(a + b, a + b + 1, (Z){1., 0});
}
/* Use a disposable low order copy for discovery. Refine each point
   against the entire, unchanged local model. No deflation of the input. */
static int scan(const Z *g, int d, int v, Z *out, uint64_t *stats) {
    Z f[LIMIT];
    memcpy(f, g, (v + 1) * sizeof(Z));
    int c = 0;
    for (int l = v; l >= 1; l--) {
        stats[0]++;
        Z z = {0, 0};
        double r;
        if (skip_disk(f, l, &z, &r))
            break;
        stats[1]++;
        int solved = 0;
        for (int a = 0; a <= 14; a++) {
            if (a > 0) {
                double theta = 2.3999632297286533 * a;
                z = (Z){r * cos(theta), r * sin(theta)};
            }
            for (int t = 0; t < 11; t++) {
                Z dz = step(f, l, z, 1);
                z = sub(z, dz);
                stats[2]++;
                if (!(sq(z) < 2.0))
                    break;
                if (sq(dz) < 1e-15) {
                    solved = 1;
                    break;
                }
            }
            if (solved)
                break;
            if (r > 1.05 && a >= 2)
                break;
        }
        if (!solved) {
            stats[4]++;
            break;
        }
        Z a = f[l];
        for (int j = l - 1; j >= 0; j--) {
            Z u = add(f[j], mul(z, a));
            f[j] = a;
            a = u;
        }
        if (sq(z) > 1.04)
            continue;
        for (int t = 0; t < 6; t++) {
            Z dz = step(g, d, z, 0);
            z = sub(z, dz);
            stats[3]++;
            if (sq(dz) < 1e-26)
                break;
        }
        if (sq(z) < 1.00001)
            out[c++] = z;
    }
    return c;
}

/* Each high part is quantized to a multiple of 2^-26 so the two leading
   products and their sum/difference are exact in binary64. */
static inline Z coarse(Z t) {
    return (Z){nearbyint(t.x * 0x1p26) * 0x1p-26, nearbyint(t.y * 0x1p26) * 0x1p-26};
}

/* Compensated half angles, followed by binary doubling of the table.
   The FFT needs only the high part. Keep the residual for final output. */
static void angles(Z *w, Z *lo, int full) {
    Z high[26], tail[26];
    high[0] = (Z){1, 0};
    high[1] = (Z){-1, 0};
    high[2] = (Z){0, 1};
    tail[0] = tail[1] = tail[2] = (Z){0, 0};
    int s = 2;
    while ((1 << s) < full) {
        Z c = high[s], u = tail[s];
        double h = .5 * (1 + c.x), e = .5 * (((1. - 2 * h) + c.x) + u.x);
        double d = sqrt(h), dl = (fma(-d, d, h) + e) / (2 * d);
        double g = (.5 * c.y) / d, gl = (fma(-g, d, .5 * c.y) + (.5 * u.y - g * dl)) / d;
        ++s;
        high[s] = (Z){d, g};
        tail[s] = (Z){dl, gl};
    }
    w[0] = (Z){1, 0};
    lo[0] = (Z){0, 0};
    for (int b = 1; b < full; b *= 2, s--) {
        Z x = coarse(high[s]), u = add(sub(high[s], x), tail[s]);
        for (int j = 0; j < b; j++) {
            Z p = mul(w[j], x), q = add(mul(lo[j], x), mul(add(w[j], lo[j]), u));
            w[b + j] = coarse(add(p, q));
            lo[b + j] = add(sub(p, w[b + j]), q);
        }
    }
    for (int j = 0; j < full; j++) {
        Z h = add(w[j], lo[j]);
        lo[j] = add(sub(w[j], h), lo[j]);
        w[j] = h;
    }
}

/* Form W + W*expm1(x+iy) to preserve small corrections near |z|=1.
   An outside tile returns the reciprocal of the modeled point. */
static inline Z point(double x, double y, int idx, int rev, const Z *w, const Z *lo) {
    if (rev)
        x = -x;
    Z h = w[idx], res;
    if (fabs(x) + fabs(y) < 0x1p-9) {
        Z z = {x, y}, t = {1. / 720, 0};
        t = add((Z){1. / 120, 0}, mul(z, t));
        t = add((Z){1. / 24, 0}, mul(z, t));
        t = add((Z){1. / 6, 0}, mul(z, t));
        t = add((Z){.5, 0}, mul(z, t));
        t = add((Z){1, 0}, mul(z, t));
        res = add(h, add(lo[idx], mul(h, mul(z, t))));
    } else if (fabs(x) < .25) {
        double r = exp(x), s = sin(.5 * y);
        res = add(h, add(lo[idx], mul(h, (Z){expm1(x) - 2 * r * s * s, r * sin(y)})));
    } else
        res = scale(mul(h, (Z){cos(y), sin(y)}), exp(x));
    if (rev)
        res.y = -res.y;
    return res;
}

static unsigned reverse(unsigned j, int m) {
    unsigned x = 0;
    for (; m > 1; m >>= 1, j >>= 1)
        x = 2 * x + (j & 1);
    return x;
}

#include "clusters.h"
#include "edge_peaks.h"

/* Test membership in a half-open chart after local refinement. */
static inline int chart_point(int sweep, const Z *w, const Z *lo, int full, int j, int m,
                              int rev, double a, double R, double r0, Z root, Z *result,
                              double left, double right) {
    Z z = scale(root, R);
    if (a)
        z = scale(divide(add((Z){1, 0}, z), sub((Z){1, 0}, z)), -a);
    if (!(z.y >= left && z.y < right))
        return 0;
    if (a ? !(z.x <= -r0 && z.x > -(sweep ? SWEEP_GROW : 4) * r0) : !(fabs(z.x) < r0))
        return 0;
    Z y = point(z.x, z.y, j * (full / m), rev, w, lo);
    if (!isfinite(y.x) || !isfinite(y.y))
        return 0;
    *result = y;
    return 1;
}

static int place(int sweep, const Z *w, const Z *lo, int full, Batch *grid, int i, int j, int m,
                 int stride, int h, int rev, int ref, double a, double R, double r0, const Z *out,
                 int len) {
    int r = 0;
    for (int t = 0; t < len; t++) {
        Z y;
        if (!chart_point(sweep, w, lo, full, j, m, rev, a, R, r0, out[t], &y,
                         -(TURN * .5) / m, (TURN * .5) / m))
            continue;
        if (ref && r >= h / 2)
            return -1;
        if (ref && i <= 1 && fabs(y.y) <= 1e-15 * fabs(y.x))
            y.y = 0;
        Batch *p = grid + (size_t)(r / 4) * stride + i;
        p->x[r % 4] = y.x;
        p->y[r % 4] = y.y;
        r++;
    }
    return r;
}

static int emit(int sweep, int power, const Z *w, const Z *lo, int full, Batch *grid, int i, int m,
                int stride, int h, int v, int rev, int ref, double a, double R, double r0,
                uint64_t *stats) {
    int j = reverse(i, m);
    Z g[LIMIT], out[LIMIT];
    /* Only the owner writes. The reflected row is read-only, except at
       j=0 or j=m/2 where the same worker owns both reads and the write. */
    if (ref && j > m / 2)
        return 0;
    if (ref) {
        int twin = reverse((m - j) & (m - 1), m);
        for (int l = 0; l < h; l += 8) {
            const Batch *b = grid + (size_t)(l / 8) * stride + i;
            const Batch *c = grid + (size_t)(l / 8) * stride + twin;
            for (int u = 0; u < 4; u++) {
                g[l + u] = (Z){.5 * (b->x[u] + c->x[u]), .5 * (b->y[u] - c->y[u])};
                g[l + 4 + u] = (Z){.5 * (b->y[u] + c->y[u]), .5 * (c->x[u] - b->x[u])};
            }
        }
    } else
        for (int l = 0; l < h; l++) {
            const Batch *b = grid + (size_t)(l / 4) * stride + i;
            g[l] = (Z){b->x[l % 4], b->y[l % 4]};
        }
    int len = sweep        ? sweep_scan(g, h - 1, v, out, stats, r0, TURN * .5 / m, a, R)
              : power == 1 ? scan(g, h - 1, v, out, stats)
                           : power_scan(g, h - 1, out, stats, power);
    return place(sweep, w, lo, full, grid, i, j, m, stride, h, rev, ref, a, R, r0, out, len);
}

#if defined(__AVX512F__) && defined(__GNUC__) && !defined(CERTIFIED_ROOTS_SCALAR_SWEEP)
#define SWEEP_BATCH 1
#include "sweep8.h"
#endif

/* Keep the two spare slots behind a distinct export. The original ABI
 * accepts buffers of exactly n points. */
#ifdef CERTIFIED_ROOTS_SPARE
#ifndef CERTIFIED_ROOTS_SHORT_SWEEP
#error "CERTIFIED_ROOTS_SPARE requires CERTIFIED_ROOTS_SHORT_SWEEP"
#endif
#define SPARE_POINTS 2

/* The moment estimates can lose several digits to cancellation. Use the
 * whole polynomial on at most two points, without division by a factor.
 * Reverse if direct evaluation might overflow. */
static Z polish(const Z *a, int n, Z z) {
    const Z one = {1, 0};
    const int reverse = sq(z) > 1. + 120. / n;
    if (reverse)
        z = divide(one, z);
    for (int pass = 0; pass < 2; ++pass) {
        Z h;
        if (reverse) {
            Z f = a[0], df = {0, 0};
            for (int j = 1; j <= n; ++j) {
                df = add(mul(z, df), f);
                f = add(mul(z, f), a[j]);
            }
            h = correction(f, df, (Z){0, 0}, 0, n);
        } else {
            h = step(a, n, z, 0);
        }
        if (!(sq(h) < 1. / ((double)n * n)))
            break;
        z = sub(z, h);
        if (sq(h) < 1e-30)
            break;
    }
    return reverse ? divide(one, z) : z;
}

API int certified_roots_hint_polish(const Z *a, int n, Z *hints, int count, int ref) {
    if (!a || !hints || n < 1024 || n > (1 << 20) || count < 1 || count > SPARE_POINTS ||
        (ref != 0 && ref != 1))
        return -3;
    int pair = ref && count == 2 && hints[0].x == hints[1].x && hints[0].y == -hints[1].y;
    for (int i = 0; i < count; ++i) {
        Z y = pair && i ? (Z){hints[0].x, -hints[0].y} : polish(a, n, hints[i]);
        if (!isfinite(y.x) || !isfinite(y.y))
            return -2;
        hints[i] = y;
    }
    return 0;
}
#else
#define SPARE_POINTS 0
#endif

/* Return the proposed count, even if it exceeds the output extent.
 * On a negative result ignore the entire list. The nine counters record
 * five scan totals, FFT work, heap size, owned cells and team size. */
static int tile_run(int sweep, int power, const Z *coeff, int n, Z *out, int ref, int threads,
                    uint64_t *stats) {
    if (power < 1 || power > 4 || !coeff || !out || !stats || n < (sweep ? 1024 : 4096) ||
        n > (1 << 20) || (ref != 0 && ref != 1) || threads < 1 || threads > 64 || n % power)
        return -3;
    memset(stats, 0, 9 * sizeof(*stats));
    int full = 1;
    while (full * 4 < n)
        full *= 2;
    /* All side grids in a sweep have m <= full/2, so 64*(m+4)
       fits in 40*(full+4) even at the minimum supported degree. */
#ifdef CERTIFIED_ROOTS_SHORT_SWEEP
    /* The short variant only exposes the single-root sweep. A deeper
       grid gets 64 terms only when m <= full/4. */
    const int capacity = 32 / (ref ? 8 : 4);
#else
    const int capacity = (sweep ? SWEEP_CENTER : 48) / (ref ? 8 : 4);
#endif
    const size_t grid_bytes = (size_t)capacity * (full + 4) * sizeof(Batch);
    const size_t angle_bytes = (size_t)2 * full * sizeof(Z);
    const size_t count_bytes = (size_t)full * sizeof(int);
    stats[6] = grid_bytes + angle_bytes + count_bytes;
    stats[8] = 1;
    Batch *grid = malloc(grid_bytes);
    Z *w = malloc(angle_bytes);
    int *counts = malloc(count_bytes);
    const int output_limit = n + SPARE_POINTS;
    int total = 0;
    if (!grid || !w || !counts) {
        total = -1;
        goto finish;
    }
    angles(w, w + full, full);

    /* Each side band covers [r0,grow*r0) in both orientations.
       Its Cayley radius is the larger of the two endpoint values. */
    int m = full;
    int grow = sweep ? SWEEP_GROW : 4;
    double r0 = (sweep ? 2.85 : 3.25) / full;
    for (int ring = 0;; ring++) {
#ifdef CERTIFIED_ROOTS_SHORT_SWEEP
        int height = (ring && m < 512 && m * 4 <= full) ? SWEEP_SIDE : 32;
#else
        int height = sweep ? (ring ? SWEEP_SIDE : SWEEP_CENTER) : 48;
#endif
        int batches = height / (ref ? 8 : 4);
        double a = ring ? (sweep ? 2.7 : 2.) * r0 : 0.;
        if (a >= 40.)
            break;
        double t = (TURN * .5) / m, R;
        if (!a)
            R = hypot(t, r0);
        else if (sweep) {
            double u = t / r0;
            R = fmax(hypot(2.7 - 1., u) / hypot(2.7 + 1., u),
                     hypot(2.7 - SWEEP_GROW, u) / hypot(2.7 + SWEEP_GROW, u));
        } else
            R = hypot(.5, t / a) / hypot(1.5, t / a);
        int v = a ? 17 : 11 + (int)(.5 + (sweep ? 4.25 : 5.) * n / full);
        int stride = m + 4;
        double depth = sweep ? 105. : 110.;
        int N = (a && depth / a < n) ? 1 + (int)(depth / a) : n + 1;
        int width = 1;
#ifdef SWEEP_BATCH
#ifdef CERTIFIED_ROOTS_SHORT_SWEEP
        if (height == 32 && m >= 512)
#else
        if (sweep && !ring)
#endif
            width = ref ? 16 : 8;
#endif
#ifdef _OPENMP
        int team = m > 128 ? threads : 1;
#endif
        for (int rev = 0; rev <= (ring != 0); rev++) {
            stats[7] += ref ? m / 2 + 1 : m;
            for (int l = m; l > 1; l /= 2)
                stats[5] += (uint64_t)2 * batches * m;
#ifdef _OPENMP
#pragma omp parallel num_threads(team)
#endif
            {
                unsigned short orig = set_x87();
                uint64_t mine[5] = {0};
#ifdef _OPENMP
#pragma omp single nowait
                {
                    int actual = omp_get_num_threads();
                    if ((uint64_t)actual > stats[8])
                        stats[8] = (uint64_t)actual;
                }
#pragma omp for
#endif
                for (int j = 0; j < m; j += CHUNK) {
                    if (sweep) {
                        if (ref)
                            deposit(1, 1, grid, coeff, n, N, m, j, rev, stride, height, R, a);
                        else
                            deposit(1, 0, grid, coeff, n, N, m, j, rev, stride, height, R, a);
                    } else {
                        if (ref)
                            deposit(0, 1, grid, coeff, n, N, m, j, rev, stride, height, R, a);
                        else
                            deposit(0, 0, grid, coeff, n, N, m, j, rev, stride, height, R, a);
                    }
                }
#ifdef _OPENMP
#pragma omp for
#endif
                for (int l = 0; l < batches; l++)
                    fft(grid + (size_t)l * stride, m, w, full);
#ifdef _OPENMP
#pragma omp for
#endif
                for (int i = 0; i < m; i += width) {
#ifdef SWEEP_BATCH
                    if (width > 1) {
                        sweep_eight(w, w + full, grid, i, m, stride, v, ref, R, r0, mine, counts,
                                    height, full, a, rev);
                        continue;
                    }
#endif
                    counts[i] = emit(sweep, power, w, w + full, full, grid, i, m, stride, height, v,
                                     rev, ref, a, R, r0, mine);
                }
                restore_x87(orig);
#ifdef _OPENMP
#pragma omp critical(certified_roots_tile_totals)
#endif
                for (int j = 0; j < 5; j++)
                    stats[j] += mine[j];
            }
#ifdef CERTIFIED_ROOTS_SHORT_SWEEP
            /* The low bits of a reversed index identify an angular sector.
               An eight-bit counting pass groups points sharing cached samples.
               The members of a conjugate pair remain adjacent. */
            int mask = (m < 256 ? m : 256) - 1;
            int write_at[256] = {0};
            for (int i = 0; i < m; ++i) {
                if (counts[i] < 0) {
                    total = -2;
                    goto finish;
                }
                write_at[i & mask] += counts[i] * (1 + (ref && i > 1));
            }
            int end = total;
            for (int j = 0; j <= mask; ++j) {
                int begin = end;
                end += write_at[j];
                write_at[j] = begin;
            }
#endif
            /* Stable within each sector, independent of the team size. */
            for (int i = 0; i < m; i++) {
#ifdef CERTIFIED_ROOTS_SHORT_SWEEP
                total = write_at[i & mask];
#else
                if (counts[i] < 0) {
                    total = -2;
                    goto finish;
                }
#endif
                for (int r = 0; r < counts[i]; r++) {
                    const Batch *p = grid + (size_t)(r / 4) * stride + i;
                    Z z = {p->x[r % 4], p->y[r % 4]};
                    if (total < output_limit)
                        out[total] = z;
                    total++;
                    if (ref && i > 1) {
                        if (total < output_limit)
                            out[total] = (Z){z.x, -z.y};
                        total++;
                    }
                }
#ifdef CERTIFIED_ROOTS_SHORT_SWEEP
                write_at[i & mask] = total;
#endif
            }
#ifdef CERTIFIED_ROOTS_SHORT_SWEEP
            total = end;
#endif
        }
        if (ring) {
            r0 *= grow;
            m = m / grow < 4 ? 4 : m / grow;
        } else if (sweep)
            m /= 2;
    }
finish:
    free(grid);
    free(w);
    free(counts);
    return total;
}

#ifndef CERTIFIED_ROOTS_SHORT_SWEEP
API int certified_roots_tile_propose(const Z *coeff, int n, Z *out, int ref, int threads, uint64_t *stats) {
    return tile_run(0, 1, coeff, n, out, ref, threads, stats);
}
API int certified_roots_tile_clusters(const Z *coeff, int n, Z *out, int ref, int threads, uint64_t *stats,
                            int power) {
    return tile_run(0, power, coeff, n, out, ref, threads, stats);
}

#endif

#ifdef CERTIFIED_ROOTS_SPARE
API int certified_roots_tile_sweep_spare(const Z *coeff, int n, Z *out, int ref, int threads, uint64_t *stats,
                               int slots) {
    if (n < 1024 || n > (1 << 20) || slots < n + SPARE_POINTS)
        return -3;
#else
API int certified_roots_tile_sweep(const Z *coeff, int n, Z *out, int ref, int threads, uint64_t *stats) {
#endif
    return tile_run(1, 1, coeff, n, out, ref, threads, stats);
}
