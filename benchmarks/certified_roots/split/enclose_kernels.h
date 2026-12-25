/* Compensated kernels shared by Enclose and Focus. Strict binary64,
 * with explicit FMA only. */
#ifndef CERTIFIED_ROOTS_ENCLOSE_KERNELS_H
#define CERTIFIED_ROOTS_ENCLOSE_KERNELS_H
#include <float.h>
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "strict_fma.h"
#if defined(__AVX512F__) && (defined(__GNUC__) || defined(__clang__)) && !defined(CERTIFIED_ROOTS_PLAIN)
#include <immintrin.h>
#ifdef _WIN32
typedef __m512d_u V;
#else
typedef __m512d V;
#endif
#define LANES 8
#define VFMA(a, b, c) _mm512_fmadd_pd((a), (b), (c))
#define SPLAT(a) _mm512_set1_pd(a)
#else
typedef double V;
#define LANES 1
#define VFMA(a, b, c) strict_fma((a), (b), (c))
#define SPLAT(a) (a)
#endif
#ifdef _OPENMP
#include <omp.h>
#endif
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
#if defined(__FAST_MATH__) || DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024 || FLT_EVAL_METHOD != 0
#error "requires strict binary64 arithmetic"
#endif
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC optimize("fp-contract=off")
#elif defined(__clang__)
#pragma clang fp contract(off)
#endif

typedef struct {
    double x, y;
} Z;
typedef struct {
    double h, l;
} D;
typedef struct {
    D x, y;
} C;
typedef struct {
    V h, l;
} P;
typedef struct {
    P x, y;
} B;
_Static_assert(sizeof(C) == 4 * sizeof(double), "unexpected padding");
_Static_assert(sizeof(Z) == 2 * sizeof(double), "unexpected padding");

static inline D line(double a) { return (D){a, 0.}; }
static inline D neg(D a) { return (D){-a.h, -a.l}; }
static inline D sum(double a, double b) {
    double h = a + b, t = h - a;
    return (D){h, (a - (h - t)) + (b - t)};
}
static inline D plus(D a, D b) {
    D y = sum(a.h, b.h);
    return sum(y.h, y.l + (a.l + b.l));
}
static inline D times(D a, D b) {
    double h = a.h * b.h;
    return sum(h, strict_fma(a.h, b.l, strict_fma(a.l, b.h, strict_fma(a.h, b.h, -h))));
}
static inline D by(D a, double b) {
    double h = a.h * b;
    return sum(h, strict_fma(a.l, b, strict_fma(a.h, b, -h)));
}
static inline D inverse(D a) {
    double x = 1. / a.h;
    return sum(x, x * strict_fma(-x, a.l, strict_fma(-x, a.h, 1.)));
}
static inline C add(C a, C b) { return (C){plus(a.x, b.x), plus(a.y, b.y)}; }
static inline C mul(C a, C b) {
    return (C){plus(times(a.x, b.x), neg(times(a.y, b.y))), plus(times(a.x, b.y), times(a.y, b.x))};
}
static inline C scale(C a, D s) { return (C){times(a.x, s), times(a.y, s)}; }
static inline C inverse_c(C a) {
    return scale((C){a.x, neg(a.y)}, inverse(plus(times(a.x, a.x), times(a.y, a.y))));
}
static inline C with(Z z) { return (C){line(z.x), line(z.y)}; }
static inline Z mainpart(C z) { return (Z){z.x.h, z.y.h}; }
static inline double mass(Z a) { return fabs(a.x) + fabs(a.y); }
static inline Z zdiv(Z a, Z b) {
    double f = 1. / (b.x * b.x + b.y * b.y);
    return (Z){(a.x * b.x + a.y * b.y) * f, (a.y * b.x - a.x * b.y) * f};
}
static inline C one(void) { return (C){{1., 0.}, {0., 0.}}; }

enum { MID = 80, SIDE = 144, CHARTS = 11 };
typedef struct {
    D inv[SIDE + 1];
} Tables;

/* |z| <= 1/8. Terms through degree 20 inclusive. */
static inline C tinyexp(C z, const Tables *tab) {
    C y = one();
    for (int i = 20; i >= 1; --i)
        y = add(one(), scale(mul(z, y), tab->inv[i]));
    return y;
}
static C exponential(C z, int count, const Tables *tab) {
    C y = tinyexp(scale(z, line(ldexp(1., -count))), tab);
    for (int j = 0; j < count; ++j)
        y = mul(y, y);
    return y;
}
/* Table entry j approximates the positive m-th root of unity with index j.
   Use binary doubling to keep every path short. */
static inline void twiddles(C *w, int m, const Tables *tab) {
    const D pi = {0x1.921fb54442d18p+1, 0x1.1a62633145c07p-53};
    w[0] = one();
    for (int b = 1; b < m; b *= 2) {
        C t = exponential((C){line(0), by(pi, 2. * b / m)}, 5, tab);
        for (int i = 0; i < b; ++i)
            w[i + b] = mul(w[i], t);
    }
}
static inline P pzero(void) {
    V z = SPLAT(0.);
    return (P){z, z};
}
static inline P pack(D a) { return (P){SPLAT(a.h), SPLAT(a.l)}; }
static inline P pneg(P a) { return (P){-a.h, -a.l}; }
static inline P psum(V a, V b) {
    V h = a + b, t = h - a;
    return (P){h, (a - (h - t)) + (b - t)};
}
static inline P padd(P a, P b) {
    P c = psum(a.h, b.h);
    c.l += (a.l + b.l);
    return c;
}
static inline P psub(P a, P b) { return padd(a, pneg(b)); }
static inline P pmul(P a, P b) {
    V h = a.h * b.h;
    return (P){h, VFMA(a.h, b.l, VFMA(a.l, b.h, VFMA(a.h, b.h, -h)))};
}
static inline P pby(P a, V b) {
    V h = a.h * b;
    return (P){h, VFMA(a.l, b, VFMA(a.h, b, -h))};
}
static inline P norm(P a) { return psum(a.h, a.l); }
static inline B bplus(B a, B b) { return (B){padd(a.x, b.x), padd(a.y, b.y)}; }
static inline B bminus(B a, B b) { return (B){psub(a.x, b.x), psub(a.y, b.y)}; }
static inline B rotate(B a, C w) {
    P wr = pack(w.x), wi = pack(w.y);
    return (B){psub(pmul(a.x, wr), pmul(a.y, wi)), padd(pmul(a.x, wi), pmul(a.y, wr))};
}
static inline void part(D *v, P a) {
#if LANES == 8
    for (int i = 0; i < 8; ++i)
        v[i] = (D){a.h[i], a.l[i]};
#else
    v[0] = (D){a.h, a.l};
#endif
}
static inline V loadv(const double *v) {
    V z;
    memcpy(&z, v, sizeof(z));
    return z;
}
static inline P gather(const D *v) {
    double x[LANES], y[LANES];
    for (int t = 0; t < LANES; ++t) {
        x[t] = v[t].h;
        y[t] = v[t].l;
    }
    return (P){loadv(x), loadv(y)};
}

/* Use one packet per set of consecutive Taylor orders. */
static inline void fourier(B *restrict f, int m, const C *restrict w, int full) {
    for (int s = m; s > 1; s >>= 1) {
        int h = s / 2, step = full / s;
        for (int b = 0; b < m; b += s) {
            B x = f[b], y = f[b + h];
            f[b] = bplus(x, y);
            f[b + h] = bminus(x, y);
            for (int i = b + 1; i < b + h; ++i) {
                B a = f[i], v = f[i + h];
                f[i] = bplus(a, v);
                f[i + h] = rotate(bminus(a, v), w[step * (i - b)]);
            }
        }
        if (s >= 512) {
            for (int j = 0; j < m; j += h)
                fourier(f + j, h, w, full);
            return;
        }
    }
}
static inline unsigned bitrev(unsigned x, unsigned m) {
    x = ((x & 0x55555555u) << 1) | ((x >> 1) & 0x55555555u);
    x = ((x & 0x33333333u) << 2) | ((x >> 2) & 0x33333333u);
    x = ((x & 0x0f0f0f0fu) << 4) | ((x >> 4) & 0x0f0f0f0fu);
    x = ((x & 0x00ff00ffu) << 8) | ((x >> 8) & 0x00ff00ffu);
    x = (x << 16) | (x >> 16);
    return x >> (32 - __builtin_ctz(m));
}

/* Transpose a fold of LANES directions to LANES orders. In the real
   center pack two adjacent orders. On the real sides pack both ends. */
static inline void put(B *grid, int i, const P *r, const P *s) {
    D a[LANES][LANES], b[LANES][LANES];
    for (int j = 0; j < LANES; ++j) {
        part(a[j], r[j]);
        part(b[j], s[j]);
    }
    for (int j = 0; j < LANES; ++j) {
        D u[LANES], v[LANES];
        for (int t = 0; t < LANES; ++t) {
            u[t] = a[t][j];
            v[t] = b[t][j];
        }
        grid[i + j] = (B){gather(u), gather(v)};
    }
}
typedef struct {
    Z x;
    int j, reverse, at, pair;
} Guess;
typedef struct {
    V x, y;
} W;
static inline W basic(W a, W b, W c) {
    return (W){VFMA(-a.y, b.y, VFMA(a.x, b.x, c.x)), VFMA(a.y, b.x, VFMA(a.x, b.y, c.y))};
}
static inline B hh(B a, W b, B c) {
    P x = psub(pby(a.x, b.x), pby(a.y, b.y));
    P y = padd(pby(a.x, b.y), pby(a.y, b.x));
    return (B){padd(c.x, x), padd(c.y, y)};
}
static inline W top(B a) { return (W){a.x.h, a.y.h}; }
static inline int supported(void) {
    volatile double x = 0x1p-1022, y = x * .5;
    return fegetround() == FE_TONEAREST && y + y == x;
}

#endif
