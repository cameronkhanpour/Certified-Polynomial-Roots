#ifndef POLYROOTS_ORBIT_CHECK_H
#define POLYROOTS_ORBIT_CHECK_H

#include "packed_check.h"
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdint.h>

/* A complete coefficient check for H(z)(z^m-c), c = +/-1 or +/-i.
 * Only the small cofactor needs a product tree. Membership in the
 * orbit is insufficient without the angular separation and winding
 * tests. */
#if defined(__SIZEOF_INT128__) && !defined(__FAST_MATH__) && !defined(POLYROOTS_NO_ORBIT_CHECK)
#define POLYROOTS_HAVE_ORBIT 1
#define ORBIT_UNIT (INT64_C(1) << 61)
typedef __int128 OrbitInt;
typedef unsigned __int128 OrbitNat;
typedef struct { int64_t x, y; } OrbitPoint;

/* Inputs have components bounded by 2 in modulus. Before scaling,
 * each signed sum of products is bounded by 8 * 2^122. */
static int orbit_mul(OrbitPoint *out, OrbitPoint a, OrbitPoint b) {
    OrbitInt x = ((OrbitInt)a.x*b.x - (OrbitInt)a.y*b.y) / ORBIT_UNIT;
    OrbitInt y = ((OrbitInt)a.x*b.y + (OrbitInt)a.y*b.x) / ORBIT_UNIT;
    if (x > 2*ORBIT_UNIT || x < -2*ORBIT_UNIT ||
        y > 2*ORBIT_UNIT || y < -2*ORBIT_UNIT) return 0;
    *out = (OrbitPoint){(int64_t)x, (int64_t)y};
    return 1;
}

static OrbitPoint orbit_fixed(cpx z) {
    return (OrbitPoint){(int64_t)(z.re*0x1p61), (int64_t)(z.im*0x1p61)};
}

static int orbit_close(cpx z) {
    return fabs(z.re) <= 2 && fabs(z.im) <= 2;
}

static uint64_t orbit_abs(int64_t x) {
    return x < 0 ? (uint64_t)-x : (uint64_t)x;
}

/* Twice an upper bound on the maximum squared cofactor multiplier
 * over all prefixes, suffixes and the complete row. */
static int orbit_weight(int r, const cpx *a) {
    int w = 0;
    for (int reverse = 0; reverse < 2; ++reverse) {
        double peak = 0;
        for (int j = 0; j <= r; ++j) {
            cpx v = a[reverse ? r-j : j];
            peak = fmax(peak, fmax(fabs(v.re), fabs(v.im)));
            int score = 0;
            for (int k = 0; k <= j; ++k) {
                v = a[reverse ? r-k : k];
                double x = fmax(fabs(v.re), fabs(v.im));
                if (x) score += (x <= DBL_MAX*0.5 && 2*x <= peak) ? 1 : 2;
            }
            if (score > w) w = score;
        }
    }
    /* All coefficients, including zeros, count in the 2-norm bound. */
    return w > r+1 ? w : r+1;
}

/* Return ceil(sqrt(v/d)) for v/d < 2^102 and 0 < d < 2^24. */
static uint64_t orbit_ceil_sqrt(OrbitNat v, int d) {
    uint64_t lo = 0, hi = UINT64_C(1) << 51;
    while (hi-lo > 1) {
        uint64_t j = (lo+hi)/2;
        if ((OrbitNat)j*j*d < v) lo = j;
        else hi = j;
    }
    return hi;
}

/* Identify two disjoint coefficient rows. Ratios are tested exactly
 * by sign changes and exchanges of real and imaginary components. */
static int orbit_equation(cpx low, cpx high, int u) {
    switch (u) {
    case 0: return low.re == -high.re && low.im == -high.im;
    case 1: return low.re ==  high.im && low.im == -high.re;
    case 2: return low.re ==  high.re && low.im ==  high.im;
    default:return low.re == -high.im && low.im ==  high.re;
    }
}

static int orbit_shape(int n, const cpx *a, int *phase) {
    if (n < 16 || n >= (1L << 23) || a[n/2].re || a[n/2].im) return 0;
    if (!a[0].re && !a[0].im) return 0;
    volatile double tiny = 0x1p-1022;
    volatile double half = tiny*0.5;
    if (fegetround() != FE_TONEAREST || half*2 != tiny) return 0;
    int m = n/2+1;
    while (m < n && !a[m].re && !a[m].im) ++m;
    int r = n-m;
    if (r > 64) return 0;
    for (int j = r+1; j < m; ++j)
        if (a[j].re || a[j].im) return 0;
    int u = 0;
    while (u < 4 && !orbit_equation(a[0], a[m], u)) ++u;
    if (u == 4) return 0;
    for (int j = 1; j <= r; ++j)
        if (!orbit_equation(a[j], a[m+j], u)) return 0;
    *phase = u;
    return m;
}

static int orbit_check(int n, const cpx *a, const cpx *z,
                       double tol, PolyRootsBounds *out) {
    int u;
    int m = orbit_shape(n, a, &u);
    if (!m) return 0;
    int r = n-m;

    /* Match the output order of the lift. An arbitrary permutation
     * which fails these tests can still pass the general verifier. */
    double nh = 0., eh = 0.;
    if (r && (polyroots_bound_product(r, a+m, z, 192, &nh, &eh) ||
              nh > tol || eh > tol)) return 0;
    z += r;
    static const OrbitPoint target[4] = {
        {ORBIT_UNIT,0}, {0,ORBIT_UNIT}, {-ORBIT_UNIT,0}, {0,-ORBIT_UNIT}
    };
    int lead = 1, wraps = 0;
    OrbitInt sep = (OrbitInt)ORBIT_UNIT * ORBIT_UNIT / 16;
    while (lead <= m/2) {
        lead *= 2;
        sep >>= 1;
    }
    OrbitNat sum = 0;
    if (!orbit_close(z[m-1])) return 0;
    OrbitPoint prev = orbit_fixed(z[m-1]);
    for (int j = 0; j < m; ++j) {
        if (!orbit_close(z[j])) return 0;
        OrbitPoint v = orbit_fixed(z[j]), w = v;
        if ((OrbitInt)prev.x*v.y - (OrbitInt)prev.y*v.x <= sep) return 0;
        wraps += z[j ? j-1 : m-1].im < 0 && z[j].im >= 0;
        prev = v;
        for (int b = lead/2; b; b /= 2) {
            if (!orbit_mul(&w, w, w)) return 0;
            if ((m & b) && !orbit_mul(&w, w, v)) return 0;
        }
        uint64_t dx = orbit_abs(w.x-target[u].x);
        uint64_t dy = orbit_abs(w.y-target[u].y);
        uint64_t err = 16*(uint64_t)m;
        if (dx+dy+err > (UINT64_C(1) << 47)) return 0;
        dx += err;
        dy += err;
        sum += (OrbitNat)dx*dx + (OrbitNat)dy*dy;
    }
    if (wraps != 1) return 0;

    /* RMS residual times a cofactor weight. Each squared residual
     * is at most 2^95, m < 2^23, and the weight is at most 130. */
    int weight = orbit_weight(r, a+m);
    uint64_t s = orbit_ceil_sqrt(sum*weight, 2*m);
    double orbit = (double)(s+(s+1023)/1024)*0x1p-61;
    double nb = (orbit+2*nh)*(1.+0x1p-48);
    double eb = (orbit+2*eh)*(1.+0x1p-48);
    if (nb > tol || eb > tol) return 0;
    *out = (PolyRootsBounds){nb, eb, -1, -1};
    return 1;
}

#endif
#endif
