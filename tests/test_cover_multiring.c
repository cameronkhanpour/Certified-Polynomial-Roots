#if defined(__linux__) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "fast_ea_fmm.h"
#include "polyroots.h"
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static unsigned long long rng_state = 0x123456789abcdef0ULL;
static double rand_uniform(void) {
    rng_state ^= rng_state >> 12;
    rng_state ^= rng_state << 25;
    rng_state ^= rng_state >> 27;
    return (double)((rng_state * 2685821657736338717ULL) >> 11) * (1.0 / 9007199254740992.0);
}
static double rand_normal(void) {
    double u1 = rand_uniform();
    double u2 = rand_uniform();
    if (u1 < 1e-15) u1 = 1e-15;
    return sqrt(-2.0 * log(u1)) * cos(6.28318530717958647692 * u2);
}

/* Compute exact scaled residual max_i |p(z_i)| / sum_k |a_k| |z_i|^k (for modest n or sampled) */
static double sample_max_res(int n, const cpx *a, const cpx *roots, int nsample) {
    double mr = 0.0;
    int step = (n > nsample) ? (n / nsample) : 1;
    for (int i = 0; i < n; i += step) {
        cpx z = roots[i];
        double az = hypot(z.re, z.im);
        cpx pv;
        double bp;
        if (az <= 1.0) {
            pv = a[n]; bp = hypot(pv.re, pv.im);
            for (int k = n - 1; k >= 0; k--) {
                cpx t = {pv.re * z.re - pv.im * z.im + a[k].re,
                         pv.re * z.im + pv.im * z.re + a[k].im};
                pv = t;
                bp = bp * az + hypot(a[k].re, a[k].im);
            }
        } else {
            double inv2 = 1.0 / (z.re * z.re + z.im * z.im);
            cpx w = {z.re * inv2, -z.im * inv2};
            double aw = 1.0 / az;
            pv = a[0]; bp = hypot(pv.re, pv.im);
            for (int k = 1; k <= n; k++) {
                cpx t = {pv.re * w.re - pv.im * w.im + a[k].re,
                         pv.re * w.im + pv.im * w.re + a[k].im};
                pv = t;
                bp = bp * aw + hypot(a[k].re, a[k].im);
            }
        }
        double r = (bp > 0.0) ? (hypot(pv.re, pv.im) / bp) : 0.0;
        if (r > mr) mr = r;
    }
    return mr;
}

int main(void) {
    printf("=== Annular cover on multiple rings ===\n");

    /* 1. Multi-annulus (K rings of deg M each) fed DIRECTLY into Stage 2:
     *    p(z) = prod_{m=0}^{K-1} (z^M - r_m^M e^{i phi_m}) with close radii spanning [e^{-2}, e^{+2}] */
    int ring_configs[][2] = {
        {10, 100},  /* n = 1000 */
        {20, 100},  /* n = 2000 */
        {40, 100},  /* n = 4000 */
        {80, 100},  /* n = 8000 */
    };
    printf("\n--- Multi-Ring Product (K closely-spaced concentric annuli, direct Stage 2) ---\n");
    for (int ci = 0; ci < 4; ci++) {
        int K = ring_configs[ci][0];
        int M = ring_configs[ci][1];
        int n = K * M;
        cpx *a = (cpx *)calloc((size_t)(n + 1), sizeof(cpx));
        a[0] = (cpx){1.0, 0.0};
        int cur_deg = 0;
        for (int m = 0; m < K; m++) {
            /* radii span [e^{-1.5}, e^{+1.5}] with small per-ring gap so many shells are active */
            double s_r = -1.5 + 3.0 * (double)m / (double)(K - 1);
            double rM = exp(s_r * (double)M);
            /* wait: keep coefficients in binary64 range by capping |s_r| * M <= 150 */
            (void)rM;
        }
        /* Actually build directly as balanced multi-shell: choose radii in [0.65, 1.55] */
        for (int k = 0; k <= n; k++) a[k] = (cpx){0.0, 0.0};
        a[0] = (cpx){1.0, 0.0};
        cur_deg = 0;
        for (int m = 0; m < K; m++) {
            double s_r = -0.35 + 0.70 * (double)m / (double)(K - 1);
            double rM = exp(s_r * (double)M);
            double phi = 0.713 * (double)m + 0.19;
            cpx c0 = {-rM * cos(phi), -rM * sin(phi)};
            for (int k = cur_deg; k >= 0; k--) {
                a[k + M].re += a[k].re;
                a[k + M].im += a[k].im;
                cpx pr = {a[k].re * c0.re - a[k].im * c0.im,
                          a[k].re * c0.im + a[k].im * c0.re};
                a[k] = pr;
            }
            cur_deg += M;
        }
        /* Normalize max|a_k| = 1 */
        double mx = 0.0;
        for (int k = 0; k <= n; k++) {
            double v = hypot(a[k].re, a[k].im);
            if (v > mx) mx = v;
        }
        for (int k = 0; k <= n; k++) { a[k].re /= mx; a[k].im /= mx; }

        cpx *roots = (cpx *)malloc((size_t)n * sizeof(cpx));
        FastEAStats st;
        double t0 = now_sec();
        int ret = fast_ea_fmm_solve_complex(n, a, roots, &st);
        double dt = now_sec() - t0;
        double res = sample_max_res(n, a, roots, 256);
        printf("MultiRing K=%2d M=%3d (n=%4d): ret=%d cert=%d it=%2d mat_sh=%2d t=%.4fs  t/(n log2 n)=%.2e  res=%.2e  berr=%.2e\n",
               K, M, n, ret, st.certified, st.iterations, st.num_shells_last,
               dt, dt / ((double)n * log2((double)n)), res, st.cert_berr_bound);
        free(a); free(roots);
    }

    /* 2. Smooth parabolic super-concave polynomials (wide multi-shell spectra!) */
    printf("\n--- Parabolic Multi-Shell Ensemble: a_k = N(0,1) * exp(-c * (k - n/2)^2), direct Stage 2 ---\n");
    int pdegs[] = {1024, 2048, 4096, 8192};
    for (int di = 0; di < 4; di++) {
        int n = pdegs[di];
        /* Choose c so peak-to-edge drop is exp(-120) ~ 1e-52 (fits binary64, spans ~50 shells!) */
        double c_par = 120.0 / ((0.5 * (double)n) * (0.5 * (double)n));
        cpx *a = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
        for (int k = 0; k <= n; k++) {
            double dk = (double)k - 0.5 * (double)n;
            double sc = exp(-c_par * dk * dk);
            a[k] = (cpx){rand_normal() * sc, rand_normal() * sc};
        }
        cpx *roots = (cpx *)malloc((size_t)n * sizeof(cpx));
        FastEAStats st;
        double t0 = now_sec();
        int ret = fast_ea_fmm_solve_complex(n, a, roots, &st);
        double dt = now_sec() - t0;
        double res = sample_max_res(n, a, roots, 256);
        printf("Parabolic n=%5d: ret=%d cert=%d it=%2d mat_sh=%2d t=%.4fs  t/(n log2 n)=%.2e  res=%.2e  berr=%.2e\n",
               n, ret, st.certified, st.iterations, st.num_shells_last,
               dt, dt / ((double)n * log2((double)n)), res, st.cert_berr_bound);
        free(a); free(roots);
    }

    /* 3. Standard roots of unity + random Gaussian sanity check */
    printf("\n--- Sanity Check: z^n - 1 & Random Gaussian ---\n");
    int sdegs[] = {4096, 16384};
    for (int di = 0; di < 2; di++) {
        int n = sdegs[di];
        cpx *a = (cpx *)calloc((size_t)(n + 1), sizeof(cpx));
        a[0] = (cpx){-1.0, 0.0}; a[n] = (cpx){1.0, 0.0};
        cpx *roots = (cpx *)malloc((size_t)n * sizeof(cpx));
        FastEAStats st;
        double t0 = now_sec();
        int ret = fast_ea_fmm_solve_complex(n, a, roots, &st);
        double dt = now_sec() - t0;
        printf("z^%d - 1:   ret=%d cert=%d it=%2d mat_sh=%2d t=%.4fs  berr=%.2e\n",
               n, ret, st.certified, st.iterations, st.num_shells_last, dt, st.cert_berr_bound);
        for (int k = 0; k <= n; k++) a[k] = (cpx){rand_normal(), rand_normal()};
        t0 = now_sec();
        ret = fast_ea_fmm_solve_complex(n, a, roots, &st);
        dt = now_sec() - t0;
        printf("RandC %5d: ret=%d cert=%d it=%2d mat_sh=%2d t=%.4fs  berr=%.2e\n",
               n, ret, st.certified, st.iterations, st.num_shells_last, dt, st.cert_berr_bound);
        free(a); free(roots);
    }

    return 0;
}
