#if defined(__linux__) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "amvw_baseline.h"
#include "ms_amvw.h"
#include "fast_ea_fmm.h"
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>

static double wall_time(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static unsigned long long rng_state = 88172645463325252ULL;
static double rand_uniform(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return (double)(rng_state >> 11) * (1.0 / 9007199254740992.0);
}
static double rand_normal(void) {
    double u1 = rand_uniform() + 1e-18;
    double u2 = rand_uniform();
    return sqrt(-2.0 * log(u1)) * cos(6.2831853071795864769 * u2);
}

static double max_root_err_unity(int n, const cpx *roots) {
    double maxe = 0.0;
    for (int i = 0; i < n; i++) {
        double ang = atan2(roots[i].im, roots[i].re);
        if (ang < 0) ang += 6.2831853071795864769;
        long k = llround(ang * n / 6.2831853071795864769) % n;
        double ex = cos(6.2831853071795864769 * k / n);
        double ey = sin(6.2831853071795864769 * k / n);
        double e = hypot(roots[i].re - ex, roots[i].im - ey);
        if (e > maxe) maxe = e;
    }
    return maxe;
}

static double max_rel_resid_c(int n, const cpx *a, const cpx *roots) {
    double maxr = 0.0;
    for (int i = 0; i < n; i++) {
        cpx z = roots[i];
        double az = hypot(z.re, z.im);
        cpx val;
        double bound;
        if (az <= 1.0) {
            val = a[n];
            bound = hypot(a[n].re, a[n].im);
            for (int k = n - 1; k >= 0; k--) {
                double vr = val.re * z.re - val.im * z.im + a[k].re;
                double vi = val.re * z.im + val.im * z.re + a[k].im;
                val.re = vr; val.im = vi;
                bound = bound * az + hypot(a[k].re, a[k].im);
            }
        } else {
            double inv2 = 1.0 / (z.re * z.re + z.im * z.im);
            cpx iz = {z.re * inv2, -z.im * inv2};
            double aiz = 1.0 / az;
            val = a[0];
            bound = hypot(a[0].re, a[0].im);
            for (int k = 1; k <= n; k++) {
                double vr = val.re * iz.re - val.im * iz.im + a[k].re;
                double vi = val.re * iz.im + val.im * iz.re + a[k].im;
                val.re = vr; val.im = vi;
                bound = bound * aiz + hypot(a[k].re, a[k].im);
            }
        }
        double r = hypot(val.re, val.im) / (bound > 0.0 ? bound : 1.0);
        if (r > maxr) maxr = r;
    }
    return maxr;
}

int main(void) {
    printf("=== Stage 2 Subquadratic Certified Annular-NUFFT + 2D-FMM Benchmark ===\n");
    int sizes[] = {128, 512, 1024, 2048, 4096, 8192, 12288, 16384};
    int nsizes = sizeof(sizes) / sizeof(sizes[0]);

    printf("\n--- Roots of unity z^n - 1 ---\n");
    for (int s = 0; s < nsizes; s++) {
        int n = sizes[s];
        cpx *ac = (cpx *)calloc((size_t)(n + 1), sizeof(cpx));
        cpx *r_fast = (cpx *)malloc((size_t)n * sizeof(cpx));
        ac[0] = (cpx){-1.0, 0.0}; ac[n] = (cpx){1.0, 0.0};

        FastEAStats st;
        double t0 = wall_time();
        int ret = fast_ea_fmm_solve_complex(n, ac, r_fast, &st);
        double tf = wall_time() - t0;

        double ta = -1.0;
        if (n <= 4096) {
            cpx *r_amvw = (cpx *)malloc((size_t)n * sizeof(cpx));
            double t1 = wall_time();
            amvw_css_solve(n, ac, r_amvw, NULL);
            ta = wall_time() - t1;
            free(r_amvw);
        }

        printf("n=%5d | Fast-EA-FMM: t=%7.4fs it=%2d sh=%d cert=%d (th=%.1e, B<=%.1e) err=%.2e | AMVW-CSS: %7.4fs | speedup=%6.1fx\n",
               n, tf, st.iterations, st.num_shells_last, st.certified,
               st.cert_theta, st.cert_berr_bound,
               max_root_err_unity(n, r_fast),
               ta, (ta > 0) ? (ta / tf) : 0.0);
        (void)ret;
        free(ac); free(r_fast);
    }

    printf("\n--- Random complex polynomials ---\n");
    for (int s = 0; s < nsizes; s++) {
        int n = sizes[s];
        cpx *ac = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
        cpx *r_fast = (cpx *)malloc((size_t)n * sizeof(cpx));
        for (int k = 0; k <= n; k++) ac[k] = (cpx){rand_normal(), rand_normal()};

        FastEAStats st;
        double t0 = wall_time();
        int ret = fast_ea_fmm_solve_complex(n, ac, r_fast, &st);
        double tf = wall_time() - t0;

        double ta = -1.0;
        double res_a = -1.0;
        if (n <= 4096) {
            cpx *r_amvw = (cpx *)malloc((size_t)n * sizeof(cpx));
            double t1 = wall_time();
            amvw_css_solve(n, ac, r_amvw, NULL);
            ta = wall_time() - t1;
            res_a = max_rel_resid_c(n, ac, r_amvw);
            free(r_amvw);
        }

        double res_f = (n <= 4096) ? max_rel_resid_c(n, ac, r_fast) : -1.0;
        printf("n=%5d | Fast-EA-FMM: t=%7.4fs it=%2d sh=%d cert=%d (th=%.1e, B<=%.1e) res=%.1e | AMVW-CSS: %7.4fs (res=%.1e) | speedup=%6.1fx\n",
               n, tf, st.iterations, st.num_shells_last, st.certified,
               st.cert_theta, st.cert_berr_bound, res_f,
               ta, res_a, (ta > 0) ? (ta / tf) : 0.0);
        (void)ret;
        free(ac); free(r_fast);
    }

    printf("\n--- Certificate Rejection Tests (MUST reject!) ---\n");
    /* Multiple root (z - 1)^10 */
    {
        cpx a[11];
        double bin = 1.0;
        for (int k = 0; k <= 10; k++) {
            a[k] = (cpx){((10 - k) & 1) ? -bin : bin, 0.0};
            bin = bin * (10 - k) / (k + 1);
        }
        cpx r[10]; FastEAStats st;
        fast_ea_fmm_solve_complex(10, a, r, &st);
        printf("(z - 1)^10    : cert=%d (expected 0!) it=%d th=%.2e B=%.2e\n", st.certified, st.iterations, st.cert_theta, st.cert_berr_bound);
    }
    /* Wilkinson W_20 */
    {
        double ar[21]; ar[0] = 1.0;
        for (int k = 1; k <= 20; k++) ar[k] = 0.0;
        for (int i = 1; i <= 20; i++) {
            for (int k = i; k >= 1; k--) ar[k] = ar[k - 1] - (double)i * ar[k];
            ar[0] = -(double)i * ar[0];
        }
        cpx a[21];
        for (int k = 0; k <= 20; k++) a[k] = (cpx){ar[k], 0.0};
        cpx r[20]; FastEAStats st;
        fast_ea_fmm_solve_complex(20, a, r, &st);
        printf("Wilkinson W20 : cert=%d (expected 0!) it=%d th=%.2e B=%.2e\n", st.certified, st.iterations, st.cert_theta, st.cert_berr_bound);
    }
    return 0;
}
