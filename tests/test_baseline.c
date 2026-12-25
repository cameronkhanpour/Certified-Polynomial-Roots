#if defined(__linux__) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "amvw_baseline.h"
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
    double anorm = 0.0;
    for (int k = 0; k <= n; k++) anorm += hypot(a[k].re, a[k].im);
    double maxr = 0.0;
    for (int i = 0; i < n; i++) {
        cpx z = roots[i];
        double az = hypot(z.re, z.im);
        cpx val = {0.0, 0.0};
        double bound = 0.0;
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
    (void)anorm;
    return maxr;
}

int main(void) {
    printf("=== Baseline AMVW-CSS & AMVW-RDS Verification ===\n");
    int sizes[] = {8, 32, 128, 512, 1024, 2048};
    int nsizes = sizeof(sizes) / sizeof(sizes[0]);

    printf("\n--- Roots of unity z^n - 1 ---\n");
    for (int s = 0; s < nsizes; s++) {
        int n = sizes[s];
        cpx *ac = (cpx *)calloc((size_t)(n + 1), sizeof(cpx));
        double *ar = (double *)calloc((size_t)(n + 1), sizeof(double));
        cpx *rc = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *rr = (cpx *)malloc((size_t)n * sizeof(cpx));
        ac[0] = (cpx){-1.0, 0.0}; ac[n] = (cpx){1.0, 0.0};
        ar[0] = -1.0; ar[n] = 1.0;

        int itc = 0, itr = 0;
        double t0 = wall_time();
        int stc = amvw_css_solve(n, ac, rc, &itc);
        double tc = wall_time() - t0;

        double t1 = wall_time();
        int str = amvw_rds_solve(n, ar, rr, &itr);
        double tr = wall_time() - t1;

        printf("n=%4d | CSS: st=%d t=%8.4fs it=%5d err=%.2e | RDS: st=%d t=%8.4fs it=%5d err=%.2e\n",
               n, stc, tc, itc, max_root_err_unity(n, rc),
               str, tr, itr, max_root_err_unity(n, rr));
        free(ac); free(ar); free(rc); free(rr);
    }

    printf("\n--- Random polynomials ---\n");
    for (int s = 0; s < nsizes; s++) {
        int n = sizes[s];
        cpx *ac = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
        double *ar = (double *)malloc((size_t)(n + 1) * sizeof(double));
        cpx *ar_c = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
        cpx *rc = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *rr = (cpx *)malloc((size_t)n * sizeof(cpx));
        for (int k = 0; k <= n; k++) {
            ac[k] = (cpx){rand_normal(), rand_normal()};
            ar[k] = rand_normal();
            ar_c[k] = (cpx){ar[k], 0.0};
        }

        int itc = 0, itr = 0;
        double t0 = wall_time();
        int stc = amvw_css_solve(n, ac, rc, &itc);
        double tc = wall_time() - t0;

        double t1 = wall_time();
        int str = amvw_rds_solve(n, ar, rr, &itr);
        double tr = wall_time() - t1;

        printf("n=%4d | CSS: st=%d t=%8.4fs it=%5d res=%.2e | RDS: st=%d t=%8.4fs it=%5d res=%.2e\n",
               n, stc, tc, itc, max_rel_resid_c(n, ac, rc),
               str, tr, itr, max_rel_resid_c(n, ar_c, rr));
        free(ac); free(ar); free(ar_c); free(rc); free(rr);
    }

    printf("\n--- Multi-scale failure test: p(z) = z^3 - 1e20 z^2 + 1e20 z - 1 ---\n");
    {
        double ar[4] = {-1.0, 1e20, -1e20, 1.0};
        cpx ac[4] = {{-1,0}, {1e20,0}, {-1e20,0}, {1,0}};
        cpx rc[3], rr[3];
        int itc, itr;
        amvw_css_solve(3, ac, rc, &itc);
        amvw_rds_solve(3, ar, rr, &itr);
        printf("Exact roots: 1e-20, 1, 1e+20\n");
        printf("AMVW-CSS: (%.6e, %.2e), (%.6e, %.2e), (%.6e, %.2e)\n",
               rc[0].re, rc[0].im, rc[1].re, rc[1].im, rc[2].re, rc[2].im);
        printf("AMVW-RDS: (%.6e, %.2e), (%.6e, %.2e), (%.6e, %.2e)\n",
               rr[0].re, rr[0].im, rr[1].re, rr[1].im, rr[2].re, rr[2].im);
    }

    return 0;
}
