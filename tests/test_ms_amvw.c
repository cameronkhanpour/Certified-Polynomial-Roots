#if defined(__linux__) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "amvw_baseline.h"
#include "ms_amvw.h"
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
    printf("=== MS-AMVW (1-sqrt + Multishift Wavefront) vs AMVW Baseline ===\n");
    int sizes[] = {32, 128, 512, 1024, 2048};
    int nsizes = sizeof(sizes) / sizeof(sizes[0]);

    printf("\n--- Roots of unity z^n - 1 ---\n");
    for (int s = 0; s < nsizes; s++) {
        int n = sizes[s];
        cpx *ac = (cpx *)calloc((size_t)(n + 1), sizeof(cpx));
        double *ar = (double *)calloc((size_t)(n + 1), sizeof(double));
        cpx *r1 = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r2 = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r3 = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r4 = (cpx *)malloc((size_t)n * sizeof(cpx));
        ac[0] = (cpx){-1.0, 0.0}; ac[n] = (cpx){1.0, 0.0};
        ar[0] = -1.0; ar[n] = 1.0;

        int i1, i2, i3, i4;
        double t0 = wall_time(); int st1 = amvw_css_solve(n, ac, r1, &i1); double t1 = wall_time() - t0;
        double t2 = wall_time(); int st2 = ms_amvw_css_solve(n, ac, r2, &i2); double t3 = wall_time() - t2;
        double t4 = wall_time(); int st3 = amvw_rds_solve(n, ar, r3, &i3); double t5 = wall_time() - t4;
        double t6 = wall_time(); int st4 = ms_amvw_rds_solve(n, ar, r4, &i4); double t7 = wall_time() - t6;

        printf("n=%4d | CSS: %.4fs(e=%.1e) -> MS-CSS: %.4fs(e=%.1e, %.2fx, st=%d) | RDS: %.4fs(e=%.1e) -> MS-RDS: %.4fs(e=%.1e, %.2fx, st=%d)\n",
               n, t1, max_root_err_unity(n, r1), t3, max_root_err_unity(n, r2), t1/t3, st2,
               t5, max_root_err_unity(n, r3), t7, max_root_err_unity(n, r4), t5/t7, st4);
        (void)st1; (void)st3;
        free(ac); free(ar); free(r1); free(r2); free(r3); free(r4);
    }

    printf("\n--- Random polynomials ---\n");
    for (int s = 0; s < nsizes; s++) {
        int n = sizes[s];
        cpx *ac = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
        double *ar = (double *)malloc((size_t)(n + 1) * sizeof(double));
        cpx *arc = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
        cpx *r1 = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r2 = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r3 = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r4 = (cpx *)malloc((size_t)n * sizeof(cpx));
        for (int k = 0; k <= n; k++) {
            ac[k] = (cpx){rand_normal(), rand_normal()};
            ar[k] = rand_normal();
            arc[k] = (cpx){ar[k], 0.0};
        }

        int i1, i2, i3, i4;
        double t0 = wall_time(); int st1 = amvw_css_solve(n, ac, r1, &i1); double t1 = wall_time() - t0;
        double t2 = wall_time(); int st2 = ms_amvw_css_solve(n, ac, r2, &i2); double t3 = wall_time() - t2;
        double t4 = wall_time(); int st3 = amvw_rds_solve(n, ar, r3, &i3); double t5 = wall_time() - t4;
        double t6 = wall_time(); int st4 = ms_amvw_rds_solve(n, ar, r4, &i4); double t7 = wall_time() - t6;

        printf("n=%4d | CSS: %.4fs(r=%.1e,it=%d) -> MS-CSS: %.4fs(r=%.1e,sh=%d, %.2fx, st=%d) | RDS: %.4fs(r=%.1e,it=%d) -> MS-RDS: %.4fs(r=%.1e,sh=%d, %.2fx, st=%d)\n",
               n, t1, max_rel_resid_c(n, ac, r1), i1,
               t3, max_rel_resid_c(n, ac, r2), i2, t1/t3, st2,
               t5, max_rel_resid_c(n, arc, r3), i3,
               t7, max_rel_resid_c(n, arc, r4), i4, t5/t7, st4);
        (void)st1; (void)st3;
        free(ac); free(ar); free(arc); free(r1); free(r2); free(r3); free(r4);
    }
    return 0;
}
