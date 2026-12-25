#include "polyroots.h"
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

static double max_err_unity(int n, const cpx *r) {
    double mx = 0.0;
    for (int i = 0; i < n; i++) {
        double ang = atan2(r[i].im, r[i].re);
        if (ang < 0) ang += 6.2831853071795864769;
        long k = llround(ang * n / 6.2831853071795864769) % n;
        double e = hypot(r[i].re - cos(6.2831853071795864769 * k / n),
                         r[i].im - sin(6.2831853071795864769 * k / n));
        if (e > mx) mx = e;
    }
    return mx;
}

static double max_rel_res(int n, const cpx *a, const cpx *r) {
    double mx = 0.0;
    for (int i = 0; i < n; i++) {
        cpx z = r[i];
        double az = hypot(z.re, z.im);
        cpx v; double b;
        if (az <= 1.0) {
            v = a[n]; b = hypot(a[n].re, a[n].im);
            for (int k = n - 1; k >= 0; k--) {
                cpx nv = {v.re * z.re - v.im * z.im + a[k].re, v.re * z.im + v.im * z.re + a[k].im};
                v = nv; b = b * az + hypot(a[k].re, a[k].im);
            }
        } else {
            double i2 = 1.0 / (z.re * z.re + z.im * z.im);
            cpx iz = {z.re * i2, -z.im * i2}; double aiz = 1.0 / az;
            v = a[0]; b = hypot(a[0].re, a[0].im);
            for (int k = 1; k <= n; k++) {
                cpx nv = {v.re * iz.re - v.im * iz.im + a[k].re, v.re * iz.im + v.im * iz.re + a[k].im};
                v = nv; b = b * aiz + hypot(a[k].re, a[k].im);
            }
        }
        double res = hypot(v.re, v.im) / (b > 0.0 ? b : 1.0);
        if (res > mx) mx = res;
    }
    return mx;
}

int main(void) {
    int sizes[] = {16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 12288, 16384};
    int ns = (int)(sizeof(sizes) / sizeof(sizes[0]));

    printf("=== BENCHMARK 1A: Roots of Unity z^n - 1 (Complex & Real) ===\n");
    printf("%6s | %9s %9s %9s %7s | %9s %9s %9s %7s | %9s %9s\n",
           "n", "AMVW-CSS", "MS-CSS", "Core (C)", "Spd(C)",
           "AMVW-RDS", "MS-RDS", "Core (R)", "Spd(R)", "Err(AMVW)", "Err(Core)");
    for (int s = 0; s < ns; s++) {
        int n = sizes[s];
        int reps = (n <= 64) ? 50 : (n <= 256 ? 10 : (n <= 1024 ? 3 : 1));
        cpx *ac = (cpx *)calloc((size_t)(n + 1), sizeof(cpx));
        double *ar = (double *)calloc((size_t)(n + 1), sizeof(double));
        cpx *r_ac = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r_mc = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r_tc = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r_ar = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r_mr = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r_tr = (cpx *)malloc((size_t)n * sizeof(cpx));
        ac[0] = (cpx){-1.0, 0.0}; ac[n] = (cpx){1.0, 0.0};
        ar[0] = -1.0; ar[n] = 1.0;

        double t_ac = 0, t_mc = 0, t_tc = 0, t_ar = 0, t_mr = 0, t_tr = 0;
        double e_ac = -1, e_tc = -1;
        PolyRootsStats stc, str;

        if (n <= 8192) {
            double t0 = wall_time();
            for (int r = 0; r < reps; r++) amvw_css_solve(n, ac, r_ac, NULL);
            t_ac = (wall_time() - t0) / reps;
            e_ac = max_err_unity(n, r_ac);

            t0 = wall_time();
            for (int r = 0; r < reps; r++) ms_amvw_css_solve(n, ac, r_mc, NULL);
            t_mc = (wall_time() - t0) / reps;

            t0 = wall_time();
            for (int r = 0; r < reps; r++) amvw_rds_solve(n, ar, r_ar, NULL);
            t_ar = (wall_time() - t0) / reps;

            t0 = wall_time();
            for (int r = 0; r < reps; r++) ms_amvw_rds_solve(n, ar, r_mr, NULL);
            t_mr = (wall_time() - t0) / reps;
        }
        double t0 = wall_time();
        for (int r = 0; r < reps; r++) polyroots_solve_complex(n, ac, r_tc, &stc);
        t_tc = (wall_time() - t0) / reps;
        e_tc = max_err_unity(n, r_tc);

        t0 = wall_time();
        for (int r = 0; r < reps; r++) polyroots_solve_real(n, ar, r_tr, &str);
        t_tr = (wall_time() - t0) / reps;

        printf("%6d | %9.5f %9.5f %9.5f %6.2fx | %9.5f %9.5f %9.5f %6.2fx | %9.2e %9.2e\n",
               n, t_ac, t_mc, t_tc, (t_ac > 0 ? t_ac / t_tc : 0.0),
               t_ar, t_mr, t_tr, (t_ar > 0 ? t_ar / t_tr : 0.0),
               e_ac, e_tc);
        fflush(stdout);
        free(ac); free(ar); free(r_ac); free(r_mc); free(r_tc); free(r_ar); free(r_mr); free(r_tr);
    }

    printf("\n=== BENCHMARK 1B: Random Complex & Real Polynomials ===\n");
    printf("%6s | %9s %9s %9s %7s | %9s %9s %9s %7s | %9s %9s\n",
           "n", "AMVW-CSS", "MS-CSS", "Core (C)", "Spd(C)",
           "AMVW-RDS", "MS-RDS", "Core (R)", "Spd(R)", "Res(AMVW)", "Res(Core)");
    for (int s = 0; s < ns; s++) {
        int n = sizes[s];
        int reps = (n <= 64) ? 30 : (n <= 256 ? 8 : (n <= 1024 ? 2 : 1));
        cpx *ac = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
        double *ar = (double *)malloc((size_t)(n + 1) * sizeof(double));
        cpx *r_ac = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r_mc = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r_tc = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r_ar = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r_mr = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r_tr = (cpx *)malloc((size_t)n * sizeof(cpx));
        for (int k = 0; k <= n; k++) {
            ac[k] = (cpx){rand_normal(), rand_normal()};
            ar[k] = rand_normal();
        }

        double t_ac = 0, t_mc = 0, t_tc = 0, t_ar = 0, t_mr = 0, t_tr = 0;
        double e_ac = -1, e_tc = -1;
        PolyRootsStats stc, str;

        if (n <= 8192) {
            double t0 = wall_time();
            for (int r = 0; r < reps; r++) amvw_css_solve(n, ac, r_ac, NULL);
            t_ac = (wall_time() - t0) / reps;
            if (n <= 4096) e_ac = max_rel_res(n, ac, r_ac);

            t0 = wall_time();
            for (int r = 0; r < reps; r++) ms_amvw_css_solve(n, ac, r_mc, NULL);
            t_mc = (wall_time() - t0) / reps;

            t0 = wall_time();
            for (int r = 0; r < reps; r++) amvw_rds_solve(n, ar, r_ar, NULL);
            t_ar = (wall_time() - t0) / reps;

            t0 = wall_time();
            for (int r = 0; r < reps; r++) ms_amvw_rds_solve(n, ar, r_mr, NULL);
            t_mr = (wall_time() - t0) / reps;
        }
        double t0 = wall_time();
        for (int r = 0; r < reps; r++) polyroots_solve_complex(n, ac, r_tc, &stc);
        t_tc = (wall_time() - t0) / reps;
        if (n <= 4096) e_tc = max_rel_res(n, ac, r_tc);

        t0 = wall_time();
        for (int r = 0; r < reps; r++) polyroots_solve_real(n, ar, r_tr, &str);
        t_tr = (wall_time() - t0) / reps;

        printf("%6d | %9.5f %9.5f %9.5f %6.2fx | %9.5f %9.5f %9.5f %6.2fx | %9.2e %9.2e (c=%d/%d)\n",
               n, t_ac, t_mc, t_tc, (t_ac > 0 ? t_ac / t_tc : 0.0),
               t_ar, t_mr, t_tr, (t_ar > 0 ? t_ar / t_tr : 0.0),
               e_ac, e_tc, stc.stage2_certified, str.stage2_certified);
        fflush(stdout);
        free(ac); free(ar); free(r_ac); free(r_mc); free(r_tc); free(r_ar); free(r_mr); free(r_tr);
    }

    /* This degree also appears in Table 4.1 of Aurentz et al., Part II (2018). */
    printf("\n=== Direct comparison at n=12288 ===\n");
    {
        int n = 12288;
        cpx *ac = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
        cpx *ru = (cpx *)calloc((size_t)(n + 1), sizeof(cpx));
        cpx *r1 = (cpx *)malloc((size_t)n * sizeof(cpx));
        cpx *r2 = (cpx *)malloc((size_t)n * sizeof(cpx));
        for (int k = 0; k <= n; k++) ac[k] = (cpx){rand_normal(), rand_normal()};
        ru[0] = (cpx){-1.0, 0.0}; ru[n] = (cpx){1.0, 0.0};

        double t0 = wall_time(); amvw_css_solve(n, ac, r1, NULL); double ta_rnd = wall_time() - t0;
        PolyRootsStats st1;
        t0 = wall_time(); polyroots_solve_complex(n, ac, r2, &st1); double tt_rnd = wall_time() - t0;

        t0 = wall_time(); amvw_css_solve(n, ru, r1, NULL); double ta_uni = wall_time() - t0;
        PolyRootsStats st2;
        t0 = wall_time(); polyroots_solve_complex(n, ru, r2, &st2); double tt_uni = wall_time() - t0;

        printf("n=12288 Random : AMVW-CSS = %7.3fs | Core = %7.3fs (cert=%d) | Speedup = %.2fx\n",
               ta_rnd, tt_rnd, st1.stage2_certified, ta_rnd / tt_rnd);
        printf("n=12288 Unity  : AMVW-CSS = %7.3fs | Core = %7.3fs (cert=%d) | Speedup = %.2fx | err(AMVW)=%.2e err(Core)=%.2e\n",
               ta_uni, tt_uni, st2.stage2_certified, ta_uni / tt_uni,
               max_err_unity(n, r1), max_err_unity(n, r2));
        free(ac); free(ru); free(r1); free(r2);
    }

    return 0;
}
