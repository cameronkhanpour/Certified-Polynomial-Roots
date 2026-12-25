#include "amvw_baseline.h"
#include "tropical_split.h"
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

static int base_css(int d, const cpx *c, cpx *r, void *ctx) {
    (void)ctx;
    return amvw_css_solve(d, c, r, NULL);
}
static int base_rds(int d, const double *c, cpx *r, void *ctx) {
    (void)ctx;
    return amvw_rds_solve(d, c, r, NULL);
}

/* Build real polynomial coefficients from exact real roots */
static void poly_from_roots(int n, const double *rts, double *a) {
    a[0] = 1.0;
    for (int i = 1; i <= n; i++) a[i] = 0.0;
    for (int i = 0; i < n; i++) {
        for (int k = i + 1; k >= 1; k--) {
            a[k] = a[k - 1] - rts[i] * a[k];
        }
        a[0] = -rts[i] * a[0];
    }
    /* Now a[n] is leading coeff = 1, wait: check!
     * Start: p(z) = 1 => a[0] = 1.
     * Multiply by (z - r): new_a[k] = a[k-1] - r*a[k]!
     * Step 0: new_a[1] = a[0] - r*0 = 1, new_a[0] = -r*1 = -r. YES! */
}

/* Match computed roots to exact roots (greedy nearest) and return max relative forward error */
static double max_fwd_err(int n, const double *exact, const cpx *comp) {
    int *used = (int *)calloc((size_t)n, sizeof(int));
    double maxe = 0.0;
    for (int i = 0; i < n; i++) {
        int best = -1;
        double bestd = 1e300;
        for (int j = 0; j < n; j++) {
            if (used[j]) continue;
            double d = hypot(comp[j].re - exact[i], comp[j].im);
            if (d < bestd) { bestd = d; best = j; }
        }
        used[best] = 1;
        double rel = bestd / (fabs(exact[i]) > 0.0 ? fabs(exact[i]) : 1.0);
        if (rel > maxe) maxe = rel;
    }
    free(used);
    return maxe;
}

static void run_case(const char *name, int n, const double *exact) {
    double *ar = (double *)malloc((size_t)(n + 1) * sizeof(double));
    cpx *ac = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
    poly_from_roots(n, exact, ar);
    for (int k = 0; k <= n; k++) ac[k] = (cpx){ar[k], 0.0};

    cpx *r_amvw_c = (cpx *)malloc((size_t)n * sizeof(cpx));
    cpx *r_amvw_r = (cpx *)malloc((size_t)n * sizeof(cpx));
    cpx *r_trop_c = (cpx *)malloc((size_t)n * sizeof(cpx));
    cpx *r_trop_r = (cpx *)malloc((size_t)n * sizeof(cpx));
    TropicalStats stc, str;

    int s1 = amvw_css_solve(n, ac, r_amvw_c, NULL);
    int s2 = amvw_rds_solve(n, ar, r_amvw_r, NULL);
    int s3 = tropical_solve_complex(n, ac, r_trop_c, base_css, NULL, &stc);
    int s4 = tropical_solve_real(n, ar, r_trop_r, base_rds, NULL, &str);

    printf("%-28s | AMVW-CSS: %s%.2e | AMVW-RDS: %s%.2e | Trop-CSS: %.2e (sp=%d) | Trop-RDS: %.2e (sp=%d, k=%.1f)\n",
           name,
           s1 ? "FAIL " : "", s1 ? 9e99 : max_fwd_err(n, exact, r_amvw_c),
           s2 ? "FAIL " : "", s2 ? 9e99 : max_fwd_err(n, exact, r_amvw_r),
           s3 ? 9e99 : max_fwd_err(n, exact, r_trop_c), stc.num_splits,
           s4 ? 9e99 : max_fwd_err(n, exact, r_trop_r), str.num_splits, str.max_kappa_split);
    free(ar); free(ac); free(r_amvw_c); free(r_amvw_r); free(r_trop_c); free(r_trop_r);
}

int main(void) {
    printf("=== Stage 1 Tropical-Envelope Splitting vs AMVW Baseline (Max Relative Forward Error) ===\n");
    {
        double r[20];
        for (int i = 0; i < 20; i++) r[i] = ldexp(1.0, i - 10);
        run_case("Test 8: 2^-10 .. 2^9", 20, r);
    }
    {
        double r[20];
        for (int i = 0; i < 20; i++) r[i] = ldexp(1.0, i - 10) - 3.0;
        run_case("Test 9: (2^-10..2^9)-3", 20, r);
    }
    {
        double r[20];
        for (int i = 0; i < 20; i++) r[i] = (double)(i + 1);
        run_case("Test 3: Wilkinson 20", 20, r);
    }
    {
        double r[20];
        for (int i = 0; i < 20; i++) r[i] = 1.0 / (double)(i + 1);
        run_case("Test 7: Rev Wilkinson 20", 20, r);
    }
    {
        double r[3] = {1e-8, -1e-8, 1.0};
        run_case("Test 17: a=1e-8", 3, r);
    }
    {
        double r[3] = {1e-15, -1e-15, 1.0};
        run_case("Test 18: a=1e-15", 3, r);
    }
    {
        double r[3] = {1e8, -1e8, 1.0};
        run_case("Test 19: a=1e+8", 3, r);
    }
    {
        double r[3] = {1e15, -1e15, 1.0};
        run_case("Test 20: a=1e+15", 3, r);
    }
    {
        double r[10];
        for (int i = 0; i < 10; i++) r[i] = pow(10.0, -(i + 1));
        run_case("Test 21: 1e-1 .. 1e-10", 10, r);
    }
    {
        double r[20];
        for (int i = 0; i < 20; i++) r[i] = pow(10.0, -(i + 1));
        run_case("Test 22: 1e-1 .. 1e-20", 20, r);
    }
    {
        double r[3] = {1e-20, 1.0, 1e20};
        run_case("Multi-scale 1e-20,1,1e20", 3, r);
    }
    {
        double r[4] = {-1e-15, 1e-15, 1.0, 1e15};
        run_case("Multi-scale +-1e-15,1,1e15", 4, r);
    }
    {
        /* Noferini-like: 10 roots ~ O(1), 1 at 1e9, 1 at 1e12 */
        double r[12] = {-1.7, -1.1, -0.6, -0.2, 0.15, 0.4, 0.8, 1.2, 1.5, 2.1, 1e9, 1e12};
        run_case("Test 15-like: Noferini 12", 12, r);
    }
    {
        /* Ultra-extreme: 1e-100, 1, 1e100 */
        double r[3] = {1e-100, 1.0, 1e100};
        run_case("Ultra 1e-100, 1, 1e100", 3, r);
    }
    {
        /* Ultra-extreme degree 5: 1e-150, 1e-50, 1, 1e50, 1e150 */
        double r[5] = {1e-150, 1e-50, 1.0, 1e50, 1e150};
        run_case("Ultra 1e-150..1e150 (d=5)", 5, r);
    }
    return 0;
}
