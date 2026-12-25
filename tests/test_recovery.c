/* Regression tests for the bounded solver and extended diagnostics. */
#include "polyroots.h"
#include "lift.h"
#include "power.h"
#include "precise.h"
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define CHECK(cond) do { if (!(cond)) { \
    fprintf(stderr, "test_recovery:%d: %s\n", __LINE__, #cond); exit(1); \
} } while (0)

/* Parseval on a rotated (n+1)-point grid checks all coefficients together.
 * Neither a small residual nor nearest-neighbor matching checks multiplicity.
 * This deliberately quadratic reference is for modest, moderate-scale inputs. */
static void check_product(int n, const double *real, const cpx *a, const cpx *z,
                          long double limit) {
    const long double turn = 6.28318530717958647692528676655900577L;
    long double err = 0, norm = 0;
    for (int j = 0; j <= n; j++) {
        long double t = turn*(j+0.376L)/(n+1);
        long double wr = cosl(t), wi = sinl(t);
        long double pr = real ? real[n] : a[n].re;
        long double pi = real ? 0 : a[n].im, qr = pr, qi = pi;
        for (int k = n-1; k >= 0; k--) {
            long double tmp = pr*wr - pi*wi;
            pi = pr*wi + pi*wr + (real ? 0 : a[k].im);
            pr = tmp + (real ? real[k] : a[k].re);
            long double re = wr-z[k].re, im = wi-z[k].im;
            tmp = qr*re - qi*im;
            qi = qr*im + qi*re;
            qr = tmp;
        }
        err += (pr-qr)*(pr-qr) + (pi-qi)*(pi-qi);
        norm += pr*pr + pi*pi;
    }
    CHECK(isfinite(err) && isfinite(norm) && norm > 0);
    CHECK(sqrtl(err/norm) < limit);
}

static void test_lifts(void) {
    double a[518] = {0};
    const double h[6] = {-1, 5, -10, 10, -5, 1};
    for (int i = 0; i <= 5; i++) { a[i] = -h[i]; a[512+i] = h[i]; }
    cpx z[517];
    PolyRootsReport info;
    CHECK(polyroots_solve_real_bounded(517, a, z, &info) == 0);
    CHECK(info.lifted_roots == 512 && info.max_qr_degree == 0);
    for (int i = 0; i < 5; i++) CHECK(z[i].re == 1 && z[i].im == 0);
    check_product(517, a, NULL, z, 1e-11L);

    /* A complex linear factor, a quadratic in z^193, and three origin roots. */
    cpx b[391] = {{0}};
    const cpx q[3] = {{1,0}, {0.25,0.5}, {-1,0}};
    for (int i = 0; i < 3; i++) {
        b[3+193*i] = (cpx){q[i].re-q[i].im, q[i].re+q[i].im};
        b[4+193*i] = (cpx){q[i].re+2*q[i].im, q[i].im-2*q[i].re};
    }
    CHECK(polyroots_solve_complex_bounded(390, b, z, &info) == 0);
    CHECK(info.lifted_roots == 386 && info.max_qr_degree == 0);
    for (int i = 0; i < 3; i++) CHECK(z[i].re == 0 && z[i].im == 0);
    check_product(390, NULL, b, z, 1e-11L);

    /* Same support, but no common factor. A support-only test would be wrong. */
    b[197].re += 1e-5;
    CHECK(polyroots_solve_complex_bounded(390, b, z, &info) == 0);
    CHECK(info.lifted_roots == 0 && info.max_qr_degree < 128);
    check_product(390, NULL, b, z, 1e-10L);

    for (int k = 0; k <= 517; k++) a[k] = 1;
    CHECK(polyroots_solve_real_ex(517, a, z, &info) == 0);
    CHECK(info.lifted_roots == 517 && info.stats.stage3_calls == 0);
    check_product(517, a, NULL, z, 1e-11L);
}

static void test_adjacent_rows(void) {
    /* Thue-Morse. Product of (1-z^(2^j)), j=0..8, with no gaps
     * and a ninefold root at one. Check the coefficients as a whole. */
    double a[512] = {1};
    for (int m = 1; m <= 256; m *= 2)
        for (int k = 0; k < m; k++) a[m+k] = -a[k];
    PolyRootsReport info;
    cpx z[511];
    CHECK(polyroots_solve_real_bounded(511, a, z, &info) == 0);
    CHECK(info.lifted_roots == 510 && info.max_qr_degree == 0);
    int count = 0;
    for (int i = 0; i < 511; i++) count += z[i].re == 1 && z[i].im == 0;
    CHECK(count == 9);
    check_product(511, a, NULL, z, 1e-11L);
    a[411] *= -1;
    CHECK(polyroots_solve_real_bounded(511, a, z, &info) == 0);
    CHECK(info.lifted_roots == 0);
    check_product(511, a, NULL, z, 1e-10L);
}

static void test_sparse_gaps(void) {
    /* (z^137-1)(z^164-1)(z^240-1). A single wandering point
     * can enter a window whose rounded derivative vanishes. */
    double a[542] = {0};
    a[541] = a[137] = a[164] = a[240] = 1;
    a[0] = a[301] = a[377] = a[404] = -1;
    PolyRootsReport info;
    cpx z[541];
    for (int i = 0; i < 2; i++) {
        CHECK(polyroots_solve_real_bounded(541, a, z, &info) == 0);
        CHECK(info.max_qr_degree == 0);
        check_product(541, a, NULL, z, 1e-10L);
        a[301] += 0x1p-32;
    }
}

static void test_repeated(void) {
    uint32_t state = 413;
    double x[257], a[513] = {0};
    for (int k = 0; k <= 256; k++) {
        state = 1664525u * state + 1013904223u;
        x[k] = (state >> 31) ? 1 : -1;
    }
    for (int i = 0; i <= 256; i++)
        for (int j = 0; j <= 256; j++) a[i+j] += x[i]*x[j];
    cpx z[512];
    PolyRootsReport info;
    CHECK(polyroots_solve_real_bounded(512, a, z, &info) == 0);
    CHECK(info.power_drop == 256 && info.max_qr_degree == 0);
    for (int i = 0; i < 256; i++)
        CHECK(z[i].re == z[256+i].re && z[i].im == z[256+i].im);
    check_product(512, a, NULL, z, 1e-10L);

    /* A genuine repeated complex cluster in a dense, non-lattice polynomial. */
    cpx c[513];
    for (int j = 0; j <= 512; j++) {
        double v = a[j];
        c[j] = (cpx){j % 2 ? 0 : (j % 4 ? -v : v), j % 2 ? (j % 4 == 1 ? v : -v) : 0};
    }
    CHECK(polyroots_solve_complex_bounded(512, c, z, &info) == 0);
    CHECK(info.power_drop == 256 && info.max_qr_degree == 0);
    check_product(512, NULL, c, z, 1e-10L);

    /* The direct leaf still has to handle the same input, independently
     * of power detection. A significant interior change must not pass
     * the coefficient test even when both ends match. */
    FastEAStats fs;
    int retries, m;
    CHECK(fast_ea_solve_leaf(512, c, z, &fs, &retries) == 0);
    CHECK(retries > 0 && fs.certified);
    check_product(512, NULL, c, z, 1e-10L);
    c[300].re += 0.01;
    CHECK(polyroots_power_factor(512, NULL, c, &m) == NULL);
    a[250] += 0.01;
    CHECK(polyroots_power_factor(512, a, NULL, &m) == NULL);

    /* Odd degree, negative leading sign and three copies of each root. */
    double b[382] = {0};
    for (int i = 0; i <= 127; i++)
        for (int j = 0; j <= 127; j++)
            for (int k = 0; k <= 127; k++)
                b[i+j+k] -= x[i]*x[j]*x[k];
    CHECK(polyroots_solve_real_bounded(381, b, z, &info) == 0);
    CHECK(info.power_drop == 254 && info.max_qr_degree == 0);
    check_product(381, b, NULL, z, 1e-10L);
}

static void test_exact_divisions(void) {
    /* Dense quotient with both signs. Its alternating pattern avoids
     * huge cancellation for a factor at +1. */
    double a[529] = {0};
    for (int k = 0; k <= 512; k++) a[k] = (k & 1) ? -1 : 1;
    for (int d = 512; d < 528; d++) {
        for (int i = d+1; i; i--) a[i] = a[i-1] - a[i];
        a[0] = -a[0];
    }
    cpx z[528];
    PolyRootsReport info;
    CHECK(polyroots_solve_real_bounded(528, a, z, &info) == 0);
    CHECK(info.deflated_roots == 16);
    for (int j = 0; j < 16; j++) CHECK(z[j].re == 1 && z[j].im == 0);
    check_product(528, a, NULL, z, 1e-10L);

    cpx complex_a[529];
    for (int i = 0; i <= 528; i++) complex_a[i] = (cpx){a[i], 0};
    CHECK(polyroots_solve_complex_bounded(528, complex_a, z, &info) == 0);
    CHECK(info.deflated_roots == 16);
    for (int j = 0; j < 16; j++) CHECK(z[j].re == 1 && z[j].im == 0);

    /* Break the exact factor by one ulp, even though the rounded
     * value of a large intermediate sum can hide the perturbation. */
    a[0] = nextafter(a[0], INFINITY);
    int m;
    CHECK(polyroots_deflate_exact(528, a, z, &m) == NULL);

    /* A squared difference of long geometric sums has a double root
     * at 1 but the norm of the second quotient is much too large. */
    double b[510] = {0};
    b[0] = 1; b[253] = b[256] = -1; b[509] = 1;
    CHECK(polyroots_deflate_exact(509, b, z, &m) == NULL);

    /* An imaginary pair with multiplicity 3, multiplied by 1 + z. */
    double c[] = {1, 1, 3, 3, 3, 3, 1, 1};
    CHECK(polyroots_solve_real_bounded(7, c, z, &info) == 0);
    CHECK(info.deflated_roots == 6);
    check_product(7, c, NULL, z, 1e-14L);
}

/* For the original two fixed sign streams this has p(1) = p'(1) = 0
 * both before and after each retry. Reproducible seven-term example. */
static void test_sign_cancellation(void) {
    double a[513] = {0};
    a[0] = -1; a[10] = 0.5; a[17] = 1; a[32] = 0.5;
    a[272] = -1; a[278] = -1; a[512] = 1;
    cpx z[512];
    PolyRootsReport info;
    CHECK(polyroots_solve_real_bounded(512, a, z, &info) == 0);
    CHECK(info.max_qr_degree == 0);
    check_product(512, a, NULL, z, 1e-10L);

    /* An integer nullspace construction. Both dense offset sequences
     * preserve the double root at 1. The hull retry changes two terms. */
    int neg[] = {0,11,44,55,61,63,68,92,139,145,155,213,235,239,244,249,285};
    int pos[] = {13,24,25,29,37,64,65,90,100,102,152,192,219,260,297,309,320};
    double b[321] = {0};
    for (int i = 0; i < 17; i++) { b[neg[i]] = -1; b[pos[i]] = 1; }
    CHECK(polyroots_solve_real_bounded(320, b, z, &info) == 0);
    CHECK(info.max_qr_degree == 0);
    check_product(320, b, NULL, z, 1e-10L);
}

static void test_precision(void) {
    /* (z^2 - 1.5 z + 13/16)^2 (1 + z^508). The first root is exactly
     * representable and lies off the Fourier grid. Check Horner, then
     * the promoted Taylor grid, for real and complex coefficient arrays. */
    cpx a[513] = {{0}};
    double h[] = {13.0/16, -1.5, 1};
    for (int i = 0; i <= 2; i++)
        for (int j = 0; j <= 2; j++) a[i+j].re += h[i]*h[j];
    for (int i = 0; i <= 4; i++) a[508+i] = a[i];
    for (int pass = 0; pass <= 1; pass++) {
        for (int i = 0; i <= 512; i++) a[i].im = pass * a[i].re;
        cpx z = {0.75, 0.5}, p, dp;
        double e, de;
        PreciseSlice s = {0};
        for (int j = 0; j < 64; j++) {
            CHECK(precise_eval(&s, 513, 0, a, log(hypot(z.re,z.im)), z, atan2(z.im,z.re),
                               &p, &dp, &e, &de, 512));
            CHECK(hypot(p.re, p.im) < 1e-25 && hypot(dp.re, dp.im) < 1e-22);
        }
        CHECK(s.grid && s.real == !pass);
        precise_free(&s);
    }
}

static void test_sparse_precision(void) {
    cpx a[2049] = {{0}};
    double h[] = {13.0/16, -1.5, 1};
    for (int i = 0; i <= 2; i++)
        for (int j = 0; j <= 2; j++) a[i+j].re += h[i]*h[j];
    for (int k = 0; k <= 4; k++) a[2044+k] = a[k];
    for (int pass = 0; pass < 2; pass++) {
        for (int k = 0; k <= 2048; k++) a[k].im = pass * a[k].re;
        PreciseSlice s = {0};
        double angles[64], radius = log(hypot(0.75, 0.5));
        int next[64];
        for (int i = 0; i < 64; i++) next[i] = i-1;
        for (int sign = 1; sign >= -1; sign -= 2) {
            cpx z = {0.75, 0.5*sign}, p, dp;
            double e, de;
            for (int i = 0; i < 64; i++) angles[i] = atan2(z.im, z.re);
            /* Force the direct miss path, then a rebuild for complex data.
             * Real data should recover the opposite column by conjugation. */
            if (sign < 0) {
                CHECK(precise_batch(&s, 2049, a, radius, 1, 0, next, angles));
                CHECK(s.misses == pass);
                CHECK(precise_eval(&s, 2049, 0, a, radius, z, angles[0],
                                   &p, &dp, &e, &de, 2048));
                CHECK(hypot(p.re, p.im) < 1e-25);
            }
            CHECK(precise_batch(&s, 2049, a, radius, 64, 63, next, angles));
            CHECK(s.slots && s.grid && s.stride <= 16);
            CHECK(s.slots[precise_index(s.N, angles[0])] >= 0);
            CHECK(precise_eval(&s, 2049, 0, a, radius, z, angles[0],
                               &p, &dp, &e, &de, 2048));
            CHECK(hypot(p.re, p.im) < 1e-25 && hypot(dp.re, dp.im) < 1e-22);
        }
        precise_free(&s);
    }
}

static void test_refinement(void) {
    cpx a[513] = {{-1, 0}}, z[512];
    a[512].re = 1;
    /* Perturb every radius by the same amount. The resulting error in
     * the constant term is about 5e-10 before the correction. */
    for (int k = 0; k < 512; ++k) {
        double t = 6.283185307179586476925286766559 * k / 512;
        z[k] = (cpx){(1+1e-12)*cos(t), (1+1e-12)*sin(t)};
    }
    CHECK(fast_ea_refine(512, a, z, 0) == 0);
    check_product(512, NULL, a, z, 3e-12L);
    CHECK(fast_ea_refine(512, a, z, 1) == 0);
    check_product(512, NULL, a, z, 3e-12L);

    z[4].re = NAN;
    CHECK(fast_ea_refine(512, a, z, 0) != 0);
    CHECK(fast_ea_refine(512, a, z, 1) != 0);
    CHECK(fast_ea_refine(512, a, NULL, 1) != 0);
    CHECK(fast_ea_refine(512, NULL, z, 0) != 0);
    CHECK(fast_ea_refine(0, a, z, 0) != 0);
    CHECK(fast_ea_refine(511, a, z, 0) != 0);
}

static void test_edges(void) {
    double a[5] = {0};
    cpx z[4];
    PolyRootsStats stats;
    CHECK(polyroots_solve_real(4, a, z, &stats) == POLYROOTS_BAD_INPUT);
    CHECK(polyroots_solve_real(-1, a, z, NULL) == POLYROOTS_BAD_INPUT);
    a[4] = 1;
    CHECK(polyroots_solve_real(4, a, z, NULL) == 0);
    for (int k = 0; k < 4; k++) CHECK(z[k].re == 0 && z[k].im == 0);
    a[2] = INFINITY;
    CHECK(polyroots_solve_real(4, a, z, NULL) == POLYROOTS_BAD_INPUT);
    for (int j = 0; j <= 1; j++) {
        a[0] = a[2] = j ? 1e-300 : 1e300;
        a[1] = 0;
        CHECK(polyroots_solve_real(2, a, z, NULL) == 0);
        CHECK(z[0].re == 0 && fabs(z[0].im) == 1 && z[0].im == -z[1].im);
    }
    a[0] = a[2] = 1;
    a[1] = 1e300;
    CHECK(polyroots_solve_real(2, a, z, NULL) == 0);
    CHECK(fabs(z[0].re / a[1] + 1) < 1e-15 && fabs(z[1].re * a[1] + 1) < 1e-15);
    a[0] = DBL_MAX;
    a[1] = DBL_MIN;
    CHECK(polyroots_solve_real(1, a, z, NULL) == POLYROOTS_RANGE_ERROR);
    CHECK(polyroots_solve_real(0, a, NULL, NULL) == 0);
}

int main(void) {
    test_edges();
    test_exact_divisions();
    test_precision();
    test_refinement();
    test_sparse_precision();
    test_sign_cancellation();
    test_lifts();
    test_adjacent_rows();
    test_sparse_gaps();
    test_repeated();
    puts("Recovery, full-product and range tests passed.");
    return 0;
}
