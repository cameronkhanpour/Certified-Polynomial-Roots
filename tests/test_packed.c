#include "packed_check.h"

#include <assert.h>
#include <math.h>
#include <stdio.h>

int main(void) {
    cpx a[] = {{-1., 0.}, {0., 0.}, {1., 0.}};
    const cpx duplicate[] = {{1., 0.}, {1., 0.}};
    cpx z[2];
    PolyRootsBounds bounds;
    PolyRootsReport report;
    int rc = polyroots_solve_complex_checked(2, a, z, 1e-12, &bounds, &report);
    assert(rc == 0 && bounds.normwise < 1e-12 && bounds.envelope < 1e-12);
    assert(report.max_qr_degree < 320);
    assert(polyroots_check_candidate(2, a, duplicate, 1e-12, &bounds) == POLYROOTS_NOT_VERIFIED);
    assert(bounds.envelope >= 2. && bounds.normwise >= 2.);
    assert(bounds.last_bits > bounds.first_bits);
    assert(polyroots_solve_complex_checked(2, a, z, NAN, NULL, NULL) == POLYROOTS_BAD_INPUT);
    assert(polyroots_check_candidate(2, a, NULL, 1e-12, NULL) == POLYROOTS_BAD_INPUT);
    assert(polyroots_check_candidate(0, a, NULL, 1e-12, NULL) == 0);

    const double b[] = {-2., 0., 1.};
    rc = polyroots_solve_real_checked(2, b, z, 1e-12, &bounds, NULL);
    assert(rc == 0 && bounds.normwise < 1e-12 && bounds.envelope < 1e-12);
    assert(polyroots_solve_real_checked(2, b, z, 1e-40, NULL, NULL) == POLYROOTS_NOT_VERIFIED);
    const double power[] = {0., 0., 3.};
    assert(polyroots_solve_real_checked(2, power, z, 1e-40, &bounds, NULL) == 0);
    assert(bounds.normwise == 0. && bounds.envelope == 0.);

    a[0].im = 3.;
    a[2].im = -2.;
    assert(polyroots_solve_complex_checked(2, a, z, 1e-10, NULL, NULL) == 0);
    const double wide[] = {0x1p300, 1.};
#ifdef POLYROOTS_COMPACT_CHECK
    assert(polyroots_solve_real_checked(1, wide, z, 1e-10, NULL, NULL) == POLYROOTS_NOT_VERIFIED);
#else
    assert(polyroots_solve_real_checked(1, wide, z, 1e-10, &bounds, NULL) == 0);
    assert(bounds.first_bits > 256 && bounds.normwise == 0. && bounds.envelope == 0.);
    assert(z[0].re == -0x1p300 && z[0].im == 0.);
#endif
    a[1].re = INFINITY;
    assert(polyroots_solve_complex_checked(2, a, z, 1e-10, NULL, NULL) == POLYROOTS_BAD_INPUT);
    double unity[66] = {-1.};
    unity[65] = 1.;
    cpx grid[65];
    assert(polyroots_solve_real_checked(65, unity, grid, 1.e-10, &bounds, NULL) == 0);
#if defined(__SIZEOF_INT128__) && !defined(__FAST_MATH__) && !defined(POLYROOTS_NO_ORBIT_CHECK)
    assert(bounds.first_bits == -1 && bounds.last_bits == -1);
#endif
#ifndef POLYROOTS_NO_REFINEMENT
    /* A moderate-size QR result can be improved without moving a
     * previously accepted list. Null diagnostic pointers are valid. */
    double sample[129];
    cpx c[129], trial[128];
    for (int k = 0; k <= 128; ++k) {
        sample[k] = (k*k*59 + k*11 + 21) % 113 - 57;
        c[k] = (cpx){sample[k], 0};
    }
    assert(polyroots_solve_real_checked(128, sample, trial, 0x1p-43, NULL, NULL) == 0);
    assert(polyroots_check_candidate(128, c, trial, 0x1p-43, &bounds) == 0);
    assert(bounds.normwise <= 0x1p-43 && bounds.envelope <= 0x1p-43);
#endif

    const cpx scaled[] = {{0, 0}, {0x1p-1074, 0}, {0x1p1023, 0}, {0, 0x1p-1074}};
    cpx out[3];
    int e[3];
    PolyRootsScaledReport sr;
    assert(polyroots_solve_scaled_checked(3, scaled, out, e, 1e-10, &sr) == 0);
    assert(sr.blocks == 2 && sr.tilted == 2 && sr.largest_block == 1);
    assert(sr.normwise < 1e-10 && sr.envelope < 1e-10 && sr.max_qr_degree < 320);
    assert(e[0] == 0 && e[1] == -2097 && e[2] == 2097);
    assert(out[0].re == 0 && out[0].im == 0);
    assert(out[1].re == -1 && out[1].im == 0);
    assert(out[2].re == 0 && out[2].im == 1);
    assert(polyroots_solve_scaled_checked(3, scaled, out, NULL, 1e-10, &sr) == POLYROOTS_BAD_INPUT);
    assert(isinf(sr.normwise) && isinf(sr.envelope));
    assert(polyroots_solve_scaled_checked(0, scaled+1, NULL, NULL, 1e-10, &sr) == 0);
    assert(sr.normwise == 0 && sr.envelope == 0);
    assert(polyroots_solve_scaled_checked(0, scaled, NULL, NULL, 1e-10, &sr) == POLYROOTS_BAD_INPUT);
    const cpx short_degree[] = {{0, 0}, {0x1p1023, 0}, {0, 0}};
    assert(polyroots_solve_scaled_checked(2, short_degree, out, e, 1e-10, &sr) == POLYROOTS_BAD_INPUT);
    assert(isinf(sr.normwise) && isinf(sr.envelope));
    puts("checked C tests passed");
    return 0;
}
