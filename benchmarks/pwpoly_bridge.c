/* Optional benchmark adapter, separate from libpolyroots. Requires pwpoly
 * built with the default BEFFT and EARoots submodules.
 * Each complex value in the flat buffers is a consecutive (real,imag) pair.
 * mode 0 uses the adaptive relative-approximation goal. Positive m
 * sets an isolation budget, without a precision doubling loop. */
#include <stdint.h>
#include <stdio.h>
#include <math.h>
#include "pw_base.h"
#include "common/pw_common.h"
#include "solving/pw_solving.h"
#include "geometry/domain.h"

int polyroots_pwpoly(int n, const double *a, const int64_t *offsets, int shift, int m,
                int accuracy, double *z, int *found, int *pieces, int *work_m,
                double *widest) {
    if (n < 1 || !a || !z || !found || !pieces || !work_m || !widest ||
        shift < 0 || shift > 160 || m < 0 || accuracy <= 0) return -1;
    acb_poly_t p;
    acb_poly_init(p);
    acb_t x;
    acb_init(x);
    arb_t factor;
    arb_init(factor);
    domain_t plane;
    domain_init(plane);
    fmpq_t scale, ratio;
    fmpq_init(scale); fmpq_init(ratio);
    fmpq_set_si(scale, 3, 2); fmpq_set_si(ratio, 2, 5);
    acb_ptr roots = _acb_vec_init(n);
    slong *mults = pwpoly_malloc((size_t)n * sizeof(slong));
    *found = *pieces = *work_m = 0;
    *widest = 0;
    int rc = -1;
    /* Avoid an exponent equal to zero at a nonzero endpoint in the
     * fixed-m covering code of the pinned release. An exact common
     * binary scale leaves both roots and relative errors unchanged. */
    double peak = 0.0;
    for (int k = 0; k <= n; k++)
        peak = fmax(peak, fmax(fabs(a[2*k]), fabs(a[2*k+1])));
    if (!(peak > 0 && isfinite(peak))) goto done;
    int expo;
    frexp(peak, &expo);
    for (int k = 0; k <= n; k++) {
        if (!isfinite(a[2*k]) || !isfinite(a[2*k+1])) goto done;
        acb_set_d_d(x, a[2*k], a[2*k+1]);
        if (offsets && k < n && offsets[k]) {
            if ((int64_t)(slong)offsets[k] != offsets[k]) goto done;
            arb_set_si(factor, (slong)offsets[k]);
            arb_mul_2exp_si(factor, factor, -shift);
            arb_add_ui(factor, factor, 1, 256);
            acb_mul_arb(x, x, factor, 256);
        }
        acb_mul_2exp_si(x, x, -expo-4);
        if (!acb_is_exact(x)) goto done;
        acb_poly_set_coeff_acb(p, k, x);
    }
    if (acb_poly_degree(p) != n) goto done;

    slong count;
    ulong wm = m ? (ulong)m : 10;
    if (m) {
        count = pwpoly_isolate_m_acb_poly(roots, p, wm, 2, scale, ratio,
                                           plane, n, 63, 0, NULL);
        for (slong k = 0; k < n; k++) mults[k] = 1;
    } else {
        count = pwpoly_solve_acb_poly(roots, mults, &wm, p, PW_GOAL_APPROXIMATE,
                                      -accuracy, plane, n, 2, scale, ratio, 63, 0, NULL);
    }
    *work_m = (int)wm;
    if (count < 0 || count > n) goto done;
    *pieces = (int)count;
    for (slong k = 0; k < count; k++) {
        if (mults[k] < 1 || mults[k] > n - *found) goto done;
        arb_srcptr re = acb_realref(roots+k), im = acb_imagref(roots+k);
        double u = arf_get_d(arb_midref(re), ARF_RND_NEAR);
        double v = arf_get_d(arb_midref(im), ARF_RND_NEAR);
        if (!isfinite(u) || !isfinite(v)) goto done;
        /* Diagnostic only. Independent coefficient checks on (u,v)
         * account for rounding and do not depend on this ratio. */
        double rad = hypot(mag_get_d(arb_radref(re)), mag_get_d(arb_radref(im)));
        *widest = fmax(*widest, rad/hypot(u, v));
        for (slong i = 0; i < mults[k]; i++) {
            z[2*(*found)] = u;
            z[2*(*found)+1] = v;
            (*found)++;
        }
    }
    rc = *found == n ? 0 : 1;
done:
    pwpoly_free(mults);
    _acb_vec_clear(roots, n);
    fmpq_clear(ratio); fmpq_clear(scale);
    domain_clear(plane);
    arb_clear(factor);
    acb_clear(x);
    acb_poly_clear(p);
    return rc;
}
