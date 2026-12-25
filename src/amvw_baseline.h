#ifndef AMVW_BASELINE_H
#define AMVW_BASELINE_H

#include <stdint.h>

typedef struct {
    double cr;
    double ci;
    double s;
} CRot;

typedef struct {
    double c;
    double s;
} RRot;

typedef struct {
    double re;
    double im;
} cpx;

/*
 * AMVW-CSS baseline (complex single shift) from Aurentz et al. (2015).
 * The improved turnover uses equation (5.3) of Aurentz et al., Part II
 * (2018), doi:10.1137/17M1152802, with Taylor renormalization.
 *
 * coeffs[0..n]: polynomial coefficients p(z) = sum_{k=0}^n coeffs[k] z^k
 *               (coeffs[n] != 0, coeffs[0] != 0).
 * roots[0..n-1]: output computed roots.
 * Returns 0 on success, nonzero on failure/non-convergence.
 */
int amvw_css_solve(int n, const cpx *coeffs, cpx *roots, int *total_iters_out);

/*
 * AMVW-RDS baseline (real double shift) from Aurentz et al. (2015).
 * The improved turnover uses equation (5.3) of Aurentz et al., Part II
 * (2018), doi:10.1137/17M1152802, with Taylor renormalization.
 *
 * coeffs[0..n]: real polynomial coefficients p(z) = sum_{k=0}^n coeffs[k] z^k.
 * roots[0..n-1]: output computed roots (complex conjugate pairs).
 * Returns 0 on success, nonzero on failure/non-convergence.
 */
int amvw_rds_solve(int n, const double *coeffs, cpx *roots, int *total_iters_out);

#endif
