#ifndef FAST_EA_FMM_H
#define FAST_EA_FMM_H

#include "amvw_baseline.h"

typedef struct {
    int iterations;
    int certified;          /* 1 if the numerical backward error test passed */
    double cert_theta;      /* positive row-sum estimate */
    double cert_berr_bound; /* estimate of the bound on ||a - a_tilde||_2 / ||a||_2 */
    int num_shells_last;    /* number of annular FFT shells used on final pass */
} FastEAStats;

/* One unperturbed EA attempt. A zero status means that the estimated
 * errors passed the global test. Assumes nonzero constant and leading
 * coefficients. No QR or perturbation is performed by these functions. */
int fast_ea_fmm_solve_complex(
    int n, const cpx *coeffs, cpx *roots, FastEAStats *stats_out
);

int fast_ea_fmm_solve_real(
    int n, const double *coeffs, cpx *roots, FastEAStats *stats_out
);

/* The leaf driver also allows two mixed-precision recovery attempts. */
int fast_ea_solve_leaf(int n, const cpx *a, cpx *roots, FastEAStats *st, int *retries);

/* Internal root candidate. A zero return still requires an independent
 * whole-list check. Does not perform the numerical row-sum test. */
int fast_ea_propose_leaf(int n, const cpx *a, cpx *roots, FastEAStats *st, int *retries);

/* Optional full-precision sweep for aligned phases and wide scales.
 * A zero return is only a proposal for the global product check. */
int fast_ea_coherent(int n, const cpx *a, cpx *z, double tolerance);

/* Propose an improved list of n finite nonzero roots for a degree-n
 * polynomial with nonzero endpoints. Set perturbed if the original
 * list needed a shared perturbation. Success (0) still requires
 * independent verification. Discard the buffer on failure (-1). */
int fast_ea_refine(int n, const cpx *a, cpx *roots, int perturbed);

/* One batched proposal for use with an independent high-precision check.
 * Same input conditions as fast_ea_refine. The buffers must not overlap.
 * On success (0), form z[i] - correction[i] in extra precision. The
 * input z is preserved. Nonzero status means discard the proposal. */
int fast_ea_corrections(int n, const cpx *a, const cpx *z, cpx *correction);
/* Same proposal-only contract. Use a direct SIMD pass on sparse shells. */
int fast_ea_accelerated_corrections(int n, const cpx *a, const cpx *z, cpx *correction);

/* First proposal retaining the residual of the final update.
 * Numerical only. Certify hi+lo separately before use. */
int fast_ea_accelerated_extra(int n, const cpx *a, cpx *hi, cpx *lo);

/* Numerical proposal for the approximate square filter. Supply n/2
 * factor roots in the first half of an n-point array. A zero return
 * preserves those roots. A nonzero return proposes n separate points. */
int fast_ea_split_pairs(int n, const double *real, const cpx *a, const cpx *q, cpx *z);

/* Optional interaction step for external refinement of finite, distinct
 * nonzero points. Write sum_{j != i} 1/(z[i]-z[j]) to each active entry.
 * 'active' may be NULL for all targets. Arrays must not overlap. This
 * numerical approximation ignores coincident points. Return 0 on success
 * and -1 for invalid input, a rejected tree, or nonfinite output. */
int fast_ea_interactions(int n, const cpx *z, const unsigned char *active, cpx *sums);

/* Optional independent check for a single finite ascending slice of
 * count coefficients. With z=x+iy, parts[0]+parts[1] approximate p(z),
 * parts[2]+parts[3] approximate z*p'(z). Supply two doubles in bounds.
 * For the returned parts interpreted exactly, allow an absolute error of
 * count*2^-95*bounds[0] + 2^-48*bounds[1] in the value, and count times
 * this in z*p'(z). Requires strict IEEE operations with the specified evaluation order. Returns -1 when unavailable or inconclusive. */
int polyroots_compensated_jet(int count, const cpx *a, double x, double y, cpx *parts, double *bounds);

/* Test the strict compilation and current floating-point environment. */
int polyroots_jet_ready(void);

/* Only after a successful call to polyroots_compensated_jet with the same
 * slice, z and IEEE arithmetic. For d=order in [2,8], approximate
 * sum j^d a[j] z^j to absolute error 2^-47 count^(d+1) bounds[0]. */
int polyroots_jet_moment(int count, const cpx *a, double x, double y, int order, cpx *value);

/* Same preconditions as polyroots_jet_moment. Supply space for three parts.
 * Their sum approximates p(z) with absolute error <= 2^-46 * *bound. */
int polyroots_jet_deep(int count, const cpx *a, double x, double y, cpx *parts, double *bound);

#endif
