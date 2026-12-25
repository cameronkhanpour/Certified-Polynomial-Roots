#ifndef MS_AMVW_H
#define MS_AMVW_H

#include "amvw_baseline.h"

/*
 * Accelerated Multishift Single-Sqrt Core-Chasing Companion QR (MS-AMVW):
 * - Single-sqrt, single-div improved turnover (preserves s_1...s_n to high relative
 *   accuracy AND immune to gimbal lock at s_hat -> 0) with branchless Newton-Raphson
 *   unitarity renormalization.
 * - Tightly-coupled multishift wavefront bulge chasing (m simultaneous disjoint bulges
 *   for SIMD / ILP parallelism and L1 cache reuse).
 * - Trailing w x w submatrix Hessenberg QR multishift extraction.
 */
int ms_amvw_css_solve(int n, const cpx *coeffs, cpx *roots, int *total_shifts_out);
int ms_amvw_rds_solve(int n, const double *coeffs, cpx *roots, int *total_shifts_out);

#endif
