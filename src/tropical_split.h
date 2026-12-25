#ifndef TROPICAL_SPLIT_H
#define TROPICAL_SPLIT_H

#include "amvw_baseline.h"

/* Callback for solving an unsplit, balanced polynomial block of degree d */
typedef int (*base_complex_solver_fn)(int d, const cpx *coeffs, cpx *roots, void *ctx);
typedef int (*base_real_solver_fn)(int d, const double *coeffs, cpx *roots, void *ctx);

typedef struct {
    int num_splits;
    int num_rejected_splits;
    int max_block_degree;
    double max_kappa_split;
} TropicalStats;

/*
 * Solve complex polynomial p(z) = sum_{k=0}^n coeffs[k] z^k using
 * tropical-envelope splitting + minimax balancing + base_solver.
 */
int tropical_solve_complex(
    int n, const cpx *coeffs, cpx *roots,
    base_complex_solver_fn base_solver, void *ctx,
    TropicalStats *stats_out
);

/*
 * Solve real polynomial p(z) = sum_{k=0}^n coeffs[k] z^k using
 * tropical-envelope splitting + minimax balancing + base_solver.
 */
int tropical_solve_real(
    int n, const double *coeffs, cpx *roots,
    base_real_solver_fn base_solver, void *ctx,
    TropicalStats *stats_out
);

#endif
