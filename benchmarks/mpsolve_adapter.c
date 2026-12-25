/* Optional comparison with MPSolve 3.2.1. This file is compiled
 * separately. Neither the library nor its headers are needed by the solver. */
#include <mps/mps.h>
#include <stddef.h>

/* This exported API is also used by the 3.2.1 command-line program
 * for its thread limit. It isn't declared in the installed headers. */
extern void mps_thread_pool_set_concurrency_limit(mps_context *,mps_thread_pool *,unsigned int);

int compare_mpsolve(int n, const double *a, double *roots, int bits, int secular) {
    if (n<1 || !a || !roots || bits<1 || (!a[0] && !a[1]) ||
            (!a[2*n] && !a[2*n+1]) || sizeof(cplx_t)!=2*sizeof(double)) return -1;
    mps_context *ctx = mps_context_new();
    if (!ctx) return -2;
    mps_thread_pool_set_concurrency_limit(ctx,NULL,1);
    mps_monomial_poly *p = mps_monomial_poly_new(ctx,n);
    int status = -3;
    if (p) {
        for (int k = 0; k <= n; ++k)
            mps_monomial_poly_set_coefficient_d(ctx,p,k,a[2*k],a[2*k+1]);
        mps_context_set_output_prec(ctx,bits);
        mps_context_set_output_goal(ctx,MPS_OUTPUT_GOAL_APPROXIMATE);
        mps_context_select_algorithm(ctx,secular ? MPS_ALGORITHM_SECULAR_GA :
                                                  MPS_ALGORITHM_STANDARD_MPSOLVE);
        mps_context_set_input_poly(ctx,MPS_POLYNOMIAL(p));
        mps_mpsolve(ctx);
        if (!mps_context_has_errors(ctx) && mps_context_get_degree(ctx)==n) {
            cplx_t *buf = (cplx_t *)roots;
            status = mps_context_get_roots_d(ctx,&buf,NULL);
        }
        mps_polynomial_free(ctx,MPS_POLYNOMIAL(p));
    }
    mps_context_free(ctx);
    return status;
}
