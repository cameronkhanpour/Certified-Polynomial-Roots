#ifndef POLYROOTS_H
#define POLYROOTS_H

#include "amvw_baseline.h"
#include "tropical_split.h"
#include "ms_amvw.h"
#include "fast_ea_fmm.h"

typedef struct {
    TropicalStats tropical;
    int stage2_attempts;
    int stage2_certified;
    int stage3_calls;
    double last_cert_berr_bound;
} PolyRootsStats;

/* Extended diagnostics. Keep the layout of PolyRootsStats and the existing
 * entry points unchanged for clients that allocate their own buffers. */
typedef struct {
    PolyRootsStats stats;
    int max_qr_degree;    /* largest block sent to MS-AMVW */
    int lifted_roots;     /* roots returned by power substitution */
    int retries;          /* number of mixed-precision recovery passes */
    int recovered;        /* rejected blocks solved by these passes */
    int deflated_roots;  /* roots removed by checked binomial divisions */
    int power_drop;      /* degree saved by coefficient-checked powers */
} PolyRootsReport;

/* n is the true degree. Supply n+1 finite coefficients in ascending
 * order with a nonzero leading coefficient and space for n complex
 * roots. The output and input must not overlap. Check the return value
 * before reading any roots. Statistics and reports are optional.
 *
 * Zero means success. Negative values include -1 (internal error),
 * -2 (QR did not converge), and the statuses below. The stage2_certified
 * field counts passes of a numerical test, not interval certificates. */
enum {
    POLYROOTS_UNRESOLVED = -3,
    POLYROOTS_BAD_INPUT = -4,
    POLYROOTS_RANGE_ERROR = -5
};

/* The bounded variants skip companion QR at degree >= 320. They return
 * POLYROOTS_UNRESOLVED when a large block fails every fast attempt. Small
 * direct, graded Hessenberg and companion QR kernels remain enabled. */
int polyroots_solve_complex_bounded(int n, const cpx *coeffs, cpx *roots, PolyRootsReport *report);
int polyroots_solve_real_bounded(int n, const double *coeffs, cpx *roots, PolyRootsReport *report);

/* The default solver retains the original last-resort QR fallback. */
int polyroots_solve_complex_ex(int n, const cpx *coeffs, cpx *roots, PolyRootsReport *report);
int polyroots_solve_real_ex(int n, const double *coeffs, cpx *roots, PolyRootsReport *report);
int polyroots_solve_complex(int n, const cpx *coeffs, cpx *roots, PolyRootsStats *stats_out);
int polyroots_solve_real(int n, const double *coeffs, cpx *roots, PolyRootsStats *stats_out);

/* Also expose C-ABI flat double arrays for Python ctypes benchmarking */
int api_amvw_css(int n, const double *re_in, const double *im_in, double *re_out, double *im_out);
int api_amvw_rds(int n, const double *a_in, double *re_out, double *im_out);
int api_ms_amvw_css(int n, const double *re_in, const double *im_in, double *re_out, double *im_out);
int api_ms_amvw_rds(int n, const double *a_in, double *re_out, double *im_out);
int api_polyroots_complex(int n, const double *re_in, const double *im_in, double *re_out, double *im_out,
                     int *splits_out, int *stage2_cert_out, int *stage3_calls_out);
int api_polyroots_real(int n, const double *a_in, double *re_out, double *im_out,
                  int *splits_out, int *stage2_cert_out, int *stage3_calls_out);

#endif
