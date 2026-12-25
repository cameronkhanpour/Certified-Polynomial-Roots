#include "polyroots.h"
#include "lift.h"
#include "power.h"
#include <string.h>
#include <stdlib.h>
#include <math.h>
#include <limits.h>

typedef struct {
    PolyRootsReport report;
    int bounded;
} SolveContext;

/* Crossover chosen on the small-block comparison.
 * Tropical leaves are scaled to peak modulus one in this range unless
 * their exponent spread is extreme. Prefer EA on very tall leaves
 * for stability, and on flat leaves where retries are less common. */
#define POLYROOTS_LARGE 320
static int prefer_ea(int d, double endpoint) {
    if (d >= POLYROOTS_LARGE) return 1;
    return (d >= 160 && endpoint >= 0.125) || (d >= 72 && endpoint < 0x1p-12);
}

static int try_leaf(int d, const cpx *a, cpx *roots, PolyRootsReport *report, int mode) {
    PolyRootsStats *st = &report->stats;
    st->stage2_attempts++;
    FastEAStats fstat;
    int retries;
    int rc = mode == POLYROOTS_PROPOSE
        ? fast_ea_propose_leaf(d, a, roots, &fstat, &retries)
        : fast_ea_solve_leaf(d, a, roots, &fstat, &retries);
    report->retries += retries;
    if (rc != 0 || (mode != POLYROOTS_PROPOSE && !fstat.certified)) return 0;
    if (retries) report->recovered++;
    if (mode == POLYROOTS_PROPOSE) return 1;
    st->stage2_certified++;
    st->last_cert_berr_bound = fstat.cert_berr_bound;
    return 1;
}

static int polyroots_base_complex(int d, const cpx *coeffs, cpx *roots, void *ctx) {
    SolveContext *solver = ctx;
    PolyRootsReport *report = &solver->report;
    if ((solver->bounded == POLYROOTS_PROPOSE && d >= 56) ||
        prefer_ea(d, hypot(coeffs[d].re, coeffs[d].im))) {
        if (try_leaf(d, coeffs, roots, report, solver->bounded)) return 0;
        if (solver->bounded && d >= POLYROOTS_LARGE) return POLYROOTS_UNRESOLVED;
    }
    report->stats.stage3_calls++;
    if (d > report->max_qr_degree) report->max_qr_degree = d;
    return ms_amvw_css_solve(d, coeffs, roots, NULL);
}

static int polyroots_base_real(int d, const double *coeffs, cpx *roots, void *ctx) {
    SolveContext *solver = ctx;
    PolyRootsReport *report = &solver->report;
    if ((solver->bounded == POLYROOTS_PROPOSE && d >= 56) || prefer_ea(d, fabs(coeffs[d]))) {
        cpx *a = malloc((size_t)(d + 1) * sizeof(*a));
        if (!a) return -1;
        for (int i = 0; i <= d; i++) a[i] = (cpx){coeffs[i], 0};
        int ok = try_leaf(d, a, roots, report, solver->bounded);
        free(a);
        if (ok) return 0;
        if (solver->bounded && d >= POLYROOTS_LARGE) return POLYROOTS_UNRESOLVED;
    }
    report->stats.stage3_calls++;
    if (d > report->max_qr_degree) report->max_qr_degree = d;
    return ms_amvw_rds_solve(d, coeffs, roots, NULL);
}

/* Try one nonrecursive power reduction. If it fails, discard the
 * attempt and solve the original block. Never spend large QR work on
 * a proposed factor. */
static int try_power(int n, const double *real, const cpx *a, cpx *roots,
                     PolyRootsReport *out, int mode) {
    if (mode != POLYROOTS_PROPOSE && n < 192) return 0;
    int m;
    cpx *q = polyroots_power_factor(n, real, a, &m);
    if (!q) return 0;
    int d = n / m;
    PolyRootsReport result = {0};
    /* Skip the usual small-block QR crossover. Errors in this factor
     * also appear in every copy of the root list. */
    int ok = try_leaf(d, q, roots, &result, mode);
    int split = ok && mode == POLYROOTS_PROPOSE && m == 2 && n > 160 &&
                !result.retries && fast_ea_split_pairs(n,real,a,q,roots);
    free(q);
    if (!ok) return 0;
    if (!split)
        for (int j = 1; j < m; j++)
            memcpy(roots + j*d, roots, (size_t)d*sizeof(*roots));
    result.power_drop = n - d;
    *out = result;
    return 1;
}

/* Avoid rounding the coefficients by balancing when the endpoints
 * already have a modest range. The extra rounding can overwhelm the
 * residual of a tightly clustered root in a compensated iteration. */
static int modest_range(int n, const double *real, const cpx *a) {
    double peak = 0., low = INFINITY;
    for (int j = 0; j <= n; ++j) {
        double v = real ? fabs(real[j]) : fmax(fabs(a[j].re),fabs(a[j].im));
        if (j == 0 || j == n) low = fmin(low,v);
        peak = fmax(peak,v);
    }
    return peak <= 0x1p120 && low >= 0x1p-120 && low >= peak*0x1p-72;
}

/* Coefficients are ascending, with n the actual degree. A successful
 * call always returns n finite roots, including exact origin roots. */
int polyroots_dispatch(int n, const double *a, const cpx *b, cpx *roots,
                  PolyRootsReport *out, int bounded) {
    if (out) *out = (PolyRootsReport){0};
    if (n < 0 || n > INT_MAX / 256 || (!a && !b) || (n && !roots))
        return POLYROOTS_BAD_INPUT;
    int lo = -1, all_real = b != NULL;
    for (int k = 0; k <= n; k++) {
        cpx c = a ? (cpx){a[k], 0} : b[k];
        if (!isfinite(c.re) || !isfinite(c.im)) return POLYROOTS_BAD_INPUT;
        if (c.im != 0.0) all_real = 0;
        if (c.re != 0.0 || c.im != 0.0) {
            if (lo < 0) lo = k;
        } else if (k == n) return POLYROOTS_BAD_INPUT;
    }
    for (int k = 0; k < lo; k++) roots[k] = (cpx){0, 0};
    if (lo == n) return 0;
    if (all_real) {
        /* Use the same exact-factor tests regardless of the input ABI. */
        double *real = malloc((size_t)(n + 1) * sizeof(*real));
        if (!real) return -1;
        for (int k = 0; k <= n; k++) real[k] = b[k].re;
        int status = polyroots_dispatch(n, real, NULL, roots, out, bounded);
        free(real);
        return status;
    }
    int d = n - lo;
    SolveContext ctx = {.bounded = bounded};
    int rc = 0;
    if (!polyroots_try_lift(d, a ? a + lo : NULL, b ? b + lo : NULL, roots + lo,
                       &ctx.report, bounded) &&
        !try_power(d, a ? a + lo : NULL, b ? b + lo : NULL, roots + lo, &ctx.report, bounded)) {
        TropicalStats *s = &ctx.report.stats.tropical;
        int removed = 0;
        double *q = a ? polyroots_deflate_exact(d, a + lo, roots + lo, &removed) : NULL;
        if (q) {
            int m = d - removed;
            cpx *out_roots = roots + lo + removed;
            /* Keep just one recursive power-substitution branch per call. */
            rc = tropical_solve_real(m, q, out_roots, polyroots_base_real, &ctx, s);
            ctx.report.deflated_roots += removed;
            free(q);
        } else if (bounded == POLYROOTS_PROPOSE && d > 160 &&
                   modest_range(d, a ? a+lo : NULL, b ? b+lo : NULL)) {
            rc = a ? polyroots_base_real(d,a+lo,roots+lo,&ctx)
                   : polyroots_base_complex(d,b+lo,roots+lo,&ctx);
        } else {
            rc = a ? tropical_solve_real(d, a + lo, roots + lo, polyroots_base_real, &ctx, s)
                   : tropical_solve_complex(d, b + lo, roots + lo, polyroots_base_complex, &ctx, s);
        }
    }
    if (out) *out = ctx.report;
    if (rc != 0) return rc;
    for (int i = lo; i < n; i++) {
        if (!isfinite(roots[i].re) || !isfinite(roots[i].im) ||
            (roots[i].re == 0.0 && roots[i].im == 0.0))
            return POLYROOTS_RANGE_ERROR;
    }
    return 0;
}

int polyroots_solve_complex_ex(int n, const cpx *a, cpx *roots, PolyRootsReport *out) {
    return polyroots_dispatch(n, NULL, a, roots, out, 0);
}

int polyroots_solve_real_ex(int n, const double *a, cpx *roots, PolyRootsReport *out) {
    return polyroots_dispatch(n, a, NULL, roots, out, 0);
}

int polyroots_solve_complex_bounded(int n, const cpx *a, cpx *roots, PolyRootsReport *out) {
    return polyroots_dispatch(n, NULL, a, roots, out, 1);
}

int polyroots_solve_real_bounded(int n, const double *a, cpx *roots, PolyRootsReport *out) {
    return polyroots_dispatch(n, a, NULL, roots, out, 1);
}

int polyroots_solve_complex(int n, const cpx *a, cpx *roots, PolyRootsStats *stats_out) {
    PolyRootsReport report;
    int rc = polyroots_solve_complex_ex(n, a, roots, &report);
    if (stats_out) *stats_out = report.stats;
    return rc;
}

int polyroots_solve_real(int n, const double *a, cpx *roots, PolyRootsStats *stats_out) {
    PolyRootsReport report;
    int rc = polyroots_solve_real_ex(n, a, roots, &report);
    if (stats_out) *stats_out = report.stats;
    return rc;
}

/* =========================================================================
 * C-ABI wrapper functions for Python/mpmath benchmark harness
 * ========================================================================= */
int api_amvw_css(int n, const double *re_in, const double *im_in, double *re_out, double *im_out) {
    if (n < 0 || n > INT_MAX / 256 || !re_in || !im_in
        || (n && (!re_out || !im_out))) return POLYROOTS_BAD_INPUT;
    cpx *a = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
    cpx *r = (cpx *)malloc((size_t)n * sizeof(cpx));
    if (!a || (!r && n)) { free(a); free(r); return -1; }
    for (int k = 0; k <= n; k++) a[k] = (cpx){re_in[k], im_in[k]};
    int status = amvw_css_solve(n, a, r, NULL);
    if (!status) for (int i = 0; i < n; i++) { re_out[i] = r[i].re; im_out[i] = r[i].im; }
    free(a); free(r);
    return status;
}

int api_amvw_rds(int n, const double *a_in, double *re_out, double *im_out) {
    if (n < 0 || n > INT_MAX / 256 || !a_in
        || (n && (!re_out || !im_out))) return POLYROOTS_BAD_INPUT;
    cpx *r = (cpx *)malloc((size_t)n * sizeof(cpx));
    if (!r && n) return -1;
    int status = amvw_rds_solve(n, a_in, r, NULL);
    if (!status) for (int i = 0; i < n; i++) { re_out[i] = r[i].re; im_out[i] = r[i].im; }
    free(r);
    return status;
}

int api_ms_amvw_css(int n, const double *re_in, const double *im_in, double *re_out, double *im_out) {
    if (n < 0 || n > INT_MAX / 256 || !re_in || !im_in
        || (n && (!re_out || !im_out))) return POLYROOTS_BAD_INPUT;
    cpx *a = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
    cpx *r = (cpx *)malloc((size_t)n * sizeof(cpx));
    if (!a || (!r && n)) { free(a); free(r); return -1; }
    for (int k = 0; k <= n; k++) a[k] = (cpx){re_in[k], im_in[k]};
    int status = ms_amvw_css_solve(n, a, r, NULL);
    if (!status) for (int i = 0; i < n; i++) { re_out[i] = r[i].re; im_out[i] = r[i].im; }
    free(a); free(r);
    return status;
}

int api_ms_amvw_rds(int n, const double *a_in, double *re_out, double *im_out) {
    if (n < 0 || n > INT_MAX / 256 || !a_in
        || (n && (!re_out || !im_out))) return POLYROOTS_BAD_INPUT;
    cpx *r = (cpx *)malloc((size_t)n * sizeof(cpx));
    if (!r && n) return -1;
    int status = ms_amvw_rds_solve(n, a_in, r, NULL);
    if (!status) for (int i = 0; i < n; i++) { re_out[i] = r[i].re; im_out[i] = r[i].im; }
    free(r);
    return status;
}

int api_polyroots_complex(int n, const double *re_in, const double *im_in, double *re_out, double *im_out,
                     int *splits_out, int *stage2_cert_out, int *stage3_calls_out) {
    if (n < 0 || n > INT_MAX / 256 || !re_in || !im_in
        || (n && (!re_out || !im_out))) return POLYROOTS_BAD_INPUT;
    cpx *a = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
    cpx *r = (cpx *)malloc((size_t)n * sizeof(cpx));
    if (!a || (!r && n)) { free(a); free(r); return -1; }
    for (int k = 0; k <= n; k++) a[k] = (cpx){re_in[k], im_in[k]};
    PolyRootsStats st;
    int status = polyroots_solve_complex(n, a, r, &st);
    if (!status) for (int i = 0; i < n; i++) { re_out[i] = r[i].re; im_out[i] = r[i].im; }
    if (splits_out) *splits_out = st.tropical.num_splits;
    if (stage2_cert_out) *stage2_cert_out = st.stage2_certified;
    if (stage3_calls_out) *stage3_calls_out = st.stage3_calls;
    free(a); free(r);
    return status;
}

int api_polyroots_real(int n, const double *a_in, double *re_out, double *im_out,
                  int *splits_out, int *stage2_cert_out, int *stage3_calls_out) {
    if (n < 0 || n > INT_MAX / 256 || !a_in
        || (n && (!re_out || !im_out))) return POLYROOTS_BAD_INPUT;
    cpx *r = (cpx *)malloc((size_t)n * sizeof(cpx));
    if (!r && n) return -1;
    PolyRootsStats st;
    int status = polyroots_solve_real(n, a_in, r, &st);
    if (!status) for (int i = 0; i < n; i++) { re_out[i] = r[i].re; im_out[i] = r[i].im; }
    if (splits_out) *splits_out = st.tropical.num_splits;
    if (stage2_cert_out) *stage2_cert_out = st.stage2_certified;
    if (stage3_calls_out) *stage3_calls_out = st.stage3_calls;
    free(r);
    return status;
}
