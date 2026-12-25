#ifndef POLYROOTS_PACKED_CHECK_H
#define POLYROOTS_PACKED_CHECK_H

#include "polyroots.h"
#include <stddef.h>

#define POLYROOTS_PACKED_MAX_BITS 2688

/* Optional GMP library, separate from libpolyroots. Ascending complex coefficients.
 * Return 0 with two global upper bounds, 1 if this budget is inconclusive,
 * -1 on workspace allocation failure, -4 on invalid arguments. A bound can
 * exceed the requested tolerance. Always compare BOTH before accepting.
 * Roots may be in any order. Sorting by phase helps the even/odd product
 * tree avoid growth. Use 64 to POLYROOTS_PACKED_MAX_BITS precision bits in steps of
 * 32. Above 128 bits each node also carries a dyadic scale.
 */
int polyroots_bound_product(int n, const cpx *a, const cpx *roots, int bits,
                       double *normwise, double *envelope);

/* The j-th root is the exact complex sum hi[j]+lo[j], with no rounding
 * of that sum. The same precision and status conventions apply. Remove
 * origin factors before calling. Interleave the two arrays identically,
 * preferably in phase order. No matching or copy reuse is assumed. */
int polyroots_bound_split(int n, const cpx *a, const cpx *hi, const cpx *lo, int bits,
                     double *normwise, double *envelope);

/* Enclose a component list by fixed-point grid boxes. Every coordinate
 * is within 2^-bits of its supplied center. The data buffer holds n
 * pairs of signed little-endian two's-complement integers (real, imag),
 * each bits/8 + 8 bytes, to be multiplied by 2^-bits. The order may
 * be chosen by the caller. Degree 1..65536, both endpoints nonzero.
 * Use the precision and return conventions of polyroots_bound_product. */
int polyroots_bound_point_grid(int n, const cpx *a, const unsigned char *data,
                          size_t length, int bits, double *normwise, double *envelope);

typedef struct {
    double normwise, envelope;
    int first_bits, last_bits;  /* 0 compensated, -1 orbit, -2..-11 below, >0 packed */
} PolyRootsBounds;

/* Same status and bounds as the accelerated calls. On success the optional
 * separate adjacent output is an all-scale upper bound for these roots,
 * or +infinity if unavailable. Compare it independently to tolerance. */
int polyroots_solve_complex_adjacent(int n, const cpx *a, cpx *roots, double tolerance,
                                PolyRootsBounds *bounds, PolyRootsReport *report, double *adjacent);
int polyroots_solve_real_adjacent(int n, const double *a, cpx *roots, double tolerance,
                             PolyRootsBounds *bounds, PolyRootsReport *report, double *adjacent);

enum { POLYROOTS_NOT_VERIFIED = -6 };

/* All three functions require 0 < tolerance < 1. Zero status means
 * both global errors are bounded by tolerance. POLYROOTS_NOT_VERIFIED means
 * a candidate could not be accepted. Other errors use polyroots.h statuses.
 * Output bounds and solver reports are optional. Never accept a failed
 * list. Only on POLYROOTS_NOT_VERIFIED may a caller use the bounded output
 * as guesses for a separate solve with its own check. On other failures
 * discard the entire root list. Buffers must not overlap. The two solve calls
 * can try one higher-precision refinement if the first check fails.
 * The solver report describes the initial bounded solve. Bounds always
 * refer to the accepted list on success. Checking a supplied candidate
 * never changes the list or performs a refinement. */
int polyroots_check_candidate(int n, const cpx *a, const cpx *roots,
                         double tolerance, PolyRootsBounds *bounds);
int polyroots_solve_real_checked(int n, const double *a, cpx *roots, double tolerance,
                            PolyRootsBounds *bounds, PolyRootsReport *report);
int polyroots_solve_complex_checked(int n, const cpx *a, cpx *roots, double tolerance,
                               PolyRootsBounds *bounds, PolyRootsReport *report);

/* Accelerated native path. Same contracts and failure statuses as Checked.
 * A budget of -2 denotes the arc-wise Fourier product certificate.
 * A budget of -3 denotes the scaled coefficientwise product check.
 * A budget of -4 denotes a matched polygon.
 * A first budget of -5 also certifies relative root locations at
 * 1e-10. last_bits then records the final product check.
 * A budget of -6 denotes hierarchical sampling. This is a label in
 * PolyRootsBounds, independent of the function's return status.
 * A budget of -7 denotes a repeated product on the Fourier grid.
 * A budget of -8 denotes a matched power of a binomial.
 * A budget of -9 denotes the locally scaled product tree.
 * A budget of -10 denotes the midpoint Fourier product tree.
 * A budget of -11 denotes that tree with direct initial samples.
 * The complete solver with deterministic restart lives in dyadic_solver.py. */
int polyroots_check_candidate_accelerated(int n, const cpx *a, const cpx *roots,
                               double tolerance, PolyRootsBounds *bounds);
/* Standalone check of roots[j]*2^exponents[j]. Strip exact origins
 * first. Positive degree and nonzero endpoints required. A finite
 * -9 pair after POLYROOTS_NOT_VERIFIED proves a miss. All other failures
 * are inconclusive. The check declines above degree 32768. */
int polyroots_check_scaled_accelerated(int n, const cpx *a, const cpx *roots, const int *exponents,
                            double tolerance, PolyRootsBounds *bounds);
/* Standalone midpoint and ordinary Fourier attempts. Both include
 * phase sorting and require nonzero endpoints. The midpoint filter
 * needs n >= 256. Both decline above 2^22. Only a zero status proves
 * success. No subsequent check or change of the candidate. */
int polyroots_check_band_accelerated(int n, const cpx *a, const cpx *roots,
                          double tolerance, PolyRootsBounds *bounds);
int polyroots_check_arcs_accelerated(int n, const cpx *a, const cpx *roots,
                          double tolerance, PolyRootsBounds *bounds);
/* Standalone O(n log n) attempt by sampling the entire root product.
 * Requires positive degree and nonzero endpoints. The order and values
 * are unchanged. Only a zero STATUS certifies the candidate. */
int polyroots_check_samples_accelerated(int n, const cpx *a, const cpx *roots,
                             double tolerance, PolyRootsBounds *bounds);
/* Standalone attempt on powers of a binomial. Degree >= 2 and nonzero
 * endpoints required. A zero status bounds both backward errors. Only
 * a FINITE relative value also certifies a matching to the original
 * roots, including exact multiplicities. Buffers must not overlap. */
int polyroots_solve_ring_accelerated(int n, const cpx *a, cpx *roots, double tolerance,
                           PolyRootsBounds *bounds, double *relative);
/* Check the exact sums hi[j]+lo[j] at the requested tolerance. Positive
 * degree and nonzero endpoints required. Prefer phase order. A nonzero
 * status never authorizes a result. No input buffer is modified. */
int polyroots_check_split_accelerated(int n, const cpx *a, const cpx *hi, const cpx *lo,
                           double tolerance, PolyRootsBounds *bounds);
/* Try a phase-ordered two-limb proposal and certify the exact sums.
 * Requires nonzero endpoints, degree 1 through 2^22 and disjoint
 * buffers. Only use the outputs after a zero return. No per-root
 * accuracy or normalization of the individual limbs is assumed. */
int polyroots_solve_split_accelerated(int n, const cpx *a, cpx *hi, cpx *lo,
                           double tolerance, PolyRootsBounds *bounds);
int polyroots_solve_complex_accelerated(int n, const cpx *a, cpx *roots, double tolerance,
                             PolyRootsBounds *bounds, PolyRootsReport *report);
int polyroots_solve_real_accelerated(int n, const double *a, cpx *roots, double tolerance,
                          PolyRootsBounds *bounds, PolyRootsReport *report);

/* Optional stronger contract on nonzero endpoints, 1 <= n <= 1024.
 * start may be NULL for automatic seeds. On zero status the product
 * passes tolerance and a bijection with the input roots has relative
 * error at most *relative <= target <= 1e-6. Buffers must not overlap.
 * Discard out and all bounds on any nonzero return. */
int polyroots_polish_accelerated(int n, const cpx *a, const cpx *start, cpx *out,
                      double tolerance, double target, PolyRootsBounds *bounds, double *relative);

/* Check the given list without moving it. Zero status certifies both
 * global errors and a relative match to all roots of the input.
 * Requires nonzero endpoints, 8 <= n <= 2^20, 2^-44 <= target <= 2^-26.
 * May decline, including on overlaps or unsupported arithmetic. */
int polyroots_match_accelerated(int n, const cpx *a, const cpx *roots, double tolerance,
                     double target, PolyRootsBounds *bounds);

/* Additional checked solver with a separate power of two at each root.
 * On success the j-th root is EXACTLY roots[j] * 2^exponents[j] for
 * purposes of both bounds. Keep both arrays. The optional report gives
 * the number of separated blocks, the number using a nonzero exponent,
 * the largest block, the largest QR degree inside any block, and
 * the number of blocks with a certified coefficient truncation.
 * This call accepts real data as complex numbers with zero imaginary
 * components. Failure and buffer rules are the same as above. */
typedef struct {
    double normwise, envelope;
    int blocks, tilted, largest_block, max_qr_degree, trimmed;
} PolyRootsScaledReport;

int polyroots_solve_scaled_checked(int n, const cpx *a, cpx *roots, int *exponents,
                              double tolerance, PolyRootsScaledReport *report);

/* Root proposals and certificates within the same block join. */
int polyroots_solve_scaled_accelerated(int n, const cpx *a, cpx *roots, int *exponents,
                            double tolerance, PolyRootsScaledReport *report);

#endif
