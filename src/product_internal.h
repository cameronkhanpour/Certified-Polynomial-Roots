#ifndef POLYROOTS_PRODUCT_INTERNAL_H
#define POLYROOTS_PRODUCT_INTERNAL_H

#include <stdint.h>
#include "packed_check.h"

/* Common implementation for the explicit fixed-precision call and the
 * automatic checker. The latter may shrink packed digits up the tree. */
enum { POLYROOTS_UNIFORM = 0, POLYROOTS_TAPERED = 1, POLYROOTS_SHARP = 2 };

int polyroots_product_core(int n, const cpx *a, const cpx *roots, int bits,
                      int mode, double *normwise, double *envelope);

/* Also bound all radii and all top-k sums in the same product pass. */
int polyroots_product_adjacent(int n, const cpx *a, const cpx *roots, int bits,
                          int mode, double *normwise, double *envelope, double *adjacent);

/* Integer lower bounds for log2 of the coefficient envelope. */
int polyroots_hull_floors(int n, const cpx *a, int *exponents);

/* Optional simultaneous forward/backward solve on a bounded block. */
int polyroots_try_forward(int n, const cpx *a, cpx *out, double tolerance, PolyRootsBounds *bounds);
typedef struct { cpx w; int index; double target; } PolyRootsMatchPoint;
int polyroots_forward_disks(int n, const cpx *a, const cpx *z, int reversed,
                       const PolyRootsMatchPoint *points, int count, double tail,
                       int full, int *left);

/* Integer-only full-chart accelerator. Coefficients and points contain
 * 2*(n+1) and 2*n components of stride bytes, real then imaginary.
 * The last byte is the sign flag. Orientation has n bytes. A zero return
 * proves each point has a root in its disk, still requiring disjointness. */
int polyroots_integer_disks(int n, int bits, int target, int stride, int limit,
                       const unsigned char *coeff, unsigned char *points,
                       unsigned char *orientation, int *sweeps);
/* Same input format. Refine count <= n points by independent Newton
 * steps, returning only those count inclusion disks. */
int polyroots_integer_has_ifma(void);
int polyroots_integer_newton(int n, int bits, int target, int stride, int limit,
                        const unsigned char *coeff, unsigned char *points,
                        unsigned char *orientation, int *sweeps, int count);

/* Bounded integer angular models. The driver supplies a proven uniform
 * error for the exact function and a table of dyadic twiddles. */
int polyroots_integer_modes(const int *parameters, const unsigned char *input,
                       const unsigned char *roots_of_unity, const int *sectors,
                       unsigned char *points, int *steps, unsigned char *trace);

/* Exact power sums, translations and leaf values for the independent
 * two-tree coefficient audit. See integer_audit.h for the buffer layout. */
int polyroots_integer_series(const int *args, const unsigned char *input,
                        unsigned char *output);
int polyroots_integer_samples(const int *args, int64_t exponent,
                         const unsigned char *input, unsigned char *output);

/* Produce a whole ring of truncated local Taylor models. */
int polyroots_integer_ring(const int *args, const unsigned char *input,
                      const unsigned char *directions, unsigned char *output);

/* Fixed-grid short-vector subdivision. The Python driver supplies the
 * model and budgets. Its callback consumes a blocked center or an
 * accepted local disk before conversion and duplicate suppression. */
typedef int (*PolyRootsCellVisit)(int level, const unsigned char *point);
int polyroots_integer_cells_v3(const int *args, const unsigned char *initial,
                       PolyRootsCellVisit visit, uint64_t *stats);
/* Same 14 parameters with the fine precision and a fifteenth L.
 * The result contains 11 counters instead of 8. */
int polyroots_integer_depth_v1(const int *args, const unsigned char *initial,
                          PolyRootsCellVisit visit, uint64_t *stats);

#endif
