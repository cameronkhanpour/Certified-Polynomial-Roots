#ifndef POLYROOTS_LIFT_H
#define POLYROOTS_LIFT_H

#include "polyroots.h"

/* In addition to the ordinary (0) and bounded (1) entry points a
 * proposal can be requested by checked.c before a global check. */
enum { POLYROOTS_PROPOSE = 2 };

int polyroots_dispatch(int n, const double *real, const cpx *complex_a, cpx *roots,
                  PolyRootsReport *report, int bounded);

/* Exactly one input vector is non-NULL. Returns 1 on success, otherwise
 * the caller runs the ordinary solver and ignores any partial output. */
int polyroots_try_lift(int n, const double *real, const cpx *complex_a,
                  cpx *roots, PolyRootsReport *report, int bounded);

/* On success returns an allocated quotient and writes the removed roots. */
double *polyroots_deflate_exact(int n, const double *a, cpx *z, int *removed);

#endif
