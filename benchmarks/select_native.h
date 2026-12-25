#ifndef POLYROOTS_SELECT_NATIVE_H
#define POLYROOTS_SELECT_NATIVE_H

#include "polyroots.h"
#include "packed_check.h"

enum {
    SELECT_CORE = 0,
    SELECT_MICRO,
    SELECT_DUAL,
    SELECT_SWEEP,
    SELECT_GRID,
    SELECT_GRID_SWEEP,
    SELECT_ORBIT,
    SELECT_RING,
    SELECT_SCALE,
    SELECT_CURVED,
    SELECT_RADIAL,
    SELECT_NEAR_PAIRS,
    SELECT_LIFT,
    SELECT_CENTERED,
    SELECT_EDGES,
    SELECT_GRADED
};

typedef struct {
    PolyRootsBounds bounds;
    double relative; /* negative if no location proof was requested or obtained */
    int route;
} SelectReport;

/* A return of zero certifies both global errors for the whole list.
 * Use exactly one of real or a, in ascending order, and disjoint output.
 * When include_core is nonzero, run the regular native solver on a miss.
 * These bounded attempts can decline. See select_roots.py for completion. */
int polyroots_try_select(int n, const double *real, const cpx *a, cpx *z, double tol, int include_core,
                    SelectReport *report);

/* Whole-list interpolation and relative locations for up to 384 points. */
int polyroots_check_residual(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *bounds,
                        double *location);

/* Only the dyadic scaling and Fourier check, without modifying z. */
int polyroots_check_scale(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *bounds);

/* A unit-circle check for each group of comparable radii, with
 * certified recombination. The optional shifts are exact binary
 * exponents, one per supplied root. */
int polyroots_check_radial(int n, const cpx *a, const cpx *z, const int *shifts, double tol,
                      PolyRootsBounds *bounds);

/* A named shortcut for a supplied exactly conjugate-closed list. */
int polyroots_check_half(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *bounds);

/* Whole-list Fourier certificate using a shared binary grid.
 * Applies to ordinary-scale supplied points and can decline. */
int polyroots_check_lattice(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *bounds);

/* Check the complete lift of a low degree compressed polynomial. */
int polyroots_check_lift(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *bounds);

/* Select the most relevant shortcuts. */
int polyroots_check_select(int n, const cpx *a, const cpx *z, const int *shifts, double tol,
                      PolyRootsBounds *bounds);

#endif
