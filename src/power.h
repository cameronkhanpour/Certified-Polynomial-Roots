#ifndef POLYROOTS_POWER_H
#define POLYROOTS_POWER_H

#include "amvw_baseline.h"

/* Try a coefficient-checked square or cube. On success write its
 * multiplicity m to power, and return a newly allocated, scaled factor
 * of degree n/m. Exactly one of the two input pointers is non-NULL. */
cpx *polyroots_power_factor(int n, const double *real, const cpx *a, int *power);

#endif
