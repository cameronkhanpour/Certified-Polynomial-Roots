#ifndef POLYROOTS_PRODUCT_ERROR_H
#define POLYROOTS_PRODUCT_ERROR_H

#include <math.h>

/* Return a*b - p for a rounded product p. All callers use scaled
 * operands well inside the exponent range. The fallback is Dekker's
 * split for binary64. Some MinGW software fma implementations lose
 * low bits in cancellation, so use the split there without native FMA.
 * Both paths require round-to-nearest without reassociation. */
#if defined(POLYROOTS_DEKKER) || (defined(__MINGW32__) && (!defined(__FMA__) || !defined(__OPTIMIZE__)))
#define POLYROOTS_SPLIT_PRODUCT 1
#endif

static inline double polyroots_product_error(double a, double b, double p) {
#ifdef POLYROOTS_SPLIT_PRODUCT
    const double split = 0x1.0000002p27; /* 2^27 + 1 */
    double x = split * a, y = split * b;
    double ah = x - (x - a), al = a - ah;
    double bh = y - (y - b), bl = b - bh;
    double rem = p - ah * bh;
    rem -= al * bh;
    rem -= ah * bl;
    return al * bl - rem;
#else
    return fma(a, b, -p);
#endif
}

/* Accurate a*b - c when a*b and c nearly cancel. */
static inline double polyroots_product_difference(double a, double b, double c) {
#ifdef POLYROOTS_SPLIT_PRODUCT
    double p = a*b;
    return (p-c) + polyroots_product_error(a, b, p);
#else
    return fma(a, b, -c);
#endif
}

#endif
