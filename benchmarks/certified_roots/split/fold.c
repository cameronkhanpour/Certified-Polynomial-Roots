/* A dyadic Fourier quantizer using the trace exponential.
 *
 * An untrusted floating-point proposal. Use the independent inverse audit
 * in fold.py for decisions. Directions use negative-sign Fourier phases.
 * No allocations or global state. C11, IEEE binary64.
 */
#include <math.h>
#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32)
#define CERTIFIED_ROOTS_PUBLIC __declspec(dllexport)
#else
#define CERTIFIED_ROOTS_PUBLIC __attribute__((visibility("default")))
#endif

typedef struct {
    double x, y;
} Z;
_Static_assert(sizeof(Z) == 2 * sizeof(double), "expected interleaved complex storage");
static const double h = 0x1.6a09e667f3bcdp-1; /* 1/sqrt(2) */

static inline Z add(Z a, Z b) { return (Z){a.x + b.x, a.y + b.y}; }
static inline Z sub(Z a, Z b) { return (Z){a.x - b.x, a.y - b.y}; }
static inline Z times(Z z, double s) { return (Z){z.x * s, z.y * s}; }
static inline Z phase(Z a, Z b) { return (Z){a.x * b.x - a.y * b.y, a.y * b.x + a.x * b.y}; }
static inline Z unphase(Z a, Z b) { return (Z){a.x * b.x + a.y * b.y, a.x * b.y - a.y * b.x}; }

/* sinh(sqrt(x))/sqrt(x) and asinh(sqrt(x))/sqrt(x) near the origin.
 * Use only for x <= .016 (including the continuous values at zero).
 */
static inline double sinhc(double x) {
    return 1 + x * (1. / 6 +
                    x * (1. / 120 + x * (1. / 5040 + x * (1. / 362880 + x * (1. / 39916800)))));
}
static inline double asinhc(double x) {
    return 1 +
           x * (-1. / 6 +
                x * (3. / 40 + x * (-5. / 112 +
                                    x * (35. / 1152 +
                                         x * (-63. / 2816 +
                                              x * (231. / 13312 +
                                                   x * (-143. / 10240 + x * (6435. / 557056))))))));
}

/* The two eigenvalues are a*exp(t)+b*exp(-t) and its swap. Compute
 * their geometric mean and half their log ratio divided by t without
 * subtracting nearly equal values. The latter is the tilt of the target.
 */
static inline int tilt(double a, double b, double t2, double *mass, double *rate) {
    double sum = a + b;
    if (!(t2 <= 160000) || !(sum > 0 && sum < 0x1p480))
        return 1;
    if (t2 <= 0x1p-6) {
        double p = sinhc(t2);
        double m = sqrt(sum * sum + 4 * a * b * t2 * p * p);
        double u = (a - b) * p / m;
        *mass = m;
        *rate = u * asinhc(u * u * t2);
    } else {
        double t = sqrt(t2);
        double s = sinh(t);
        double m = hypot(sum, 2 * sqrt(a * b) * s);
        *mass = m;
        *rate = asinh((a - b) * s / m) / t;
    }
    return 0;
}

/* x enters as a target and leaves as the residual in the same units.
 * y is strided to place the even and odd symbols in their final order.
 * The scratch arrays hold one child weight and one tilt per pair. */
static int visit(Z *x, const double *w, size_t n, size_t stride, const Z *roots, double beta2, Z *y,
                 double *next, Z *delta) {
    if (n == 1) {
        Z a = x[0];
        if (!(fabs(a.x) < 0x1p52 && fabs(a.y) < 0x1p52))
            return 1;
        y[0] = (Z){nearbyint(a.x), nearbyint(a.y)};
        x[0] = sub(y[0], a);
        return 0;
    }
    const size_t s = n / 2;
    for (size_t i = 0; i < s; ++i) {
        Z a = x[i], b = x[i + s];
        x[i] = times(add(a, b), h);
        x[i + s] = times(unphase(roots[stride * i], sub(a, b)), h);
        next[i] = w[i] + w[i + s];
    }
    const double alpha2 = .5 * beta2;
    if (visit(x, next, s, 2 * stride, roots, alpha2, y, next + s, delta + s))
        return 1;
    for (size_t i = 0; i < s; ++i) {
        Z u = x[i];
        double rate;
        if (tilt(w[i], w[i + s], alpha2 * (u.x * u.x + u.y * u.y), next + i, &rate))
            return 1;
        delta[i] = times(u, rate);
        x[i + s] = sub(x[i + s], unphase(roots[stride * i], delta[i]));
    }
    if (visit(x + s, next, s, 2 * stride, roots, alpha2, y + stride, next + s, delta + s))
        return 1;
    for (size_t i = 0; i < s; ++i) {
        Z u = x[i], v = sub(phase(roots[stride * i], x[i + s]), delta[i]);
        x[i] = times(add(u, v), h);
        x[i + s] = times(sub(u, v), h);
    }
    return 0;
}

/* All arrays disjoint. Complex arrays x, y, delta have n entries.
 * roots contains n/2 unit phases. work has 2*n doubles. */
CERTIFIED_ROOTS_PUBLIC int certified_roots_fold(size_t n, Z *x, const Z *roots, double beta2, Z *y, double *work,
                            Z *delta) {
    if (!x || !y || !roots || !work || !delta || !n || (n & (n - 1)) || n > SIZE_MAX / sizeof(Z) ||
        !(beta2 > 0 && beta2 < 0x1p32))
        return 2;
    for (size_t i = 0; i < n; ++i)
        work[i] = 1;
    return visit(x, work, n, 1, roots, beta2, y, work + n, delta);
}
