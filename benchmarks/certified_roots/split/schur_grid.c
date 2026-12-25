/* Bounded-size blocks for the causal Schur grid proposal.
   The independent inverse audit alone may authorize this candidate. */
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
_Static_assert(sizeof(Z) == 2 * sizeof(double), "requires interleaved binary64");
static inline Z plus(Z a, Z b) { return (Z){a.x + b.x, a.y + b.y}; }
static inline Z minus(Z a, Z b) { return (Z){a.x - b.x, a.y - b.y}; }
static inline Z times(Z a, Z b) { return (Z){a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x}; }
static inline Z scale(Z a, double b) { return (Z){a.x * b, a.y * b}; }
static inline Z star(Z a) { return (Z){a.x, -a.y}; }
static inline double inner(Z a, Z b) { return a.x * b.x + a.y * b.y; }

/* Advance the displaced rows G,H and the bottom row Q,D.
   For a single degree-one transfer, D gains a leading factor z and
   the new G drops its first (zero) entry. */
static void advance(unsigned n, Z a, Z f, Z *restrict g, Z *restrict h, Z *restrict q,
                    Z *restrict d) {
    Z last = {0, 0};
    for (unsigned i = 0; i < n; ++i) {
        Z u = plus(q[i], times(d[i], a));
        Z v = plus(d[i], times(q[i], star(a)));
        Z t = minus(plus(g[i], times(h[i], a)), times(u, f));
        h[i] = minus(plus(h[i], times(g[i], star(a))), times(v, f));
        q[i] = u;
        d[i] = last;
        last = v;
        if (i)
            g[i - 1] = t;
    }
}

/* The Laurent arrays are centered at coefficient zero. Only the
   central 2*(n-1)-1 coefficients can affect any later prediction. */
static void steer(int n, Z a, const Z *restrict c, const Z *restrict e, Z *restrict next,
                  Z *restrict mass) {
    Z square = times(a, a);
    double norm = 1 + inner(a, a);
    for (int i = 2 - n; i <= n - 2; ++i) {
        int j = i + 1;
        next[i] = plus(plus(c[j], times(a, e[j])), times(square, star(c[-j])));
        mass[i] =
            plus(scale(e[i], norm), scale(plus(times(star(a), c[i]), times(a, star(c[-i]))), 2));
    }
}

/* Right multiplication by one Schur transfer, storing just A and Q.
   Read both ends of the reversed rows before overwriting either. */
static void extend(unsigned k, Z v, Z *restrict a, Z *restrict q) {
    for (unsigned i = 0; i <= k / 2; ++i) {
        unsigned j = k - i;
        Z al = a[i], ar = a[j], ql = q[i], qr = q[j];
        a[i] = plus(al, times(v, star(qr)));
        q[i] = plus(ql, times(v, star(ar)));
        a[j] = plus(ar, times(v, star(ql)));
        q[j] = plus(qr, times(v, star(al)));
    }
}

/* Disjoint arrays. Mutable work is 12*m complex numbers. Its first 4*m
   entries hold the four input rows and the next two groups of 2*m
   each hold centered Laurent arrays at offset m-1, with one slack entry.
   The final 4*m are free scratch. pair has 2*m entries, the other
   complex vectors have m. stats is gain, largest energy, moves. */
static int schur_block(unsigned m, const Z *restrict y, const double *restrict widths,
                       Z *restrict work, Z *restrict pair, Z *restrict symbols, Z *restrict alpha,
                       Z *restrict series, double *restrict stats, unsigned degree,
                       const Z *restrict filter) {
    if (!m || m > 2048 || !y || !widths || !work || !pair || !symbols || !alpha || !series ||
        !stats)
        return 2;
    Z *g = work, *h = g + m, *q = h + m, *d = q + m;
    Z *c = work + 5 * m - 1, *e = c + 2 * m, *next = e + 2 * m, *mass = next + 2 * m;
    for (unsigned j = 0; j < 2 * m; ++j)
        pair[j] = (Z){0, 0};
    pair[m].x = 1;
    double peak = 0, gain = 1;
    unsigned count = 0;
    for (unsigned k = 0; k < m; ++k) {
        double energy = e[0].x, w = widths[k];
        gain = h[0].x;
        if (!(gain > 0.245 && gain < 1.01 && energy > 0 && energy < 12.1 && w > 0 &&
              fabs(q[0].x - 1) + fabs(q[0].y) + fabs(d[0].x) + fabs(d[0].y) + fabs(h[0].y) < .01))
            return 1;
        /* Previous blocks have already contributed through y. Only
           the strictly lower triangle within this block is missing. */
        Z input = y[k];
        for (unsigned j = 1; j <= degree && j <= k; ++j)
            input = plus(input, times(filter[j], scale(series[k - j], widths[k - j])));
        Z p = plus(input, scale(g[0], w));
        if (!(fabs(p.x) < 0x1p50 && fabs(p.y) < 0x1p50))
            return 1;
        Z shifted = minus(p, scale(c[0], gain * w / (8 * (gain + energy / 16))));
        if (!(fabs(shifted.x) < 0x1p50 && fabs(shifted.y) < 0x1p50))
            return 1;
        Z b = {nearbyint(shifted.x), nearbyint(shifted.y)};
        if (b.x != nearbyint(p.x) || b.y != nearbyint(p.y))
            count++;
        Z a = scale(minus(b, p), 1 / (gain * w));
        Z f = plus(g[0], scale(a, gain));
        gain *= 1 - inner(a, a);
        if (!(gain > 0.245))
            return 1;
        if (peak < energy)
            peak = energy;
        symbols[k] = b;
        alpha[k] = a;
        series[k] = f;
        extend(k, a, pair, pair + m);
        unsigned n = m - k;
        if (n > 1) {
            advance(n, a, f, g, h, q, d);
            steer((int)n, a, c, e, next, mass);
            Z *t = c;
            c = next;
            next = t;
            t = e;
            e = mass;
            mass = t;
        }
    }
    stats[0] = gain;
    stats[1] = peak;
    stats[2] = (double)count;
    return 0;
}

CERTIFIED_ROOTS_PUBLIC int certified_roots_schur_block(unsigned m, const Z *y, const double *widths, Z *work, Z *pair,
                                   Z *symbols, Z *alpha, Z *series, double *stats) {
    return schur_block(m, y, widths, work, pair, symbols, alpha, series, stats, 0, NULL);
}

/* filter contains degree+1 complex values with constant term one. */
CERTIFIED_ROOTS_PUBLIC int certified_roots_schur_guard(unsigned m, const Z *y, const double *widths, Z *work, Z *pair,
                                   Z *symbols, Z *alpha, Z *series, double *stats, unsigned degree,
                                   const Z *filter) {
    if (!filter || degree >= m || filter[0].x != 1 || filter[0].y != 0)
        return 2;
    return schur_block(m, y, widths, work, pair, symbols, alpha, series, stats, degree, filter);
}
