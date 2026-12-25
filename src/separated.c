/* Verified joins across large drops in tropical slope.
 *
 * Each block is a contiguous slice of the ORIGINAL input. Adjacent
 * blocks share precisely their common endpoint.
 */
#include "packed_check.h"

#include <fenv.h>
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>

#if FLT_RADIX != 2 || DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024
#error "scaled output needs IEEE binary64 doubles"
#endif

typedef struct { int index, height; } Point;
typedef struct { int first, gap; } Cut;

/* Total integer-hull slope drop <= 2 * 2097. Every cut consumes at
 * least 56. Include the first and final endpoints in this bound. */
#define CUT_CAPACITY 80

static int height(cpx z) {
    return ilogb(fmax(fabs(z.re), fabs(z.im)));
}

static int floor_ratio(int x, int d) {
    return x < 0 ? -((-x+d-1)/d) : x/d;
}

static int partition(int n, const cpx *a, Cut *cuts, int minimum) {
    Point *v = malloc((size_t)(n+1)*sizeof(*v));
    if (!v) return -1;
    int h = 0;
    for (int j = 0; j <= n; ++j) {
        if (a[j].re == 0 && a[j].im == 0) continue;
        int y = height(a[j]);
        while (h >= 2) {
            Point l = v[h-2], r = v[h-1];
            if ((int64_t)(r.height-l.height)*(j-r.index) >
                (int64_t)(y-r.height)*(r.index-l.index)) break;
            --h;
        }
        v[h++] = (Point){j, y};
    }
    int count = 1;
    cuts[0] = (Cut){0, 0};
    for (int j = 1; j+1 < h; ++j) {
        Point l = v[j-1], m = v[j], r = v[j+1];
        /* Actual log2 magnitude lies in [height, height+2). */
        int gap = floor_ratio(m.height-l.height, m.index-l.index)
                + floor_ratio(m.height-r.height, r.index-m.index) - 4;
        if (gap >= minimum) {
            if (count == CUT_CAPACITY-1) { free(v); return -1; }
            cuts[count++] = (Cut){m.index, gap};
        }
    }
    free(v);
    cuts[count] = (Cut){n, 0};
    return count;
}

/* Normalize 2^c p(2^k x). The chord between the endpoints of the
 * tilted polynomial bounds its envelope below by 2^low throughout.
 * Delete a component only when its tilted magnitude is below
 * 2^(low-129), then charge 2^-128 in the envelope norm. */
static double component(double x, int shift, int low, int *trimmed) {
    if (!x) return 0;
    if (ilogb(fabs(x))+shift < low-129) {
        *trimmed = 1;
        return 0;
    }
    return x;
}

#define TILT_FIRST 64
static const cpx *tilt(int d, const cpx *a, cpx *b, int *shift, int *trimmed) {
    *shift = *trimmed = 0;
    int delta = height(a[0]) - height(a[d]);
    int k = d > TILT_FIRST && abs(delta) < 192 ? 0 : floor_ratio(delta+d/2, d);
    /* |d*k| <= 2097+d/2, so the exponent arithmetic fits in int. */
    int peak = height(a[0]), low = height(a[d])+d*k;
    if (low > peak) low = peak;
    for (int j = 1; j <= d; ++j) {
        if (a[j].re == 0 && a[j].im == 0) continue;
        int y = height(a[j])+j*k;
        if (y > peak) peak = y;
    }
    /* Place the least retained component in the normal range. If that
     * would overflow, keep the original input, with no rounding. */
    int c = -peak;
    if (low-129+c < -1022) c = 129-1022-low;
    if (c+peak > 1022) return a;
    int removed = 0;
    for (int j = 0; j <= d; ++j) {
        double x = component(a[j].re, j*k, low, &removed);
        double y = component(a[j].im, j*k, low, &removed);
        int t = c+j*k;
        double u = scalbn(x, t), v = scalbn(y, t);
        if (!isfinite(u) || !isfinite(v) || scalbn(u,-t) != x || scalbn(v,-t) != y) return a;
        b[j] = (cpx){u, v};
    }
    *shift = k;
    *trimmed = removed;
    return b;
}

static double add_up(double x, double y) { return nextafter(x+y, INFINITY); }
static double mul_up(double x, double y) { return nextafter(x*y, INFINITY); }

/* E is invariant under a geometric change of the coefficients. After
 * undoing that change N <= sqrt(d+1) E. Use an integer majorant. */
static int norm_factor(int d) {
    int m = 1;
    while (m*m <= d) m *= 2;
    return m;
}

/* Skip the scale change on long blocks unless the original fails.
 * The transported norm can be much looser on these blocks. Commit a
 * block only after both checks. */
static int solve_block(int d, const cpx *a, cpx *work, cpx *z, int *e, int count,
                       double tol, PolyRootsScaledReport *result, double *nb, double *eb, int accelerated) {
    int rc = POLYROOTS_NOT_VERIFIED;
    for (int pass = 0; pass < 2; ++pass) {
        int k = 0, trimmed = 0;
        int change = (d <= TILT_FIRST) == (pass == 0);
        const cpx *x = change ? tilt(d, a, work, &k, &trimmed) : a;
        if (change && x == a) continue;
        PolyRootsReport r = {0};
        PolyRootsBounds bounds;
        rc = accelerated ? polyroots_solve_complex_accelerated(d,x,z,tol,&bounds,&r)
                   : polyroots_solve_complex_bounded(d,x,z,&r);
        if (r.max_qr_degree > result->max_qr_degree) result->max_qr_degree = r.max_qr_degree;
        if (rc) continue;
        int factor = k ? norm_factor(d) : 1;
        double target = (count == 1 && !k) ? tol : tol / (4*count*factor);
        if (!(target > 0)) target = tol;
        if (!accelerated) rc = polyroots_check_candidate(d, x, z, target, &bounds);
        /* A deliberately tight local target only requests more
         * precision. The final test uses the actual joined bounds. */
        if (rc && rc != POLYROOTS_NOT_VERIFIED) continue;
        rc = POLYROOTS_NOT_VERIFIED;
        if (!(bounds.normwise <= tol && bounds.envelope <= tol)) continue;
        /* Undoing any trimming, including a component of the leading
         * coefficient, costs <= 8 times the relative allowance. */
        *eb = trimmed ? add_up(bounds.envelope, 0x1p-125) : bounds.envelope;
        *nb = k ? mul_up(factor, *eb) : bounds.normwise;
        if (!k && trimmed) *nb = add_up(*nb, norm_factor(d)*0x1p-125);
        if (!(*nb <= tol && *eb <= tol)) continue;
        for (int t = 0; t < d; ++t) e[t] = k;
        result->tilted += (k != 0);
        result->trimmed += trimmed;
        return 0;
    }
    return rc;
}

static int solve_blocks(int n, const cpx *a, cpx *z, int *e, double tol,
                        PolyRootsScaledReport *result, int accelerated) {
    int exp;
    frexp(tol, &exp);
    int minimum = 1-exp+16;
    if (minimum < 52) minimum = 52;
    Cut cuts[CUT_CAPACITY];
    int count = partition(n, a, cuts, minimum);
    if (count < 0) return -1;
    int largest = 0;
    for (int i = 0; i < count; ++i) {
        int d = cuts[i+1].first-cuts[i].first;
        if (d > largest) largest = d;
    }
    cpx *b = malloc((size_t)(largest+1)*sizeof(*b));
    if (!b) return -1;
    result->blocks = count;
    result->largest_block = largest;
    int rc = 0;
    for (int i = 0; i < count; ++i) {
        int j = cuts[i].first, d = cuts[i+1].first-j;
        double nb, eb;
        rc = solve_block(d, a+j, b, z+j, e+j, count, tol, result, &nb, &eb, accelerated);
        if (rc) break;
        if (!i) {
            result->normwise = nb;
            result->envelope = eb;
        } else {
            /* Both children have N,E <= tol < 1. The cross terms cost
             * <= 16 * 2^-gap in either metric, including any geometric
             * scaling. Join from the left to bound accumulation. */
            double cross = nextafter(scalbn(16., -cuts[i].gap), INFINITY);
            double nf = result->normwise, ef = result->envelope;
            result->normwise = add_up(add_up(nf, nb), add_up(mul_up(eb, add_up(1., nf)), cross));
            result->envelope = add_up(add_up(ef, eb), add_up(mul_up(ef, eb), cross));
        }
        if (!(result->normwise <= tol && result->envelope <= tol)) {
            rc = POLYROOTS_NOT_VERIFIED;
            break;
        }
    }
    free(b);
    return rc;
}

static int solve_scaled(int n, const cpx *a, cpx *z, int *exponents,
                        double tolerance, PolyRootsScaledReport *report, int accelerated) {
    if (report) *report = (PolyRootsScaledReport){.normwise = INFINITY, .envelope = INFINITY};
    if (n < 0 || n > INT_MAX/256 || !a || (n && (!z || !exponents)) ||
        !(tolerance > 0 && tolerance < 1)) return POLYROOTS_BAD_INPUT;
    volatile double tiny = 0x1p-1022;
    volatile double sub = tiny*0.5;
    if (fegetround() != FE_TONEAREST || sub*2 != tiny) return POLYROOTS_NOT_VERIFIED;
    int start = 0;
    for (int i = 0; i <= n; ++i) {
        if (!isfinite(a[i].re) || !isfinite(a[i].im)) return POLYROOTS_BAD_INPUT;
        if (i == start && a[i].re == 0 && a[i].im == 0) ++start;
    }
    /* Both endpoints must be nonzero before partition or height().
     * In particular, ilogb(0) need not leave room for integer offsets. */
    if (a[n].re == 0 && a[n].im == 0) return POLYROOTS_BAD_INPUT;
    for (int i = 0; i < start; ++i) {
        z[i] = (cpx){0, 0};
        exponents[i] = 0;
    }
    PolyRootsScaledReport result = {0};
    int rc = start == n ? 0 :
        solve_blocks(n-start, a+start, z+start, exponents+start, tolerance, &result, accelerated);
    if (!rc && report) *report = result;
    return rc;
}

int polyroots_solve_scaled_checked(int n, const cpx *a, cpx *z, int *exponents,
                              double tolerance, PolyRootsScaledReport *report) {
    return solve_scaled(n,a,z,exponents,tolerance,report,0);
}

int polyroots_solve_scaled_accelerated(int n, const cpx *a, cpx *z, int *exponents,
                            double tolerance, PolyRootsScaledReport *report) {
    return solve_scaled(n,a,z,exponents,tolerance,report,1);
}
