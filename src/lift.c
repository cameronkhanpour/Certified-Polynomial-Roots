#include "lift.h"
#include "product_error.h"

#include <float.h>
#include <math.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* A coefficient block of width <= 65 may accompany a polynomial in z^m.
 * Two rows may have any width <= m. Plain substitutions need only m >= 2. */
#define MAX_FACTOR 64
static const long double pi = 3.14159265358979323846264338327950288L;

static cpx coeff(const double *a, const cpx *b, int k) {
    return a ? (cpx){a[k], 0} : b[k];
}

static int nonzero(cpx x) { return x.re != 0.0 || x.im != 0.0; }

static int gcd(int a, int b) {
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}

/* Write all m roots of z^m = num / den, including repeated orbits.
 * Taking the log before division avoids overflow in the quotient.
 * Reduce the angle before multiplying by pi to preserve symmetry. */
static int orbit(cpx *out, int m, cpx num, cpx den, int skip_zero) {
    long double a = hypotl(num.re, num.im), b = hypotl(den.re, den.im);
    if (!(a > 0 && b > 0 && isfinite(a) && isfinite(b))) return 0;
    long double radius = expl((logl(a) - logl(b)) / m);
    if (!(radius > 0 && radius <= DBL_MAX)) return 0;
    int real = (num.im == 0 && den.im == 0);
    int negative = (num.re < 0) != (den.re < 0);
    long double phase = real ? (negative ? pi : 0)
                             : atan2l(num.im, num.re) - atan2l(den.im, den.re);
    for (int j = skip_zero; j < m; j++) {
        /* Real quotients have exact axial directions. In particular
         * preserve coincident roots on recursively lifted unit circles. */
        if (real && (4*j + 2*negative) % m == 0) {
            int q = (4*j + 2*negative) / m;
            double u = (double)radius;
            if (u == 0) return 0;
            *out++ = (cpx){q == 0 ? u : q == 2 ? -u : 0, q == 1 ? u : q == 3 ? -u : 0};
            continue;
        }
        int k = j > m / 2 ? j - m : j;
        long double theta = (2 * pi * k + phase) / m;
        cpx r = {(double)(radius * cosl(theta)), (double)(radius * sinl(theta))};
        if (!nonzero(r) || !isfinite(r.re) || !isfinite(r.im)) return 0;
        *out++ = r;
    }
    return 1;
}

static void merge(PolyRootsReport *dst, const PolyRootsReport *child) {
    dst->deflated_roots += child->deflated_roots;
    dst->power_drop += child->power_drop;
    dst->retries += child->retries;
    dst->recovered += child->recovered;
    PolyRootsStats *s = &dst->stats;
    const PolyRootsStats *t = &child->stats;
    s->tropical.num_splits += t->tropical.num_splits;
    s->tropical.num_rejected_splits += t->tropical.num_rejected_splits;
    if (s->tropical.max_block_degree < t->tropical.max_block_degree)
        s->tropical.max_block_degree = t->tropical.max_block_degree;
    if (s->tropical.max_kappa_split < t->tropical.max_kappa_split)
        s->tropical.max_kappa_split = t->tropical.max_kappa_split;
    s->stage2_attempts += t->stage2_attempts;
    s->stage2_certified += t->stage2_certified;
    s->stage3_calls += t->stage3_calls;
    if (t->stage2_certified) s->last_cert_berr_bound = t->last_cert_berr_bound;
    if (dst->max_qr_degree < child->max_qr_degree) dst->max_qr_degree = child->max_qr_degree;
}

/* Test that the input row equals q times the initial row, coefficient by
 * coefficient. In particular an exact zero cannot hide a missing term. */
static int matches(cpx x, cpx y, cpx q) {
    if (!nonzero(x) || !nonzero(y) || !nonzero(q))
        return nonzero(x) == (nonzero(y) && nonzero(q));
    long double re = (long double)y.re * q.re - (long double)y.im * q.im;
    long double im = (long double)y.re * q.im + (long double)y.im * q.re;
    return hypotl(re - x.re, im - x.im) <= 4 * DBL_EPSILON * hypotl(x.re, x.im);
}

static cpx row_ratio(cpx q, cpx low) {
    double s = fmax(fabs(low.re), fabs(low.im));
    double x = low.re / s, y = low.im / s;
    double u = q.re / s, v = q.im / s, norm = x * x + y * y;
    return (cpx){(u * x + v * y) / norm, (v * x - u * y) / norm};
}

/* If p = H(z)(1 + c z^m), deg H < m, the start of the second
 * row is the first nonzero strictly beyond the midpoint. This also
 * recognizes adjacent rows. Only H recurses and its degree is < n/2. */
static int two_blocks(int n, const double *a, const cpx *b) {
    int m = n/2 + 1;
    while (m < n && !nonzero(coeff(a, b, m))) m++;
    if (m == n) return 0;
    int r = n - m;
    cpx q = row_ratio(coeff(a, b, m), coeff(a, b, 0));
    if (!isfinite(q.re) || !isfinite(q.im) ||
        !matches(coeff(a, b, n), coeff(a, b, r), q)) return 0;
    for (int k = r+1; k < m; k++)
        if (nonzero(coeff(a, b, k))) return 0;
    for (int k = 0; k < r; k++)
        if (!matches(coeff(a, b, m+k), coeff(a, b, k), q)) return 0;
    return m;
}

/* Detect a pure real power by an exact coefficient recurrence. With
 * finite binary64 data, two products of normalized mantissas can be
 * compared exactly via product and its low part. If multiplying the
 * proposed root by k would round, simply decline this shortcut.
 *
 * (n-k+1) a[k-1] = -r k a[k] for every k iff p = a[n](z-r)^n.
 * An approximate test here could change forward multiplicities. */
static int linear_power(int n, const double *a, cpx *roots) {
    if (a[n-1] == 0 || a[1] == 0) return 0;
    int ex, ey, er;
    double x = frexp(a[n-1], &ex), y = frexp(a[n], &ey);
    double r = ldexp((-x/y)/n, ex-ey);
    if (r == 0 || !isfinite(r)) return 0;
    double mr = frexp(-r, &er);
    for (int k = n; k > 0; k--) {
        if (a[k-1] == 0) return 0;
        x = frexp(a[k-1], &ex);
        y = frexp(a[k], &ey);
        int shift = ey+er-ex;
        if (shift < -32 || shift > 32) return 0;
        double j = n-k+1, t = mr*k;
        if (polyroots_product_error(mr, k, t) != 0) return 0;
        double left = x*j, right = y*t;
        if (left != ldexp(right, shift) ||
            polyroots_product_error(x, j, left) != ldexp(polyroots_product_error(y, t, right), shift)) return 0;
    }
    for (int k = 0; k < n; k++) roots[k] = (cpx){r, 0};
    return 1;
}

int polyroots_try_lift(int n, const double *a, const cpx *b, cpx *roots, PolyRootsReport *report, int bounded) {
    if (n < 3) return 0;
    cpx low = coeff(a, b, 0), high = coeff(a, b, n);
    if (!nonzero(low) || !nonzero(high)) return 0;
    if (a && linear_power(n, a, roots)) return 1;

    /* A geometric sum with ratio +1 is a complete orbit with
     * the j=0 point removed. Check the identity on the entire input. */
    cpx next = coeff(a, b, 1);
    if (next.re == low.re && next.im == low.im) {
        int k = 2;
        for (; k <= n; k++) {
            cpx x = coeff(a, b, k);
            if (x.re != low.re || x.im != low.im) break;
        }
        if (k > n && orbit(roots, n + 1, (cpx){1, 0}, (cpx){1, 0}, 1)) {
            report->lifted_roots = n;
            return 1;
        }
    }

    /* Discover an exact lattice of exponents. If it is trivial, try a
     * short factor H by looking for separated copies of its support. */
    int m = n;
    for (int k = 1; k < n && m > 1; k++)
        if (nonzero(coeff(a, b, k))) m = gcd(m, k);
    if (m == n) {
        if (!orbit(roots, n, (cpx){-low.re, -low.im}, high, 0)) return 0;
        report->lifted_roots = n;
        return 1;
    }
    int r = 0;
    if (m == 1) {
        int p = two_blocks(n, a, b);
        if (p) { m = p; r = n - p; }
    }
    if (m == 1) {
        if (n <= MAX_FACTOR + 1) return 0;
        int start = 0;
        m = 0;
        for (int k = 1; k <= n; k++) {
            if (!nonzero(coeff(a, b, k))) continue;
            if (k - start <= MAX_FACTOR) {
                if (!start) r = k;
            } else {
                start = k;
                m = gcd(m, start);
                if (m <= MAX_FACTOR) return 0;
            }
        }
        if (!m || !r || n % m != r) return 0;
    }
    int d = n / m;
    double *qr = a ? malloc((size_t)(d + 1) * sizeof(*qr)) : NULL;
    cpx *qc = b ? malloc((size_t)(d + 1) * sizeof(*qc)) : NULL;
    cpx *z = malloc((size_t)d * sizeof(*z));
    int success = 0;
    PolyRootsReport child, result = {0};
    if ((!qr && !qc) || !z) goto done;
    for (int j = 0; j <= d; j++) {
        cpx q = coeff(a, b, j * m);
        if (r) {
            q = j ? row_ratio(q, low) : (cpx){1, 0};
            if (!isfinite(q.re) || !isfinite(q.im)) goto done;
            for (int k = 0; k < m && j * m + k <= n; k++) {
                cpx h = k <= r ? coeff(a, b, k) : (cpx){0, 0};
                if (!matches(coeff(a, b, j * m + k), h, q)) goto done;
            }
        }
        if (qr) qr[j] = q.re;
        else qc[j] = q;
    }
    if (r) {
        int rc = polyroots_dispatch(r, a, b, roots, &child, bounded);
        if (rc != 0) goto done;
        merge(&result, &child);
        result.lifted_roots = child.lifted_roots;
    }
    if (d == 1) {
        cpx c = coeff(qr, qc, 0);
        if (!orbit(roots + r, m, (cpx){-c.re, -c.im}, coeff(qr, qc, 1), 0)) goto done;
    } else {
        int rc = polyroots_dispatch(d, qr, qc, z, &child, bounded);
        if (rc != 0) goto done;
        merge(&result, &child);
        for (int i = 0; i < d; i++)
            if (!orbit(roots + r + i * m, m, z[i], (cpx){1, 0}, 0)) goto done;
    }
    result.lifted_roots += n - r;
    *report = result;
    success = 1;
done:
    free(qr); free(qc); free(z);
    return success;
}

/* Exact division by z^h - sign. FastTwoSum after an absolute-value
 * swap checks every addition. With round-to-nearest and gradual
 * underflow a zero low part means the quotient coefficient is exact.
 * A failed pass may have overwritten the workspace. */
static int divide_exact(int n, double *q, int h, int sign) {
    for (int k = n - h; k >= 0; k--) {
        double x = q[k], y = sign * q[k+h];
        if (fabs(x) < fabs(y)) { double t = x; x = y; y = t; }
        double s = x + y;
        if (!isfinite(s) || y != s - x) return 0;
        q[k] = s;
    }
    for (int i = 0; i < h; i++)
        if (q[i] != 0) return 0;
    return 1;
}

/* An exact quotient can still be unsafe to solve separately. Bound
 * ||H||_1 ||Q||_2 / ||p||_2 and (|H| * e_Q)[k] / e_p[k], H=(z^h-s)^m.
 * For the second use max |Q_i| above e_Q and chords of integer heights
 * below log2 e_p. The binomial row sum only loses terms at the ends. */
static int safe_quotient(int n, const double *a, int h, int m, const double *q) {
    int d = n - h*m;
    double scale = 0, peak = 0;
    for (int k = 0; k <= n; k++) scale = fmax(scale, fabs(a[k]));
    for (int k = 0; k <= d; k++) peak = fmax(peak, fabs(q[k]));
    if (!(peak > 0) || !q[0] || !q[d]) return 0;
    double nq = 0, na = 0;
    for (int k = 0; k <= d; k++) { double x = q[k]/scale; nq += x*x; }
    for (int k = 0; k <= n; k++) { double x = a[k]/scale; na += x*x; }
    if (!(ldexp(nq, 2*m) <= 16*na)) return 0;

    int *hull = malloc((size_t)(n+1) * sizeof(*hull));
    if (!hull) return 0;
    int count = 0;
    for (int k = 0; k <= n; k++) {
        if (!a[k]) continue;
        int y = ilogb(fabs(a[k]));
        while (count >= 2) {
            int i = hull[count-2], j = hull[count-1];
            int yi = ilogb(fabs(a[i])), yj = ilogb(fabs(a[j]));
            if ((int64_t)(yj-yi)*(k-j) > (int64_t)(y-yj)*(j-i)) break;
            count--;
        }
        hull[count++] = k;
    }
    /* Prefix sums of a binomial row. m <= 48 keeps them exact. */
    double sums[50] = {0};
    for (int i = 0; i <= m; i++) {
        for (int k = i; k > 0; k--) sums[k+1] += sums[k];
        sums[1] = 1;
    }
    for (int k = 1; k <= m; k++) sums[k+1] += sums[k];
    int ok = 1;
    for (int e = 1; ok && e < count; e++) {
        int i = hull[e-1], j = hull[e];
        int yi = ilogb(fabs(a[i])), yj = ilogb(fabs(a[j]));
        for (int k = i; k <= j; k++) {
            int64_t y = (int64_t)yi*(j-k) + (int64_t)yj*(k-i);
            int floor_y = (int)((y < 0 ? y - (j-i-1) : y) / (j-i));
            int lo = k <= d ? 0 : (k-d+h-1)/h;
            int hi = k/h < m ? k/h : m;
            if (ldexp(peak, -floor_y) * (sums[hi+1] - sums[lo]) > 32) {
                ok = 0;
                break;
            }
        }
    }
    free(hull);
    return ok;
}

/* Try one bounded extraction. The caller solves the quotient without
 * re-entering this test at successive degrees n-1, n-2, ... . */
double *polyroots_deflate_exact(int n, const double *a, cpx *z, int *removed) {
    if (n < 4 || !a || !z || !removed) return NULL;
    double *work = malloc((size_t)(n+1) * sizeof(*work));
    if (!work) return NULL;
    const int steps[] = {2, 1, 1, 2}, signs[] = {1, 1, -1, -1};
    for (int t = 0; t < 4; t++) {
        int h = steps[t], s = signs[t], m = 0;
        memcpy(work, a, (size_t)(n+1)*sizeof(*work));
        while (m < 48 && n-h*m > h && divide_exact(n-h*m, work+h*m, h, s)) m++;
        if (m < 2) continue;
        /* The failing next division may have changed the last quotient. */
        memcpy(work, a, (size_t)(n+1)*sizeof(*work));
        for (int j = 0; j < m; j++) {
            if (!divide_exact(n-h*j, work+h*j, h, s)) { free(work); return NULL; }
        }
        if (!safe_quotient(n, a, h, m, work+h*m)) continue;
        *removed = h*m;
        for (int j = 0; j < m; j++) {
            if (h == 1) z[j] = (cpx){s, 0};
            else {
                z[2*j] = s == 1 ? (cpx){1, 0} : (cpx){0, 1};
                z[2*j+1] = s == 1 ? (cpx){-1, 0} : (cpx){0, -1};
            }
        }
        memmove(work, work+h*m, (size_t)(n+1-h*m)*sizeof(*work));
        return work;
    }
    free(work);
    return NULL;
}
