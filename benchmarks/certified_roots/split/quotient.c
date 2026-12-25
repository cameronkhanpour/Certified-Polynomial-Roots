/* Givens QR for a regularized convolution least-squares problem.
 * This is a proposal only. Certify any output against the original row. */
#include <math.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API __attribute__((visibility("default")))
#endif
enum { LIMIT = 64 };
typedef struct {
    double x, y;
} Z;
_Static_assert(sizeof(Z) == 2 * sizeof(double), "expected interleaved complex storage");
static inline Z sub(Z a, Z b) { return (Z){a.x - b.x, a.y - b.y}; }
static inline Z add(Z a, Z b) { return (Z){a.x + b.x, a.y + b.y}; }
static inline Z mul(Z a, Z b) { return (Z){a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x}; }
static inline Z cmul(Z a, Z b) { return (Z){a.x * b.x + a.y * b.y, a.x * b.y - a.y * b.x}; }
static inline Z times(double t, Z a) { return (Z){t * a.x, t * a.y}; }

/* In the full problem m unknowns have a d-banded R with one RHS.
 * Budget up to 32 MiB for small problems to avoid recomputation. Otherwise
 * use segments near sqrt(m*d) and retain the d live rows at each seam. */
static int block_width(int m, int d) {
    size_t bytes = (size_t)m * (d + 2) * sizeof(Z);
    if (bytes <= (size_t)32 << 20)
        return m;
    int width = 1;
    while ((size_t)width * width < (size_t)m * d)
        width *= 2;
    return width < m ? width : m;
}
static size_t rows_used(int m, int d, int width) {
    if (m == width)
        return m;
    int blocks = 1 + (m - 1) / width;
    return width + (size_t)blocks * d;
}
API size_t certified_roots_qr_bytes(int n, int d) {
    if (d < 1 || d > LIMIT || n < d || n > (1 << 20))
        return 0;
    int m = n - d + 1;
    return rows_used(m, d, block_width(m, d)) * (d + 2) * sizeof(Z);
}

/* Produce the completed rows [lo,hi). Previous equations have index
 * below lo+d, and subsequent equations cannot touch a column below hi.
 * Thus only d unfinished rows need to pass from one block to the next. */
static void eliminate(const Z *p, const Z *h, int m, int d, double lambda, const double *scale,
                      int lo, int hi, const Z *front, Z *R) {
    const size_t stride = (size_t)d + 2;
    int live = (hi + d < m ? hi + d : m) - lo;
    int retained = lo ? (d < live ? d : live) : 0;
    if (retained)
        memcpy(R, front, retained * stride * sizeof(Z));
    memset(R + retained * stride, 0, (live - retained) * stride * sizeof(Z));
    for (int i = retained; i < live; ++i)
        R[(size_t)i * stride].x = lambda;
    for (int i = lo ? lo + d : 0; i < hi + d; ++i) {
        // At this time no earlier equation touched columns beyond i.
        int a = i < d ? 0 : i - d, b = i < m ? i : m - 1;
        Z row[LIMIT + 1];
        double weight = scale ? scale[i] : 1.;
        Z y = times(weight, p[i]);
        for (int j = a; j <= b; ++j)
            row[j - a] = times(weight, h[i - j]);
        for (int j = a; j <= b; ++j) {
            Z *r = R + (size_t)(j - lo) * stride;
            Z z = row[j - a];
            double diag = r[0].x;
            /* [c, conj(s); -s, c] sends (diag,z) to (D,0). */
            double D = sqrt(diag * diag + z.x * z.x + z.y * z.y);
            double inv = 1. / D, c = diag * inv;
            Z s = times(inv, z);
            r[0].x = D;
            for (int k = j + 1; k <= b; ++k) {
                Z u = r[k - j], v = row[k - a];
                r[k - j] = add(times(c, u), cmul(s, v));
                row[k - a] = sub(times(c, v), mul(s, u));
            }
            Z u = r[d + 1];
            r[d + 1] = add(times(c, u), cmul(s, y));
            y = sub(times(c, y), mul(s, u));
        }
    }
}

/* Solve min ||diag(scale) (h*q-p)||^2 + lambda^2 ||q||^2. Here * means
 * linear convolution. h has degree d, p degree n and q degree n-d. Arrays
 * are disjoint. A null scale is the identity. Initially R = lambda I. */
API int certified_roots_quotient(const Z *p, const Z *h, Z *q, int n, int d, double lambda,
                       const double *scale) {
    size_t bytes = certified_roots_qr_bytes(n, d);
    if (!p || !q || !h || !bytes || !(lambda >= 0x1p-100 && lambda < 1.))
        return -1;
    const int m = n - d + 1, width = block_width(m, d);
    const size_t stride = (size_t)d + 2;
    Z *R = malloc(bytes);
    if (!R)
        return -2;
    const int last = (m - 1) / width;
    Z *saved = last ? R + (width + d) * stride : NULL;
    for (int b = 0; b <= last; ++b) {
        int lo = b * width, hi = b == last ? m : lo + width;
        const Z *front = b ? saved + (size_t)(b - 1) * d * stride : NULL;
        eliminate(p, h, m, d, lambda, scale, lo, hi, front, R);
        if (b < last) {
            int keep = m - hi < d ? m - hi : d;
            memcpy(saved + (size_t)b * d * stride, R + width * stride, keep * stride * sizeof(Z));
        }
    }
    // The last block is still resident. Replay earlier blocks when needed.
    int rc = 0;
    for (int b = last; b >= 0 && !rc; --b) {
        int lo = b * width, hi = b == last ? m : lo + width;
        if (b != last) {
            const Z *front = b ? saved + (size_t)(b - 1) * d * stride : NULL;
            eliminate(p, h, m, d, lambda, scale, lo, hi, front, R);
        }
        for (int j = hi - 1; j >= lo; --j) {
            const Z *r = R + (size_t)(j - lo) * stride;
            Z y = r[d + 1];
            int band = m - 1 - j < d ? m - 1 - j : d;
            for (int k = 1; k <= band; ++k)
                y = sub(y, mul(r[k], q[j + k]));
            q[j] = times(1. / r[0].x, y);
            if (!isfinite(q[j].x) || !isfinite(q[j].y)) {
                rc = 1;
                break;
            }
        }
    }
    free(R);
    return rc;
}

/* First order+1 coefficients of
 * p((z+w)/(1+conj(z)*w))/(1+conj(z)*w) at w=0. Reversal is literal.
 * The caller zeros out the omitted high monomials for the probe only. */
API int certified_roots_jets(const Z *p, int length, int step, double x, double y, int order, Z *a) {
    if (!p || !a || (step != 1 && step != -1) || length < 1 || length > (1 << 20) + 1 ||
        order < 1 || order > LIMIT + 1 || !(x * x + y * y < 1.0))
        return -1;
    Z z = {x, y};
    for (int i = 0; i <= order; i++)
        a[i] = (Z){0., 0.};
    for (int j = length - 1; j >= 0; --j) {
        Z v = a[0];
        a[0] = add(mul(z, v), p[step * j]);
        for (int k = 1; k <= order; ++k) {
            Z u = a[k];
            a[k] = add(mul(z, u), sub(v, cmul(z, a[k - 1])));
            v = u;
        }
    }
    return 0;
}

/* Each row consists of the coefficients of w^j in
 * sqrt(1-r^2)/(1+r*w) ((r+w)/(1+r*w))^i, as i varies.
 * A single FFT of that row times the coefficients gives the j-th jet
 * on the whole ring, up to a unit phase. */
API int certified_roots_jet_basis(double r, int length, int order, double *a) {
    if (!a || !(r > 0 && r < 1) || length < 1 || length > (1 << 21) || order < 1 || order > LIMIT)
        return -1;
    a[0] = sqrt(1 - r * r);
    for (int i = 1; i < length; ++i)
        a[i] = r * a[i - 1];
    for (int j = 1; j <= order; ++j) {
        double *b = a + (size_t)j * length;
        const double *c = b - length;
        b[0] = -r * c[0];
        for (int i = 1; i < length; ++i)
            b[i] = c[i - 1] + r * (b[i - 1] - c[i]);
    }
    return 0;
}

/* Batched Newton proposals on a recentered coefficient. A small ratio of
 * early jet energy to the next term is a ranking criterion only. Inputs
 * are seeds, one derivative order per seed. Emit z, ratio, residual. */
API int certified_roots_jet_centers(const Z *p, int n, int step, int count, const Z *seeds, const int *orders,
                          double *results) {
    if (!p || !seeds || !results || !orders || n < 1 || n > (1 << 20) + 1 ||
        (step != 1 && step != -1) || count < 1 || count > 4096)
        return -1;
    for (int i = 0; i < count; ++i) {
        int k = orders[i];
        if (k < 2 || k > LIMIT)
            return -1;
        Z z = seeds[i], best = z;
        double score = 1e100, best_norm = 1e100;
        for (int j = 0; j < 12; ++j) {
            double r = sqrt(z.x * z.x + z.y * z.y);
            if (!(r >= .35 && r < .998))
                break;
            int length = (int)((54. + 4. * k) / (1. - r));
            if (length > n)
                length = n;
            Z a[LIMIT + 1];
            if (certified_roots_jets(p, length, step, z.x, z.y, k, a))
                break;
            double u = 0;
            for (int l = 0; l < k; ++l)
                u += a[l].x * a[l].x + a[l].y * a[l].y;
            double v = a[k].x * a[k].x + a[k].y * a[k].y;
            if (!(v > 0 && v < 1e60))
                break;
            double ratio = u / v;
            if (j > 1 && (ratio > 4. || ratio >= 1.2 * score))
                break;
            if (ratio < score) {
                score = ratio;
                best = z;
                best_norm = (1. - r * r) * u;
            }
            if (ratio < 1e-26)
                break;
            Z w = times(-1. / (k * v), cmul(a[k], a[k - 1]));
            double jump = w.x * w.x + w.y * w.y;
            if (!(jump > 1e-30 && jump < .25))
                break;
            Z den = add((Z){1., 0.}, cmul(z, w));
            z = times(1. / (den.x * den.x + den.y * den.y), cmul(den, add(z, w)));
        }
        results[4 * i] = best.x;
        results[4 * i + 1] = best.y;
        results[4 * i + 2] = sqrt(score);
        results[4 * i + 3] = sqrt(best_norm);
    }
    return 0;
}
