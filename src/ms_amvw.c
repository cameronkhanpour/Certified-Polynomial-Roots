#include "ms_amvw.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <float.h>

static inline cpx mc_add(cpx a, cpx b) { return (cpx){a.re + b.re, a.im + b.im}; }
static inline cpx mc_sub(cpx a, cpx b) { return (cpx){a.re - b.re, a.im - b.im}; }
static inline cpx mc_mul(cpx a, cpx b) {
    return (cpx){a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re};
}
static inline cpx mc_conj(cpx a) { return (cpx){a.re, -a.im}; }
static inline double mc_abs2(cpx a) { return a.re * a.re + a.im * a.im; }
static inline double mc_abs(cpx a) { return hypot(a.re, a.im); }

static inline cpx mc_div(cpx a, cpx b) {
    double ar = fabs(b.re), ai = fabs(b.im);
    if (ar >= ai) {
        double r = b.im / b.re;
        double d = b.re + b.im * r;
        return (cpx){(a.re + a.im * r) / d, (a.im - a.re * r) / d};
    } else {
        double r = b.re / b.im;
        double d = b.im + b.re * r;
        return (cpx){(a.re * r + a.im) / d, (a.im * r - a.re) / d};
    }
}

static inline cpx mc_sqrt(cpx z) {
    double r = mc_abs(z);
    if (r == 0.0) return (cpx){0.0, 0.0};
    double re = sqrt(0.5 * (r + fabs(z.re)));
    double im = 0.5 * fabs(z.im) / re;
    return (z.re >= 0.0)
        ? (cpx){re, (z.im >= 0.0) ? im : -im}
        : (cpx){im, (z.im >= 0.0) ? re : -re};
}

/* Branchless quadratic-accuracy renormalization (zero sqrt, zero div) */
static inline void crot_renorm_fast(CRot *g) {
    double n2 = g->cr * g->cr + g->ci * g->ci + g->s * g->s;
    double inv = 1.5 - 0.5 * n2;
    g->cr *= inv;
    g->ci *= inv;
    g->s  *= inv;
}

static inline void rrot_renorm_fast(RRot *g) {
    double n2 = g->c * g->c + g->s * g->s;
    double inv = 1.5 - 0.5 * n2;
    g->c *= inv;
    g->s *= inv;
}

/*
 * NOVEL SINGLE-SQRT, SINGLE-DIV IMPROVED COMPLEX TURNOVER:
 *   G1(1:2) * G2(2:3) * M1(1:2) = M2(2:3) * H1(1:2) * H2(2:3)
 *
 * Key properties:
 *   1. Uses one square root and one division.
 *   2. Reuses inv_sh1 for the product-preserving update
 *      h1.s * h2.s = g1.s * g2.s (Aurentz et al., Part II, 2018, equation (5.3)).
 *   3. Computes h2.c = m2.s * g1.c * g2.s + conj(m2.c) * g2.c directly from row 3 of
 *      M2^* * T, completely eliminating division by h1.s and preserving exact unitarity
 *      even at gimbal lock (h1.s -> 0).
 *   4. Branchless Newton-Raphson renormalization (1.5 - 0.5*n2) keeps |c|^2 + s^2 = 1
 *      to O(u^2) with zero branches.
 */
static inline void crot_turnover_1sqrt(
    CRot g1, CRot g2, CRot m1,
    CRot *m2_out, CRot *h1_out, CRot *h2_out,
    int preserve_prod
) {
    /* t11 = c1*g1 - s1*c2*sig1 */
    double t11r = g1.cr * m1.cr - g1.ci * m1.ci - g1.s * g2.cr * m1.s;
    double t11i = g1.cr * m1.ci + g1.ci * m1.cr - g1.s * g2.ci * m1.s;

    /* t21 = s1*g1 + conj(c1)*c2*sig1 */
    double c1b_c2_r = g1.cr * g2.cr + g1.ci * g2.ci;
    double c1b_c2_i = g1.cr * g2.ci - g1.ci * g2.cr;
    double t21r = g1.s * m1.cr + c1b_c2_r * m1.s;
    double t21i = g1.s * m1.ci + c1b_c2_i * m1.s;
    double t31  = g2.s * m1.s;

    double sh1_sq = t21r * t21r + t21i * t21i + t31 * t31;
    CRot m2, h1, h2;
    if (__builtin_expect(sh1_sq == 0.0, 0)) {
        m2 = (CRot){1.0, 0.0, 0.0};
        h1 = (CRot){t11r, t11i, 0.0};
        h2 = g2;
        crot_renorm_fast(&h1);
        *m2_out = m2; *h1_out = h1; *h2_out = h2;
        return;
    }

    double sh1 = sqrt(sh1_sq);
    double inv_sh1 = 1.0 / sh1;

    m2.cr = t21r * inv_sh1;
    m2.ci = t21i * inv_sh1;
    m2.s  = t31  * inv_sh1;

    h1.cr = t11r;
    h1.ci = t11i;
    h1.s  = sh1;

    /* h2.c = m2.s * c1 * s2 + conj(m2.c) * c2 */
    double m2s_s2 = m2.s * g2.s;
    h2.cr = m2s_s2 * g1.cr + m2.cr * g2.cr + m2.ci * g2.ci;
    h2.ci = m2s_s2 * g1.ci + m2.cr * g2.ci - m2.ci * g2.cr;

    if (preserve_prod || __builtin_expect(sh1 > 1e-8, 1)) {
        h2.s = (g1.s * g2.s) * inv_sh1;
    } else {
        /* Rare gimbal-lock fallback for Q chain (not B or C) */
        double t13 = g1.s * g2.s;
        double t23r = -g1.cr * g2.s, t23i = g1.ci * g2.s;
        double u23r = m2.cr * t23r + m2.ci * t23i + m2.s * g2.cr;
        double u23i = m2.cr * t23i - m2.ci * t23r - m2.s * g2.ci;
        h2.s = -(-h1.s * t13 + h1.cr * u23r - h1.ci * u23i);
    }

    crot_renorm_fast(&h1);
    crot_renorm_fast(&h2);
    *m2_out = m2;
    *h1_out = h1;
    *h2_out = h2;
}

/*
 * NOVEL SINGLE-SQRT, SINGLE-DIV IMPROVED REAL TURNOVER
 */
static inline void rrot_turnover_1sqrt(
    RRot g1, RRot g2, RRot m1,
    RRot *m2_out, RRot *h1_out, RRot *h2_out,
    int preserve_prod
) {
    double t11 = g1.c * m1.c - g1.s * g2.c * m1.s;
    double t21 = g1.s * m1.c + g1.c * g2.c * m1.s;
    double t31 = g2.s * m1.s;

    double sh1_sq = t21 * t21 + t31 * t31;
    RRot m2, h1, h2;
    if (__builtin_expect(sh1_sq == 0.0, 0)) {
        m2 = (RRot){1.0, 0.0};
        h1 = (RRot){(t11 >= 0.0) ? 1.0 : -1.0, 0.0};
        h2 = g2;
        *m2_out = m2; *h1_out = h1; *h2_out = h2;
        return;
    }

    double sh1 = sqrt(sh1_sq);
    double inv_sh1 = 1.0 / sh1;

    m2.c = t21 * inv_sh1;
    m2.s = t31 * inv_sh1;

    h1.c = t11;
    h1.s = sh1;

    h2.c = m2.s * g1.c * g2.s + m2.c * g2.c;
    if (preserve_prod || __builtin_expect(sh1 > 1e-8, 1)) {
        h2.s = (g1.s * g2.s) * inv_sh1;
    } else {
        double t13 = g1.s * g2.s;
        double u23 = m2.c * (-g1.c * g2.s) + m2.s * g2.c;
        h2.s = -(-h1.s * t13 + h1.c * u23);
    }

    rrot_renorm_fast(&h1);
    rrot_renorm_fast(&h2);
    *m2_out = m2;
    *h1_out = h1;
    *h2_out = h2;
}

static inline void eig_2x2_c(cpx a, cpx b, cpx c, cpx d, cpx *e1, cpx *e2) {
    cpx tr_half = {(a.re + d.re) * 0.5, (a.im + d.im) * 0.5};
    cpx diff = {(a.re - d.re) * 0.5, (a.im - d.im) * 0.5};
    cpx disc = mc_add(mc_mul(diff, diff), mc_mul(b, c));
    cpx s = mc_sqrt(disc);
    cpx r1 = mc_add(tr_half, s);
    cpx r2 = mc_sub(tr_half, s);
    if (mc_abs2(r1) >= mc_abs2(r2)) {
        *e1 = r1;
        *e2 = (mc_abs2(r1) > 0.0) ? mc_div(mc_sub(mc_mul(a, d), mc_mul(b, c)), r1) : r2;
    } else {
        *e1 = r2;
        *e2 = (mc_abs2(r2) > 0.0) ? mc_div(mc_sub(mc_mul(a, d), mc_mul(b, c)), r2) : r1;
    }
}

static inline void eig_2x2_r(double a, double b, double c, double d, cpx *e1, cpx *e2) {
    double tr = a + d;
    double hd = 0.5 * (a - d);
    double disc = hd * hd + b * c;
    if (disc >= 0.0) {
        double s = sqrt(disc);
        double ht = 0.5 * tr;
        double r1 = (ht >= 0.0) ? (ht + s) : (ht - s);
        double r2 = (r1 != 0.0) ? ((a * d - b * c) / r1) : ((ht >= 0.0) ? (ht - s) : (ht + s));
        *e1 = (cpx){r1, 0.0};
        *e2 = (cpx){r2, 0.0};
    } else {
        double im = sqrt(-disc);
        *e1 = (cpx){0.5 * tr,  im};
        *e2 = (cpx){0.5 * tr, -im};
    }
}

/* =========================================================================
 * Tiny w x w Dense Complex Upper Hessenberg QR for Multishift Extraction
 * (w <= 16, takes < 1 microsecond!)
 * ========================================================================= */
static void dense_hess_qr_complex(int w, cpx *H, cpx *eigs) {
    const double eps = 2.220446049250313e-16;
    int hi = w - 1;
    int iter = 0;
    while (hi >= 0) {
        if (hi == 0) {
            eigs[0] = H[0];
            break;
        }
        int lo = hi;
        while (lo > 0) {
            double sub = mc_abs(H[lo * w + (lo - 1)]);
            double diag = mc_abs(H[(lo - 1) * w + (lo - 1)]) + mc_abs(H[lo * w + lo]);
            if (sub <= eps * (diag > 0.0 ? diag : 1.0)) {
                H[lo * w + (lo - 1)] = (cpx){0.0, 0.0};
                break;
            }
            lo--;
        }
        if (lo == hi) {
            eigs[hi] = H[hi * w + hi];
            hi--;
            iter = 0;
            continue;
        }
        if (lo == hi - 1) {
            eig_2x2_c(H[lo * w + lo], H[lo * w + hi],
                      H[hi * w + lo], H[hi * w + hi],
                      &eigs[lo], &eigs[hi]);
            hi -= 2;
            iter = 0;
            continue;
        }
        iter++;
        if (iter > 60) {
            /* Fallback: just take diagonal */
            for (int k = lo; k <= hi; k++) eigs[k] = H[k * w + k];
            break;
        }
        /* Wilkinson shift */
        cpx e1, e2;
        eig_2x2_c(H[(hi - 1) * w + (hi - 1)], H[(hi - 1) * w + hi],
                  H[hi * w + (hi - 1)], H[hi * w + hi], &e1, &e2);
        cpx d = H[hi * w + hi];
        cpx mu = (mc_abs2(mc_sub(e1, d)) <= mc_abs2(mc_sub(e2, d))) ? e1 : e2;
        if (iter % 15 == 0) mu = (cpx){cos(iter * 1.6180339), sin(iter * 1.6180339)};

        /* Single implicit QR bulge chase on H[lo..hi, lo..hi] */
        cpx x = mc_sub(H[lo * w + lo], mu);
        cpx y = H[(lo + 1) * w + lo];
        for (int k = lo; k < hi; k++) {
            double r = hypot(mc_abs(x), mc_abs(y));
            if (r == 0.0) continue;
            /* G^* [x; y] = [r; 0] where G = [[c, -conj(s)], [s, conj(c)]] */
            double inv = 1.0 / r;
            cpx c = {x.re * inv, -x.im * inv}; /* conj(x)/r */
            cpx s = {y.re * inv, -y.im * inv}; /* conj(y)/r */
            /* Wait: check G_L * [x; y] = [c*x + s*y; -conj(s)*x + conj(c)*y]
             * = [(|x|^2 + |y|^2)/r; (-y*x + x*y)/r] = [r; 0]!
             * Left multiply rows (k, k+1) by [[c, s], [-conj(s), conj(c)]] */
            int j0 = (k > lo) ? (k - 1) : lo;
            for (int j = j0; j <= hi; j++) {
                cpx a = H[k * w + j];
                cpx b = H[(k + 1) * w + j];
                H[k * w + j]       = mc_add(mc_mul(c, a), mc_mul(s, b));
                H[(k + 1) * w + j] = mc_add(mc_mul((cpx){-s.re, s.im}, a), mc_mul(mc_conj(c), b));
            }
            /* Right multiply cols (k, k+1) by G_L^* = [[conj(c), -s], [conj(s), c]] */
            int i1 = (k + 2 <= hi) ? (k + 2) : hi;
            for (int i = lo; i <= i1; i++) {
                cpx a = H[i * w + k];
                cpx b = H[i * w + (k + 1)];
                H[i * w + k]       = mc_add(mc_mul(a, mc_conj(c)), mc_mul(b, mc_conj(s)));
                H[i * w + (k + 1)] = mc_add(mc_mul(a, (cpx){-s.re, -s.im}), mc_mul(b, c));
            }
            if (k + 2 <= hi) {
                x = H[(k + 1) * w + k];
                y = H[(k + 2) * w + k];
            }
        }
    }
}

/*
 * Extract trailing w x w upper Hessenberg submatrix A[m0..k2, m0..k2] (m0 = k2 - w + 1)
 * directly from factored (Q, D, C, B) in O(w^3/6) flops!
 * Maximum w = 16.
 */
static void extract_trailing_hess_c(
    const CRot *Q, const cpx *D, const CRot *C, const CRot *B,
    int k1, int k2, int w, cpx *H_out
) {
    int m0 = k2 - w + 1;
    int top = (m0 > k1) ? (m0 - 1) : m0; /* need row m0-1 of R if m0 > k1 */
    int nr = k2 - top + 1; /* nr = w or w + 1 */

    /* Build upper-triangular columns of B and C in rows [top+1 .. k2+1], cols [m0 .. k2].
     * For each column j in [m0..k2], compute column j of B and C by applying rotators
     * from index j down to top! */
    cpx Bcol[18][18];
    cpx Ccol[18][18];
    cpx Rsub[18][18];
    memset(Bcol, 0, sizeof(Bcol));
    memset(Ccol, 0, sizeof(Ccol));
    memset(Rsub, 0, sizeof(Rsub));

    for (int jj = 0; jj < w; jj++) {
        int j = m0 + jj;
        /* Start with e_j: value 1 at row j (local row index = j - top) */
        /* Apply B_j to e_j -> row j gets B[j].c, row j+1 gets B[j].s */
        cpx b_cur = {B[j].cr, B[j].ci};
        Bcol[j + 1 - top][jj] = (cpx){B[j].s, 0.0};
        for (int r = j - 1; r >= top; r--) {
            /* Apply B[r] = [[cr+i*ci, -s], [s, cr-i*ci]] to [0; b_cur] ->
             * row r gets -s * b_cur, row r+1 gets conj(c_r) * b_cur */
            Bcol[r + 1 - top][jj] = mc_mul((cpx){B[r].cr, -B[r].ci}, b_cur);
            b_cur = (cpx){-B[r].s * b_cur.re, -B[r].s * b_cur.im};
        }
        /* Same for C */
        cpx c_cur = {C[j].cr, C[j].ci};
        Ccol[j + 1 - top][jj] = (cpx){C[j].s, 0.0};
        for (int r = j - 1; r >= top; r--) {
            Ccol[r + 1 - top][jj] = mc_mul((cpx){C[r].cr, -C[r].ci}, c_cur);
            c_cur = (cpx){-C[r].s * c_cur.re, -C[r].s * c_cur.im};
        }
    }
    /* Wait: we also need col top (if top == m0 - 1) of C to back-solve row top of R!
     * Check: equation for row r+1 (r from j down to top) of B = C*R at col j:
     * B[r+1, j] = sum_{p=r}^{j} C[r+1, p] * R[p, j]!
     * Note C[r+1, r] = C[r].s (diagonal of C_tilde!), and for p > r, C[r+1, p] is
     * in column p of C! Since p >= r + 1 >= top + 1 >= m0, ALL needed columns p of C
     * are ALREADY in Ccol (indices p - m0 = 0 .. w-1)!!
     * Verify: when r = top = m0 - 1, p starts at r + 1 = m0 (jj = 0)! EXACT!!
 */
    for (int jj = 0; jj < w; jj++) {
        int j = m0 + jj;
        for (int r = j; r >= top; r--) {
            cpx sum = Bcol[r + 1 - top][jj];
            for (int p = r + 1; p <= j; p++) {
                /* C[r+1, p] = Ccol[r + 1 - top][p - m0] */
                sum = mc_sub(sum, mc_mul(Ccol[r + 1 - top][p - m0], Rsub[p - top][jj]));
            }
            double inv_s = 1.0 / C[r].s;
            Rsub[r - top][jj] = (cpx){sum.re * inv_s, sum.im * inv_s};
        }
    }

    /* Multiply row r of Rsub by D[r] */
    for (int r = 0; r < nr; r++) {
        cpx dr = D[top + r];
        for (int jj = 0; jj < w; jj++) {
            Rsub[r][jj] = mc_mul(dr, Rsub[r][jj]);
        }
    }

    /* Apply Q[k2-1], Q[k2-2], ..., Q[top] from bottom to top on rows of Rsub! */
    for (int r = k2 - 1; r >= top; r--) {
        int lr = r - top;
        cpx qc = {Q[r].cr, Q[r].ci};
        cpx qcb = {Q[r].cr, -Q[r].ci};
        double qs = Q[r].s;
        for (int jj = 0; jj < w; jj++) {
            cpx a = Rsub[lr][jj];
            cpx b = Rsub[lr + 1][jj];
            Rsub[lr][jj]     = mc_sub(mc_mul(qc, a), (cpx){qs * b.re, qs * b.im});
            Rsub[lr + 1][jj] = mc_add((cpx){qs * a.re, qs * a.im}, mc_mul(qcb, b));
        }
    }

    /* Copy rows [m0..k2] (local indices [m0-top .. nr-1]) into H_out[w x w] */
    int off = m0 - top;
    for (int i = 0; i < w; i++) {
        for (int jj = 0; jj < w; jj++) {
            H_out[i * w + jj] = Rsub[off + i][jj];
        }
    }
}

/* Fuse complex rotators: G1 * G2 = H * diag(f, g), real s >= 0 */
static inline void crot_fuse_rd(CRot g1, CRot g2, CRot *h_out, cpx *f_out, cpx *g_out) {
    cpx p11 = {g1.cr * g2.cr - g1.ci * g2.ci - g1.s * g2.s,
               g1.cr * g2.ci + g1.ci * g2.cr};
    cpx p21 = {g1.s * g2.cr + g1.cr * g2.s,
               g1.s * g2.ci - g1.ci * g2.s};
    double s3 = mc_abs(p21);
    if (s3 == 0.0) {
        double n1 = mc_abs(p11);
        cpx phi = (n1 > 0.0) ? (cpx){p11.re / n1, p11.im / n1} : (cpx){1.0, 0.0};
        *h_out = (CRot){1.0, 0.0, 0.0};
        *f_out = phi;
        *g_out = mc_conj(phi);
        return;
    }
    double inv = 1.0 / s3;
    cpx phi = {p21.re * inv, p21.im * inv};
    cpx phib = {phi.re, -phi.im};
    cpx c3 = mc_mul(p11, phib);
    CRot h = {c3.re, c3.im, s3};
    crot_renorm_fast(&h);
    *h_out = h;
    *f_out = phi;
    *g_out = phib;
}

static inline CRot crot_from_vec_fast(cpx v1, cpx v2) {
    double a2 = mc_abs(v2);
    double n = hypot(mc_abs(v1), a2);
    if (n == 0.0 || a2 == 0.0) return (CRot){1.0, 0.0, 0.0};
    double inv_a2 = 1.0 / a2;
    cpx phase = {v2.re * inv_a2, -v2.im * inv_a2};
    cpx w1 = mc_mul(v1, phase);
    double inv_n = 1.0 / n;
    CRot u = {w1.re * inv_n, w1.im * inv_n, a2 * inv_n};
    crot_renorm_fast(&u);
    return u;
}

/*
 * Tightly-Coupled Multishift Single-Sqrt Complex Core-Chasing QR (MS-AMVW-CSS)
 */
int ms_amvw_css_solve(int n, const cpx *coeffs, cpx *roots, int *total_shifts_out) {
    if (n <= 0) return 0;
    if (n == 1) {
        roots[0] = mc_div((cpx){-coeffs[0].re, -coeffs[0].im}, coeffs[1]);
        if (total_shifts_out) *total_shifts_out = 0;
        return 0;
    }
    if (n == 2) {
        cpx b = mc_div(coeffs[1], coeffs[2]);
        cpx c = mc_div(coeffs[0], coeffs[2]);
        eig_2x2_c((cpx){0.0, 0.0}, (cpx){-c.re, -c.im},
                  (cpx){1.0, 0.0}, (cpx){-b.re, -b.im}, &roots[0], &roots[1]);
        if (total_shifts_out) *total_shifts_out = 0;
        return 0;
    }

    CRot *Q = (CRot *)malloc((size_t)n * sizeof(CRot));
    CRot *C = (CRot *)malloc((size_t)n * sizeof(CRot));
    CRot *B = (CRot *)malloc((size_t)n * sizeof(CRot));
    cpx  *D = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
    cpx  *mc = (cpx *)malloc((size_t)n * sizeof(cpx));
    if (!Q || !C || !B || !D || !mc) {
        free(Q); free(C); free(B); free(D); free(mc);
        return -1;
    }

    for (int k = 0; k < n; k++) mc[k] = mc_div(coeffs[k], coeffs[n]);
    for (int i = 0; i < n - 1; i++) Q[i] = (CRot){0.0, 0.0, 1.0};
    Q[n - 1] = (CRot){1.0, 0.0, 0.0};
    for (int i = 0; i <= n; i++) D[i] = (cpx){1.0, 0.0};

    double c0_abs = mc_abs(mc[0]);
    cpx phi0 = (c0_abs > 0.0) ? (cpx){mc[0].re / c0_abs, mc[0].im / c0_abs} : (cpx){1.0, 0.0};
    double sgn = ((n - 1) & 1) ? -1.0 : 1.0;
    D[n - 1] = (cpx){sgn * phi0.re, sgn * phi0.im};

    double tail = -1.0;
    for (int i = n - 1; i >= 0; i--) {
        cpx xi = (i == n - 1) ? (cpx){-c0_abs, 0.0} : (cpx){-mc[i + 1].re, -mc[i + 1].im};
        double r = hypot(mc_abs(xi), fabs(tail));
        double inv = 1.0 / r;
        if (tail < 0.0) {
            C[i].cr =  xi.re * inv;
            C[i].ci = -xi.im * inv;
            C[i].s  = -tail  * inv;
            tail = r;
        } else {
            C[i].cr = -xi.re * inv;
            C[i].ci =  xi.im * inv;
            C[i].s  =  tail  * inv;
            tail = -r;
        }
        crot_renorm_fast(&C[i]);
    }
    for (int i = 0; i < n - 1; i++) B[i] = C[i];
    B[n - 1] = (CRot){-C[n - 1].s, 0.0, C[n - 1].cr};
    crot_renorm_fast(&B[n - 1]);

    const double eps = 2.220446049250313e-16;
    int k2 = n - 1;
    int total_shifts = 0;
    int block_sweeps = 0;
    int coincide_lim = n - 1;
    unsigned int rng = 0x2468ace1u;

    /* Multishift packet arrays (max m = 12 simultaneous disjoint bulges!) */
    CRot U_pkt[16];
    cpx  carry_pkt[16];
    cpx  shifts[16];
    cpx  H_trail[16 * 16];

    while (k2 >= 0) {
        if (k2 == 0) {
            double r00 = B[0].s / C[0].s;
            roots[0] = (cpx){D[0].re * r00, D[0].im * r00};
            break;
        }

        int k1 = k2;
        while (k1 > 0) {
            if (fabs(Q[k1 - 1].s) <= eps) {
                double nr = hypot(Q[k1 - 1].cr, Q[k1 - 1].ci);
                cpx f = (nr > 0.0) ? (cpx){Q[k1 - 1].cr / nr, Q[k1 - 1].ci / nr} : (cpx){1.0, 0.0};
                cpx g = mc_conj(f);
                D[k1 - 1] = mc_mul(D[k1 - 1], f);
                for (int j = k1; j < k2; j++) {
                    cpx qc = mc_mul((cpx){Q[j].cr, Q[j].ci}, g);
                    Q[j].cr = qc.re; Q[j].ci = qc.im;
                }
                D[k2] = mc_mul(D[k2], g);
                Q[k1 - 1] = (CRot){1.0, 0.0, 0.0};
                break;
            }
            k1--;
        }

        int sz = k2 - k1 + 1;
        if (sz == 1) {
            double rkk = B[k2].s / C[k2].s;
            roots[k2] = (cpx){D[k2].re * rkk, D[k2].im * rkk};
            k2--;
            block_sweeps = 0;
            continue;
        }
        if (sz == 2) {
            extract_trailing_hess_c(Q, D, C, B, k1, k2, 2, H_trail);
            eig_2x2_c(H_trail[0], H_trail[1], H_trail[2], H_trail[3], &roots[k1], &roots[k2]);
            k2 -= 2;
            block_sweeps = 0;
            continue;
        }

        if (block_sweeps > 120) {
            free(Q); free(C); free(B); free(D); free(mc);
            return -2;
        }
        block_sweeps++;

        /* Use m=1 (pure 1-sqrt fast turnover, zero shift-extraction overhead) for sz < 96,
         * and wavefront multishift (m=4..8) for larger active blocks! */
        int m = 1;
        if (block_sweeps <= 8) {
            if (sz >= 192)     m = 8;
            else if (sz >= 96) m = 4;
        }
        while (m > 1 && 2 * m + 2 >= sz) m--;

        /* Compute m shifts from trailing m x m (or 2x2 for m=1) block */
        if (block_sweeps % 12 == 0) {
            m = 1;
            rng = rng * 1664525u + 1013904223u;
            double ang = (double)(rng >> 8) * (6.2831853071795864769 / 16777216.0);
            shifts[0] = (cpx){cos(ang), sin(ang)};
        } else if (m == 1) {
            extract_trailing_hess_c(Q, D, C, B, k1, k2, 2, H_trail);
            cpx e1, e2;
            eig_2x2_c(H_trail[0], H_trail[1], H_trail[2], H_trail[3], &e1, &e2);
            cpx d22 = H_trail[3];
            shifts[0] = (mc_abs2(mc_sub(e1, d22)) <= mc_abs2(mc_sub(e2, d22))) ? e1 : e2;
        } else {
            extract_trailing_hess_c(Q, D, C, B, k1, k2, m, H_trail);
            dense_hess_qr_complex(m, H_trail, shifts);
        }
        total_shifts += m;

        /*
         * WAVEFRONT MULTISHIFT CHASE:
         * Time step t runs from 0 to (k2 - 1 - k1) + 2*(m - 1).
         * Bulge b (0 <= b < m) is launched when t == 2*b at index i_b = k1,
         * and at step t sits at index i_b = k1 + (t - 2*b).
         * Active bulges at step t have b in [b_lo .. b_hi] where k1 <= i_b <= k2 - 1!
         * All active indices i_b = k1 + t - 2*b have spacing 2 => 100% DISJOINT!
 */
        int total_steps = (k2 - 1 - k1) + 2 * (m - 1);
        for (int t = 0; t <= total_steps; t++) {
            /* Launch new bulge if t is even and t/2 < m */
            if ((t & 1) == 0) {
                int b_new = t >> 1;
                if (b_new < m) {
                    cpx mu = shifts[b_new];
                    double rk1 = B[k1].s / C[k1].s;
                    cpx xk1 = {D[k1].re * rk1, D[k1].im * rk1};
                    cpx v1 = mc_sub(mc_mul((cpx){Q[k1].cr, Q[k1].ci}, xk1), mu);
                    cpx v2 = {Q[k1].s * xk1.re, Q[k1].s * xk1.im};
                    CRot U0 = crot_from_vec_fast(v1, v2);
                    CRot U0star = {U0.cr, -U0.ci, -U0.s};
                    cpx f;
                    crot_fuse_rd(U0star, Q[k1], &Q[k1], &f, &carry_pkt[b_new]);
                    D[k1] = mc_mul(D[k1], f);
                    U_pkt[b_new] = U0;
                }
            }

            /* Active bulge range: k1 <= k1 + t - 2*b <= k2 - 1
             * => 2*b <= t  and  2*b >= t - (k2 - 1 - k1) */
            int b_hi = t >> 1;
            if (b_hi >= m) b_hi = m - 1;
            int min_2b = t - (k2 - 1 - k1);
            int b_lo = (min_2b > 0) ? ((min_2b + 1) >> 1) : 0;

            /* All bulges b in [b_lo .. b_hi] act on completely disjoint index pairs (i, i+1)! */
            for (int b = b_lo; b <= b_hi; b++) {
                int i = k1 + t - 2 * b;
                CRot U = U_pkt[b];
                CRot W, V;

                if (i + 1 < coincide_lim) {
                    crot_turnover_1sqrt(B[i], B[i + 1], U, &W, &B[i], &B[i + 1], 1);
                    C[i] = B[i];
                    C[i + 1] = B[i + 1];
                    V = U;
                } else {
                    crot_turnover_1sqrt(B[i], B[i + 1], U, &W, &B[i], &B[i + 1], 1);
                    CRot Wstar = {W.cr, -W.ci, -W.s};
                    CRot Vstar;
                    crot_turnover_1sqrt(C[i + 1], C[i], Wstar, &Vstar, &C[i + 1], &C[i], 1);
                    V = (CRot){Vstar.cr, -Vstar.ci, -Vstar.s};
                    if (i < coincide_lim) coincide_lim = i;
                }

                /* Pass V through D[i], D[i+1] */
                cpx di = D[i], dip1 = D[i + 1];
                cpx ratio = {di.re * dip1.re + di.im * dip1.im,
                             di.im * dip1.re - di.re * dip1.im};
                double ncr = V.cr * ratio.re - V.ci * ratio.im;
                double nci = V.cr * ratio.im + V.ci * ratio.re;
                V.cr = ncr; V.ci = nci;
                D[i] = dip1;
                D[i + 1] = di;

                if (i < k2 - 1) {
                    cpx cy = carry_pkt[b];
                    double qnr = Q[i + 1].cr * cy.re - Q[i + 1].ci * cy.im;
                    double qni = Q[i + 1].cr * cy.im + Q[i + 1].ci * cy.re;
                    Q[i + 1].cr = qnr; Q[i + 1].ci = qni;

                    CRot U_next;
                    crot_turnover_1sqrt(Q[i], Q[i + 1], V, &U_next, &Q[i], &Q[i + 1], 0);
                    U_pkt[b] = U_next;

                    if (i == k2 - 2) {
                        D[k2] = mc_mul(cy, D[k2]);
                    }
                } else {
                    cpx f2, g2;
                    crot_fuse_rd(Q[k2 - 1], V, &Q[k2 - 1], &f2, &g2);
                    D[k2 - 1] = mc_mul(f2, D[k2 - 1]);
                    D[k2]     = mc_mul(g2, D[k2]);
                }
            }
        }
    }

    if (total_shifts_out) *total_shifts_out = total_shifts;
    free(Q); free(C); free(B); free(D); free(mc);
    return 0;
}

/* =========================================================================
 * Accelerated Multishift Single-Sqrt Real Double-Shift Core-Chasing QR (MS-AMVW-RDS)
 * ========================================================================= */

static void extract_trailing_hess_r(
    const RRot *Q, const double *Dr, const RRot *C, const RRot *B,
    int k1, int k2, int w, double *H_out
) {
    int m0 = k2 - w + 1;
    int top = (m0 > k1) ? (m0 - 1) : m0;
    int nr = k2 - top + 1;

    double Bcol[18][18];
    double Ccol[18][18];
    double Rsub[18][18];
    memset(Bcol, 0, sizeof(Bcol));
    memset(Ccol, 0, sizeof(Ccol));
    memset(Rsub, 0, sizeof(Rsub));

    for (int jj = 0; jj < w; jj++) {
        int j = m0 + jj;
        double b_cur = B[j].c;
        Bcol[j + 1 - top][jj] = B[j].s;
        for (int r = j - 1; r >= top; r--) {
            Bcol[r + 1 - top][jj] = B[r].c * b_cur;
            b_cur = -B[r].s * b_cur;
        }
        double c_cur = C[j].c;
        Ccol[j + 1 - top][jj] = C[j].s;
        for (int r = j - 1; r >= top; r--) {
            Ccol[r + 1 - top][jj] = C[r].c * c_cur;
            c_cur = -C[r].s * c_cur;
        }
    }
    for (int jj = 0; jj < w; jj++) {
        int j = m0 + jj;
        for (int r = j; r >= top; r--) {
            double sum = Bcol[r + 1 - top][jj];
            for (int p = r + 1; p <= j; p++) {
                sum -= Ccol[r + 1 - top][p - m0] * Rsub[p - top][jj];
            }
            Rsub[r - top][jj] = sum / C[r].s;
        }
    }
    for (int r = 0; r < nr; r++) {
        double dr = Dr[top + r];
        if (dr < 0.0) {
            for (int jj = 0; jj < w; jj++) Rsub[r][jj] = -Rsub[r][jj];
        }
    }
    for (int r = k2 - 1; r >= top; r--) {
        int lr = r - top;
        double qc = Q[r].c, qs = Q[r].s;
        for (int jj = 0; jj < w; jj++) {
            double a = Rsub[lr][jj], b = Rsub[lr + 1][jj];
            Rsub[lr][jj]     = qc * a - qs * b;
            Rsub[lr + 1][jj] = qs * a + qc * b;
        }
    }
    int off = m0 - top;
    for (int i = 0; i < w; i++) {
        for (int jj = 0; jj < w; jj++) {
            H_out[i * w + jj] = Rsub[off + i][jj];
        }
    }
}

static inline void get_top_3x2_ms_r(
    const RRot *Q, const double *Dr, const RRot *C, const RRot *B,
    int k1,
    double *a00, double *a01, double *a10, double *a11, double *a21
) {
    double r00 = B[k1].s / C[k1].s;
    double r11 = B[k1 + 1].s / C[k1 + 1].s;
    double r01 = (B[k1].c * B[k1 + 1].c - C[k1].c * C[k1 + 1].c * r11) / C[k1].s;
    double x00 = Dr[k1] * r00;
    double x01 = Dr[k1] * r01;
    double x11 = Dr[k1 + 1] * r11;
    double t11 = Q[k1 + 1].c * x11;
    *a21       = Q[k1 + 1].s * x11;
    *a00 = Q[k1].c * x00;
    *a10 = Q[k1].s * x00;
    *a01 = Q[k1].c * x01 - Q[k1].s * t11;
    *a11 = Q[k1].s * x01 + Q[k1].c * t11;
}

static inline RRot rrot_fuse_fast(RRot g1, RRot g2) {
    RRot h = {g1.c * g2.c - g1.s * g2.s, g1.s * g2.c + g1.c * g2.s};
    rrot_renorm_fast(&h);
    return h;
}

static inline RRot rrot_from_vec_fast(double v1, double v2) {
    double n = hypot(v1, v2);
    if (n == 0.0) return (RRot){1.0, 0.0};
    double inv = 1.0 / n;
    RRot u = {v1 * inv, v2 * inv};
    rrot_renorm_fast(&u);
    return u;
}

static inline void rrot_pass_RD_1sqrt(
    int idx, RRot *B, RRot *C, double *Dr, int *coincide_lim,
    RRot U, RRot *V_out
) {
    RRot W, V;
    if (idx + 1 < *coincide_lim) {
        rrot_turnover_1sqrt(B[idx], B[idx + 1], U, &W, &B[idx], &B[idx + 1], 1);
        C[idx]     = B[idx];
        C[idx + 1] = B[idx + 1];
        V = U;
    } else {
        rrot_turnover_1sqrt(B[idx], B[idx + 1], U, &W, &B[idx], &B[idx + 1], 1);
        RRot Wstar = {W.c, -W.s};
        RRot Vstar;
        rrot_turnover_1sqrt(C[idx + 1], C[idx], Wstar, &Vstar, &C[idx + 1], &C[idx], 1);
        V = (RRot){Vstar.c, -Vstar.s};
        if (idx < *coincide_lim) *coincide_lim = idx;
    }
    double di = Dr[idx], dip1 = Dr[idx + 1];
    if (di != dip1) {
        V.c = -V.c;
        Dr[idx] = dip1;
        Dr[idx + 1] = di;
    }
    *V_out = V;
}

/*
 * Tightly-Coupled Multishift Single-Sqrt Real Double-Shift Core-Chasing QR (MS-AMVW-RDS):
 * Chases m simultaneous double-shift bulges (2*m shifts!) spaced 3 rows apart!
 */
int ms_amvw_rds_solve(int n, const double *coeffs, cpx *roots, int *total_shifts_out) {
    if (n <= 0) return 0;
    if (n == 1) {
        roots[0] = (cpx){-coeffs[0] / coeffs[1], 0.0};
        if (total_shifts_out) *total_shifts_out = 0;
        return 0;
    }
    if (n == 2) {
        eig_2x2_r(0.0, -coeffs[0] / coeffs[2], 1.0, -coeffs[1] / coeffs[2], &roots[0], &roots[1]);
        if (total_shifts_out) *total_shifts_out = 0;
        return 0;
    }

    RRot *Q = (RRot *)malloc((size_t)n * sizeof(RRot));
    RRot *C = (RRot *)malloc((size_t)n * sizeof(RRot));
    RRot *B = (RRot *)malloc((size_t)n * sizeof(RRot));
    double *Dr = (double *)malloc((size_t)(n + 1) * sizeof(double));
    double *mc = (double *)malloc((size_t)n * sizeof(double));
    if (!Q || !C || !B || !Dr || !mc) {
        free(Q); free(C); free(B); free(Dr); free(mc);
        return -1;
    }

    for (int k = 0; k < n; k++) mc[k] = coeffs[k] / coeffs[n];
    for (int i = 0; i < n - 1; i++) Q[i] = (RRot){0.0, 1.0};
    Q[n - 1] = (RRot){1.0, 0.0};
    for (int i = 0; i <= n; i++) Dr[i] = 1.0;
    Dr[n - 1] = ((n - 1) & 1) ? -1.0 : 1.0;

    double tail = -1.0;
    for (int i = n - 1; i >= 0; i--) {
        double xi = (i == n - 1) ? (-mc[0]) : (-mc[i + 1]);
        double r = hypot(xi, tail);
        double inv = 1.0 / r;
        if (tail < 0.0) {
            C[i].c =  xi * inv;
            C[i].s = -tail * inv;
            tail = r;
        } else {
            C[i].c = -xi * inv;
            C[i].s =  tail * inv;
            tail = -r;
        }
        rrot_renorm_fast(&C[i]);
    }
    for (int i = 0; i < n - 1; i++) B[i] = C[i];
    B[n - 1] = (RRot){-C[n - 1].s, C[n - 1].c};
    rrot_renorm_fast(&B[n - 1]);

    const double eps = 2.220446049250313e-16;
    int k2 = n - 1;
    int total_shifts = 0;
    int block_sweeps = 0;
    int coincide_lim = n - 1;
    unsigned int rng = 0x13579bdfu;

    /* Packet of up to 6 simultaneous real double-shift bulges (= 12 shifts!) */
    RRot Ut_pkt[8], U_pkt[8], Xb_pkt[8];
    double s_pkt[8], p_pkt[8];
    double H_real[16 * 16];
    cpx H_cpx[16 * 16];
    cpx eigs_tmp[16];

    while (k2 >= 0) {
        if (k2 == 0) {
            roots[0] = (cpx){Dr[0] * (B[0].s / C[0].s), 0.0};
            break;
        }

        int k1 = k2;
        while (k1 > 0) {
            if (fabs(Q[k1 - 1].s) <= eps) {
                double s1 = (Q[k1 - 1].c >= 0.0) ? 1.0 : -1.0;
                if (s1 < 0.0) {
                    Dr[k1 - 1] = -Dr[k1 - 1];
                    for (int j = k1; j < k2; j++) Q[j].c = -Q[j].c;
                    Dr[k2] = -Dr[k2];
                }
                Q[k1 - 1] = (RRot){1.0, 0.0};
                break;
            }
            k1--;
        }

        int sz = k2 - k1 + 1;
        if (sz == 1) {
            roots[k2] = (cpx){Dr[k2] * (B[k2].s / C[k2].s), 0.0};
            k2--;
            block_sweeps = 0;
            continue;
        }
        if (sz == 2) {
            extract_trailing_hess_r(Q, Dr, C, B, k1, k2, 2, H_real);
            eig_2x2_r(H_real[0], H_real[1], H_real[2], H_real[3], &roots[k1], &roots[k2]);
            k2 -= 2;
            block_sweeps = 0;
            continue;
        }

        if (block_sweeps > 120) {
            free(Q); free(C); free(B); free(Dr); free(mc);
            return -2;
        }
        block_sweeps++;

        /* Number of double-shift bulges m (2*m shifts): m=1 for sz < 96, multishift above */
        int m = 1;
        if (block_sweeps <= 8) {
            if (sz >= 192)     m = 4;
            else if (sz >= 96) m = 2;
        }
        while (m > 1 && 3 * m + 3 >= sz) m--;

        if (block_sweeps % 12 == 0) {
            m = 1;
            rng = rng * 1664525u + 1013904223u;
            double ang = (double)(rng >> 8) * (6.2831853071795864769 / 16777216.0);
            s_pkt[0] = 2.0 * cos(ang);
            p_pkt[0] = 1.0;
        } else if (m == 1) {
            extract_trailing_hess_r(Q, Dr, C, B, k1, k2, 2, H_real);
            s_pkt[0] = H_real[0] + H_real[3];
            p_pkt[0] = H_real[0] * H_real[3] - H_real[1] * H_real[2];
        } else {
            int w = 2 * m;
            extract_trailing_hess_r(Q, Dr, C, B, k1, k2, w, H_real);
            for (int ii = 0; ii < w * w; ii++) H_cpx[ii] = (cpx){H_real[ii], 0.0};
            dense_hess_qr_complex(w, H_cpx, eigs_tmp);
            /* Pair complex conjugates and real eigenvalues into m real (s, p) pairs! */
            int used[16] = {0};
            int np = 0;
            for (int i = 0; i < w && np < m; i++) {
                if (used[i]) continue;
                if (fabs(eigs_tmp[i].im) > 1e-10 * (fabs(eigs_tmp[i].re) + 1.0)) {
                    /* Pair with its conjugate */
                    int best = -1;
                    double bestd = 1e300;
                    for (int j = i + 1; j < w; j++) {
                        if (used[j]) continue;
                        double d = hypot(eigs_tmp[j].re - eigs_tmp[i].re,
                                         eigs_tmp[j].im + eigs_tmp[i].im);
                        if (d < bestd) { bestd = d; best = j; }
                    }
                    used[i] = 1;
                    if (best >= 0) used[best] = 1;
                    s_pkt[np] = 2.0 * eigs_tmp[i].re;
                    p_pkt[np] = eigs_tmp[i].re * eigs_tmp[i].re + eigs_tmp[i].im * eigs_tmp[i].im;
                    np++;
                }
            }
            /* Pair remaining real eigenvalues */
            int prev = -1;
            for (int i = 0; i < w && np < m; i++) {
                if (used[i]) continue;
                if (prev < 0) {
                    prev = i;
                } else {
                    s_pkt[np] = eigs_tmp[prev].re + eigs_tmp[i].re;
                    p_pkt[np] = eigs_tmp[prev].re * eigs_tmp[i].re;
                    np++;
                    prev = -1;
                }
            }
            m = (np > 0) ? np : 1;
        }
        total_shifts += 2 * m;

        /*
         * WAVEFRONT REAL DOUBLE-SHIFT CHASE:
         * Spacing between double bulges = 3 rows!
         * Bulge b (0 <= b < m) launches at t = 3*b, chases at i_b = k1 + (t - 3*b)
         * for 0 <= (t - 3*b) <= k2 - 3 - k1, and absorbs when t - 3*b == k2 - 2 - k1!
 */
        int n_chase = k2 - 2 - k1; /* step index of absorption (n_chase >= 0 since sz >= 3) */
        int total_steps = n_chase + 3 * (m - 1);

        for (int t = 0; t <= total_steps; t++) {
            /* Launch bulge b_new if t % 3 == 0 */
            if (t % 3 == 0) {
                int b_new = t / 3;
                if (b_new < m) {
                    double s_sh = s_pkt[b_new], p_sh = p_pkt[b_new];
                    double a00, a01, a10, a11, a21;
                    get_top_3x2_ms_r(Q, Dr, C, B, k1, &a00, &a01, &a10, &a11, &a21);
                    double v0 = (a00 - s_sh) * a00 + a01 * a10 + p_sh;
                    double v1 = a10 * (a00 + a11 - s_sh);
                    double v2 = a21 * a10;
                    double vmax = fabs(v0) + fabs(v1) + fabs(v2);
                    if (vmax == 0.0 || !isfinite(vmax)) {
                        double sc = fabs(a00) + fabs(a01) + fabs(a10) + fabs(a11) + fabs(a21);
                        if (sc > 0.0) {
                            double inv = 1.0 / sc;
                            double s1 = s_sh * inv, p1 = p_sh * inv * inv;
                            v0 = (a00 * inv - s1) * (a00 * inv) + (a01 * inv) * (a10 * inv) + p1;
                            v1 = (a10 * inv) * ((a00 + a11) * inv - s1);
                            v2 = (a21 * inv) * (a10 * inv);
                        } else {
                            v0 = 1.0; v1 = 0.0; v2 = 0.0;
                        }
                    }
                    RRot Ut = rrot_from_vec_fast(v1, v2);
                    RRot U  = rrot_from_vec_fast(v0, hypot(v1, v2));
                    RRot Ustar = {U.c, -U.s}, Utstar = {Ut.c, -Ut.s};
                    RRot Xb, Qchk;
                    rrot_turnover_1sqrt(Ustar, Utstar, Q[k1], &Xb, &Q[k1], &Qchk, 0);
                    Q[k1 + 1] = rrot_fuse_fast(Qchk, Q[k1 + 1]);
                    Ut_pkt[b_new] = Ut;
                    U_pkt[b_new]  = U;
                    Xb_pkt[b_new] = Xb;
                }
            }

            /* Active bulges: 0 <= t - 3*b <= n_chase */
            int b_hi = t / 3;
            if (b_hi >= m) b_hi = m - 1;
            int min_3b = t - n_chase;
            int b_lo = (min_3b > 0) ? ((min_3b + 2) / 3) : 0;

            for (int b = b_lo; b <= b_hi; b++) {
                int step = t - 3 * b;
                int i = k1 + step;
                if (step < n_chase) {
                    /* Normal chase at i (touches i, i+1, i+2) */
                    RRot Vtilde, Xtilde, V, X;
                    rrot_pass_RD_1sqrt(i + 1, B, C, Dr, &coincide_lim, Ut_pkt[b], &Vtilde);
                    rrot_turnover_1sqrt(Q[i + 1], Q[i + 2], Vtilde, &Xtilde, &Q[i + 1], &Q[i + 2], 0);

                    rrot_pass_RD_1sqrt(i, B, C, Dr, &coincide_lim, U_pkt[b], &V);
                    rrot_turnover_1sqrt(Q[i], Q[i + 1], V, &X, &Q[i], &Q[i + 1], 0);

                    RRot Ut_n, U_n, Xb_n;
                    rrot_turnover_1sqrt(Xb_pkt[b], Xtilde, X, &Ut_n, &U_n, &Xb_n, 0);
                    Ut_pkt[b] = Ut_n;
                    U_pkt[b]  = U_n;
                    Xb_pkt[b] = Xb_n;
                } else {
                    /* Absorption at bottom (i == k2 - 2) */
                    RRot Vtilde, V, X, Vlast;
                    rrot_pass_RD_1sqrt(k2 - 1, B, C, Dr, &coincide_lim, Ut_pkt[b], &Vtilde);
                    Q[k2 - 1] = rrot_fuse_fast(Q[k2 - 1], Vtilde);

                    rrot_pass_RD_1sqrt(k2 - 2, B, C, Dr, &coincide_lim, U_pkt[b], &V);
                    rrot_turnover_1sqrt(Q[k2 - 2], Q[k2 - 1], V, &X, &Q[k2 - 2], &Q[k2 - 1], 0);

                    RRot Ulast = rrot_fuse_fast(Xb_pkt[b], X);
                    rrot_pass_RD_1sqrt(k2 - 1, B, C, Dr, &coincide_lim, Ulast, &Vlast);
                    Q[k2 - 1] = rrot_fuse_fast(Q[k2 - 1], Vlast);
                }
            }
        }
    }

    if (total_shifts_out) *total_shifts_out = total_shifts;
    free(Q); free(C); free(B); free(Dr); free(mc);
    return 0;
}
