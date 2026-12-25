#include "amvw_baseline.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <float.h>
#include <stdio.h>

static inline cpx c_add(cpx a, cpx b) { return (cpx){a.re + b.re, a.im + b.im}; }
static inline cpx c_sub(cpx a, cpx b) { return (cpx){a.re - b.re, a.im - b.im}; }
static inline cpx c_mul(cpx a, cpx b) {
    return (cpx){a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re};
}
static inline cpx c_conj(cpx a) { return (cpx){a.re, -a.im}; }
static inline double c_abs2(cpx a) { return a.re * a.re + a.im * a.im; }
static inline double c_abs(cpx a) { return hypot(a.re, a.im); }

static inline cpx c_div(cpx a, cpx b) {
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

static inline cpx c_sqrt(cpx z) {
    double r = c_abs(z);
    if (r == 0.0) return (cpx){0.0, 0.0};
    double re = sqrt(0.5 * (r + fabs(z.re)));
    double im = 0.5 * fabs(z.im) / re;
    if (z.re >= 0.0) {
        return (cpx){re, (z.im >= 0.0) ? im : -im};
    } else {
        return (cpx){im, (z.im >= 0.0) ? re : -re};
    }
}

static inline void crot_renorm(CRot *g) {
    double n2 = g->cr * g->cr + g->ci * g->ci + g->s * g->s;
    double w = n2 - 1.0;
    if (fabs(w) > 2.220446049250313e-16) {
        double inv = (fabs(w) < 1e-6) ? (1.0 - 0.5 * w) : (1.0 / sqrt(n2));
        g->cr *= inv;
        g->ci *= inv;
        g->s *= inv;
    }
}

static inline void rrot_renorm(RRot *g) {
    double n2 = g->c * g->c + g->s * g->s;
    double w = n2 - 1.0;
    if (fabs(w) > 2.220446049250313e-16) {
        double inv = (fabs(w) < 1e-6) ? (1.0 - 0.5 * w) : (1.0 / sqrt(n2));
        g->c *= inv;
        g->s *= inv;
    }
}

/*
 * Complex turnover for the companion QR baseline.
 * G1(1:2) * G2(2:3) * M1(1:2) = M2(2:3) * H1(1:2) * H2(2:3)
 * Use columns 1 and 3 of the 3-by-3 product. For the product-preserving
 * update see Aurentz et al., Part II (2018), equation (5.3).
 */
static inline void crot_turnover_baseline(
    CRot g1, CRot g2, CRot m1,
    CRot *m2_out, CRot *h1_out, CRot *h2_out,
    int preserve_prod
) {
    /* Column 1 of T = G1 * G2 * M1 */
    /* t11 = c1*g1 - s1*c2*sig1 */
    double t11r = g1.cr * m1.cr - g1.ci * m1.ci - g1.s * g2.cr * m1.s;
    double t11i = g1.cr * m1.ci + g1.ci * m1.cr - g1.s * g2.ci * m1.s;

    /* t21 = s1*g1 + conj(c1)*c2*sig1 */
    double c1b_c2_r = g1.cr * g2.cr + g1.ci * g2.ci;
    double c1b_c2_i = g1.cr * g2.ci - g1.ci * g2.cr;
    double t21r = g1.s * m1.cr + c1b_c2_r * m1.s;
    double t21i = g1.s * m1.ci + c1b_c2_i * m1.s;

    /* t31 = s2 * sig1 (real) */
    double t31 = g2.s * m1.s;

    /* First rotator M2^* eliminates t31 into t21:
     * M2 = [gam2, -sig2; sig2, conj(gam2)] with M2 * [sh1; 0] = [t21; t31] */
    double sh1 = sqrt(t21r * t21r + t21i * t21i + t31 * t31);
    CRot m2, h1, h2;
    if (sh1 == 0.0) {
        m2 = (CRot){1.0, 0.0, 0.0};
        h1 = (CRot){t11r, t11i, 0.0};
        h2 = g2;
        crot_renorm(&h1);
        *m2_out = m2; *h1_out = h1; *h2_out = h2;
        return;
    }
    double inv_sh1 = 1.0 / sh1;
    m2.cr = t21r * inv_sh1;
    m2.ci = t21i * inv_sh1;
    m2.s  = t31  * inv_sh1;

    /* Second rotator H1: first col is [t11; sh1] */
    double n1 = sqrt(t11r * t11r + t11i * t11i + sh1 * sh1);
    double inv_n1 = 1.0 / n1;
    h1.cr = t11r * inv_n1;
    h1.ci = t11i * inv_n1;
    h1.s  = sh1  * inv_n1;

    /* Column 3 of T: [s1*s2; -conj(c1)*s2; conj(c2)] */
    double t13 = g1.s * g2.s;
    double t23r = -g1.cr * g2.s;
    double t23i =  g1.ci * g2.s;
    double t33r =  g2.cr;
    double t33i = -g2.ci;

    /* Apply M2^* to rows 2,3 of col 3:
     * M2^* = [conj(m2.c), m2.s; -m2.s, m2.c] */
    double u23r =  m2.cr * t23r + m2.ci * t23i + m2.s * t33r;
    double u23i =  m2.cr * t23i - m2.ci * t23r + m2.s * t33i;
    double u33r = -m2.s * t23r + m2.cr * t33r - m2.ci * t33i;
    double u33i = -m2.s * t23i + m2.cr * t33i + m2.ci * t33r;

    /* Apply H1^* to rows 1,2 of col 3 -> row 2 gives -sh2, row 3 gives conj(ch2) */
    double v23r = -h1.s * t13 + h1.cr * u23r - h1.ci * u23i;
    /* Note: H1^* * [t13; u23] = [h1.s*sh2? Wait: H1*H2 col 3 is [h1.s*h2.s; -conj(h1.c)*h2.s; conj(h2.c)]
     * Applying H1^* = [conj(h1.c), h1.s; -h1.s, h1.c] to col 3 gives:
     * row 1 = 0, row 2 = -h2.s (real), row 3 = conj(h2.c) ! */
    if (preserve_prod) {
        h2.s = (g1.s * g2.s) / h1.s;
    } else {
        h2.s = -v23r;
    }
    h2.cr =  u33r;
    h2.ci = -u33i;

    crot_renorm(&m2);
    crot_renorm(&h1);
    crot_renorm(&h2);
    *m2_out = m2;
    *h1_out = h1;
    *h2_out = h2;
}

/*
 * Real turnover with the same optional product-preserving update.
 * G1(1:2) * G2(2:3) * M1(1:2) = M2(2:3) * H1(1:2) * H2(2:3)
 */
static inline void rrot_turnover_baseline(
    RRot g1, RRot g2, RRot m1,
    RRot *m2_out, RRot *h1_out, RRot *h2_out,
    int preserve_prod
) {
    double t11 = g1.c * m1.c - g1.s * g2.c * m1.s;
    double t21 = g1.s * m1.c + g1.c * g2.c * m1.s;
    double t31 = g2.s * m1.s;

    double sh1 = sqrt(t21 * t21 + t31 * t31);
    RRot m2, h1, h2;
    if (sh1 == 0.0) {
        m2 = (RRot){1.0, 0.0};
        h1 = (RRot){(t11 >= 0.0) ? 1.0 : -1.0, 0.0};
        h2 = g2;
        *m2_out = m2; *h1_out = h1; *h2_out = h2;
        return;
    }
    double inv_sh1 = 1.0 / sh1;
    m2.c = t21 * inv_sh1;
    m2.s = t31 * inv_sh1;

    double n1 = sqrt(t11 * t11 + sh1 * sh1);
    double inv_n1 = 1.0 / n1;
    h1.c = t11 * inv_n1;
    h1.s = sh1 * inv_n1;

    double t13 = g1.s * g2.s;
    double t23 = -g1.c * g2.s;
    double t33 =  g2.c;

    double u23 =  m2.c * t23 + m2.s * t33;
    double u33 = -m2.s * t23 + m2.c * t33;

    if (preserve_prod) {
        h2.s = (g1.s * g2.s) / h1.s;
    } else {
        h2.s = -(-h1.s * t13 + h1.c * u23);
    }
    h2.c = u33;

    rrot_renorm(&m2);
    rrot_renorm(&h1);
    rrot_renorm(&h2);
    *m2_out = m2;
    *h1_out = h1;
    *h2_out = h2;
}

/* Compute Wilkinson shift from 2x2 complex matrix [[a, b], [c, d]] */
static inline cpx wilkinson_shift_2x2(cpx a, cpx b, cpx c, cpx d) {
    /* Eigenvalues of [[a,b],[c,d]] closest to d */
    cpx tr_half = {(a.re + d.re) * 0.5, (a.im + d.im) * 0.5};
    cpx diff = {(a.re - d.re) * 0.5, (a.im - d.im) * 0.5};
    cpx disc = c_add(c_mul(diff, diff), c_mul(b, c));
    cpx s = c_sqrt(disc);
    cpx e1 = c_add(tr_half, s);
    cpx e2 = c_sub(tr_half, s);
    return (c_abs2(c_sub(e1, d)) <= c_abs2(c_sub(e2, d))) ? e1 : e2;
}

static inline void eig_2x2_complex(cpx a, cpx b, cpx c, cpx d, cpx *e1, cpx *e2) {
    cpx tr_half = {(a.re + d.re) * 0.5, (a.im + d.im) * 0.5};
    cpx diff = {(a.re - d.re) * 0.5, (a.im - d.im) * 0.5};
    cpx disc = c_add(c_mul(diff, diff), c_mul(b, c));
    cpx s = c_sqrt(disc);
    /* Pick larger magnitude eigenvalue first to avoid cancellation */
    cpx r1 = c_add(tr_half, s);
    cpx r2 = c_sub(tr_half, s);
    if (c_abs2(r1) >= c_abs2(r2)) {
        *e1 = r1;
        if (c_abs2(r1) > 0.0) {
            cpx det = c_sub(c_mul(a, d), c_mul(b, c));
            *e2 = c_div(det, r1);
        } else {
            *e2 = r2;
        }
    } else {
        *e1 = r2;
        if (c_abs2(r2) > 0.0) {
            cpx det = c_sub(c_mul(a, d), c_mul(b, c));
            *e2 = c_div(det, r2);
        } else {
            *e2 = r1;
        }
    }
}

/* Extract r_{i,i} (real!) and r_{i-1,i} (complex) from B and C */
static inline double get_r_diag_c(const CRot *B, const CRot *C, int i) {
    return B[i].s / C[i].s;
}

static inline cpx get_r_super_c(const CRot *B, const CRot *C, int i, double rii) {
    /* B_{i,i} = conj(B_{i-1}.c) * B_i.c */
    cpx bii = {
        B[i-1].cr * B[i].cr + B[i-1].ci * B[i].ci,
        B[i-1].cr * B[i].ci - B[i-1].ci * B[i].cr
    };
    cpx cii = {
        C[i-1].cr * C[i].cr + C[i-1].ci * C[i].ci,
        C[i-1].cr * C[i].ci - C[i-1].ci * C[i].cr
    };
    double inv_s = 1.0 / C[i-1].s;
    return (cpx){(bii.re - cii.re * rii) * inv_s, (bii.im - cii.im * rii) * inv_s};
}

/* Extract 2x2 block A[m1:m2, m1:m2] where m2 = m1 + 1, block starts at k1 */
static inline void get_block_2x2_c(
    const CRot *Q, const cpx *D, const CRot *C, const CRot *B,
    int k1, int m1,
    cpx *a11, cpx *a12, cpx *a21, cpx *a22
) {
    int m2 = m1 + 1;
    double r11 = get_r_diag_c(B, C, m1);
    double r22 = get_r_diag_c(B, C, m2);
    cpx r12 = get_r_super_c(B, C, m2, r22);

    /* X = D * R */
    cpx x11 = {D[m1].re * r11, D[m1].im * r11};
    cpx x12 = c_mul(D[m1], r12);
    cpx x22 = {D[m2].re * r22, D[m2].im * r22};

    /* Apply Q[m1] to rows (m1, m2) */
    cpx qc = {Q[m1].cr, Q[m1].ci};
    cpx qcb = {Q[m1].cr, -Q[m1].ci};
    double qs = Q[m1].s;

    cpx t11 = c_mul(qc, x11);
    *a21 = (cpx){qs * x11.re, qs * x11.im};

    cpx t12 = c_sub(c_mul(qc, x12), (cpx){qs * x22.re, qs * x22.im});
    *a22 = c_add((cpx){qs * x12.re, qs * x12.im}, c_mul(qcb, x22));

    if (m1 > k1) {
        /* Apply row 2 of Q[m1-1] to rows (m1-1, m1) */
        cpx r01 = get_r_super_c(B, C, m1, r11);
        /* Also need r_{m1-1, m2} = r_{m2-2, m2} */
        /* B_{m1-1, m2} = -conj(B_{m1-2}.c)*B_{m1-1}.s*B_{m1}.c? Wait:
         * Column m2 of B at row m1: B_{m1, m2} = -conj(B_{m1-1}.c)*B_{m1}.s*B_{m1+1}.c!
         * Wait: in our notation, row m1-1 of H = C*R at col m2:
         * Wait: row idx of H is (row_R + 1)! So row m1 of B = C[m1, m1-1]*r_{m1-1,m2} + C[m1, m1]*r_{m1,m2} + C[m1, m2]*r_{m2,m2}
         * Let's double check!
         * Row m1 of B:
         * (B)_{m1, m2} = sum_{k=m1-1}^{m2} C_{m1, k} r_{k, m2}
         * Let's verify for m1 = 1, m2 = 2:
         * Row 1 of B (0-based):
         * C = C_0 C_1 C_2 ...
         * Row 1 of C has nonzero entries at col 0 (C_{1,0} = s_0), col 1 (C_{1,1} = conj(c_0)*c_1), col 2 (C_{1,2} = -conj(c_0)*s_1*c_2)!
         * So (B)_{1, 2} = C_{1,0}*r_{0,2} + C_{1,1}*r_{1,2} + C_{1,2}*r_{2,2}!
         * WAIT: above we used row m2 = 2 of B to get r_{1,2}, and row m1 = 1 of B to get r_{0,2}!
         * Check row m2 of B (col m2):
         * (B)_{m2, m2} = C_{m2, m2-1}*r_{m2-1, m2} + C_{m2, m2}*r_{m2, m2} = C_{m2, m1}*r_{m1, m2} + C_{m2, m2}*r_{m2, m2}. YES!
         * Check row m1 of B (col m2):
         * (B)_{m1, m2} = C_{m1, m1-1}*r_{m1-1, m2} + C_{m1, m1}*r_{m1, m2} + C_{m1, m2}*r_{m2, m2}. YES!
         * Formula for (B)_{m1, m2}: apply B_{m2} to e_{m2} -> c_{m2} e_{m2} + ...
         * Apply B_{m1} (acts on m1, m2) to c_{m2} e_{m2} -> -s_{m1} c_{m2} e_{m1} + ...
         * Apply B_{m1-1} (acts on m1-1, m1) to -s_{m1} c_{m2} e_{m1} -> conj(c_{m1-1}) * (-s_{m1} c_{m2}) e_{m1}!
         * So (B)_{m1, m2} = -conj(B_{m1-1}.c) * B_{m1}.s * B_{m2}.c ! EXACT!
 */
        cpx b_m1_m2, c_m1_m2, c_m1_m1;
        {
            cpx tmp = {
                B[m1-1].cr * B[m2].cr + B[m1-1].ci * B[m2].ci,
                B[m1-1].cr * B[m2].ci - B[m1-1].ci * B[m2].cr
            };
            b_m1_m2 = (cpx){-B[m1].s * tmp.re, -B[m1].s * tmp.im};
        }
        {
            cpx tmp = {
                C[m1-1].cr * C[m2].cr + C[m1-1].ci * C[m2].ci,
                C[m1-1].cr * C[m2].ci - C[m1-1].ci * C[m2].cr
            };
            c_m1_m2 = (cpx){-C[m1].s * tmp.re, -C[m1].s * tmp.im};
        }
        c_m1_m1 = (cpx){
            C[m1-1].cr * C[m1].cr + C[m1-1].ci * C[m1].ci,
            C[m1-1].cr * C[m1].ci - C[m1-1].ci * C[m1].cr
        };
        cpx rhs = c_sub(c_sub(b_m1_m2, c_mul(c_m1_m1, r12)),
                        (cpx){c_m1_m2.re * r22, c_m1_m2.im * r22});
        double inv_s = 1.0 / C[m1-1].s;
        cpx r02 = {rhs.re * inv_s, rhs.im * inv_s};

        cpx x01 = c_mul(D[m1-1], r01);
        cpx x02 = c_mul(D[m1-1], r02);
        cpx qprev_b = {Q[m1-1].cr, -Q[m1-1].ci};
        double qprev_s = Q[m1-1].s;

        *a11 = c_add((cpx){qprev_s * x01.re, qprev_s * x01.im}, c_mul(qprev_b, t11));
        *a12 = c_add((cpx){qprev_s * x02.re, qprev_s * x02.im}, c_mul(qprev_b, t12));
    } else {
        *a11 = t11;
        *a12 = t12;
    }
}

/*
 * Fuse two complex rotators: G1 * G2 = H * diag(f, g) where H has real s >= 0.
 * Here f = phi, g = conj(phi), |phi| = 1.
 */
static inline void crot_fuse_right_diag(CRot g1, CRot g2, CRot *h_out, cpx *f_out, cpx *g_out) {
    /* Product P = G1 * G2:
     * p11 = c1*c2 - s1*s2
     * p21 = s1*c2 + conj(c1)*s2 */
    cpx p11 = {g1.cr * g2.cr - g1.ci * g2.ci - g1.s * g2.s,
               g1.cr * g2.ci + g1.ci * g2.cr};
    cpx p21 = {g1.s * g2.cr + g1.cr * g2.s,
               g1.s * g2.ci - g1.ci * g2.s};
    double s3 = c_abs(p21);
    if (s3 == 0.0) {
        /* P = diag(p11, conj(p11)) */
        double n1 = c_abs(p11);
        cpx phi = (n1 > 0.0) ? (cpx){p11.re / n1, p11.im / n1} : (cpx){1.0, 0.0};
        *h_out = (CRot){1.0, 0.0, 0.0};
        *f_out = phi;
        *g_out = c_conj(phi);
        return;
    }
    cpx phi = {p21.re / s3, p21.im / s3};
    cpx phib = c_conj(phi);
    /* P = [c3, -s3; s3, conj(c3)] * diag(phi, conj(phi))
     * Check (1,1): c3 * phi = p11 => c3 = p11 * conj(phi)
     * Check (2,1): s3 * phi = p21. Exact!
     * Check (1,2): -s3 * conj(phi) = -conj(p21) = p12. Exact! */
    cpx c3 = c_mul(p11, phib);
    CRot h = {c3.re, c3.im, s3};
    crot_renorm(&h);
    *h_out = h;
    *f_out = phi;
    *g_out = phib;
}

/* Construct rotator U with real s such that U^* * [v1; v2] = [alpha; 0], i.e. U * e1 proportional to [v1; v2] */
static inline CRot crot_from_vec(cpx v1, cpx v2) {
    double a2 = c_abs(v2);
    double n = hypot(c_abs(v1), a2);
    if (n == 0.0) return (CRot){1.0, 0.0, 0.0};
    if (a2 == 0.0) return (CRot){1.0, 0.0, 0.0};
    /* Multiply [v1; v2] by conj(v2)/|v2| so second entry becomes real positive a2 */
    cpx phase = {v2.re / a2, -v2.im / a2};
    cpx w1 = c_mul(v1, phase);
    CRot u = {w1.re / n, w1.im / n, a2 / n};
    crot_renorm(&u);
    return u;
}

int amvw_css_solve(int n, const cpx *coeffs, cpx *roots, int *total_iters_out) {
    if (n <= 0) return 0;
    if (n == 1) {
        roots[0] = c_div((cpx){-coeffs[0].re, -coeffs[0].im}, coeffs[1]);
        if (total_iters_out) *total_iters_out = 0;
        return 0;
    }
    if (n == 2) {
        cpx b = c_div(coeffs[1], coeffs[2]);
        cpx c = c_div(coeffs[0], coeffs[2]);
        eig_2x2_complex((cpx){0.0, 0.0}, (cpx){-c.re, -c.im},
                        (cpx){1.0, 0.0}, (cpx){-b.re, -b.im},
                        &roots[0], &roots[1]);
        if (total_iters_out) *total_iters_out = 0;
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

    /* Make monic: mc[k] = coeffs[k] / coeffs[n] */
    for (int k = 0; k < n; k++) {
        mc[k] = c_div(coeffs[k], coeffs[n]);
    }

    /* Initialize Q_0..Q_{n-2} = [0, -1; 1, 0] */
    for (int i = 0; i < n - 1; i++) {
        Q[i] = (CRot){0.0, 0.0, 1.0};
    }
    Q[n - 1] = (CRot){1.0, 0.0, 0.0};

    /* Initialize D */
    for (int i = 0; i <= n; i++) D[i] = (cpx){1.0, 0.0};
    double c0_abs = c_abs(mc[0]);
    cpx phi0 = (c0_abs > 0.0) ? (cpx){mc[0].re / c0_abs, mc[0].im / c0_abs} : (cpx){1.0, 0.0};
    double sgn = ((n - 1) & 1) ? -1.0 : 1.0;
    D[n - 1] = (cpx){sgn * phi0.re, sgn * phi0.im};

    /* Roll up x = -[mc[1], mc[2], ..., mc[n-1], |mc[0]|, 1]^T */
    /* Build C[n-1] down to C[0] */
    double tail = -1.0; /* x[n] = -1, keep tail real! */
    for (int i = n - 1; i >= 0; i--) {
        cpx xi;
        if (i == n - 1) {
            xi = (cpx){-c0_abs, 0.0};
        } else {
            xi = (cpx){-mc[i + 1].re, -mc[i + 1].im};
        }
        double r = hypot(c_abs(xi), fabs(tail));
        /* C_i * [xi; tail] = [new_tail; 0] with s_i real:
         * c_i = conj(xi)/r, s_i = -tail/r =>
         * row1 = (|xi|^2 + tail^2)/r = r (real > 0)
         * row2 = (-tail*xi + xi*tail)/r = 0.
         * Note: if we want s_i > 0 when tail < 0, s_i = -tail/r > 0!
         * Next step tail = r > 0, so to keep s_i > 0 we flip sign:
         * c_i = -conj(xi)/r, s_i = tail/r > 0 => row1 = -r < 0!
         * Let's always make s_i > 0! */
        if (tail < 0.0) {
            C[i].cr =  xi.re / r;
            C[i].ci = -xi.im / r;
            C[i].s  = -tail / r; /* > 0 */
            tail = r;
        } else {
            C[i].cr = -xi.re / r;
            C[i].ci =  xi.im / r;
            C[i].s  =  tail / r; /* > 0 */
            tail = -r;
        }
        crot_renorm(&C[i]);
    }

    /* B_i = C_i for i = 0..n-2; B_{n-1} = C_{n-1} * [0, -1; 1, 0] */
    for (int i = 0; i < n - 1; i++) {
        B[i] = C[i];
    }
    /* C[n-1] is purely real (ci = 0)! */
    B[n - 1].cr = -C[n - 1].s;
    B[n - 1].ci = 0.0;
    B[n - 1].s  =  C[n - 1].cr;
    crot_renorm(&B[n - 1]);

    const double eps = 2.220446049250313e-16;
    int k2 = n - 1; /* active bottom index */
    int total_iters = 0;
    int block_iters = 0;
    const int max_block_iters = 100;
    /* Track early-stage coincidence B_i == C_i for i < coincide_lim */
    int coincide_lim = n - 1;
    /* Deterministic pseudo-random state for exceptional shifts */
    unsigned int rng = 0x12345678u;

    while (k2 >= 0) {
        if (k2 == 0) {
            double r00 = get_r_diag_c(B, C, 0);
            roots[0] = (cpx){D[0].re * r00, D[0].im * r00};
            break;
        }

        /* Scan from bottom k2-1 up to 0 for deflation */
        int k1 = k2;
        while (k1 > 0) {
            if (fabs(Q[k1 - 1].s) <= eps) {
                /* Deflate Q[k1-1]: set Q[k1-1] = I, absorb unimodular diag into D */
                double nr = hypot(Q[k1 - 1].cr, Q[k1 - 1].ci);
                cpx f = (nr > 0.0) ? (cpx){Q[k1 - 1].cr / nr, Q[k1 - 1].ci / nr} : (cpx){1.0, 0.0};
                cpx g = c_conj(f);
                /* Q[k1-1] = diag(f, g); push f to D[k1-1] directly?
                 * Wait: Q[k1-1] sits BEFORE Q[k1..k2-1]!
                 * f (row k1-1) commutes with Q[k1..k2-1] -> D[k1-1] *= f!
                 * g (row k1) must pass through Q[k1..k2-1] -> Q[j].c *= g for j=k1..k2-1, then D[k2] *= g!
 */
                D[k1 - 1] = c_mul(D[k1 - 1], f);
                for (int j = k1; j < k2; j++) {
                    cpx qc = c_mul((cpx){Q[j].cr, Q[j].ci}, g);
                    Q[j].cr = qc.re;
                    Q[j].ci = qc.im;
                }
                D[k2] = c_mul(D[k2], g);
                Q[k1 - 1] = (CRot){1.0, 0.0, 0.0};
                break;
            }
            k1--;
        }

        int sz = k2 - k1 + 1;
        if (sz == 1) {
            double rkk = get_r_diag_c(B, C, k2);
            roots[k2] = (cpx){D[k2].re * rkk, D[k2].im * rkk};
            k2--;
            block_iters = 0;
            continue;
        }
        if (sz == 2) {
            cpx a11, a12, a21, a22;
            get_block_2x2_c(Q, D, C, B, k1, k1, &a11, &a12, &a21, &a22);
            eig_2x2_complex(a11, a12, a21, a22, &roots[k1], &roots[k2]);
            k2 -= 2;
            block_iters = 0;
            continue;
        }

        if (block_iters >= max_block_iters) {
            free(Q); free(C); free(B); free(D); free(mc);
            return -2;
        }
        block_iters++;
        total_iters++;

        /* Compute shift mu */
        cpx mu;
        if (block_iters % 15 == 0) {
            /* Exceptional shift on unit circle (random angle) */
            rng = rng * 1664525u + 1013904223u;
            double ang = (double)(rng >> 8) * (6.2831853071795864769 / 16777216.0);
            mu = (cpx){cos(ang), sin(ang)};
        } else {
            cpx a11, a12, a21, a22;
            get_block_2x2_c(Q, D, C, B, k1, k2 - 1, &a11, &a12, &a21, &a22);
            mu = wilkinson_shift_2x2(a11, a12, a21, a22);
        }

        /* Compute first column of (A - mu*I) on active block [k1..k2] */
        double rk1 = get_r_diag_c(B, C, k1);
        cpx xk1 = {D[k1].re * rk1, D[k1].im * rk1};
        cpx v1 = c_sub(c_mul((cpx){Q[k1].cr, Q[k1].ci}, xk1), mu);
        cpx v2 = {Q[k1].s * xk1.re, Q[k1].s * xk1.im};

        CRot U = crot_from_vec(v1, v2);

        /* Fuse U^* with Q[k1] on the left: U^* * Q[k1] = Q_hat[k1] * diag(f, g) */
        CRot Ustar = {U.cr, -U.ci, -U.s};
        cpx f, carry;
        crot_fuse_right_diag(Ustar, Q[k1], &Q[k1], &f, &carry);
        D[k1] = c_mul(D[k1], f);

        /* Chase U from i = k1 to k2 - 1 */
        for (int i = k1; i < k2; i++) {
            CRot W, V;
            /* Check early-stage coincidence: if i + 1 < coincide_lim and B[i]==C[i], B[i+1]==C[i+1],
             * passing U through B[i]B[i+1] and W through C[i+1]^* C[i]^* leaves C_hat == B_hat and V == U!
             * Verify: C^* B U = I * U = U * I => V = U and C_hat = B_hat!
             * Wait: ONLY if B[i]==C[i] and B[i+1]==C[i+1] BEFORE step i!
             * Let's verify: (C_{i+1}^* C_i^*)(B_i B_{i+1}) U = I * U = U * I, so
             * B_i B_{i+1} U = W B'_i B'_{i+1} and C_{i+1}^* C_i^* W = U (B'_{i+1})^* (B'_i)^*!
             * Indeed, 1 turnover instead of 2 when i + 1 < coincide_lim! */
            if (i + 1 < coincide_lim) {
                /* Wait: B_i B_{i+1} U = W B'_i B'_{i+1}; then C'_i = B'_i, C'_{i+1} = B'_{i+1}, V = U! */
                crot_turnover_baseline(B[i], B[i + 1], U, &W, &B[i], &B[i + 1], 1);
                C[i] = B[i];
                C[i + 1] = B[i + 1];
                V = U;
            } else {
                /* 1. Pass U through B[i], B[i+1] -> W at (i+1, i+2) */
                crot_turnover_baseline(B[i], B[i + 1], U, &W, &B[i], &B[i + 1], 1);

                /* 2. Pass W through C[i+1]^*, C[i]^* -> V at (i, i+1)
                 * Using exact identity: turnover(C[i+1], C[i], W^*) -> (V^*, C_hat[i+1], C_hat[i]) */
                CRot Wstar = {W.cr, -W.ci, -W.s};
                CRot Vstar;
                crot_turnover_baseline(C[i + 1], C[i], Wstar, &Vstar, &C[i + 1], &C[i], 1);
                V = (CRot){Vstar.cr, -Vstar.ci, -Vstar.s};
            }

            /* 3. Pass V through D[i], D[i+1] */
            cpx di = D[i], dip1 = D[i + 1];
            /* c_new = c_v * di * conj(dip1), swap D[i] <-> D[i+1] */
            cpx ratio = c_mul(di, c_conj(dip1));
            cpx vc = c_mul((cpx){V.cr, V.ci}, ratio);
            V.cr = vc.re; V.ci = vc.im;
            D[i] = dip1;
            D[i + 1] = di;

            if (i < k2 - 1) {
                /* Pass carry phase across Q[i+1] */
                cpx qc = c_mul((cpx){Q[i + 1].cr, Q[i + 1].ci}, carry);
                Q[i + 1].cr = qc.re;
                Q[i + 1].ci = qc.im;

                /* 4. Pass V through Q[i], Q[i+1] -> new U at (i+1, i+2) */
                crot_turnover_baseline(Q[i], Q[i + 1], V, &U, &Q[i], &Q[i + 1], 0);
            } else {
                /* Absorb carry into D[k2] BEFORE final fusion!
                 * Wait: carry sits to the RIGHT of Q[k2-1], i.e., between Q[k2-1] and V?
                 * NO! Check!
                 * Before step i=k2-1: carry was passed across Q[k2-1] at step i=k2-2!
                 * So carry sits at row k2, to the RIGHT of Q[k2-1] AND to the LEFT of D[k2]!
                 * Wait: V was just passed through D[k2-1], D[k2], so V is to the LEFT of D_new,
                 * i.e. right next to carry!
                 * Wait: BEFORE passing V through D, carry was ALREADY between Q[k2-1] and D[k2] ->
                 * that means carry ALREADY belonged in D[k2] BEFORE step k2-1!
                 * Let's verify: at step i = k2-2, we passed carry across Q[k2-1], so carry moved to
                 * the right of Q[k2-1] (row k2), which IS D[k2]!
                 * So we should absorb carry into D[k2] IMMEDIATELY at the end of step i = k2-2,
                 * BEFORE step i = k2-1 passes V through D[k2-1..k2]!
                 * Let's check when k2 - k1 == 1 (sz == 2): we already handled sz == 2 analytically!
                 * So always k2 - 1 > k1, meaning step i = k2 - 2 ALWAYS executes!
 */
                cpx f2, g2;
                crot_fuse_right_diag(Q[k2 - 1], V, &Q[k2 - 1], &f2, &g2);
                D[k2 - 1] = c_mul(f2, D[k2 - 1]);
                D[k2]     = c_mul(g2, D[k2]);
            }

            if (i == k2 - 2) {
                /* Carry just crossed Q[k2-1] and is now at position k2, right in front of D[k2]! */
                D[k2] = c_mul(carry, D[k2]);
            }
        }
        if (coincide_lim > 0) coincide_lim--;
    }

    if (total_iters_out) *total_iters_out = total_iters;
    free(Q); free(C); free(B); free(D); free(mc);
    return 0;
}

/* =========================================================================
 * baseline AMVW-RDS (Real Double Shift)
 * ========================================================================= */

static inline double get_r_diag_r(const RRot *B, const RRot *C, int i) {
    return B[i].s / C[i].s;
}

static inline double get_r_super_r(const RRot *B, const RRot *C, int i, double rii) {
    double bii = B[i-1].c * B[i].c;
    double cii = C[i-1].c * C[i].c;
    return (bii - cii * rii) / C[i-1].s;
}

static inline void get_block_2x2_r(
    const RRot *Q, const double *Dr, const RRot *C, const RRot *B,
    int k1, int m1,
    double *a11, double *a12, double *a21, double *a22
) {
    int m2 = m1 + 1;
    double r11 = get_r_diag_r(B, C, m1);
    double r22 = get_r_diag_r(B, C, m2);
    double r12 = get_r_super_r(B, C, m2, r22);

    double x11 = Dr[m1] * r11;
    double x12 = Dr[m1] * r12;
    double x22 = Dr[m2] * r22;

    double qc = Q[m1].c, qs = Q[m1].s;
    double t11 = qc * x11;
    *a21 = qs * x11;
    double t12 = qc * x12 - qs * x22;
    *a22 = qs * x12 + qc * x22;

    if (m1 > k1) {
        double r01 = get_r_super_r(B, C, m1, r11);
        double b_m1_m2 = -B[m1-1].c * B[m1].s * B[m2].c;
        double c_m1_m2 = -C[m1-1].c * C[m1].s * C[m2].c;
        double c_m1_m1 =  C[m1-1].c * C[m1].c;
        double r02 = (b_m1_m2 - c_m1_m1 * r12 - c_m1_m2 * r22) / C[m1-1].s;

        double x01 = Dr[m1-1] * r01;
        double x02 = Dr[m1-1] * r02;
        double qpc = Q[m1-1].c, qps = Q[m1-1].s;
        *a11 = qps * x01 + qpc * t11;
        *a12 = qps * x02 + qpc * t12;
    } else {
        *a11 = t11;
        *a12 = t12;
    }
}

/* Extract top 3x2 submatrix [[a00, a01], [a10, a11], [0, a21]] of active block [k1..k2] */
static inline void get_top_3x2_r(
    const RRot *Q, const double *Dr, const RRot *C, const RRot *B,
    int k1,
    double *a00, double *a01, double *a10, double *a11, double *a21
) {
    double r00 = get_r_diag_r(B, C, k1);
    double r11 = get_r_diag_r(B, C, k1 + 1);
    double r01 = get_r_super_r(B, C, k1 + 1, r11);

    double x00 = Dr[k1]     * r00;
    double x01 = Dr[k1]     * r01;
    double x11 = Dr[k1 + 1] * r11;

    /* Apply Q[k1+1] to (x11, 0) at rows (k1+1, k1+2), col k1+1 */
    double t11 = Q[k1 + 1].c * x11;
    *a21       = Q[k1 + 1].s * x11;

    /* Apply Q[k1] to col k1: (x00, 0) and col k1+1: (x01, t11) */
    *a00 = Q[k1].c * x00;
    *a10 = Q[k1].s * x00;
    *a01 = Q[k1].c * x01 - Q[k1].s * t11;
    *a11 = Q[k1].s * x01 + Q[k1].c * t11;
}

static inline void eig_2x2_real(double a, double b, double c, double d, cpx *e1, cpx *e2) {
    double tr = a + d;
    double half_diff = 0.5 * (a - d);
    double disc = half_diff * half_diff + b * c;
    if (disc >= 0.0) {
        double s = sqrt(disc);
        double half_tr = 0.5 * tr;
        double r1 = (half_tr >= 0.0) ? (half_tr + s) : (half_tr - s);
        double r2;
        if (r1 != 0.0) {
            r2 = (a * d - b * c) / r1;
        } else {
            r2 = (half_tr >= 0.0) ? (half_tr - s) : (half_tr + s);
        }
        *e1 = (cpx){r1, 0.0};
        *e2 = (cpx){r2, 0.0};
    } else {
        double im = sqrt(-disc);
        *e1 = (cpx){0.5 * tr,  im};
        *e2 = (cpx){0.5 * tr, -im};
    }
}

static inline RRot rrot_fuse(RRot g1, RRot g2) {
    RRot h = {g1.c * g2.c - g1.s * g2.s, g1.s * g2.c + g1.c * g2.s};
    rrot_renorm(&h);
    return h;
}

static inline RRot rrot_from_vec(double v1, double v2) {
    double n = hypot(v1, v2);
    if (n == 0.0) return (RRot){1.0, 0.0};
    RRot u = {v1 / n, v2 / n};
    rrot_renorm(&u);
    return u;
}

static inline void rrot_pass_R_and_D(
    int idx, RRot *B, RRot *C, double *Dr, int *coincide_lim,
    RRot U, RRot *V_out
) {
    RRot W, V;
    if (idx + 1 < *coincide_lim) {
        rrot_turnover_baseline(B[idx], B[idx + 1], U, &W, &B[idx], &B[idx + 1], 1);
        C[idx]     = B[idx];
        C[idx + 1] = B[idx + 1];
        V = U;
    } else {
        rrot_turnover_baseline(B[idx], B[idx + 1], U, &W, &B[idx], &B[idx + 1], 1);
        RRot Wstar = {W.c, -W.s};
        RRot Vstar;
        rrot_turnover_baseline(C[idx + 1], C[idx], Wstar, &Vstar, &C[idx + 1], &C[idx], 1);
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

int amvw_rds_solve(int n, const double *coeffs, cpx *roots, int *total_iters_out) {
    if (n <= 0) return 0;
    if (n == 1) {
        roots[0] = (cpx){-coeffs[0] / coeffs[1], 0.0};
        if (total_iters_out) *total_iters_out = 0;
        return 0;
    }
    if (n == 2) {
        double b = coeffs[1] / coeffs[2];
        double c = coeffs[0] / coeffs[2];
        eig_2x2_real(0.0, -c, 1.0, -b, &roots[0], &roots[1]);
        if (total_iters_out) *total_iters_out = 0;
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

    double sgn = ((n - 1) & 1) ? -1.0 : 1.0;
    Dr[n - 1] = sgn;

    /* R = Z_n + x e_{n-1}^T with Z_n[n-1:n, n-1:n] = [0, -1; 1, 0], x[n] = -1, x[n-1] = -mc[0] */
    double tail = -1.0;
    for (int i = n - 1; i >= 0; i--) {
        double xi = (i == n - 1) ? (-mc[0]) : (-mc[i + 1]);
        double r = hypot(xi, tail);
        if (tail < 0.0) {
            C[i].c =  xi / r;
            C[i].s = -tail / r;
            tail = r;
        } else {
            C[i].c = -xi / r;
            C[i].s =  tail / r;
            tail = -r;
        }
        rrot_renorm(&C[i]);
    }
    for (int i = 0; i < n - 1; i++) B[i] = C[i];
    /* B[n-1] = C[n-1] * [0, -1; 1, 0] */
    B[n - 1].c = -C[n - 1].s;
    B[n - 1].s =  C[n - 1].c;
    rrot_renorm(&B[n - 1]);

    const double eps = 2.220446049250313e-16;
    int k2 = n - 1;
    int total_iters = 0;
    int block_iters = 0;
    const int max_block_iters = 100;
    int coincide_lim = n - 1;
    unsigned int rng = 0x87654321u;

    while (k2 >= 0) {
        if (k2 == 0) {
            roots[0] = (cpx){Dr[0] * get_r_diag_r(B, C, 0), 0.0};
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
            roots[k2] = (cpx){Dr[k2] * get_r_diag_r(B, C, k2), 0.0};
            k2--;
            block_iters = 0;
            continue;
        }
        if (sz == 2) {
            double a11, a12, a21, a22;
            get_block_2x2_r(Q, Dr, C, B, k1, k1, &a11, &a12, &a21, &a22);
            eig_2x2_real(a11, a12, a21, a22, &roots[k1], &roots[k2]);
            k2 -= 2;
            block_iters = 0;
            continue;
        }

        if (block_iters >= max_block_iters) {
            free(Q); free(C); free(B); free(Dr); free(mc);
            return -2;
        }
        block_iters++;
        total_iters++;

        /* Compute double shift sum s and product p */
        double s_sh, p_sh;
        if (block_iters % 15 == 0) {
            rng = rng * 1664525u + 1013904223u;
            double ang = (double)(rng >> 8) * (6.2831853071795864769 / 16777216.0);
            s_sh = 2.0 * cos(ang);
            p_sh = 1.0;
        } else {
            double a11, a12, a21, a22;
            get_block_2x2_r(Q, Dr, C, B, k1, k2 - 1, &a11, &a12, &a21, &a22);
            s_sh = a11 + a22;
            p_sh = a11 * a22 - a12 * a21;
        }

        /* Compute first column of (A^2 - s*A + p*I) */
        double a00, a01, a10, a11, a21;
        get_top_3x2_r(Q, Dr, C, B, k1, &a00, &a01, &a10, &a11, &a21);

        /* Scale safely to avoid overflow when computing v */
        double scale = fabs(a00) + fabs(a01) + fabs(a10) + fabs(a11) + fabs(a21);
        double v0, v1, v2;
        if (scale == 0.0) {
            v0 = 1.0; v1 = 0.0; v2 = 0.0;
        } else {
            v0 = (a00 - s_sh) * a00 + a01 * a10 + p_sh;
            v1 = a10 * (a00 + a11 - s_sh);
            v2 = a21 * a10;
            double vmax = fabs(v0) + fabs(v1) + fabs(v2);
            if (vmax == 0.0 || !isfinite(vmax)) {
                /* Fallback scaled shift calculation */
                double inv = 1.0 / scale;
                double s1 = s_sh * inv, p1 = p_sh * inv * inv;
                v0 = (a00 * inv - s1) * (a00 * inv) + (a01 * inv) * (a10 * inv) + p1;
                v1 = (a10 * inv) * ((a00 + a11) * inv - s1);
                v2 = (a21 * inv) * (a10 * inv);
            }
        }

        /* Build Utilde (at k1+1) and U (at k1) so U^* Utilde^* v = gamma^{-1} e1 */
        RRot Utilde = rrot_from_vec(v1, v2);
        double w1 = hypot(v1, v2);
        RRot U = rrot_from_vec(v0, w1);

        /* Left side: turnover of U^* * Utilde^* * Q[k1] = Xbreve * Q_hat[k1] * Qcheck */
        RRot Ustar = {U.c, -U.s};
        RRot Utildestar = {Utilde.c, -Utilde.s};
        RRot Xbreve, Qcheck;
        rrot_turnover_baseline(Ustar, Utildestar, Q[k1], &Xbreve, &Q[k1], &Qcheck, 0);
        Q[k1 + 1] = rrot_fuse(Qcheck, Q[k1 + 1]);

        /* Chase for i = k1 .. k2 - 3 */
        for (int i = k1; i <= k2 - 3; i++) {
            RRot Vtilde, Xtilde, V, X;
            /* Push Utilde (at i+1) through R, D, Q */
            rrot_pass_R_and_D(i + 1, B, C, Dr, &coincide_lim, Utilde, &Vtilde);
            rrot_turnover_baseline(Q[i + 1], Q[i + 2], Vtilde, &Xtilde, &Q[i + 1], &Q[i + 2], 0);

            /* Push U (at i) through R, D, Q */
            rrot_pass_R_and_D(i, B, C, Dr, &coincide_lim, U, &V);
            rrot_turnover_baseline(Q[i], Q[i + 1], V, &X, &Q[i], &Q[i + 1], 0);

            /* Turnover Xbreve * Xtilde * X = Utilde_new * U_new * Xbreve_new */
            RRot Utilde_new, U_new, Xbreve_new;
            rrot_turnover_baseline(Xbreve, Xtilde, X, &Utilde_new, &U_new, &Xbreve_new, 0);
            Utilde = Utilde_new;
            U = U_new;
            Xbreve = Xbreve_new;
        }

        /* Absorb at bottom (i = k2 - 2):
         * Xbreve at (k2-1, k2); Utilde at (k2-1, k2); U at (k2-2, k2-1) */
        RRot Vtilde;
        rrot_pass_R_and_D(k2 - 1, B, C, Dr, &coincide_lim, Utilde, &Vtilde);
        Q[k2 - 1] = rrot_fuse(Q[k2 - 1], Vtilde);

        RRot V, X;
        rrot_pass_R_and_D(k2 - 2, B, C, Dr, &coincide_lim, U, &V);
        rrot_turnover_baseline(Q[k2 - 2], Q[k2 - 1], V, &X, &Q[k2 - 2], &Q[k2 - 1], 0);

        RRot Ulast = rrot_fuse(Xbreve, X);
        RRot Vlast;
        rrot_pass_R_and_D(k2 - 1, B, C, Dr, &coincide_lim, Ulast, &Vlast);
        Q[k2 - 1] = rrot_fuse(Q[k2 - 1], Vlast);
    }

    if (total_iters_out) *total_iters_out = total_iters;
    free(Q); free(C); free(B); free(Dr); free(mc);
    return 0;
}
