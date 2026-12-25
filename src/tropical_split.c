#include "tropical_split.h"
#include "polyroots.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <float.h>

static inline cpx tc_add(cpx a, cpx b) { return (cpx){a.re + b.re, a.im + b.im}; }
static inline cpx tc_sub(cpx a, cpx b) { return (cpx){a.re - b.re, a.im - b.im}; }
static inline cpx tc_mul(cpx a, cpx b) {
    return (cpx){a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re};
}
static inline double tc_abs(cpx a) { return hypot(a.re, a.im); }
static inline double tc_abs2(cpx a) { return a.re * a.re + a.im * a.im; }
static inline cpx tc_div(cpx a, cpx b) {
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
static inline cpx tc_sqrt(cpx z) {
    double r = tc_abs(z);
    if (r == 0.0) return (cpx){0.0, 0.0};
    double re = sqrt(0.5 * (r + fabs(z.re)));
    double im = 0.5 * fabs(z.im) / re;
    return (z.re >= 0.0)
        ? (cpx){re, (z.im >= 0.0) ? im : -im}
        : (cpx){im, (z.im >= 0.0) ? re : -re};
}

/* Safe scaling x * exp(log_scale) avoiding intermediate overflow/underflow */
static inline double scale_exp_real(double x, double log_s) {
    if (x == 0.0 || log_s == 0.0) return x;
    if (!(log_s >= -1600.0)) return isnan(log_s) ? NAN : copysign(0.0, x);
    if (log_s > 1600.0) return copysign(INFINITY, x);
    const double LN2 = 0.69314718055994530941723212145818;
    int m = (int)floor(log_s / LN2 + 0.5);
    double rem = log_s - m * LN2;
    /* Multiply a normalized mantissa so x * exp(rem) cannot overflow
     * before a large negative shift, or underflow before a positive one. */
    int e;
    double frac = frexp(x, &e);
    return ldexp(frac * exp(rem), e + m);
}

static inline cpx scale_exp_cpx(cpx x, double log_s) {
    return (cpx){scale_exp_real(x.re, log_s), scale_exp_real(x.im, log_s)};
}

/*
 * Compute upper concave hull of (k, y[k]) for k = 0..n (y[0] > -1e200, y[n] > -1e200).
 * Outputs vertex indices hull[0..m] (with hull[0]=0, hull[m]=n), returns m (#edges).
 * Also fills envelope env[0..n] = linear interpolation of hull.
 */
static int compute_newton_polygon(int n, const double *y, int *hull, double *env) {
    int h = 0;
    for (int k = 0; k <= n; k++) {
        if (y[k] <= -1e200) continue;
        while (h >= 2) {
            int i1 = hull[h - 2];
            int i2 = hull[h - 1];
            /* Pop i2 if slope(i1->i2) <= slope(i2->k) (non-concave) */
            double lhs = (y[i2] - y[i1]) * (double)(k - i2);
            double rhs = (y[k]  - y[i2]) * (double)(i2 - i1);
            if (lhs <= rhs + 1e-12 * (fabs(lhs) + fabs(rhs))) {
                h--;
            } else {
                break;
            }
        }
        hull[h++] = k;
    }
    int m = h - 1;
    for (int j = 0; j < m; j++) {
        int a = hull[j], b = hull[j + 1];
        double slope = (y[b] - y[a]) / (double)(b - a);
        for (int k = a; k <= b; k++) {
            env[k] = y[a] + slope * (double)(k - a);
        }
    }
    return m;
}

/*
 * Continuous optimal log-scaling s* minimizing the convex function:
 *   Phi(s) = max_{0<=k<=n} (g[k] + k*s) - min(g[0], g[n] + n*s)
 * Returns s* in [-707, 707] and optionally writes Phi(s*) to *phi_out.
 * For any single-edge block, s* = (g[0] - g[n])/n gives Phi(s*) = 0 identically!
 */
static double eval_phi(int n, const double *g, double s) {
    double mx = -1e300;
    for (int k = 0; k <= n; k++) {
        double v = g[k] + s * (double)k;
        if (v > mx) mx = v;
    }
    double e0 = g[0];
    double en = g[n] + s * (double)n;
    return mx - ((e0 < en) ? e0 : en);
}

static double find_optimal_log_scale(int n, const double *g, double *phi_out) {
    const double LN2 = 0.69314718055994530941723212145818;
    /* Each k contributes the maximum of two affine functions of s,
     * of slopes k and k-n. All these V's have the SAME minimizer,
     * the point where the endpoint heights agree. */
    double s_best = fmax(-707.0, fmin(707.0, (g[0] - g[n]) / (double)n));
    double phi_best = eval_phi(n, g, s_best);
    double p0 = eval_phi(n, g, 0.0);
    if (p0 <= phi_best + 1e-12) { phi_best = p0; s_best = 0.0; }

    /* For small degrees (n <= 8), snap to exact power-of-two if it adds <= 1.5 log-units */
    if (n <= 8) {
        int m_int = (int)floor(s_best / LN2 + 0.5);
        if (m_int < -1020) m_int = -1020;
        if (m_int >  1020) m_int =  1020;
        double s_int = (double)m_int * LN2;
        double pi = eval_phi(n, g, s_int);
        if (pi <= phi_best + 1.5 && pi <= 4.0) {
            s_best = s_int;
            phi_best = pi;
        }
    }
    if (phi_out) *phi_out = phi_best;
    return s_best;
}

/* =========================================================================
 * Dense linear solvers (for small Newton-Sylvester systems)
 * ========================================================================= */
static int solve_linear_real(int m, double *A, double *b) {
    for (int k = 0; k < m; k++) {
        int piv = k;
        double mx = fabs(A[k * m + k]);
        for (int i = k + 1; i < m; i++) {
            double v = fabs(A[i * m + k]);
            if (v > mx) { mx = v; piv = i; }
        }
        if (mx < 1e-14) return -1;
        if (piv != k) {
            for (int j = k; j < m; j++) {
                double tmp = A[k * m + j]; A[k * m + j] = A[piv * m + j]; A[piv * m + j] = tmp;
            }
            double tmp = b[k]; b[k] = b[piv]; b[piv] = tmp;
        }
        double inv_akk = 1.0 / A[k * m + k];
        for (int i = k + 1; i < m; i++) {
            double f = A[i * m + k] * inv_akk;
            if (f == 0.0) continue;
            for (int j = k + 1; j < m; j++) A[i * m + j] -= f * A[k * m + j];
            b[i] -= f * b[k];
        }
    }
    for (int i = m - 1; i >= 0; i--) {
        double s = b[i];
        for (int j = i + 1; j < m; j++) s -= A[i * m + j] * b[j];
        b[i] = s / A[i * m + i];
    }
    return 0;
}

static int solve_linear_cpx(int m, cpx *A, cpx *b) {
    for (int k = 0; k < m; k++) {
        int piv = k;
        double mx = tc_abs(A[k * m + k]);
        for (int i = k + 1; i < m; i++) {
            double v = tc_abs(A[i * m + k]);
            if (v > mx) { mx = v; piv = i; }
        }
        if (mx < 1e-14) return -1;
        if (piv != k) {
            for (int j = k; j < m; j++) {
                cpx tmp = A[k * m + j]; A[k * m + j] = A[piv * m + j]; A[piv * m + j] = tmp;
            }
            cpx tmp = b[k]; b[k] = b[piv]; b[piv] = tmp;
        }
        cpx akk = A[k * m + k];
        for (int i = k + 1; i < m; i++) {
            cpx f = tc_div(A[i * m + k], akk);
            if (f.re == 0.0 && f.im == 0.0) continue;
            for (int j = k + 1; j < m; j++) A[i * m + j] = tc_sub(A[i * m + j], tc_mul(f, A[k * m + j]));
            b[i] = tc_sub(b[i], tc_mul(f, b[k]));
        }
    }
    for (int i = m - 1; i >= 0; i--) {
        cpx s = b[i];
        for (int j = i + 1; j < m; j++) s = tc_sub(s, tc_mul(A[i * m + j], b[j]));
        b[i] = tc_div(s, A[i * m + i]);
    }
    return 0;
}

/*
 * Exact concave coupling bandwidth at interior vertex d:
 *   bw = max { delta <= min(d, n-d) : g[d-delta] + g[d+delta] - 2*g[d] > CUTOFF }
 * Automatically captures BOTH linear gap decay (gamma^delta) AND bilinear parabolic
 * decay (exp(-alpha * delta^2)) on tightly-graded geometric chains!
 */
static int compute_concave_bw(int n, int d, const double *g, double cutoff) {
    int max_del = (d < n - d) ? d : (n - d);
    int bw = 0;
    for (int del = 1; del <= max_del; del++) {
        double lg = g[d - del] + g[d + del] - 2.0 * g[d];
        if (lg > cutoff) bw = del;
        else break;
    }
    return bw;
}

/* Only eight sharp gaps and four central narrow interfaces can be
 * tried. Maintaining this short list avoids sorting the entire hull.
 * A tie within 15 percent prefers the more central split. */
static int split_candidates(int n, const int *hull, int edges, const double *y,
                            const double *env, double phi, int *degree, double *gap) {
    double sharp = (n <= 64 && phi > 4.0) ? 0.55 : 0.12;
    int count = 0;
    /* On gently graded blocks the second list can spend more
     * time solving a succession of 64-column interfaces than EA spends
     * solving the entire leaf. Keep it for steep tails. */
    int try_soft = phi > 8.0 && (n < 72 ||
        (env[1] - env[0]) - (env[n] - env[n-1]) > 25.0);
    for (int pass = 0; pass <= try_soft; pass++) {
        int start = count;
        int limit = start + (pass ? 4 : 8);
        for (int j = 1; j < edges; j++) {
            int a = hull[j - 1], d = hull[j], c = hull[j + 1];
            double sl = (y[d] - y[a]) / (double)(d - a);
            double sr = (y[c] - y[d]) / (double)(c - d);
            double gamma = exp(sr - sl);
            if (gamma > (pass ? 0.96 : sharp)) continue;
            if (pass) {
                int used = 0;
                for (int t = 0; t < start; t++) used |= degree[t] == d;
                /* The centered second difference decreases with width. */
                if (used || (d >= 65 && n - d >= 65 &&
                    env[d - 65] + env[d + 65] - 2.0 * env[d] > -44.0)) continue;
            }
            int dist = abs(d - (n - d));
            int pos = count;
            while (pos > start) {
                double old = gap[pos - 1];
                int prev = degree[pos - 1];
                int closer = abs(prev - (n - prev)) > dist;
                if (pass ? !closer :
                    !(old > gamma * 1.15 || (old >= gamma / 1.15 && closer))) break;
                if (pos < limit) {
                    degree[pos] = prev;
                    gap[pos] = old;
                }
                pos--;
            }
            if (pos < limit) {
                degree[pos] = d;
                gap[pos] = gamma;
                if (count < limit) count++;
            }
        }
    }
    return count;
}

/* The Schur columns and all Newton iterations use the same band.
 * Row k is indexed by delta = min(d-s,t) for s+t=k. */
static double *coupling_band(int n, int d, int b, const double *g) {
    double *band = malloc((size_t)(n + 1) * (b + 1) * sizeof(*band));
    if (!band) return NULL;
    for (int k = 0; k <= n; k++) {
        int right = (k < d) ? k : d;
        int left = right - b;
        if (left < k - (n - d)) left = k - (n - d);
        if (left < 0) left = 0;
        for (int s = right; s >= left; s--) {
            double lg = g[s] + g[d + (k - s)] - g[d] - g[k];
            band[(size_t)k * (b + 1) + (right - s)] = lg > -44.0 ? exp(lg) : 0.0;
        }
    }
    return band;
}

/* =========================================================================
 * O(b^2 n + b^3) Sparse Triangular-Schur Newton-Sylvester Solver (Real)
 * Exploit exact block structure J = [L, B; C, U] where L is lower triangular,
 * U is upper triangular, and C only touches the last b entries of du!
 * ========================================================================= */
static int schur_newton_real(
    int n, int d, int b, const double *at, const double *g,
    double *u, double *v
) {
    int m = n - d;
    const double eps = 2.220446049250313e-16;
    if (b > d) b = d;
    if (b > m) b = m;

    double *ru   = (double *)malloc((size_t)d * sizeof(double));
    double *rv   = (double *)malloc((size_t)(m + 1) * sizeof(double));
    double *v0   = (double *)malloc((size_t)(m + 1) * sizeof(double));
    double *u0   = (double *)malloc((size_t)d * sizeof(double));
    double *tmpu = (double *)malloc((size_t)d * sizeof(double));
    double *tmpv = (double *)malloc((size_t)(m + 1) * sizeof(double));
    double *Vcol = (b > 0) ? (double *)malloc((size_t)b * (size_t)(m + 1) * sizeof(double)) : NULL;
    double *Wcol = (b > 0) ? (double *)malloc((size_t)b * (size_t)d * sizeof(double)) : NULL;
    double *Mmat = (b > 0) ? (double *)malloc((size_t)b * (size_t)b * sizeof(double)) : NULL;
    double *xvec = (b > 0) ? (double *)malloc((size_t)b * sizeof(double)) : NULL;
    double *band = coupling_band(n, d, b, g);
    if (!band || !ru || !rv || !v0 || !u0 || !tmpu || !tmpv || (b > 0 && (!Vcol || !Wcol || !Mmat || !xvec))) {
        free(ru); free(rv); free(v0); free(u0); free(tmpu); free(tmpv);
        free(band); free(Vcol); free(Wcol); free(Mmat); free(xvec);
        return -3;
    }

    int converged = 0;
    for (int iter = 0; iter < 18; iter++) {
        /* 1. Compute residuals ru[0..d-1], rv[0..m] in O(b*n) */
        double max_res = 0.0;
        for (int k = 0; k < d; k++) {
            double sum = 0.0;
            int t_hi = (k < b) ? k : b;
            if (t_hi > m) t_hi = m;
            for (int t = 0; t <= t_hi; t++) {
                int s = k - t;
                double gam = band[(size_t)k * (b + 1) + t];
                if (gam > 0.0) sum += gam * u[s] * v[t];
            }
            ru[k] = at[k] - sum;
            double ar = fabs(ru[k]);
            if (ar > max_res) max_res = ar;
        }
        for (int t = 0; t <= m; t++) {
            int k = d + t;
            double sum = 0.0;
            int del_hi = (d < b) ? d : b;
            if (del_hi > m - t) del_hi = m - t;
            for (int del = 0; del <= del_hi; del++) {
                int s = d - del;
                int tt = t + del;
                double gam = band[(size_t)k * (b + 1) + del];
                if (gam > 0.0) sum += gam * u[s] * v[tt];
            }
            rv[t] = at[k] - sum;
            double ar = fabs(rv[t]);
            if (ar > max_res) max_res = ar;
        }
        if (max_res <= 8.0 * eps && iter > 0) { converged = 1; break; }
        if (fabs(v[0]) < 1e-12) break;
        double inv_v0 = 1.0 / v[0];

        /* 2. v0 = U^{-1} rv */
        for (int t = m; t >= 0; t--) {
            double s = rv[t];
            int del_hi = (b < d) ? b : d;
            if (del_hi > m - t) del_hi = m - t;
            for (int del = 1; del <= del_hi; del++) {
                int tt = t + del;
                double gam = band[(size_t)(d + t) * (b + 1) + del];
                if (gam > 0.0) s -= gam * u[d - del] * v0[tt];
            }
            v0[t] = s;
        }

        /* 3. u0 = L^{-1} (ru - B * v0) */
        for (int k = 0; k < d; k++) {
            double bv = 0.0;
            int t_hi = (k < b) ? k : b;
            if (t_hi > m) t_hi = m;
            for (int t = 0; t <= t_hi; t++) {
                double gam = band[(size_t)k * (b + 1) + t];
                if (gam > 0.0) bv += gam * u[k - t] * v0[t];
            }
            double rhs = ru[k] - bv;
            for (int t = 1; t <= t_hi; t++) {
                double gam = band[(size_t)k * (b + 1) + t];
                if (gam > 0.0) rhs -= gam * v[t] * u0[k - t];
            }
            u0[k] = rhs * inv_v0;
        }

        if (b == 0) {
            double max_step = 0.0;
            for (int s = 0; s < d; s++) { u[s] += u0[s]; if (fabs(u0[s]) > max_step) max_step = fabs(u0[s]); }
            for (int t = 0; t <= m; t++) { v[t] += v0[t]; if (fabs(v0[t]) > max_step) max_step = fabs(v0[t]); }
            if (max_step <= 4.0 * eps) { converged = 1; break; }
            continue;
        }

        /* 4. For each active column j = 0..b-1 (s_col = d - b + j), form Vcol[j] and Wcol[j] */
        for (int j = 0; j < b; j++) {
            int s_col = d - b + j;
            int del_c = d - s_col; /* >= 1 */
            double *vc = Vcol + (size_t)j * (size_t)(m + 1);
            double *wc = Wcol + (size_t)j * (size_t)d;

            /* Build C[:, s_col] in tmpv and solve U * vc = tmpv */
            int t_last = -1;
            for (int t = 0; t <= m - del_c; t++) {
                int tt = t + del_c;
                double gam = band[(size_t)(d + t) * (b + 1) + del_c];
                if (gam > 0.0) {
                    tmpv[t] = gam * v[tt];
                    t_last = t;
                } else {
                    tmpv[t] = 0.0;
                }
            }
            for (int t = m; t > t_last; t--) vc[t] = 0.0;
            for (int t = t_last; t >= 0; t--) {
                double s = tmpv[t];
                int del_hi = (b < d) ? b : d;
                if (del_hi > t_last - t) del_hi = t_last - t;
                for (int del = 1; del <= del_hi; del++) {
                    int tt = t + del;
                    double gam = band[(size_t)(d + t) * (b + 1) + del];
                    if (gam > 0.0) s -= gam * u[d - del] * vc[tt];
                }
                vc[t] = s;
            }

            /* wc = L^{-1} (B * vc) */
            for (int k = 0; k < d; k++) {
                double bv = 0.0;
                int t_hi = (k < b) ? k : b;
                if (t_hi > m) t_hi = m;
                for (int t = 0; t <= t_hi; t++) {
                    double gam = band[(size_t)k * (b + 1) + t];
                    if (gam > 0.0) bv += gam * u[k - t] * vc[t];
                }
                double rhs = bv;
                for (int t = 1; t <= t_hi; t++) {
                    double gam = band[(size_t)k * (b + 1) + t];
                    if (gam > 0.0) rhs -= gam * v[t] * wc[k - t];
                }
                wc[k] = rhs * inv_v0;
            }

            for (int i = 0; i < b; i++) {
                Mmat[i * b + j] = ((i == j) ? 1.0 : 0.0) - wc[d - b + i];
            }
        }
        for (int i = 0; i < b; i++) xvec[i] = u0[d - b + i];
        if (solve_linear_real(b, Mmat, xvec) != 0) break;

        /* 5. Recover full Newton step du, dv with step damping */
        double max_step = 0.0;
        for (int s = 0; s < d; s++) {
            double du = u0[s];
            for (int j = 0; j < b; j++) du += Wcol[(size_t)j * (size_t)d + s] * xvec[j];
            tmpu[s] = du;
            if (fabs(du) > max_step) max_step = fabs(du);
        }
        for (int t = 0; t <= m; t++) {
            double dv = v0[t];
            for (int j = 0; j < b; j++) dv -= Vcol[(size_t)j * (size_t)(m + 1) + t] * xvec[j];
            tmpv[t] = dv;
            if (fabs(dv) > max_step) max_step = fabs(dv);
        }
        if (!isfinite(max_step) || max_step > 1e5) break;
        double damp = (max_step > 1.5) ? (1.5 / max_step) : 1.0;
        for (int s = 0; s < d; s++) u[s] += damp * tmpu[s];
        for (int t = 0; t <= m; t++) v[t] += damp * tmpv[t];
        if (max_step <= 4.0 * eps) { converged = 1; break; }
    }

    free(ru); free(rv); free(v0); free(u0); free(tmpu); free(tmpv);
    free(band); free(Vcol); free(Wcol); free(Mmat); free(xvec);
    return converged ? 0 : -6;
}

/* Complex O(b^2 n + b^3) Sparse Triangular-Schur Newton-Sylvester Solver */
static int schur_newton_cpx(
    int n, int d, int b, const cpx *at, const double *g,
    cpx *u, cpx *v
) {
    int m = n - d;
    const double eps = 2.220446049250313e-16;
    if (b > d) b = d;
    if (b > m) b = m;

    cpx *ru   = (cpx *)malloc((size_t)d * sizeof(cpx));
    cpx *rv   = (cpx *)malloc((size_t)(m + 1) * sizeof(cpx));
    cpx *v0   = (cpx *)malloc((size_t)(m + 1) * sizeof(cpx));
    cpx *u0   = (cpx *)malloc((size_t)d * sizeof(cpx));
    cpx *tmpu = (cpx *)malloc((size_t)d * sizeof(cpx));
    cpx *tmpv = (cpx *)malloc((size_t)(m + 1) * sizeof(cpx));
    cpx *Vcol = (b > 0) ? (cpx *)malloc((size_t)b * (size_t)(m + 1) * sizeof(cpx)) : NULL;
    cpx *Wcol = (b > 0) ? (cpx *)malloc((size_t)b * (size_t)d * sizeof(cpx)) : NULL;
    cpx *Mmat = (b > 0) ? (cpx *)malloc((size_t)b * (size_t)b * sizeof(cpx)) : NULL;
    cpx *xvec = (b > 0) ? (cpx *)malloc((size_t)b * sizeof(cpx)) : NULL;
    double *band = coupling_band(n, d, b, g);
    if (!band || !ru || !rv || !v0 || !u0 || !tmpu || !tmpv || (b > 0 && (!Vcol || !Wcol || !Mmat || !xvec))) {
        free(ru); free(rv); free(v0); free(u0); free(tmpu); free(tmpv);
        free(band); free(Vcol); free(Wcol); free(Mmat); free(xvec);
        return -3;
    }

    int converged = 0;
    for (int iter = 0; iter < 18; iter++) {
        double max_res = 0.0;
        for (int k = 0; k < d; k++) {
            cpx sum = {0.0, 0.0};
            int t_hi = (k < b) ? k : b;
            if (t_hi > m) t_hi = m;
            for (int t = 0; t <= t_hi; t++) {
                int s = k - t;
                double gam = band[(size_t)k * (b + 1) + t];
                if (gam > 0.0) {
                    cpx pr = tc_mul(u[s], v[t]);
                    sum.re += gam * pr.re; sum.im += gam * pr.im;
                }
            }
            ru[k] = tc_sub(at[k], sum);
            double ar = tc_abs(ru[k]);
            if (ar > max_res) max_res = ar;
        }
        for (int t = 0; t <= m; t++) {
            int k = d + t;
            cpx sum = {0.0, 0.0};
            int del_hi = (d < b) ? d : b;
            if (del_hi > m - t) del_hi = m - t;
            for (int del = 0; del <= del_hi; del++) {
                int s = d - del;
                int tt = t + del;
                double gam = band[(size_t)k * (b + 1) + del];
                if (gam > 0.0) {
                    cpx pr = tc_mul(u[s], v[tt]);
                    sum.re += gam * pr.re; sum.im += gam * pr.im;
                }
            }
            rv[t] = tc_sub(at[k], sum);
            double ar = tc_abs(rv[t]);
            if (ar > max_res) max_res = ar;
        }
        if (max_res <= 8.0 * eps && iter > 0) { converged = 1; break; }
        if (tc_abs(v[0]) < 1e-12) break;

        for (int t = m; t >= 0; t--) {
            cpx s = rv[t];
            int del_hi = (b < d) ? b : d;
            if (del_hi > m - t) del_hi = m - t;
            for (int del = 1; del <= del_hi; del++) {
                int tt = t + del;
                double gam = band[(size_t)(d + t) * (b + 1) + del];
                if (gam > 0.0) {
                    cpx pr = tc_mul(u[d - del], v0[tt]);
                    s.re -= gam * pr.re; s.im -= gam * pr.im;
                }
            }
            v0[t] = s;
        }

        for (int k = 0; k < d; k++) {
            cpx bv = {0.0, 0.0};
            int t_hi = (k < b) ? k : b;
            if (t_hi > m) t_hi = m;
            for (int t = 0; t <= t_hi; t++) {
                double gam = band[(size_t)k * (b + 1) + t];
                if (gam > 0.0) {
                    cpx pr = tc_mul(u[k - t], v0[t]);
                    bv.re += gam * pr.re; bv.im += gam * pr.im;
                }
            }
            cpx rhs = tc_sub(ru[k], bv);
            for (int t = 1; t <= t_hi; t++) {
                double gam = band[(size_t)k * (b + 1) + t];
                if (gam > 0.0) {
                    cpx pr = tc_mul(v[t], u0[k - t]);
                    rhs.re -= gam * pr.re; rhs.im -= gam * pr.im;
                }
            }
            u0[k] = tc_div(rhs, v[0]);
        }

        if (b == 0) {
            double max_step = 0.0;
            for (int s = 0; s < d; s++) { u[s] = tc_add(u[s], u0[s]); double st = tc_abs(u0[s]); if (st > max_step) max_step = st; }
            for (int t = 0; t <= m; t++) { v[t] = tc_add(v[t], v0[t]); double st = tc_abs(v0[t]); if (st > max_step) max_step = st; }
            if (max_step <= 4.0 * eps) { converged = 1; break; }
            continue;
        }

        for (int j = 0; j < b; j++) {
            int s_col = d - b + j;
            int del_c = d - s_col;
            cpx *vc = Vcol + (size_t)j * (size_t)(m + 1);
            cpx *wc = Wcol + (size_t)j * (size_t)d;

            int t_last = -1;
            for (int t = 0; t <= m - del_c; t++) {
                int tt = t + del_c;
                double gam = band[(size_t)(d + t) * (b + 1) + del_c];
                if (gam > 0.0) {
                    tmpv[t] = (cpx){gam * v[tt].re, gam * v[tt].im};
                    t_last = t;
                } else {
                    tmpv[t] = (cpx){0.0, 0.0};
                }
            }
            for (int t = m; t > t_last; t--) vc[t] = (cpx){0.0, 0.0};
            for (int t = t_last; t >= 0; t--) {
                cpx s = tmpv[t];
                int del_hi = (b < d) ? b : d;
                if (del_hi > t_last - t) del_hi = t_last - t;
                for (int del = 1; del <= del_hi; del++) {
                    int tt = t + del;
                    double gam = band[(size_t)(d + t) * (b + 1) + del];
                    if (gam > 0.0) {
                        cpx pr = tc_mul(u[d - del], vc[tt]);
                        s.re -= gam * pr.re; s.im -= gam * pr.im;
                    }
                }
                vc[t] = s;
            }

            for (int k = 0; k < d; k++) {
                cpx bv = {0.0, 0.0};
                int t_hi = (k < b) ? k : b;
                if (t_hi > m) t_hi = m;
                for (int t = 0; t <= t_hi; t++) {
                    double gam = band[(size_t)k * (b + 1) + t];
                    if (gam > 0.0) {
                        cpx pr = tc_mul(u[k - t], vc[t]);
                        bv.re += gam * pr.re; bv.im += gam * pr.im;
                    }
                }
                cpx rhs = bv;
                for (int t = 1; t <= t_hi; t++) {
                    double gam = band[(size_t)k * (b + 1) + t];
                    if (gam > 0.0) {
                        cpx pr = tc_mul(v[t], wc[k - t]);
                        rhs.re -= gam * pr.re; rhs.im -= gam * pr.im;
                    }
                }
                wc[k] = tc_div(rhs, v[0]);
            }

            for (int i = 0; i < b; i++) {
                Mmat[i * b + j] = (cpx){((i == j) ? 1.0 : 0.0) - wc[d - b + i].re, -wc[d - b + i].im};
            }
        }
        for (int i = 0; i < b; i++) xvec[i] = u0[d - b + i];
        if (solve_linear_cpx(b, Mmat, xvec) != 0) break;

        double max_step = 0.0;
        for (int s = 0; s < d; s++) {
            cpx du = u0[s];
            for (int j = 0; j < b; j++) {
                cpx pr = tc_mul(Wcol[(size_t)j * (size_t)d + s], xvec[j]);
                du.re += pr.re; du.im += pr.im;
            }
            tmpu[s] = du;
            double st = tc_abs(du);
            if (st > max_step) max_step = st;
        }
        for (int t = 0; t <= m; t++) {
            cpx dv = v0[t];
            for (int j = 0; j < b; j++) {
                cpx pr = tc_mul(Vcol[(size_t)j * (size_t)(m + 1) + t], xvec[j]);
                dv.re -= pr.re; dv.im -= pr.im;
            }
            tmpv[t] = dv;
            double st = tc_abs(dv);
            if (st > max_step) max_step = st;
        }
        if (!isfinite(max_step) || max_step > 1e5) break;
        double damp = (max_step > 1.5) ? (1.5 / max_step) : 1.0;
        for (int s = 0; s < d; s++) { u[s].re += damp * tmpu[s].re; u[s].im += damp * tmpu[s].im; }
        for (int t = 0; t <= m; t++) { v[t].re += damp * tmpv[t].re; v[t].im += damp * tmpv[t].im; }
        if (max_step <= 4.0 * eps) { converged = 1; break; }
    }

    free(ru); free(rv); free(v0); free(u0); free(tmpu); free(tmpv);
    free(band); free(Vcol); free(Wcol); free(Mmat); free(xvec);
    return converged ? 0 : -6;
}

/* =========================================================================
 * Tropically-Scaled Factorization (Real):
 * Given normalized coefficients at[0..n] and concave log-envelope g[0..n],
 * split at degree d (1 <= d <= n-1) with separation gamma = exp(s_{j+1} - s_j).
 * Computes normalized factors u[0..d] (u[d] = 1) and v[0..n-d].
 * Returns 0 when the normalized residual and coupling tests pass.
 * ========================================================================= */
static int tropical_factor_real(
    int n, int d, const double *at, const double *g, double gamma, double kappa_limit,
    double *u, double *v, double *kappa_out
) {
    int m = n - d; /* deg(v) */
    const double eps = 2.220446049250313e-16;
    const double CUTOFF = -44.0; /* exp(-44) < 8e-20 << eps */
    int bw = compute_concave_bw(n, d, g, CUTOFF);
    if (bw > 72) return -6;

    if (fabs(at[d]) < 1e-12) return -1;

    /* Initial guess from tropical splitting */
    for (int t = 0; t <= m; t++) v[t] = at[d + t];
    double inv_v0 = 1.0 / v[0];
    for (int s = 0; s < d; s++) u[s] = at[s] * inv_v0;
    u[d] = 1.0;

    /* Fast path: banded Gauss-Seidel when gamma <= 0.18 */
    int converged = 0;
    if (gamma <= 0.18) {
        int max_gs = (gamma < 1e-16) ? 1 : 25;
        for (int iter = 0; iter < max_gs; iter++) {
            double max_diff = 0.0;
            /* Update v[0..m] */
            for (int t = 0; t <= m; t++) {
                int k = d + t;
                double sum = 0.0;
                int s_lo = d - bw;
                if (s_lo < 0) s_lo = 0;
                if (s_lo < k - m) s_lo = k - m;
                for (int s = s_lo; s < d; s++) {
                    int tt = k - s;
                    double lg = g[s] + g[d + tt] - g[d] - g[k];
                    if (lg > CUTOFF) sum += exp(lg) * u[s] * v[tt];
                }
                double nv = at[k] - sum;
                double diff = fabs(nv - v[t]);
                if (diff > max_diff) max_diff = diff;
                v[t] = nv;
            }
            if (fabs(v[0]) < 1e-10) return -2;
            inv_v0 = 1.0 / v[0];
            /* Update u[0..d-1] */
            for (int k = 0; k < d; k++) {
                double sum = 0.0;
                int t_hi = bw;
                if (t_hi > k) t_hi = k;
                if (t_hi > m) t_hi = m;
                for (int t = 1; t <= t_hi; t++) {
                    int s = k - t;
                    double lg = g[s] + g[d + t] - g[d] - g[k];
                    if (lg > CUTOFF) sum += exp(lg) * u[s] * v[t];
                }
                double nu = (at[k] - sum) * inv_v0;
                double diff = fabs(nu - u[k]);
                if (diff > max_diff) max_diff = diff;
                u[k] = nu;
            }
            if (max_diff <= 4.0 * eps) {
                converged = 1;
                break;
            }
        }
    }

    /* Sparse O(b^2 n + b^3) Triangular-Schur Newton-Sylvester lifting for tighter gaps at ANY degree n! */
    if (!converged) {
        if (schur_newton_real(n, d, bw, at, g, u, v) == 0) {
            converged = 1;
        }
    }
    /* Dense fallback only if small n <= 64 and bw > 72 */
    if (!converged && n <= 64) {
        int N = n + 1;
        double *J = (double *)malloc((size_t)N * (size_t)N * sizeof(double));
        double *r = (double *)malloc((size_t)N * sizeof(double));
        if (!J || !r) { free(J); free(r); return -3; }

        for (int iter = 0; iter < 15; iter++) {
            /* Compute residual r[k] = at[k] - sum Gamma(s,t) u[s] v[t] */
            double max_res = 0.0;
            for (int k = 0; k <= n; k++) {
                double sum = 0.0;
                int s_lo = (k - m > 0) ? (k - m) : 0;
                int s_hi = (k < d) ? k : d;
                for (int s = s_lo; s <= s_hi; s++) {
                    int t = k - s;
                    double lg = g[s] + g[d + t] - g[d] - g[k];
                    if (lg > CUTOFF) sum += exp(lg) * u[s] * v[t];
                }
                r[k] = at[k] - sum;
                double ar = fabs(r[k]);
                if (ar > max_res) max_res = ar;
            }
            if (max_res <= 8.0 * eps && iter > 0) {
                converged = 1;
                break;
            }

            /* Assemble Jacobian J of size (n+1) x (n+1) */
            memset(J, 0, (size_t)N * (size_t)N * sizeof(double));
            for (int k = 0; k <= n; k++) {
                /* dF_k / du_s for 0 <= s < d, t = k - s in [0..m] */
                int s_lo = (k - m > 0) ? (k - m) : 0;
                int s_hi = (k < d - 1) ? k : (d - 1);
                for (int s = s_lo; s <= s_hi; s++) {
                    int t = k - s;
                    double lg = g[s] + g[d + t] - g[d] - g[k];
                    if (lg > CUTOFF) J[k * N + s] = exp(lg) * v[t];
                }
                /* dF_k / dv_t for 0 <= t <= m, s = k - t in [0..d] */
                int t_lo = (k - d > 0) ? (k - d) : 0;
                int t_hi = (k < m) ? k : m;
                for (int t = t_lo; t <= t_hi; t++) {
                    int s = k - t;
                    double lg = g[s] + g[d + t] - g[d] - g[k];
                    if (lg > CUTOFF) J[k * N + (d + t)] = exp(lg) * u[s];
                }
            }

            if (solve_linear_real(N, J, r) != 0) {
                free(J); free(r); return -4;
            }
            double max_step = 0.0;
            for (int s = 0; s < d; s++) {
                u[s] += r[s];
                if (fabs(r[s]) > max_step) max_step = fabs(r[s]);
            }
            for (int t = 0; t <= m; t++) {
                v[t] += r[d + t];
                if (fabs(r[d + t]) > max_step) max_step = fabs(r[d + t]);
            }
            if (!isfinite(max_step) || max_step > 1e4) {
                free(J); free(r); return -5;
            }
            if (max_step <= 4.0 * eps) {
                converged = 1;
                break;
            }
        }
        free(J); free(r);
    }

    if (!converged) return -6;
    if (fabs(u[0]) < 1e-12 || fabs(v[m]) < 1e-12 || fabs(v[0]) < 1e-12) return -7;

    /* Banded residual test, including a bound for discarded couplings. */
    double max_res = 0.0;
    double max_kappa = 0.0;
    for (int k = 0; k <= n; k++) {
        double sum = 0.0;
        double kap = 0.0;
        /* At k=s+t the offset from the right end of this
         * convolution is min(d-s,t). Concavity bounds every omitted
         * weight by the centered second difference defining bw. */
        int s_hi = (k < d) ? k : d;
        int s_lo = s_hi - bw;
        if (s_lo < k - m) s_lo = k - m;
        if (s_lo < 0) s_lo = 0;
        for (int s = s_lo; s <= s_hi; s++) {
            int t = k - s;
            double lg = g[s] + g[d + t] - g[d] - g[k];
            if (lg > CUTOFF) {
                double gam = exp(lg);
                sum += gam * u[s] * v[t];
                kap += gam * (fabs(u[s]) + fabs(v[t]));
            }
        }
        double ar = fabs(at[k] - sum);
        if (!isfinite(ar) || !isfinite(kap)) return -8;
        if (ar > max_res) max_res = ar;
        if (kap > max_kappa) max_kappa = kap;
    }

    double umax = 0.0, vmax = 0.0;
    for (int j = 0; j <= d; j++) umax = fmax(umax, fabs(u[j]));
    for (int j = 0; j <= m; j++) vmax = fmax(vmax, fabs(v[j]));
    double tail = (1.0 + (d < m ? d : m)) * 7.8e-20;
    max_res += tail * umax * vmax;
    max_kappa += tail * (umax + vmax);
    if (kappa_out) *kappa_out = max_kappa;
    double res_tol = 64.0 * eps * (double)(n + 1) * (max_kappa > 1.0 ? max_kappa : 1.0);
    if (max_res > res_tol || max_kappa > kappa_limit) {
        return -8;
    }
    return 0;
}

/* Complex version of tropical_factor */
static int tropical_factor_cpx(
    int n, int d, const cpx *at, const double *g, double gamma, double kappa_limit,
    cpx *u, cpx *v, double *kappa_out
) {
    int m = n - d;
    const double eps = 2.220446049250313e-16;
    const double CUTOFF = -44.0;
    int bw = compute_concave_bw(n, d, g, CUTOFF);
    if (bw > 72) return -6;

    if (tc_abs(at[d]) < 1e-12) return -1;

    for (int t = 0; t <= m; t++) v[t] = at[d + t];
    for (int s = 0; s < d; s++) u[s] = tc_div(at[s], v[0]);
    u[d] = (cpx){1.0, 0.0};

    int converged = 0;
    if (gamma <= 0.18) {
        int max_gs = (gamma < 1e-16) ? 1 : 25;
        for (int iter = 0; iter < max_gs; iter++) {
            double max_diff = 0.0;
            for (int t = 0; t <= m; t++) {
                int k = d + t;
                cpx sum = {0.0, 0.0};
                int s_lo = d - bw;
                if (s_lo < 0) s_lo = 0;
                if (s_lo < k - m) s_lo = k - m;
                for (int s = s_lo; s < d; s++) {
                    int tt = k - s;
                    double lg = g[s] + g[d + tt] - g[d] - g[k];
                    if (lg > CUTOFF) {
                        double gam = exp(lg);
                        cpx prod = tc_mul(u[s], v[tt]);
                        sum.re += gam * prod.re;
                        sum.im += gam * prod.im;
                    }
                }
                cpx nv = tc_sub(at[k], sum);
                double diff = tc_abs(tc_sub(nv, v[t]));
                if (diff > max_diff) max_diff = diff;
                v[t] = nv;
            }
            if (tc_abs(v[0]) < 1e-10) return -2;
            for (int k = 0; k < d; k++) {
                cpx sum = {0.0, 0.0};
                int t_hi = bw;
                if (t_hi > k) t_hi = k;
                if (t_hi > m) t_hi = m;
                for (int t = 1; t <= t_hi; t++) {
                    int s = k - t;
                    double lg = g[s] + g[d + t] - g[d] - g[k];
                    if (lg > CUTOFF) {
                        double gam = exp(lg);
                        cpx prod = tc_mul(u[s], v[t]);
                        sum.re += gam * prod.re;
                        sum.im += gam * prod.im;
                    }
                }
                cpx nu = tc_div(tc_sub(at[k], sum), v[0]);
                double diff = tc_abs(tc_sub(nu, u[k]));
                if (diff > max_diff) max_diff = diff;
                u[k] = nu;
            }
            if (max_diff <= 4.0 * eps) {
                converged = 1;
                break;
            }
        }
    }

    if (!converged) {
        if (schur_newton_cpx(n, d, bw, at, g, u, v) == 0) {
            converged = 1;
        }
    }
    if (!converged && n <= 64) {
        int N = n + 1;
        cpx *J = (cpx *)malloc((size_t)N * (size_t)N * sizeof(cpx));
        cpx *r = (cpx *)malloc((size_t)N * sizeof(cpx));
        if (!J || !r) { free(J); free(r); return -3; }

        for (int iter = 0; iter < 15; iter++) {
            double max_res = 0.0;
            for (int k = 0; k <= n; k++) {
                cpx sum = {0.0, 0.0};
                int s_lo = (k - m > 0) ? (k - m) : 0;
                int s_hi = (k < d) ? k : d;
                for (int s = s_lo; s <= s_hi; s++) {
                    int t = k - s;
                    double lg = g[s] + g[d + t] - g[d] - g[k];
                    if (lg > CUTOFF) {
                        double gam = exp(lg);
                        cpx prod = tc_mul(u[s], v[t]);
                        sum.re += gam * prod.re;
                        sum.im += gam * prod.im;
                    }
                }
                r[k] = tc_sub(at[k], sum);
                double ar = tc_abs(r[k]);
                if (ar > max_res) max_res = ar;
            }
            if (max_res <= 8.0 * eps && iter > 0) {
                converged = 1;
                break;
            }

            memset(J, 0, (size_t)N * (size_t)N * sizeof(cpx));
            for (int k = 0; k <= n; k++) {
                int s_lo = (k - m > 0) ? (k - m) : 0;
                int s_hi = (k < d - 1) ? k : (d - 1);
                for (int s = s_lo; s <= s_hi; s++) {
                    int t = k - s;
                    double lg = g[s] + g[d + t] - g[d] - g[k];
                    if (lg > CUTOFF) {
                        double gam = exp(lg);
                        J[k * N + s] = (cpx){gam * v[t].re, gam * v[t].im};
                    }
                }
                int t_lo = (k - d > 0) ? (k - d) : 0;
                int t_hi = (k < m) ? k : m;
                for (int t = t_lo; t <= t_hi; t++) {
                    int s = k - t;
                    double lg = g[s] + g[d + t] - g[d] - g[k];
                    if (lg > CUTOFF) {
                        double gam = exp(lg);
                        J[k * N + (d + t)] = (cpx){gam * u[s].re, gam * u[s].im};
                    }
                }
            }

            if (solve_linear_cpx(N, J, r) != 0) {
                free(J); free(r); return -4;
            }
            double max_step = 0.0;
            for (int s = 0; s < d; s++) {
                u[s] = tc_add(u[s], r[s]);
                double st = tc_abs(r[s]);
                if (st > max_step) max_step = st;
            }
            for (int t = 0; t <= m; t++) {
                v[t] = tc_add(v[t], r[d + t]);
                double st = tc_abs(r[d + t]);
                if (st > max_step) max_step = st;
            }
            if (!isfinite(max_step) || max_step > 1e4) {
                free(J); free(r); return -5;
            }
            if (max_step <= 4.0 * eps) {
                converged = 1;
                break;
            }
        }
        free(J); free(r);
    }

    if (!converged) return -6;
    if (tc_abs(u[0]) < 1e-12 || tc_abs(v[m]) < 1e-12 || tc_abs(v[0]) < 1e-12) return -7;

    double max_res = 0.0;
    double max_kappa = 0.0;
    for (int k = 0; k <= n; k++) {
        cpx sum = {0.0, 0.0};
        double kap = 0.0;
        /* At k=s+t the offset from the right end of this
         * convolution is min(d-s,t). Concavity bounds every omitted
         * weight by the centered second difference defining bw. */
        int s_hi = (k < d) ? k : d;
        int s_lo = s_hi - bw;
        if (s_lo < k - m) s_lo = k - m;
        if (s_lo < 0) s_lo = 0;
        for (int s = s_lo; s <= s_hi; s++) {
            int t = k - s;
            double lg = g[s] + g[d + t] - g[d] - g[k];
            if (lg > CUTOFF) {
                double gam = exp(lg);
                cpx prod = tc_mul(u[s], v[t]);
                sum.re += gam * prod.re;
                sum.im += gam * prod.im;
                kap += gam * (tc_abs(u[s]) + tc_abs(v[t]));
            }
        }
        double ar = tc_abs(tc_sub(at[k], sum));
        if (!isfinite(ar) || !isfinite(kap)) return -8;
        if (ar > max_res) max_res = ar;
        if (kap > max_kappa) max_kappa = kap;
    }

    double umax = 0.0, vmax = 0.0;
    for (int j = 0; j <= d; j++) umax = fmax(umax, tc_abs(u[j]));
    for (int j = 0; j <= m; j++) vmax = fmax(vmax, tc_abs(v[j]));
    double tail = (1.0 + (d < m ? d : m)) * 7.8e-20;
    max_res += tail * umax * vmax;
    max_kappa += tail * (umax + vmax);
    if (kappa_out) *kappa_out = max_kappa;
    double res_tol = 64.0 * eps * (double)(n + 1) * (max_kappa > 1.0 ? max_kappa : 1.0);
    if (max_res > res_tol || max_kappa > kappa_limit) {
        return -8;
    }
    return 0;
}

/* Low-degree formulas on mantissa/exponent pairs. Scaling b^2 and ac
 * together before forming the discriminant works even when, for example,
 * all three inputs are around 1e300. Neither root forms a large quotient
 * before its own output exponent is known. */
typedef struct { cpx z; int e; } Scaled;

static Scaled normalized(cpx a, double g) {
    double v = fmax(fabs(a.re), fabs(a.im));
    if (v == 0.0) return (Scaled){{0.0, 0.0}, 0};
    const double ln2 = 0.69314718055994530941723212145818;
    int e;
    frexp(v, &e);
    int m = (int)round(g / ln2);
    double f = exp(g - m * ln2);
    return (Scaled){{ldexp(a.re, -e) * f, ldexp(a.im, -e) * f}, e + m};
}

static cpx shift_binary(cpx a, int e) {
    return (cpx){ldexp(a.re, e), ldexp(a.im, e)};
}

static void solve_small(int n, const cpx *a, const double *g, cpx *roots) {
    Scaled low = normalized(a[0], g[0]), high = normalized(a[n], g[n]);
    if (n == 1) {
        cpx q = tc_div((cpx){-low.z.re, -low.z.im}, high.z);
        roots[0] = shift_binary(q, low.e - high.e);
        return;
    }
    Scaled mid = normalized(a[1], g[1]);
    int e = (low.e + high.e) / 2;
    if ((mid.z.re || mid.z.im) && mid.e > e) e = mid.e;
    cpx b = shift_binary(mid.z, mid.e - e - 1);
    cpx ac = shift_binary(tc_mul(low.z, high.z), low.e + high.e - 2 * e);
    cpx disc = tc_sub(tc_mul(b, b), ac);
    cpx sd = tc_sqrt(disc), neg = {-b.re, -b.im};
    cpx q1 = tc_sub(neg, sd), q2 = tc_add(neg, sd);
    cpx q = tc_abs2(q1) >= tc_abs2(q2) ? q1 : q2;
    roots[0] = shift_binary(tc_div(q, high.z), e - high.e);
    if (!a[0].im && !a[1].im && !a[2].im && disc.re < 0.0) {
        roots[1] = (cpx){roots[0].re, -roots[0].im};
    } else {
        roots[1] = shift_binary(tc_div(low.z, q), low.e - e);
    }
}

/* =========================================================================
 * Tropically-Balanced Hessenberg Companion QR (Real Francis Double-Shift &
 * Complex Shifted QR) on M_trop = D_e^{-1} A_w D_e.
 * Used on small or very tall unsplit leaves (n <= 192,
 * e.g. TruncExp, Weyl/Flat, high-degree Chebyshev) where scalar balancing
 * cannot flatten the envelope, yet M_trop has O(1) entries!
 * ========================================================================= */
static int hess_qr_real(int n, double *H, cpx *eigs) {
    const double eps = 2.220446049250313e-16;
    int hi = n - 1;
    int total_its = 0;
    int max_total = 60 * n;
    int iter_cur = 0;

    while (hi >= 0) {
        if (hi == 0) {
            eigs[0] = (cpx){H[0], 0.0};
            break;
        }
        int lo = hi;
        while (lo > 0) {
            double s = fabs(H[(lo - 1) * n + (lo - 1)]) + fabs(H[lo * n + lo]);
            if (s == 0.0) {
                if (lo >= 2) s += fabs(H[(lo - 1) * n + (lo - 2)]);
                if (lo < hi) s += fabs(H[(lo + 1) * n + lo]);
                if (s == 0.0) s = 1e-300;
            }
            if (fabs(H[lo * n + (lo - 1)]) <= eps * s) {
                H[lo * n + (lo - 1)] = 0.0;
                break;
            }
            lo--;
        }
        if (lo == hi) {
            eigs[hi] = (cpx){H[hi * n + hi], 0.0};
            hi--;
            iter_cur = 0;
            continue;
        }
        if (lo == hi - 1) {
            double a = H[lo * n + lo], b = H[lo * n + hi];
            double c = H[hi * n + lo], d = H[hi * n + hi];
            double tr = 0.5 * (a + d);
            double diff = 0.5 * (a - d);
            double disc = diff * diff + b * c;
            if (disc >= 0.0) {
                double sd = sqrt(disc);
                eigs[lo] = (cpx){tr + sd, 0.0};
                eigs[hi] = (cpx){tr - sd, 0.0};
            } else {
                double sd = sqrt(-disc);
                eigs[lo] = (cpx){tr,  sd};
                eigs[hi] = (cpx){tr, -sd};
            }
            hi -= 2;
            iter_cur = 0;
            continue;
        }

        if (++total_its > max_total) return -2;
        iter_cur++;

        double s_sh, t_sh;
        if (iter_cur % 10 == 0) {
            double w = fabs(H[hi * n + (hi - 1)]) + fabs(H[(hi - 1) * n + (hi - 2)]);
            s_sh = 1.5 * w;
            t_sh = 0.75 * w * w;
        } else {
            double a = H[(hi - 1) * n + (hi - 1)], b = H[(hi - 1) * n + hi];
            double c = H[hi * n + (hi - 1)],       d = H[hi * n + hi];
            s_sh = a + d;
            t_sh = a * d - b * c;
        }

        int m = hi - 2;
        double p = 0.0, q = 0.0, r = 0.0;
        for (; m >= lo; m--) {
            double h00 = H[m * n + m], h10 = H[(m + 1) * n + m];
            double h01 = H[m * n + (m + 1)], h11 = H[(m + 1) * n + (m + 1)];
            double h21 = H[(m + 2) * n + (m + 1)];
            p = h00 * (h00 - s_sh) + t_sh + h01 * h10;
            q = h10 * (h00 + h11 - s_sh);
            r = h10 * h21;
            double sc = fabs(p) + fabs(q) + fabs(r);
            if (sc > 0.0) { p /= sc; q /= sc; r /= sc; }
            if (m == lo) break;
            double hm = fabs(H[m * n + (m - 1)]);
            double rhs = fabs(p) * (fabs(H[(m - 1) * n + (m - 1)]) + fabs(h00) + fabs(h11));
            if (hm * (fabs(q) + fabs(r)) <= eps * rhs) break;
        }

        for (int k = m; k <= hi - 1; k++) {
            int nr = (k < hi - 1) ? 3 : 2;
            if (k > m) {
                p = H[k * n + (k - 1)];
                q = H[(k + 1) * n + (k - 1)];
                r = (nr == 3) ? H[(k + 2) * n + (k - 1)] : 0.0;
            }
            double sc = fabs(p) + fabs(q) + fabs(r);
            if (sc == 0.0) continue;
            p /= sc; q /= sc; r /= sc;
            double norm = sqrt(p * p + q * q + r * r);
            if (p < 0.0) norm = -norm;
            double v0 = p + norm;
            if (fabs(v0) < 1e-300) continue;
            double v1 = q / v0;
            double v2 = r / v0;
            double tau = 2.0 / (1.0 + v1 * v1 + v2 * v2);

            if (k > m) {
                H[k * n + (k - 1)] = -norm * sc;
                H[(k + 1) * n + (k - 1)] = 0.0;
                if (nr == 3) H[(k + 2) * n + (k - 1)] = 0.0;
            } else if (m > lo) {
                H[k * n + (k - 1)] *= (1.0 - tau);
            }
            for (int j = k; j <= hi; j++) {
                double dot = H[k * n + j] + v1 * H[(k + 1) * n + j]
                           + (nr == 3 ? v2 * H[(k + 2) * n + j] : 0.0);
                dot *= tau;
                H[k * n + j] -= dot;
                H[(k + 1) * n + j] -= dot * v1;
                if (nr == 3) H[(k + 2) * n + j] -= dot * v2;
            }
            int rmax = (k + 3 < hi) ? (k + 3) : hi;
            for (int i = lo; i <= rmax; i++) {
                double dot = H[i * n + k] + v1 * H[i * n + (k + 1)]
                           + (nr == 3 ? v2 * H[i * n + (k + 2)] : 0.0);
                dot *= tau;
                H[i * n + k] -= dot;
                H[i * n + (k + 1)] -= dot * v1;
                if (nr == 3) H[i * n + (k + 2)] -= dot * v2;
            }
        }
    }
    return 0;
}

static int hess_qr_cpx(int n, cpx *H, cpx *eigs) {
    const double eps = 2.220446049250313e-16;
    int hi = n - 1;
    int total_its = 0;
    int max_total = 60 * n;
    int iter_cur = 0;

    while (hi >= 0) {
        if (hi == 0) {
            eigs[0] = H[0];
            break;
        }
        int lo = hi;
        while (lo > 0) {
            double s = tc_abs(H[(lo - 1) * n + (lo - 1)]) + tc_abs(H[lo * n + lo]);
            if (s == 0.0) {
                if (lo >= 2) s += tc_abs(H[(lo - 1) * n + (lo - 2)]);
                if (lo < hi) s += tc_abs(H[(lo + 1) * n + lo]);
                if (s == 0.0) s = 1e-300;
            }
            if (tc_abs(H[lo * n + (lo - 1)]) <= eps * s) {
                H[lo * n + (lo - 1)] = (cpx){0.0, 0.0};
                break;
            }
            lo--;
        }
        if (lo == hi) {
            eigs[hi] = H[hi * n + hi];
            hi--;
            iter_cur = 0;
            continue;
        }
        if (lo == hi - 1) {
            cpx a = H[lo * n + lo], b = H[lo * n + hi];
            cpx c = H[hi * n + lo], d = H[hi * n + hi];
            cpx tr = {0.5 * (a.re + d.re), 0.5 * (a.im + d.im)};
            cpx df = {0.5 * (a.re - d.re), 0.5 * (a.im - d.im)};
            cpx sd = tc_sqrt(tc_add(tc_mul(df, df), tc_mul(b, c)));
            eigs[lo] = tc_add(tr, sd);
            eigs[hi] = tc_sub(tr, sd);
            hi -= 2;
            iter_cur = 0;
            continue;
        }
        if (++total_its > max_total) return -2;
        iter_cur++;

        cpx mu;
        if (iter_cur % 10 == 0) {
            double w = tc_abs(H[hi * n + (hi - 1)]) + tc_abs(H[(hi - 1) * n + (hi - 2)]);
            double ang = 0.75 * (double)iter_cur;
            mu = (cpx){w * cos(ang), w * sin(ang)};
        } else {
            cpx a = H[(hi - 1) * n + (hi - 1)], b = H[(hi - 1) * n + hi];
            cpx c = H[hi * n + (hi - 1)],       d = H[hi * n + hi];
            cpx tr = {0.5 * (a.re + d.re), 0.5 * (a.im + d.im)};
            cpx df = {0.5 * (a.re - d.re), 0.5 * (a.im - d.im)};
            cpx sd = tc_sqrt(tc_add(tc_mul(df, df), tc_mul(b, c)));
            cpx l1 = tc_add(tr, sd), l2 = tc_sub(tr, sd);
            mu = (tc_abs(tc_sub(l1, d)) <= tc_abs(tc_sub(l2, d))) ? l1 : l2;
        }

        cpx x0 = tc_sub(H[lo * n + lo], mu);
        cpx y0 = H[(lo + 1) * n + lo];
        for (int k = lo; k < hi; k++) {
            cpx a = (k == lo) ? x0 : H[k * n + (k - 1)];
            cpx b = (k == lo) ? y0 : H[(k + 1) * n + (k - 1)];
            double r = hypot(tc_abs(a), tc_abs(b));
            if (r == 0.0) continue;
            cpx cc = {a.re / r, a.im / r};
            cpx ss = {b.re / r, b.im / r};
            if (k > lo) {
                H[k * n + (k - 1)] = (cpx){r, 0.0};
                H[(k + 1) * n + (k - 1)] = (cpx){0.0, 0.0};
            }
            for (int j = k; j <= hi; j++) {
                cpx h0 = H[k * n + j], h1 = H[(k + 1) * n + j];
                H[k * n + j]       = (cpx){ cc.re * h0.re + cc.im * h0.im + ss.re * h1.re + ss.im * h1.im,
                                            cc.re * h0.im - cc.im * h0.re + ss.re * h1.im - ss.im * h1.re};
                H[(k + 1) * n + j] = (cpx){-ss.re * h0.re + ss.im * h0.im + cc.re * h1.re - cc.im * h1.im,
                                           -ss.re * h0.im - ss.im * h0.re + cc.re * h1.im + cc.im * h1.re};
            }
            int rmax = (k + 2 < hi) ? (k + 2) : hi;
            for (int i = lo; i <= rmax; i++) {
                cpx h0 = H[i * n + k], h1 = H[i * n + (k + 1)];
                H[i * n + k]       = (cpx){ h0.re * cc.re - h0.im * cc.im + h1.re * ss.re - h1.im * ss.im,
                                            h0.re * cc.im + h0.im * cc.re + h1.re * ss.im + h1.im * ss.re};
                H[i * n + (k + 1)] = (cpx){-h0.re * ss.re - h0.im * ss.im + h1.re * cc.re + h1.im * cc.im,
                                            h0.re * ss.im - h0.im * ss.re - h1.re * cc.im + h1.im * cc.re};
            }
        }
    }
    return 0;
}

/* =========================================================================
 * Graded Tropically-Balanced Hessenberg Companion QR on
 *   M_trop^graded = J * (D_e^{-1} A_w D_e)^T * J
 * Because the log-envelope g_k is concave, the subdiagonal entries
 *   H[k, k-1] = r_{n-k} = exp(g_{n-1-k} - g_{n-k} - s_opt)
 * are monotonically DECREASING from top-left to bottom-right, while the
 * top row holds -(atilde_{n-1-j}/atilde_n) * r_n. Consequently, Francis QR
 * (shifting and deflating from the bottom-right) extracts the smallest
 * eigenvalues FIRST without mixing O(r_n) entries into O(r_1) eigenvalues!
 * ========================================================================= */
static int solve_trop_hess_real(int n, const double *an, const double *env, double s_opt, cpx *roots) {
    double *H = (double *)calloc((size_t)n * (size_t)n, sizeof(double));
    if (!H) return -1;
    double lgrn = (env[n - 1] - env[n]) - s_opt;
    if (lgrn > 500.0 || lgrn < -500.0) { free(H); return -1; }
    double rn = exp(lgrn);
    double inv_an = 1.0 / an[n];
    for (int k = 1; k < n; k++) {
        int m = n - k;
        double lg = (env[m - 1] - env[m]) - s_opt;
        if (lg > 500.0 || lg < -500.0) { free(H); return -1; }
        H[k * n + (k - 1)] = exp(lg);
    }
    for (int j = 0; j < n; j++) {
        H[0 * n + j] = -(an[n - 1 - j] * inv_an) * rn;
    }
    int res = hess_qr_real(n, H, roots);
    free(H);
    if (res == 0 && s_opt != 0.0) {
        for (int i = 0; i < n; i++) roots[i] = scale_exp_cpx(roots[i], s_opt);
    }
    return res;
}

static int solve_trop_hess_cpx(int n, const cpx *an, const double *env, double s_opt, cpx *roots) {
    cpx *H = (cpx *)calloc((size_t)n * (size_t)n, sizeof(cpx));
    if (!H) return -1;
    double lgrn = (env[n - 1] - env[n]) - s_opt;
    if (lgrn > 500.0 || lgrn < -500.0) { free(H); return -1; }
    double rn = exp(lgrn);
    for (int k = 1; k < n; k++) {
        int m = n - k;
        double lg = (env[m - 1] - env[m]) - s_opt;
        if (lg > 500.0 || lg < -500.0) { free(H); return -1; }
        H[k * n + (k - 1)] = (cpx){exp(lg), 0.0};
    }
    for (int j = 0; j < n; j++) {
        cpx q = tc_div(an[n - 1 - j], an[n]);
        H[0 * n + j] = (cpx){-q.re * rn, -q.im * rn};
    }
    int res = hess_qr_cpx(n, H, roots);
    free(H);
    if (res == 0 && s_opt != 0.0) {
        for (int i = 0; i < n; i++) roots[i] = scale_exp_cpx(roots[i], s_opt);
    }
    return res;
}

/* At a given depth the sum of degrees is at most n. Cap the number of
 * large levels even on a chain of successive one-root splits. Leaves
 * below degree 65 can finish with at most 63 more levels. */
static int split_budget(int n) {
    int levels = 8;
    while (n > 1) { n = (n + 1) / 2; levels += 2; }
    return levels;
}

/* Recursive tropical solver on log-normalized representation (at[0..n], g[0..n]) */
static int tropical_recurse_real(
    int n, const double *at, const double *g_in, cpx *roots,
    base_real_solver_fn base_solver, void *ctx, TropicalStats *st, int budget
) {
    if (n <= 0) return 0;
    if (n <= 2) {
        cpx a[3] = {{at[0], 0}, {at[1], 0}, {n == 2 ? at[2] : 0, 0}};
        solve_small(n, a, g_in, roots);
        return 0;
    }

    double *y   = (double *)malloc((size_t)(n + 1) * sizeof(double));
    double *env = (double *)malloc((size_t)(n + 1) * sizeof(double));
    int *hull   = (int *)malloc((size_t)(n + 1) * sizeof(int));
    double *an  = (double *)malloc((size_t)(n + 1) * sizeof(double));
    if (!y || !env || !hull || !an) {
        free(y); free(env); free(hull); free(an);
        return -1;
    }

    for (int k = 0; k <= n; k++) {
        double av = fabs(at[k]);
        if (!isfinite(av)) {
            /* In particular, hypot can overflow even when both input
             * components are finite. This is a recoverable range loss. */
            free(y); free(env); free(hull); free(an);
            return POLYROOTS_RANGE_ERROR;
        }
        y[k] = (av > 0.0) ? (g_in[k] + log(av)) : -1e300;
    }
    int num_edges = compute_newton_polygon(n, y, hull, env);
    for (int k = 0; k <= n; k++) {
        an[k] = (at[k] != 0.0) ? scale_exp_real(at[k], g_in[k] - env[k]) : 0.0;
    }

    double phi_star = 0.0;
    double s_opt = find_optimal_log_scale(n, env, &phi_star);
    double kappa_limit = (phi_star > 18.0) ? 250.0 : ((phi_star > 12.0) ? 40.0 : 12.0);

    if (num_edges >= 2 && (budget > 0 || n <= 64)) {
        int cand_d[12];
        double cand_g[12];
        int ncand = split_candidates(n, hull, num_edges, y, env, phi_star, cand_d, cand_g);
        for (int idx = 0; idx < ncand; idx++) {
            int d = cand_d[idx];
            double *u = (double *)malloc((size_t)(d + 1) * sizeof(double));
            double *v = (double *)malloc((size_t)(n - d + 1) * sizeof(double));
            if (!u || !v) { free(u); free(v); break; }
            double kappa = 0.0;
            int status = tropical_factor_real(n, d, an, env, cand_g[idx], kappa_limit, u, v, &kappa);
            if (status == 0) {
                if (st) {
                    st->num_splits++;
                    if (kappa > st->max_kappa_split) st->max_kappa_split = kappa;
                }
                double *gu = (double *)malloc((size_t)(d + 1) * sizeof(double));
                double *gv = (double *)malloc((size_t)(n - d + 1) * sizeof(double));
                if (!gu || !gv) {
                    free(u); free(v); free(gu); free(gv);
                    free(y); free(env); free(hull); free(an);
                    return -1;
                }
                for (int s = 0; s <= d; s++) gu[s] = env[s] - env[d];
                for (int t = 0; t <= n - d; t++) gv[t] = env[d + t];

                free(y); free(env); free(hull); free(an);
                int r1 = tropical_recurse_real(d, u, gu, roots, base_solver, ctx, st, budget - 1);
                int r2 = tropical_recurse_real(n - d, v, gv, roots + d, base_solver, ctx, st, budget - 1);
                free(u); free(v); free(gu); free(gv);
                return (r1 != 0) ? r1 : r2;
            } else {
                if (st) st->num_rejected_splits++;
                free(u); free(v);
            }
        }
    }

    if (st && n > st->max_block_degree) st->max_block_degree = n;

    if (n <= 192 && (n < 72 ? phi_star > 7.0 : phi_star > n)) {
        int hres = solve_trop_hess_real(n, an, env, s_opt, roots);
        if (hres == 0) {
            free(y); free(env); free(hull); free(an);
            return 0;
        }
    }

    double gmax = -1e300;
    for (int k = 0; k <= n; k++) {
        double v = env[k] + s_opt * (double)k;
        if (v > gmax) gmax = v;
    }
    /* Very tall leaves can span more than one side of the binary64
     * exponent range. Leave headroom on both sides for the shell solver. */
    if (phi_star > 680.0) gmax -= fmin(709.0, phi_star - 680.0);
    /* Do not re-round subnormals. A leaf using nearly the entire
     * exponent range can be evaluated directly by the shell solver. */
    if (phi_star > 1410.0) { s_opt = 0.0; gmax = 0.0; }
    double *bal = (double *)malloc((size_t)(n + 1) * sizeof(double));
    if (!bal) {
        free(y); free(env); free(hull); free(an);
        return -1;
    }
    for (int k = 0; k <= n; k++) {
        bal[k] = scale_exp_real(at[k], g_in[k] + s_opt * (double)k - gmax);
    }

    free(y); free(env); free(hull); free(an);
    int res = base_solver(n, bal, roots, ctx);
    free(bal);
    if (res == 0 && s_opt != 0.0) {
        for (int i = 0; i < n; i++) {
            roots[i] = scale_exp_cpx(roots[i], s_opt);
        }
    }
    return res;
}

static int tropical_recurse_cpx(
    int n, const cpx *at, const double *g_in, cpx *roots,
    base_complex_solver_fn base_solver, void *ctx, TropicalStats *st, int budget
) {
    if (n <= 0) return 0;
    if (n <= 2) { solve_small(n, at, g_in, roots); return 0; }

    double *y   = (double *)malloc((size_t)(n + 1) * sizeof(double));
    double *env = (double *)malloc((size_t)(n + 1) * sizeof(double));
    int *hull   = (int *)malloc((size_t)(n + 1) * sizeof(int));
    cpx *an     = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
    if (!y || !env || !hull || !an) {
        free(y); free(env); free(hull); free(an);
        return -1;
    }

    for (int k = 0; k <= n; k++) {
        double av = tc_abs(at[k]);
        if (!isfinite(av)) {
            /* In particular, hypot can overflow even when both input
             * components are finite. This is a recoverable range loss. */
            free(y); free(env); free(hull); free(an);
            return POLYROOTS_RANGE_ERROR;
        }
        y[k] = (av > 0.0) ? (g_in[k] + log(av)) : -1e300;
    }
    int num_edges = compute_newton_polygon(n, y, hull, env);
    for (int k = 0; k <= n; k++) {
        an[k] = (at[k].re != 0.0 || at[k].im != 0.0) ? scale_exp_cpx(at[k], g_in[k] - env[k]) : (cpx){0.0, 0.0};
    }

    double phi_star = 0.0;
    double s_opt = find_optimal_log_scale(n, env, &phi_star);
    double kappa_limit = (phi_star > 18.0) ? 250.0 : ((phi_star > 12.0) ? 40.0 : 12.0);

    if (num_edges >= 2 && (budget > 0 || n <= 64)) {
        int cand_d[12];
        double cand_g[12];
        int ncand = split_candidates(n, hull, num_edges, y, env, phi_star, cand_d, cand_g);
        for (int idx = 0; idx < ncand; idx++) {
            int d = cand_d[idx];
            cpx *u = (cpx *)malloc((size_t)(d + 1) * sizeof(cpx));
            cpx *v = (cpx *)malloc((size_t)(n - d + 1) * sizeof(cpx));
            if (!u || !v) { free(u); free(v); break; }
            double kappa = 0.0;
            int status = tropical_factor_cpx(n, d, an, env, cand_g[idx], kappa_limit, u, v, &kappa);
            if (status == 0) {
                if (st) {
                    st->num_splits++;
                    if (kappa > st->max_kappa_split) st->max_kappa_split = kappa;
                }
                double *gu = (double *)malloc((size_t)(d + 1) * sizeof(double));
                double *gv = (double *)malloc((size_t)(n - d + 1) * sizeof(double));
                if (!gu || !gv) {
                    free(u); free(v); free(gu); free(gv);
                    free(y); free(env); free(hull); free(an);
                    return -1;
                }
                for (int s = 0; s <= d; s++) gu[s] = env[s] - env[d];
                for (int t = 0; t <= n - d; t++) gv[t] = env[d + t];

                free(y); free(env); free(hull); free(an);
                int r1 = tropical_recurse_cpx(d, u, gu, roots, base_solver, ctx, st, budget - 1);
                int r2 = tropical_recurse_cpx(n - d, v, gv, roots + d, base_solver, ctx, st, budget - 1);
                free(u); free(v); free(gu); free(gv);
                return (r1 != 0) ? r1 : r2;
            } else {
                if (st) st->num_rejected_splits++;
                free(u); free(v);
            }
        }
    }

    if (st && n > st->max_block_degree) st->max_block_degree = n;

    if (n <= 192 && (n < 72 ? phi_star > 7.0 : phi_star > n)) {
        int hres = solve_trop_hess_cpx(n, an, env, s_opt, roots);
        if (hres == 0) {
            free(y); free(env); free(hull); free(an);
            return 0;
        }
    }

    double gmax = -1e300;
    for (int k = 0; k <= n; k++) {
        double v = env[k] + s_opt * (double)k;
        if (v > gmax) gmax = v;
    }
    if (phi_star > 680.0) gmax -= fmin(709.0, phi_star - 680.0);
    /* Do not re-round subnormals. A leaf using nearly the entire
     * exponent range can be evaluated directly by the shell solver. */
    if (phi_star > 1410.0) { s_opt = 0.0; gmax = 0.0; }
    cpx *bal = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
    if (!bal) {
        free(y); free(env); free(hull); free(an);
        return -1;
    }
    for (int k = 0; k <= n; k++) {
        bal[k] = scale_exp_cpx(at[k], g_in[k] + s_opt * (double)k - gmax);
    }

    free(y); free(env); free(hull); free(an);
    int res = base_solver(n, bal, roots, ctx);
    free(bal);
    if (res == 0 && s_opt != 0.0) {
        for (int i = 0; i < n; i++) {
            roots[i] = scale_exp_cpx(roots[i], s_opt);
        }
    }
    return res;
}

int tropical_solve_real(
    int n, const double *coeffs, cpx *roots,
    base_real_solver_fn base_solver, void *ctx,
    TropicalStats *stats_out
) {
    TropicalStats st = {0, 0, 0, 0.0};
    /* Strip trailing zeros (roots at infinity) and leading zeros (roots at 0) */
    int hi = n;
    while (hi > 0 && coeffs[hi] == 0.0) hi--;
    int lo = 0;
    while (lo < hi && coeffs[lo] == 0.0) {
        roots[lo] = (cpx){0.0, 0.0};
        lo++;
    }
    int deg = hi - lo;
    if (deg <= 0) {
        if (stats_out) *stats_out = st;
        return 0;
    }
    double *g0 = (double *)calloc((size_t)(deg + 1), sizeof(double));
    if (!g0) return -1;
    int r = tropical_recurse_real(deg, coeffs + lo, g0, roots + lo, base_solver, ctx, &st, split_budget(deg));
    free(g0);
    if (stats_out) *stats_out = st;
    return r;
}

int tropical_solve_complex(
    int n, const cpx *coeffs, cpx *roots,
    base_complex_solver_fn base_solver, void *ctx,
    TropicalStats *stats_out
) {
    TropicalStats st = {0, 0, 0, 0.0};
    int hi = n;
    while (hi > 0 && coeffs[hi].re == 0.0 && coeffs[hi].im == 0.0) hi--;
    int lo = 0;
    while (lo < hi && coeffs[lo].re == 0.0 && coeffs[lo].im == 0.0) {
        roots[lo] = (cpx){0.0, 0.0};
        lo++;
    }
    int deg = hi - lo;
    if (deg <= 0) {
        if (stats_out) *stats_out = st;
        return 0;
    }
    double *g0 = (double *)calloc((size_t)(deg + 1), sizeof(double));
    if (!g0) return -1;
    int r = tropical_recurse_cpx(deg, coeffs + lo, g0, roots + lo, base_solver, ctx, &st, split_budget(deg));
    free(g0);
    if (stats_out) *stats_out = st;
    return r;
}
