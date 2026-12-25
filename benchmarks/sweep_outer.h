#ifndef POLYROOTS_SWEEP_OUTER_H
#define POLYROOTS_SWEEP_OUTER_H

/* A dyadic family of damped endpoint expansions. Proposal arithmetic
 * only. Nothing here accepts a candidate or bounds its backward error.
 *
 * This header is included only by the eight-lane sweep.
 */
enum { FAMILY_ORDER = 32, FAMILY_EDGE = 2048, FAMILY_START = 4096 };
typedef struct {
    int n0, levels, tried, reverse_len;
    cpx *reverse;
    double r0;
    cpx *g[16][2];
} LagFamily;
static void family_end(LagFamily *f) {
    for (int k = 0; k < 16; k++)
        for (int t = 0; t < 2; t++) free(f->g[k][t]);
    free(f->reverse);
    *f = (LagFamily){0};
}

/* Eight independent recurrences supply one row each. Transpose so
 * each Fourier fold can load eight orders for one coefficient. */
static inline __attribute__((always_inline)) void scatter_weights(double *row, ProposalVec *a) {
    ProposalVec u[8], v[8];
    for (int k = 0; k < 8; k += 2) {
        u[k] = _mm512_unpacklo_pd(a[k], a[k + 1]);
        u[k + 1] = _mm512_unpackhi_pd(a[k], a[k + 1]);
    }
    for (int k = 0; k < 8; k += 4)
        for (int i = 0; i < 2; i++) {
            v[k + i] = _mm512_permutex2var_pd(u[k + i], _mm512_setr_epi64(0, 1, 8, 9, 4, 5, 12, 13),
                                              u[k + i + 2]);
            v[k + i + 2] = _mm512_permutex2var_pd(
                u[k + i], _mm512_setr_epi64(2, 3, 10, 11, 6, 7, 14, 15), u[k + i + 2]);
        }
    for (int k = 0; k < 4; k++) {
        prop_store(row + 8 * k, _mm512_shuffle_f64x2(v[k], v[k + 4], 0x44));
        prop_store(row + 8 * k + 32, _mm512_shuffle_f64x2(v[k], v[k + 4], 0xee));
    }
}
/* exp(-r*j) L_m^(-1)(2*r*j). At level l use row 2^l*j, also
 * for the reversed coefficients. The table is temporary. */
static void family_weights(int stride, double r, double *buf) {
    double term[8], inv[FAMILY_ORDER];
    for (int k = 0; k < 8; k++) term[k] = exp(-r * k);
    for (int k = 0; k < FAMILY_ORDER; k++) inv[k] = 1. / (k + 1.);
#if defined(POLYROOTS_SWEEP)
    #pragma omp parallel for schedule(static) if(stride >= 8192)
#endif
    for (int j = 0; j < stride; j += 8) {
        ProposalVec x = _mm512_setr_pd(j + 0, j + 1, j + 2, j + 3, j + 4, j + 5, j + 6, j + 7) *
                        prop_fill(2. * r);
        ProposalVec a = prop_load(term) * prop_fill(exp(-r * j)), b = prop_fill(0.);
        for (int m = 0; m < FAMILY_ORDER; m += 8) {
            ProposalVec v[8];
            for (int t = m; t < m + 8; t++) {
                v[t - m] = a;
                ProposalVec q =
                    prop_fms(prop_fill(t * 2.) - x, a, prop_fill(t - 1.) * b) * prop_fill(inv[t]);
                b = a;
                a = q;
            }
            scatter_weights(buf + (size_t)stride * m + 8 * j, v);
        }
    }
}
static inline __attribute__((always_inline)) void
family_fold(int n, const cpx *a, int real, int rev, int stride, const double *w, int level, int N,
            const int *perm, const cpx *mid, SweepColumn *tmp, cpx *out) {
    for (int m = 0; m < FAMILY_ORDER; m += real ? 16 : 8) {
        const double *f = w + (size_t)stride * m;
#if defined(POLYROOTS_SWEEP)
        #pragma omp parallel for schedule(static) if(N >= 2048)
#endif
        for (int j = 0; j < N; j++) {
            ProposalVec r = prop_fill(0.), i = r;
            for (int k = j; k <= (n >> level); k += N) {
                int index = 8 * (k << level);
                cpx c = a[rev ? n - k : k];
                ProposalVec u = prop_load(f + index), v = u;
                if (real) {
                    ProposalVec high = prop_load(f + index + 8 * stride);
                    v = _mm512_permutex2var_pd(u, _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15),
                                               high);
                    u = _mm512_permutex2var_pd(u, _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14),
                                               high);
                }
                r = prop_fma(u, prop_fill(c.re), r);
                i = prop_fma(v, prop_fill(real ? c.re : c.im), i);
            }
            SweepColumn *p = tmp + perm[j];
            prop_store(p->r, r);
            prop_store(p->i, i);
        }
        sweep_fft(N, tmp, mid);
        if (real)
#if defined(POLYROOTS_SWEEP)
            #pragma omp parallel for schedule(static) if(N >= 4096)
#endif
            for (int j = 0; j <= N / 2; j++)
                sweep_unpack(out + (size_t)j * FAMILY_ORDER + m, tmp + j, tmp + ((-j) & (N - 1)));
        else
#if defined(POLYROOTS_SWEEP)
            #pragma omp parallel for schedule(static) if(N >= 4096)
#endif
            for (int j = 0; j < N; j++)
                sweep_interleave(out + (size_t)j * FAMILY_ORDER + m, prop_load(tmp[j].r),
                                 prop_load(tmp[j].i));
    }
}
/* Use levels of ratio two. A partial allocation can leave the
 * coarsest grids missing. Record only levels with both directions. */
static void family_setup(LagFamily *f, int n, const cpx *a, const CoverShell *sh) {
    int N = 8;
    f->tried = 1;
    if (n < FAMILY_START) return;
    f->r0 = 3. * CENTRAL_SPAN / (n + 1.);
    while (N * f->r0 < 8.) N *= 2;
    if (N > sh->N) return;
    f->n0 = N;
    int stride = (n + 8) & -8;
    double *w = malloc((size_t)FAMILY_ORDER * stride * sizeof(*w));
    int *perm = malloc((size_t)N * sizeof(*perm));
    cpx *mid = malloc((size_t)N * sizeof(*mid));
    SweepColumn *tmp = malloc((size_t)N * sizeof(*tmp));
    if (!w || !perm || !mid || !tmp) goto done;
    family_weights(stride, f->r0, w);
    for (int k = 0; k < 16 && N >= 32 && (n >> k) >= FAMILY_EDGE; k++, N /= 2) {
        int jump = sh->N / N;
        perm[0] = 0;
        for (int j = 1; j < N; j++) perm[j] = perm[j / 2] / 2 + (j & 1) * (N / 2);
        for (int j = 0; j < N / 2; j++) mid[j] = sh->twiddles[j * jump];
        for (int sign = 0; sign < 2; sign++) {
            cpx *out = f->g[k][sign] =
                malloc((size_t)(sh->real ? N / 2 + 1 : N) * FAMILY_ORDER * sizeof(cpx));
            if (!out) goto done;
            if (sh->real) family_fold(n, a, 1, sign, stride, w, k, N, perm, mid, tmp, out);
            else
                family_fold(n, a, 0, sign, stride, w, k, N, perm, mid, tmp, out);
        }
        f->levels++;
    }
done:
    free(w);
    free(perm);
    free(mid);
    free(tmp);
}
/* y=z inside or 1/z outside. At log distance s about r use
 * t=(s-r-i*theta)/(s+r-i*theta). Convert d/dt to y*d/dy, reversing
 * it and adding the leading power for the outer endpoint. Compact
 * the unused targets in place and return their number. */
static int family_try(LagFamily *f, int n, const cpx *a, const CoverShell *sh, int count, int *ids,
                      const cpx *z, cpx *v, cpx *d) {
    if (!f->tried && count >= 16) family_setup(f, n, a, sh);
    if (!f->levels) return count;
    int len = 0;
    for (int j = 0; j < count; j++) {
        int i = ids[j];
        double r2 = fc_abs2(z[i]);
        if (!(r2 > 0x1p-24 && r2 < 0x1p24)) {
            ids[len++] = i;
            continue;
        }
        int rev = r2 > 1.;
        double ax = fmax(fabs(z[i].re), fabs(z[i].im)), ay = fmin(fabs(z[i].re), fabs(z[i].im));
        double yy = ay * ay;
        double h = polyroots_product_difference(ax, ax, 1. - yy) + (yy - (1. + (yy - 1.))) +
                   polyroots_product_error(ay, ay, yy);
        double s = fabs(half_log(h, 1));
        int k = 0;
        double r = f->r0;
        while (k < f->levels && 3. * s > 4. * r) {
            r *= 2.;
            k++;
        }
        if (k >= f->levels || !(s >= .65 * r)) {
            ids[len++] = i;
            continue;
        }
        int N = f->n0 >> k, step = sh->N / N;
        cpx y = {z[i].re, rev ? -z[i].im : z[i].im};
        double angle = proposal_phase(y, sqrt(r2));
        int q = (int)(N + .5 + angle * (N / TWO_PI)) & (N - 1);
        cpx w = sh->twiddles[q * step];
        double lo = y.re * w.im;
        double cr = polyroots_product_difference(y.im, w.re, lo) - polyroots_product_error(y.re, w.im, lo);
        double theta = short_angle(cr, y.re * w.re + y.im * w.im) + sh->bias[q * step];
        int refl = sh->real && q > N / 2;
        if (refl) {
            q = N - q;
            theta = -theta;
        }
        cpx t = fc_div((cpx){s - r, -theta}, (cpx){s + r, -theta});
        cpx h0 = {1. - t.re, -t.im}, u = fc_mul(h0, h0);
        double inv = (rev ? .5 : -.5) / r;
        u.re *= inv;
        u.im *= inv;
        cpx p, dp;
        grid_eval(f->g[k][rev] + (size_t)q * FAMILY_ORDER, FAMILY_ORDER, t, &p, &dp);
        dp = fc_mul(u, dp);
        if (rev) dp = fc_add(dp, (cpx){n * p.re, n * p.im});
        if (refl) {
            p.im = -p.im;
            dp.im = -dp.im;
        }
        v[i] = p;
        d[i] = dp;
    }
    return len;
}

enum { EP_LEVELS = 32, EP_LIMIT = 120 };

/* Evaluate the remaining short series in either orientation. */
static inline __attribute__((always_inline)) void ep8(const cpx *a, int len, int n, int sign,
                                                      int step, int *id, int w, const cpx *z,
                                                      cpx *v, cpx *d) {
    double tx[8] = {0.}, ty[8] = {0.}, dx[8], dy[8];
    for (int j = 0; j < w; j++) {
        cpx y = z[id[j]];
        if (sign) {
            double t = 1. / fc_abs2(y);
            y = (cpx){y.re * t, -y.im * t};
        }
        tx[j] = y.re;
        ty[j] = y.im;
    }
    ProposalVec x = prop_load(tx), y = prop_load(ty);
    const cpx *b = a + sign * n;
    ProposalVec r = prop_fill(b[len * step].re), i = prop_fill(b[len * step].im), u = prop_fill(0.),
                t = u;
    for (int k = len - 1; k >= 0; k--) {
        cpx c = b[k * step];
        ProposalVec dr = prop_fma(-t, y, prop_fma(x, u, r));
        t = prop_fma(u, y, prop_fma(x, t, i));
        u = dr;
        dr = prop_fma(-i, y, prop_fma(r, x, prop_fill(c.re)));
        i = prop_fma(r, y, prop_fma(i, x, prop_fill(c.im)));
        r = dr;
    }
    ProposalVec dr = u * x - t * y, di = u * y + t * x;
    prop_store(tx, r);
    prop_store(ty, i);
    if (sign) {
        dr = prop_fill(n) * r - dr;
        di = prop_fill(n) * i - di;
    }
    prop_store(dx, dr);
    prop_store(dy, di);
    for (int j = 0; j < w; j++) {
        v[id[j]] = (cpx){tx[j], ty[j]};
        d[id[j]] = (cpx){dx[j], dy[j]};
    }
}
/* Group similar truncation lengths before the packet Horner pass.
 * Spend at most EP_LIMIT*n vector iterations per sweep. On a miss
 * the ordinary cover redoes the entire unused subset. */
static int ep_side(int n, const cpx *a, int len, const int *other, const cpx *z, int modes, cpx *v,
                   cpx *d, int *links) {
    int head[EP_LEVELS][2], upper[EP_LEVELS][2];
    for (int j = 0; j < EP_LEVELS; j++)
        for (int w = 0; w < 2; w++) {
            head[j][w] = -1;
            upper[j][w] = 0;
        }
    double order = modes == MAX_MODES ? 46. : modes == 24 ? 32. : 21.;
    int quota = EP_LIMIT * n;
    for (int j = 0; j < len; j++) {
        int i = other[j];
        double r = fc_abs2(z[i]);
        if (!(r > 0x1p-260 && r < 0x1p260)) return 0;
        int sign = r > 1.;
        double u = .5 * fabs(log(r));
        int h = (u * n <= order) ? n : 1 + (int)(order / u);
        int b = 0;
        int x = h;
        while (x > 4 && b + 2 < EP_LEVELS - 1) {
            x = (x + 1) / 2;
            b += 2;
        }
        b += (x == 4);
        links[j] = head[b][sign];
        head[b][sign] = j;
        if (h > upper[b][sign]) upper[b][sign] = h;
    }
    for (int b = 0; b < EP_LEVELS; b++)
        for (int sign = 0; sign < 2; sign++) {
            int degree = upper[b][sign];
            int j = head[b][sign];
            while (j >= 0) {
                int id[8], w = 0;
                while (j >= 0 && w < 8) {
                    id[w++] = other[j];
                    j = links[j];
                }
                quota -= degree;
                if (quota < 0) return 0;
                if (sign) ep8(a, degree, n, 1, -1, id, w, z, v, d);
                else
                    ep8(a, degree, n, 0, 1, id, w, z, v, d);
            }
        }
    return 1;
}
/* A far target can still have a weak derivative. Restore compensated
 * arithmetic for that case. The reciprocal point is rounded, so also
 * undo its leading displacement in the value. A failed upgrade sends
 * the target back to the ordinary cover. */
static int family_refine(LagFamily *f, int n, const cpx *a, cpx z, cpx *v, cpx *d, int *quota) {
    double s2 = log(fc_abs2(z));
    if (!(fabs(s2) < 100.)) return 0;
    int length = fabs(s2) * n <= 168. ? n : 1 + (int)(168. / fabs(s2));
    if (length > *quota) return 0;
    *quota -= length;
    if (s2 <= 0.) {
        proposal_compensated(length + 1, 0, a, z, v, d);
        return 1;
    }
    if (!f->reverse) f->reverse = malloc(((size_t)n + 1) * sizeof(cpx));
    if (!f->reverse) return 0;
    for (int j = f->reverse_len; j <= length; j++) f->reverse[j] = a[n - j];
    if (length >= f->reverse_len) f->reverse_len = length + 1;
    cpx y = fc_div((cpx){1., 0.}, z);
    cpx e = dd_hi(dd_minus(dd_times(dd_z(y), dd_z(z)), dd_z((cpx){1., 0.})));
    proposal_compensated(length + 1, 0, f->reverse, y, v, d);
    *v = fc_sub(*v, fc_mul(*d, e));
    *d = fc_sub((cpx){n * v->re, n * v->im}, *d);
    return 1;
}
#endif
