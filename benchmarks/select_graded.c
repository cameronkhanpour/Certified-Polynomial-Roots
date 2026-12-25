/* Keep the short solver and its arithmetic identical to the original
 * micro benchmarks. These extra paths apply only to Select. */
#include "micro_trial.c"
#include "select_residual.h"

#ifdef HAVE_MICRO_PRODUCT
/* For z=x+iy use the real recurrence
 * Q_k = a_k + 2x Q_(k+1) - |z|^2 Q_(k+2), p=Q_0-conj(z) Q_1.
 * Repeat for the coefficients k*a_k. Two components in this iteration
 * help avoid stalls. Only the independent sr_check can certify it. */
static inline __attribute__((always_inline)) MicroVec g_add(MicroVec c, MicroVec p, MicroVec q, V u,
                                                            MicroVec v) {
    MicroVec a = micro_term(c, u, p.h, MUL(u, p.l));
    a = micro_term(a, v.h, q.h, FMA(v.h, q.l, MUL(v.l, q.h)));
    return micro_sum(a.h, a.l);
}
static inline __attribute__((always_inline)) void g_jet(int n, const cpx *a, V x, V y, V *pr, V *pi,
                                                        V *dr, V *di) {
    V zero = BROAD(0.), u = x + x;
    MicroVec v = micro_term((MicroVec){zero, zero}, -x, x, zero);
    v = micro_term(v, -y, y, zero);
    MicroVec p = {zero, zero}, q = p, f = p, g = p;
    for (int k = n; k >= 0; k--) {
        V m = BROAD(k), w = BROAD(a[k].re), c = m * w;
        MicroVec r = g_add((MicroVec){w, zero}, p, q, u, v);
        MicroVec e = g_add((MicroVec){c, FMS(m, w, c)}, f, g, u, v);
        q = p;
        p = r;
        g = f;
        f = e;
    }
    *pr = g_add(p, q, (MicroVec){zero, zero}, -x, (MicroVec){zero, zero}).h;
    *pi = y * q.h;
    *dr = g_add(f, g, (MicroVec){zero, zero}, -x, (MicroVec){zero, zero}).h;
    *di = y * g.h;
}

/* On a geometric sequence with step exp(h), adjacent coefficient
 * ratios have these finite-end factors. Estimate h in the interior
 * and use the identity for starting values only. Give close positive
 * or negative roots room to split into complex pairs. */
static int g_start(int n, const cpx *a, double *rx, double *ry, int *pivot) {
    if (!a[0].re || !a[1].re || a[0].im || a[1].im) return 0;
    int negative = a[0].re < 0., alternate = (a[1].re < 0.) != negative;
    for (int j = 0; j <= n; j++) {
        double v = a[j].re;
        if (a[j].im || !v || (v < 0.) != (negative ^ (alternate & (j & 1)))) return 0;
    }
    int k = n / 4;
    double h = (log(fabs(a[k + 1].re / a[k].re)) - log(fabs(a[n - k].re / a[n - k - 1].re))) /
               (n - 2 * k - 1);
    if (!(h >= .025 && h <= .19)) return 0;
    double shift = fmax(.025, fmin(.43, 3. * (.2 - h)));
    if (h >= .135) shift = .025;
    double edge[TINY_MAX + 1], q = exp(-h), power = 1.;
    for (int j = 1; j <= n; j++) {
        power *= q;
        edge[j] = 1. - power;
    }
    double prev = 0.;
    *pivot = 0;
    for (int j = 0; j < n; j++) {
        double ratio = -a[j].re / a[j + 1].re;
        if (!(fabs(ratio) > prev && fabs(ratio) >= 0x1p-140 && fabs(ratio) <= 0x1p140)) return 0;
        prev = fabs(ratio);
        double r = ratio * (edge[n - j] / edge[j + 1]);
        int off = j < n / 2 ? j : n - j - 1;
        double angle = shift * (1. - exp(-(off + 1) * .09));
        if (j & 1) angle = -angle;
        rx[j] = r * cos(angle);
        ry[j] = r * sin(angle);
        if (fabs(r) < 1.) *pivot = j + 1;
    }
    return 1;
}

static int g_try(int n, const cpx *a, cpx *z) {
    double x[TINY_MAX], y[TINY_MAX];
    int pivot, index[TINY_MAX + 8], active = n;
    if (n < 24 || n > TINY_MAX || !g_start(n, a, x, y, &pivot)) return 0;
    for (int i = 0; i < n; i++) index[i] = i;
    for (int i = n; i < n + 8; i++) index[i] = 0;
    cpx rev[TINY_MAX + 1], c[TINY_MAX + 1];
    double pk = 0.;
    for (int i = 0; i <= n; i++) pk = fmax(pk, fabs(a[i].re));
    int exponent;
    frexp(pk, &exponent);
    int scale = exponent > 400 ? exponent - 375 : 0;
    for (int i = 0; i <= n; i++) rev[n - i] = c[i] = (cpx){scalbn(a[i].re, -scale), 0.};
    for (int it = 0; it < 24 && active; it++) {
        int live = 0, nextpivot = 0;
        for (int base = 0; base < active;) {
            int outer = base >= pivot;
            int rem = (outer ? active : pivot) - base;
            __mmask8 good = rem >= 8 ? 255 : (1u << rem) - 1;
            __m256i id = _mm256_loadu_si256((__m256i *)(index + base));
            V u = _mm512_mask_i32gather_pd(BROAD(1.), good, id, x, 8);
            V v = _mm512_mask_i32gather_pd(BROAD(0.), good, id, y, 8);
            V sr = BROAD(0.), si = BROAD(0.);
            for (int j = 0; j < n; ++j) {
                V dx = u - BROAD(x[j]), dy = v - BROAD(y[j]);
                V rr = FMA(dx, dx, dy * dy);
                V inv = _mm512_rcp14_pd(_mm512_max_pd(rr, BROAD(0x1p-500)));
                sr = FMA(dx, inv, sr);
                si = FNMA(dy, inv, si);
            }
            V r2 = FMA(u, u, v * v), xx = u, yy = v, pr, pi, dr, di;
            if (outer) {
                V inv = BROAD(1.) / r2;
                xx = u * inv;
                yy = -v * inv;
            }
            g_jet(n, outer ? rev : c, xx, yy, &pr, &pi, &dr, &di);
            if (outer) {
                dr = FMS(BROAD(n), pr, dr);
                di = FMS(BROAD(n), pi, di);
            }
            V tmp = FMS(u, pr, v * pi);
            pi = FMA(u, pi, v * pr);
            pr = tmp;
            dr = FMA(si, pi, FNMA(sr, pr, dr));
            di = FNMA(si, pr, FNMA(sr, pi, di));
            V inv = BROAD(1.) / FMA(dr, dr, di * di);
            V dx = FMA(pr, dr, pi * di) * inv, dy = FMS(pi, dr, pr * di) * inv;
            V moved = FMA(dx, dx, dy * dy);
            __mmask8 next = good & _mm512_cmp_pd_mask(moved, BROAD(0x1p-96) * r2, _CMP_GT_OQ);
            _mm512_mask_i32scatter_pd(x, good, id, u - dx, 8);
            _mm512_mask_i32scatter_pd(y, good, id, v - dy, 8);
            _mm512_mask_compressstoreu_epi32(index + live, next, _mm512_castsi256_si512(id));
            live += __builtin_popcount((unsigned)next);
            if (!outer) nextpivot = live;
            base += rem < 8 ? rem : 8;
        }
        active = live;
        pivot = nextpivot;
    }
    for (int i = 0; i < n; i++) z[i] = (cpx){x[i], y[i]};
    return active == 0;
}
#endif

int polyroots_graded(int n, const cpx *a, cpx *z, double tol, PolyRootsBounds *b, double *location) {
#ifdef HAVE_MICRO_PRODUCT
    if (a && z && !(_mm_getcsr() & 0xe040u) && g_try(n, a, z) &&
        sr_check(n, a, z, tol, b, location))
        return 0;
#else
    (void)n;
    (void)a;
    (void)z;
    (void)tol;
    (void)b;
    (void)location;
#endif
    return POLYROOTS_NOT_VERIFIED;
}
