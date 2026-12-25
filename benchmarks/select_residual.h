/* Triple residuals at independently scaled points. Use interpolation
 * against the proposed factors, not a derivative bound on the input.
 * Included by select_graded.c. */
#ifndef POLYROOTS_SELECT_RESIDUAL_H
#define POLYROOTS_SELECT_RESIDUAL_H
#ifdef HAVE_MICRO_PRODUCT

#define SR_INLINE static inline __attribute__((always_inline))
typedef struct {
    V h, m, t;
} ResidualTriple;

/* Carry the rounding residuals of both additions and both products
 * into the second row. The third row receives all second-row errors.
 * No magnitude ordering of the three rows is assumed. */
SR_INLINE ResidualTriple sr_update(V c, V x, ResidualTriple p, V y, ResidualTriple q) {
    V a = x * p.h, b = y * q.h;
    MicroVec sum = micro_sum(a, b), high = micro_sum(c, sum.h);
    V u = x * p.m, v = y * q.m;
    MicroVec pair = micro_sum(u, v);
    MicroVec one = micro_sum(FMS(x, p.h, a), FMS(y, q.h, b));
    MicroVec two = micro_sum(sum.l, high.l);
    MicroVec cross = micro_sum(one.h, two.h), mid = micro_sum(pair.h, cross.h);
    V low = FMA(x, p.t, y * q.t);
    low = low + (FMS(x, p.m, u) + FMS(y, q.m, v));
    low = low + ((pair.l + cross.l) + (one.l + two.l));
    return (ResidualTriple){high.h, mid.h, low + mid.l};
}
SR_INLINE V sr_bound(ResidualTriple v) {
    MicroVec a = micro_sum(v.h, v.m), b = micro_sum(a.l, v.t);
    MicroVec c = micro_sum(a.h, b.h);
    return _mm512_abs_pd(c.h) + (_mm512_abs_pd(c.l) + _mm512_abs_pd(b.l));
}

/* g(w)=2^(-t) p(2^h w), 1/4 <= |w| < 3/4.  Choose t by the
 * largest shifted input component. Both exponents are small integers
 * represented exactly in binary64. */
SR_INLINE V sr_residual(int n, const cpx *a, V x, V y, V h, V t, V rad) {
    V zero = BROAD(0.), mass = zero;
    ResidualTriple p = {zero, zero, zero}, q = p;
    V e = BROAD(n) * h - t;
    for (int j = n; j >= 0; j--, e = e - h) {
        V r = _mm512_scalef_pd(BROAD(a[j].re), e);
        V i = _mm512_scalef_pd(BROAD(a[j].im), e);
        ResidualTriple v = sr_update(r, x, p, -y, q);
        q = sr_update(i, x, q, y, p);
        p = v;
        mass = FMA(rad, mass, _mm512_abs_pd(r) + _mm512_abs_pd(i));
    }
    return (sr_bound(p) + sr_bound(q)) + FMA(BROAD(0x1p-108), mass, BROAD(0x1p-940));
}

static int sr_check(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *b,
                    double *location) {
    if ((_mm_getcsr() & 0xe040u) || n < 1 || n > TINY_MAX || !a || !z || !(0. < tol && tol < 1.))
        return 0;
    double ex[TINY_MAX + 1], x[TINY_MAX + 8], y[TINY_MAX + 8];
    for (int j = 0; j <= n; j++) {
        if (!isfinite(a[j].re) || !isfinite(a[j].im)) return 0;
        double w = fmax(fabs(a[j].re), fabs(a[j].im));
        if (!w && (j == 0 || j == n)) return 0;
        ex[j] = w ? (double)ilogb(w) : -1.e6;
    }
    for (int j = 0; j < n; j++) {
        x[j] = z[j].re;
        y[j] = z[j].im;
        if (!(fabs(x[j]) <= 0x1p160 && fabs(y[j]) <= 0x1p160 &&
              (fabs(x[j]) >= 0x1p-160 || fabs(y[j]) >= 0x1p-160)))
            return 0;
    }
    double lead = ldexp(fmax(fabs(a[n].re), fabs(a[n].im)), -(int)ex[n]);
    V total = BROAD(0.), peak = total, one = BROAD(1.);
    for (int i = 0; i < n; i += 8) {
        int len = n - i;
        __mmask8 valid = len >= 8 ? 255 : (1u << len) - 1;
        V u = _mm512_mask_loadu_pd(one, valid, x + i);
        V v = _mm512_maskz_loadu_pd(valid, y + i);
        V h = _mm512_getexp_pd(_mm512_max_pd(_mm512_abs_pd(u), _mm512_abs_pd(v))) + BROAD(2.);
        V t = BROAD(ex[0]);
        for (int j = 1; j <= n; j++) t = _mm512_max_pd(t, FMA(BROAD(j), h, BROAD(ex[j])));
        V r = _mm512_scalef_pd(u, -h), s = _mm512_scalef_pd(v, -h);
        V rad = _mm512_sqrt_pd(FMA(r, r, s * s));
        V num = sr_residual(n, a, r, s, h, t, rad);
        V gap = BROAD(DBL_MAX), prod = one, e = BROAD(0.);
        for (int j = 0; j < n; j++) {
            V dx = u - BROAD(x[j]), dy = v - BROAD(y[j]);
            V d = FMA(dx, dx, dy * dy);
            unsigned k = (unsigned)(j - i);
            __mmask8 use = (k < 8 ? (unsigned)~(1u << k) : 255u) & valid;
            V w = _mm512_mask_mov_pd(one, use, d);
            gap = _mm512_mask_min_pd(gap, use, d, gap);
            /* Restrict EVERY factor before multiplying. */
            if (_mm512_cmp_pd_mask(w, BROAD(0x1p-440), _CMP_NGE_UQ)) return 0;
            prod = prod * w;
            if (j & 1) {
                e = e + _mm512_getexp_pd(prod);
                prod = _mm512_getmant_pd(prod, _MM_MANT_NORM_1_2, _MM_MANT_SIGN_src);
            }
        }
        e = e + _mm512_getexp_pd(prod);
        V mant = _mm512_getmant_pd(prod, _MM_MANT_NORM_1_2, _MM_MANT_SIGN_src);
        V k = _mm512_floor_pd(BROAD(.5) * e);
        __mmask8 odd = _mm512_cmp_pd_mask(k + k, e, _CMP_LT_OQ);
        V den = BROAD(lead) * rad * _mm512_sqrt_pd(_mm512_mask_add_pd(mant, odd, mant, mant));
        V ratio = _mm512_scalef_pd(num / den, t - BROAD(ex[n]) - h - k);
        ratio = FMA(BROAD(1. + 0x1p-24), ratio, BROAD(0x1p-970));
        V dist = BROAD(32. * n) * ratio * _mm512_scalef_pd(rad, h);
        __mmask8 ok = _mm512_cmp_pd_mask(ratio, BROAD(0x1p-38), _CMP_LE_OQ) &
                      _mm512_cmp_pd_mask(dist, _mm512_sqrt_pd(gap), _CMP_LE_OQ);
        if ((ok & valid) != valid) return 0;
        total = _mm512_mask_add_pd(total, valid, total, ratio);
        peak = _mm512_mask_max_pd(peak, valid, peak, ratio);
    }
    double q = (1. + 0x1p-24) * (n + 1) * _mm512_reduce_add_pd(total);
    if (!(q < .5)) return 0;
    double limit = (1. + 0x1p-24) * q / (1. - q);
    if (!(limit <= tol)) return 0;
    if (b) *b = (PolyRootsBounds){limit, limit, -13, -24};
    if (location) *location = 8. * _mm512_reduce_max_pd(peak);
    return 1;
}
#undef SR_INLINE
#endif

int polyroots_check_residual(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *b,
                        double *location) {
#ifdef HAVE_MICRO_PRODUCT
    if (sr_check(n, a, z, tol, b, location)) return 0;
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
#endif
