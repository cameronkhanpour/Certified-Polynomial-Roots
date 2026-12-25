#ifndef POLYROOTS_SWEEP_LANE_H
#define POLYROOTS_SWEEP_LANE_H

/* Packet evaluation for the single central Taylor grid. The direction
 * estimate only chooses a grid cell. Recompute each small angle with
 * its actual twiddle, including the twiddle's phase correction. */
#include "sweep_outer.h"

#define STREAM_INLINE static inline __attribute__((always_inline))
STREAM_INLINE ProposalVec stream_angle(ProposalVec x, ProposalVec y, ProposalVec r) {
    ProposalVec xx = _mm512_abs_pd(x), yy = _mm512_abs_pd(y);
    ProposalVec lo = _mm512_min_pd(xx, yy), hi = _mm512_max_pd(xx, yy);
    ProposalVec u = lo / (hi + r), t = u * u;
    ProposalVec p = prop_fma(t, prop_fill(.04707349575122414), prop_fill(-.08456193618332734));
    p = prop_fma(t, p, prop_fill(.11040489367853096));
    p = prop_fma(t, p, prop_fill(-.14281588785241553));
    p = prop_fma(t, p, prop_fill(.19999883857072315));
    p = prop_fma(t, p, prop_fill(-.33333332097617846));
    p = prop_fma(t, p, prop_fill(.9999999999783992)) * (u + u);
    p = _mm512_mask_sub_pd(p, _mm512_cmp_pd_mask(yy, xx, _CMP_GT_OQ), prop_fill(TWO_PI * .25), p);
    p = _mm512_mask_sub_pd(p, _mm512_cmp_pd_mask(x, prop_fill(0.), _CMP_LT_OQ),
                           prop_fill(TWO_PI * .5), p);
    return _mm512_mask_sub_pd(p, _mm512_cmp_pd_mask(y, prop_fill(0.), _CMP_LT_OQ), prop_fill(0.),
                              p);
}

/* atanh((r^2-1)/(r^2+1)), with extra terms for short polynomials.
 * Keep both product residuals near r=1. For a point farther out the
 * approximate radius serves only to select the separate evaluation. */
STREAM_INLINE ProposalVec stream_log(ProposalVec x, ProposalVec y, int n) {
    ProposalVec a = _mm512_abs_pd(x), b = _mm512_abs_pd(y);
    ProposalVec u = _mm512_max_pd(a, b), v = _mm512_min_pd(a, b);
    ProposalVec yy = v * v, one = prop_fill(1.);
    ProposalVec h = prop_fma(u, u, yy - one) + ((yy - (one + (yy - one))) + prop_fms(v, v, yy));
    ProposalVec w = h / (prop_fill(2.) + h), t = w * w;
    ProposalVec p = prop_fill(1. / 9);
    if (n < 1024) {
        p = prop_fma(t, prop_fill(1. / 21), prop_fill(1. / 19));
        p = prop_fma(t, p, prop_fill(1. / 17));
        p = prop_fma(t, p, prop_fill(1. / 15));
        p = prop_fma(t, p, prop_fill(1. / 13));
        p = prop_fma(t, p, prop_fill(1. / 11));
        p = prop_fma(t, p, prop_fill(1. / 9));
    } else if (n < 4096) {
        p = prop_fma(t, prop_fill(1. / 13), prop_fill(1. / 11));
        p = prop_fma(t, p, prop_fill(1. / 9));
    }
    p = prop_fma(t, p, prop_fill(1. / 7));
    p = prop_fma(t, p, prop_fill(1. / 5));
    p = prop_fma(t, p, prop_fill(1. / 3));
    return w * prop_fma(t, p, one);
}

STREAM_INLINE void stream_pack(const CoverShell *s, int n, const int *id, const cpx *z, int *qs,
                               double *rs, double *as) {
    __m256i idx = _mm256_slli_epi32(_mm256_loadu_si256((const __m256i *)id), 1);
    ProposalVec x = _mm512_i32gather_pd(idx, (const double *)z, 8);
    ProposalVec y = _mm512_i32gather_pd(idx, (const double *)z + 1, 8);
    ProposalVec r = _mm512_sqrt_pd(prop_fma(x, x, y * y));
    int N = s->N;
    ProposalVec t = prop_fma(stream_angle(x, y, r), prop_fill(N / TWO_PI), prop_fill(N + .5));
    __m256i q = _mm256_and_si256(_mm512_cvttpd_epi32(t), _mm256_set1_epi32(N - 1));
    __m256i j = _mm256_slli_epi32(q, 1);
    ProposalVec a = _mm512_i32gather_pd(j, (const double *)s->twiddles, 8);
    ProposalVec b = _mm512_i32gather_pd(j, (const double *)s->twiddles + 1, 8);
    ProposalVec bias = _mm512_i32gather_pd(q, s->bias, 8);
    ProposalVec u = x * b;
    ProposalVec cr = prop_fms(y, a, u) - prop_fms(x, b, u);
    ProposalVec dt = prop_fma(x, a, y * b);
    ProposalVec w = cr / dt, sq = w * w;
    ProposalVec p = prop_fma(sq, prop_fill(1. / 9), prop_fill(-1. / 7));
    p = prop_fma(sq, p, prop_fill(1. / 5));
    p = prop_fma(sq, p, prop_fill(-1. / 3));
    p = prop_fma(sq, p, prop_fill(1.));
    prop_store(rs, stream_log(x, y, n) * prop_fill(s->half_L));
    prop_store(as, prop_fma(p, w, bias) * prop_fill(s->half_L));
    _mm256_storeu_si256((__m256i *)qs, q);
}
#undef STREAM_INLINE

/* The scratch area holds three n-element index arrays. The first
 * fills from opposite ends with outside and sensitive central points,
 * respectively. Compact remaining outside points without touching the
 * latter. A forwarded point has its value AND derivative replaced. */
static int stream_eval(int n, const cpx *a, const double *logs, AnnularCover *cover, int count,
                       const int *ids, const cpx *z, int modes, cpx *v, cpx *d, double *eb,
                       double *de, int *other, LagFamily *family) {
    CoverShell *s = cover->shells + cover_find_shell(cover, 0.);
    if (count < 16 || !s->batch || !s->materialized || s->tilted || !s->bias || !s->extra)
        return eval_active_cover(n, a, logs, cover, count, ids, z, modes, v, d, eb, de);
    int tail = count, len = 0;

    double lead = (n >= 1024 ? 2.e-5 : 1.e-4) * (n + 1) * s->bnorm;
    double limit = lead * lead;
#if defined(POLYROOTS_SWEEP)
    /* One flag per active point. The serial compaction preserves the
     * exact order of requests for the more accurate outer evaluation. */
    int *flag = other + n;
    #pragma omp parallel for schedule(static) if(count >= 2048)
#endif
    for (int k = 0; k < count; k += 8) {
        int q[8];
        double x[8], y[8];
        /* A partial last packet reuses preceding, valid indices and
         * consumes only the new suffix. */
        int rem = count - k >= 8 ? 8 : count - k;
        stream_pack(s, n, ids + (rem == 8 ? k : count - 8), z, q, x, y);
        for (int j = 8 - rem; j < 8; j++) {
#if defined(POLYROOTS_SWEEP)
            int pos = k + j + rem - 8, i = ids[pos];
            flag[pos] = 0;
#else
            int i = ids[k + j + rem - 8];
#endif
            if (!(fabs(x[j]) <= CENTRAL_SPAN)) {
#if defined(POLYROOTS_SWEEP)
                flag[pos] = 1;
#else
                other[len++] = i;
#endif
                continue;
            }
            cpx t = {x[j], y[j]};
            double r = fabs(t.re);
            int m = modes;
            if (r > 4.) {
                int extra = (int)(r - 3.) * 2;
                m += extra < s->extra ? extra : s->extra;
            }
            int refl = s->real && q[j] > s->N / 2;
            if (refl) {
                q[j] = s->N - q[j];
                t.im = -t.im;
            }
            const cpx *g = s->grids + (size_t)q[j] * grid_width(s);
            cpx p, dp;
            grid_eval(g, (m + 3) & -4, t, &p, &dp);
            if (refl) {
                p.im = -p.im;
                dp.im = -dp.im;
            }
            v[i] = p;
            d[i] = (cpx){s->kc * p.re + s->half_L * dp.re, s->kc * p.im + s->half_L * dp.im};
            if (modes == MAX_MODES) {
                double b = limit;
                if (r > 4.) b *= exp(2. * r) / (1 + 4. * r);
                double d2 = fc_abs2(d[i]);
                if (d2 < b && (d2 < 2.5e-11 * b || fc_abs2(p) * n * n < .0625 * d2))
#if defined(POLYROOTS_SWEEP)
                    flag[pos] = -1;
#else
                    other[--tail] = i;
#endif
            }
        }
#if defined(POLYROOTS_SWEEP)
    }
    for (int k = 0; k < count; ++k) {
        if (flag[k] > 0) other[len++] = ids[k];
        if (flag[k] < 0) other[--tail] = ids[k];
#endif
    }
    int preserved = len, *sides = other + 2 * n;
    if (modes == MAX_MODES) memcpy(sides, other, (size_t)len * sizeof(*other));
    if (len) len = family_try(family, n, a, s, len, other, z, v, d);
    if (len && !ep_side(n, a, len, other, z, modes, v, d, other + n)) {
        if (tail < count)
            memmove(other + len, other + tail, (size_t)(count - tail) * sizeof(*other));
        len += count - tail;
        tail = 0;
    } else {
        if (modes == MAX_MODES) {
            int quota = 64 * n;
            double b = 1.e-6 * s->bnorm * s->bnorm / (n + 1.);
            for (int j = 0; j < preserved; j++) {
                int i = sides[j];
                double u = fabs(fc_abs2(z[i]) - 1.);
                if (fc_abs2(d[i]) * u * u * u < b * 8. &&
                    !family_refine(family, n, a, z[i], v + i, d + i, &quota))
                    other[--tail] = i;
            }
        }
        len = count - tail;
    }
    return !len || eval_active_cover(n, a, logs, cover, len, other + tail, z, modes, v, d, eb, de);
}
#endif
