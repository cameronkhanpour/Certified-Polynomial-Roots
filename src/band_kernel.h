#ifndef POLYROOTS_BAND_KERNEL_H
#define POLYROOTS_BAND_KERNEL_H

/* Extend a centered, twice-sampled polynomial to the missing half-grid.
 * Every row is periodic, with BAND_ORDER initialized slots on each side.
 * All multiplication and accumulation below is lane by lane.
 */
#include <stdint.h>
#include "band_weights.h"

#if ARC_LANES == 8 && defined(__AVX512IFMA__) && defined(__AVX512DQ__) && !defined(POLYROOTS_NO_IFMA)
#define POLYROOTS_BAND_IFMA
#define BAND_DEFECT 0x1p-89
typedef __m512i BandDigit;

/* Use two signed digits biased by 2^50. The sum of two corresponding
 * stored digits is always nonnegative and strictly less than 2^52. */
static inline void band_digits(const double *hi, const double *lo, int64_t *a, int64_t *b, int m,
                               double scale) {
    ArcV factor = arc_broadcast(0x1p49 / scale);
    BandDigit bias = _mm512_set1_epi64(INT64_C(1) << 50);
    for (int j = 0; j < m; j += 8) {
        ArcV x = arc_load(hi + j) * factor;
        ArcV h = _mm512_roundscale_pd(x, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        ArcV l = ((x - h) + arc_load(lo + j) * factor) * arc_broadcast(0x1p50);
        _mm512_storeu_si512(a + j, _mm512_add_epi64(bias, _mm512_cvtpd_epi64(h)));
        _mm512_storeu_si512(b + j, _mm512_add_epi64(bias, _mm512_cvtpd_epi64(l)));
    }
    memcpy(a - BAND_ORDER, a + m - BAND_ORDER, sizeof(int64_t) * BAND_ORDER);
    memcpy(a + m, a, sizeof(int64_t) * BAND_ORDER);
    memcpy(b - BAND_ORDER, b + m - BAND_ORDER, sizeof(int64_t) * BAND_ORDER);
    memcpy(b + m, b, sizeof(int64_t) * BAND_ORDER);
}

static inline BandDigit band_pair(const int64_t *a, int j) {
    return _mm512_add_epi64(_mm512_loadu_si512(a - j), _mm512_loadu_si512(a + 1 + j));
}

typedef struct {
    BandDigit hi, lo, tail;
} BandSum;

static inline BandSum band_step(BandSum s, const int64_t *a, const int64_t *b, int j) {
    BandDigit head = band_pair(a, j), tail = band_pair(b, j);
    BandDigit x = _mm512_set1_epi64(band_weights[j].a);
    BandDigit y = _mm512_set1_epi64(band_weights[j].b);
    s.hi = _mm512_madd52hi_epu64(s.hi, head, x);
    s.lo = _mm512_madd52lo_epu64(s.lo, head, x);
    s.lo = _mm512_madd52hi_epu64(s.lo, head, y);
    s.tail = _mm512_madd52hi_epu64(s.tail, tail, x);
    return s;
}

static inline ArcPair band_finish_sum(BandSum p, BandSum q, double scale) {
    BandDigit h = _mm512_sub_epi64(p.hi, q.hi), l = _mm512_sub_epi64(p.lo, q.lo);
    BandDigit t = _mm512_sub_epi64(p.tail, q.tail);
    l = _mm512_add_epi64(l, _mm512_slli_epi64(t, 2));
    h = _mm512_sub_epi64(h, _mm512_set1_epi64(BAND_BIAS_HIGH));
    l = _mm512_sub_epi64(l, _mm512_set1_epi64(BAND_BIAS_LOW));
    h = _mm512_add_epi64(h, _mm512_srai_epi64(l, 52));
    l = _mm512_and_si512(l, _mm512_set1_epi64((INT64_C(1) << 52) - 1));
    return arc_sum(_mm512_cvtepi64_pd(h) * arc_broadcast(0x1p-49 * scale),
                   _mm512_cvtepi64_pd(l) * arc_broadcast(0x1p-101 * scale));
}

static void band_component(const double *hi, const double *lo, double *u, double *v,
                           double *scratch, int m, double scale) {
    int64_t *a = (int64_t *)(void *)scratch + BAND_ORDER, *b = a + m + 2 * BAND_ORDER;
    band_digits(hi, lo, a, b, m, scale);
    for (int i = 0; i < m; i += 8) {
        BandSum p = {0}, q = {0};
        for (int j = 0; j < BAND_ORDER; j += 2) {
            p = band_step(p, a + i, b + i, j);
            q = band_step(q, a + i, b + i, j + 1);
        }
        ArcPair z = band_finish_sum(p, q, scale);
        arc_store(u + i, z.h);
        arc_store(v + i, z.l);
    }
}
#else
#define BAND_DEFECT 0x1p-86
static inline ArcPair band_dot(ArcPair s, ArcPair x, ArcPair y) {
    ArcV p = x.h * y.h, err = arc_fma(x.h, y.h, -p);
    ArcPair r = arc_sum(s.h, p);
    r.l = s.l + ((r.l + err) + (x.h * y.l + x.l * y.h));
    return r;
}

static void band_component(const double *hi, const double *lo, double *u, double *v,
                           double *scratch, int m, double scale) {
    (void)scratch;
    (void)scale;
    for (int i = 0; i < m; i += ARC_LANES) {
        ArcPair sum = {0};
        for (int j = 0; j < BAND_ORDER; ++j) {
            ArcPair f = {arc_broadcast(band_weights[j].high), arc_broadcast(band_weights[j].low)};
            sum = band_dot(sum, (ArcPair){arc_load(hi + i - j), arc_load(lo + i - j)}, f);
            sum = band_dot(sum, (ArcPair){arc_load(hi + i + 1 + j), arc_load(lo + i + 1 + j)}, f);
        }
        ArcPair z = arc_sum(sum.h, sum.l);
        arc_store(u + i, z.h);
        arc_store(v + i, z.l);
    }
}
#endif

static void band_radii(const double *r, double *out, int m, double scale) {
    ArcV dust = arc_broadcast(BAND_DEFECT * scale), pad = arc_broadcast(ARC_PAD);
    for (int i = 0; i < m; i += ARC_LANES) {
        ArcV a = dust, b = arc_broadcast(0.);
        for (int j = 0; j < BAND_ORDER; j += 2) {
            a = arc_fma(arc_broadcast(band_weights[j].high),
                        arc_load(r + i - j) + arc_load(r + i + 1 + j), a);
            b = arc_fma(arc_broadcast(-band_weights[j + 1].high),
                        arc_load(r + i - j - 1) + arc_load(r + i + 2 + j), b);
        }
        arc_store(out + i, pad * (a + b));
    }
}

#endif
