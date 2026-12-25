#ifndef POLYROOTS_ARC_VECTOR_H
#define POLYROOTS_ARC_VECTOR_H

/* Shared double-double butterflies. The verifier uses explicit FMA
 * products and bounds every stage. The numerical proposal grid uses
 * the same transform solely to choose candidates. */
#if defined(__AVX2__) && !defined(POLYROOTS_ARC_SCALAR)
#include <immintrin.h>
#if defined(__AVX512F__) && !defined(POLYROOTS_ARC_AVX2)
/* Win64 callers of out-of-line helpers can supply an aggregate argument
 * at only 16-byte alignment. Never require a 64- or 32-byte-aligned
 * temporary for an ArcVec passed by value. */
#if defined(POLYROOTS_ORDER_ONLY) && defined(_WIN32) && defined(__GNUC__)
typedef __m512d_u ArcV;
#else
typedef __m512d ArcV;
#endif
#define ARC_LANES 8
#define arc_load _mm512_loadu_pd
#define arc_store _mm512_storeu_pd
#define arc_fma _mm512_fmadd_pd
#define arc_broadcast _mm512_set1_pd
#else
#if defined(POLYROOTS_ORDER_ONLY) && defined(_WIN32) && defined(__GNUC__)
typedef __m256d_u ArcV;
#else
typedef __m256d ArcV;
#endif
#define ARC_LANES 4
#define arc_load _mm256_loadu_pd
#define arc_store _mm256_storeu_pd
#define arc_fma _mm256_fmadd_pd
#define arc_broadcast _mm256_set1_pd
#endif
#else
typedef double ArcV;
#define ARC_LANES 1
#define arc_load(p) (*(p))
#define arc_store(p,x) (*(p)=(x))
#define arc_fma fma
#define arc_broadcast(x) (x)
#endif

typedef struct { ArcV h, l; } ArcPair;
typedef struct { ArcPair r, i; } ArcVec;
typedef struct { double *rh, *rl, *ih, *il; } ArcArray;

typedef struct {
    ArcArray x, y, z, w, odd;
    int *reverse, length, rate;
    double *data, *samples;
} ArcPlan;

static inline ArcPair arc_sum(ArcV x, ArcV y) {
    ArcV z = x+y, u = z-x;
    return (ArcPair){z, (x-(z-u))+(y-u)};
}

/* The last three operations can lose part of the correction when
 * cancellation makes s.h smaller than l. Charge that loss explicitly.
 * The inverse output uses full TwoSum before becoming coefficients. */
static inline ArcPair arc_add(ArcPair a, ArcPair b) {
    ArcPair s = arc_sum(a.h, b.h);
    ArcV l = s.l + (a.l + b.l), h = s.h+l;
    return (ArcPair){h,l-(h-s.h)};
}

static inline ArcPair arc_neg(ArcPair x) {
    return (ArcPair){-x.h, -x.l};
}

static inline ArcPair arc_mul(ArcPair a, ArcPair b) {
    ArcV p = a.h*b.h;
    ArcV e = arc_fma(a.h,b.h,-p);
    return (ArcPair){p,arc_fma(a.h,b.l,arc_fma(a.l,b.h,e))};
}

static inline ArcVec arc_times(ArcVec a, ArcVec b) {
    return (ArcVec){arc_add(arc_mul(a.r,b.r), arc_neg(arc_mul(a.i,b.i))),
                    arc_add(arc_mul(a.r,b.i), arc_mul(a.i,b.r))};
}

static inline ArcVec arc_get(ArcArray a, int i) {
    return (ArcVec){{arc_load(a.rh+i), arc_load(a.rl+i)},
                    {arc_load(a.ih+i), arc_load(a.il+i)}};
}

static inline void arc_put(ArcArray a, int i, ArcVec z) {
    arc_store(a.rh+i,z.r.h);
    arc_store(a.rl+i,z.r.l);
    arc_store(a.ih+i,z.i.h);
    arc_store(a.il+i,z.i.l);
}

static inline ArcArray arc_array(double *x, int n) {
    return (ArcArray){x, x+n, x+2*n, x+3*n};
}

#if ARC_LANES > 1
static inline ArcV arc_lane(ArcV x, int h, int high) {
    /* Duplicate one side of each butterfly across both outputs. */
#if ARC_LANES == 8
    __m512i index = _mm512_set_epi64(7,6,5,4,3,2,1,0);
    index = _mm512_andnot_si512(_mm512_set1_epi64(h), index);
    return _mm512_permutexvar_pd(_mm512_or_si512(index,_mm512_set1_epi64(high)),x);
#else
    if (h == 1) return high ? _mm256_permute4x64_pd(x,0xf5) : _mm256_permute4x64_pd(x,0xa0);
    return high ? _mm256_permute4x64_pd(x,0xee) : _mm256_permute4x64_pd(x,0x44);
#endif
}

static inline ArcVec arc_side(ArcVec v, int h, int high) {
    return (ArcVec){{arc_lane(v.r.h,h,high),arc_lane(v.r.l,h,high)},
                    {arc_lane(v.i.h,h,high),arc_lane(v.i.l,h,high)}};
}
#endif

#if defined(POLYROOTS_PRODUCT)
enum { VI_DIT, VI_ODD, VI_DIF, VI_LATTICE, VI_LATTICE_DIF };
static int vi_layers(ArcArray, ArcArray, int, int, double);

#endif
static void arc_layers(ArcArray w, ArcArray x, int n) {
#if defined(POLYROOTS_PRODUCT)
    if (vi_split(n) && vi_layers(w, x, n, VI_DIT, 0.)) return;
#endif
    for (int h = ARC_LANES; h < n; h *= 2)
        for (int j = 0; j < n; j += 2*h)
            for (int k = 0; k < h; k += ARC_LANES) {
                ArcVec a = arc_get(x,j+k);
                ArcVec b = arc_times(arc_get(x,j+k+h),arc_get(w,h+k));
                arc_put(x,j+k,(ArcVec){arc_add(a.r,b.r),arc_add(a.i,b.i)});
                arc_put(x,j+k+h,(ArcVec){arc_add(a.r,arc_neg(b.r)),
                                          arc_add(a.i,arc_neg(b.i))});
            }
}

static void arc_fft(const ArcPlan *p, ArcArray x, int n) {
#if ARC_LANES > 1
    /* First and second layers have only 1 and i as twiddles.
     * Fold the negative output into the lane signs exactly. */
    ArcVec w1 = arc_get(p->w,p->length), w2 = arc_get(p->w,p->length+ARC_LANES);
    for (int i = 0; i < n; i += ARC_LANES) {
        ArcVec v = arc_get(x,i);
        ArcVec a = arc_side(v,1,0), b = arc_side(v,1,1);
        b.r.h *= w1.r.h; b.r.l *= w1.r.h;
        b.i.h *= w1.r.h; b.i.l *= w1.r.h;
        v = (ArcVec){arc_add(a.r,b.r),arc_add(a.i,b.i)};
        a = arc_side(v,2,0); b = arc_side(v,2,2);
        ArcVec t = {{b.r.h*w2.r.h-b.i.h*w2.i.h,b.r.l*w2.r.h-b.i.l*w2.i.h},
                    {b.i.h*w2.r.h+b.r.h*w2.i.h,b.i.l*w2.r.h+b.r.l*w2.i.h}};
        arc_put(x,i,(ArcVec){arc_add(a.r,t.r),arc_add(a.i,t.i)});
    }
#if ARC_LANES == 8
    ArcVec w4 = arc_get(p->w,p->length+3*ARC_LANES);
    for (int i = 0; i < n; i += ARC_LANES) {
        ArcVec v = arc_get(x,i), a = arc_side(v,4,0);
        ArcVec b = arc_times(arc_side(v,4,4),w4);
        arc_put(x,i,(ArcVec){arc_add(a.r,b.r),arc_add(a.i,b.i)});
    }
#endif
#endif
    arc_layers(p->w,x,n);
}

#endif
