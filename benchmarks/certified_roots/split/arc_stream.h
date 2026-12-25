/* Rounded forward differences on either half of one arc.
 * Translation only needs signed shifts and additions. All stored integers
 * have the common scale 2^100 and lane j has the extra scale G^j.
 * The scalar loop defines the same calculation as the optional vector loop. */
#ifndef CERTIFIED_ROOTS_ARC_STREAM_H
#define CERTIFIED_ROOTS_ARC_STREAM_H
enum { STREAM_LIMIT=32 };

static int arc_start(wide *a, const wide *poly, int d, int h, int c, int sign) {
    const wide cap=(wide)1<<112;
    a[0]=poly[d];
    for (int j=1;j<=STREAM_LIMIT;j++) a[j]=0;
    for (int k=d-1;k>=0;k--) {
        /* Multiplication of a Newton expansion by sign*u/H, using
         * u binom(u,j) = j binom(u,j)+(j+1)binom(u,j+1). */
        for (int j=d-k;j>0;j--) {
            int v=sign*j;
            a[j]=((v*a[j])>>h)+((v*a[j-1])>>c);
            if (a[j]<-cap || a[j]>cap) return 0;
        }
        a[0]=poly[k];
    }
    return 1;
}

static int arc_scalar(fixed *out, wide *a, wide *b, int degree, int shift,
                      int count, int sign) {
    for (int i=0;i<count;i++) {
        if ((sign>0 || i) && !store(out+sign*i,a[0],b[0])) return 0;
        for (int j=0;j<degree;j++) {
            a[j]+=a[j+1]>>shift;
            b[j]+=b[j+1]>>shift;
        }
    }
    return 1;
}

#if defined(__x86_64__) && defined(__GNUC__) && !defined(CERTIFIED_ROOTS_NO_AVX2) && !defined(CERTIFIED_ROOTS_NO_ARC_SIMD)
#include <immintrin.h>
#define ARC_SIMD 1
#define ARC_TARGET __attribute__((target("avx512f,avx512vbmi2")))
static inline wide arc_wide(uint64_t lo, int64_t hi) {
    return (wide)hi*((wide)1<<64)+lo;
}

/* Each group contains four pairs of signed 128-bit differences. A shift
 * across limbs combines an unsigned low shift with an arithmetic high shift.
 * The carry mask is calculated by comparing the old and new low limbs. */
ARC_TARGET static inline __attribute__((always_inline))
int arc_vectors(fixed *out, const wide *a, const wide *b, int shift,
                int count, int sign, int groups) {
    __m512i lo[9],hi[9];
    const __m512i amount=_mm512_set1_epi64(shift);
    const __m512i minus=_mm512_set1_epi64(-1);
    for (int j=0;j<groups;j++) {
        uint64_t l[8],h[8];
        for (int k=0;k<4;k++) {
            l[2*k]=(uint64_t)a[4*j+k];
            l[2*k+1]=(uint64_t)b[4*j+k];
            h[2*k]=(uint64_t)(a[4*j+k]>>64);
            h[2*k+1]=(uint64_t)(b[4*j+k]>>64);
        }
        lo[j]=_mm512_loadu_si512(l);
        hi[j]=_mm512_loadu_si512(h);
    }
    lo[groups]=hi[groups]=_mm512_setzero_si512();
    for (int i=0;i<count;i++) {
        if (sign>0 || i) {
            __m128i l=_mm512_castsi512_si128(lo[0]);
            __m128i h=_mm512_castsi512_si128(hi[0]);
            wide x=arc_wide((uint64_t)_mm_cvtsi128_si64(l),_mm_cvtsi128_si64(h));
            wide y=arc_wide((uint64_t)_mm_extract_epi64(l,1),_mm_extract_epi64(h,1));
            if (!store(out+sign*i,x,y)) return 0;
        }
        for (int j=0;j<groups;j++) {
            __m512i u=_mm512_alignr_epi64(lo[j+1],lo[j],2);
            __m512i v=_mm512_alignr_epi64(hi[j+1],hi[j],2);
            __m512i low=_mm512_add_epi64(lo[j],_mm512_shrdv_epi64(u,v,amount));
            __mmask8 carry=_mm512_cmplt_epu64_mask(low,lo[j]);
            __m512i high=_mm512_add_epi64(hi[j],_mm512_srav_epi64(v,amount));
            lo[j]=low;
            hi[j]=_mm512_mask_sub_epi64(high,carry,high,minus);
        }
    }
    return 1;
}

ARC_TARGET static int arc_vector(fixed *out, const wide *a, const wide *b, int d,
                                int shift, int count, int sign) {
#define GROUPS(k) if (d < 4*(k)) return arc_vectors(out,a,b,shift,count,sign,k)
    GROUPS(2);
    GROUPS(3);
    GROUPS(4);
    GROUPS(5);
    GROUPS(6);
    GROUPS(7);
    GROUPS(8);
#undef GROUPS
    return 0;
}
#endif

static int arc_stream(fixed *out, const wide *x, const wide *y, int d,
                      int h, int count, int need, int vector) {
    if (h<3 || need<1 || need>96 || count<64) return 0;
    wide tail=0, budget=(wide)1<<(100-need);
    while (d>0) {
        wide u=x[d]<0?-x[d]:x[d],v=y[d]<0?-y[d]:y[d];
        if (tail+u+v>(budget>>12)) break;
        tail+=u+v;
        d--;
    }
    if (d>=STREAM_LIMIT || (((wide)2*d+((wide)1<<h))<<8)>budget) return 0;
    int half=count/2, kind=1;
    for (int sign=1;sign>=-1;sign-=2) {
        int span=sign>0?count-half:half+1;
        wide a[STREAM_LIMIT+1],b[STREAM_LIMIT+1];
        int c=1;
        while (!arc_start(a,x,d,h,c,sign) || !arc_start(b,y,d,h,c,sign))
            if (++c>2) return 0;
#ifdef ARC_SIMD
        if (vector) {
            if (!arc_vector(out+half,a,b,d,h-c,span,sign)) return 0;
            kind=2;
            continue;
        }
#else
        (void)vector;
#endif
        if (!arc_scalar(out+half,a,b,d,h-c,span,sign)) return 0;
    }
    return kind;
}
#endif
