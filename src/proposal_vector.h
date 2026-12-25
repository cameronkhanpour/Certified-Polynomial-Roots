#ifndef POLYROOTS_PROPOSAL_VECTOR_H
#define POLYROOTS_PROPOSAL_VECTOR_H

/* Optional kernels for *proposals* in the globally checked solver.
 * No error estimates from these functions are used as certificates.
 * The portable path uses the original scalar kernels. */
#if defined(__AVX2__) && defined(__FMA__) && defined(__GNUC__) && !defined(POLYROOTS_PROPOSAL_SCALAR)
#include <immintrin.h>
#define POLYROOTS_HAVE_PROPOSAL_SIMD 1

#if defined(__AVX512F__) && !defined(POLYROOTS_PROPOSAL_AVX2)
typedef __m512d ProposalVec;
#define PROPOSAL_WIDTH 8
#define prop_fill  _mm512_set1_pd
#define prop_load  _mm512_loadu_pd
#define prop_store _mm512_storeu_pd
#define prop_fma   _mm512_fmadd_pd
#define prop_fms   _mm512_fmsub_pd
#define prop_sum   _mm512_reduce_add_pd
#else
typedef __m256d ProposalVec;
#define PROPOSAL_WIDTH 4
#define prop_fill  _mm256_set1_pd
#define prop_load  _mm256_loadu_pd
#define prop_store _mm256_storeu_pd
#define prop_fma   _mm256_fmadd_pd
#define prop_fms   _mm256_fmsub_pd
static inline double prop_sum(ProposalVec x) {
    __m128d s = _mm_add_pd(_mm256_castpd256_pd128(x), _mm256_extractf128_pd(x,1));
    return _mm_cvtsd_f64(s) + _mm_cvtsd_f64(_mm_unpackhi_pd(s,s));
}
#endif

/* Direct Cauchy interactions in a leaf. Mask out zero distances (in
 * particular the target itself) and unused points in the last vector.
 * The input arrays have a zero-padded tail of at least one vector. */
static inline cpx proposal_near(int n, const double *x, const double *y, cpx z) {
    ProposalVec re = prop_fill(0), im = prop_fill(0);
    ProposalVec xx = prop_fill(z.re), yy = prop_fill(z.im);
    for (int k = 0; k < n; k += PROPOSAL_WIDTH) {
        ProposalVec dx = xx-prop_load(x+k), dy = yy-prop_load(y+k);
        ProposalVec r = dx*dx + dy*dy;
#if PROPOSAL_WIDTH == 8
        __mmask8 mask = _mm512_cmp_pd_mask(r,prop_fill(DBL_MIN),_CMP_GE_OQ);
        if (n-k < 8) mask &= (1u << (n-k))-1;
        ProposalVec w = _mm512_maskz_rcp14_pd(mask,r);
        w *= prop_fill(2)-r*w;
#else
        ProposalVec mask = _mm256_cmp_pd(r,prop_fill(DBL_MIN),_CMP_GE_OQ);
        if (n-k < 4)
            mask = _mm256_and_pd(mask,_mm256_cmp_pd(_mm256_set_pd(3,2,1,0),
                                                     prop_fill(n-k),_CMP_LT_OQ));
        ProposalVec denom = _mm256_blendv_pd(prop_fill(1),r,mask);
        ProposalVec w = _mm256_and_pd(mask,prop_fill(1)/denom);
#endif
        re += w*dx;
        im -= w*dy;
    }
    return (cpx){prop_sum(re),prop_sum(im)};
}

#endif
#endif
