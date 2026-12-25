/* Include from lanes.c only, with CERTIFIED_ROOTS_BYTE and AVX512. */
#ifndef CERTIFIED_ROOTS_BYTE_LANE_SIMD_H
#define CERTIFIED_ROOTS_BYTE_LANE_SIMD_H

static inline J random8(Tape tape, U seed, U at) {
    (void)seed;
    return _mm512_cvtepu8_epi64(_mm_loadl_epi64((const __m128i *)(tape->bytes + at)));
}

static inline J round_eight(Acc a, Tape tape, U seed, U at) {
    J offset = _mm512_slli_epi64(random8(tape, seed, at), REST - 31);
    J m = ADD(ADD(a.mid, HI(a.lo)), offset);
    J base = ADD(a.hi, HI(m));
    const J test = EACH((I)255 << (REST - 31));
    unsigned tied = _mm512_cmpeq_epi64_mask(_mm512_and_si512(m, test), test);
    if (__builtin_expect(tied != 0, 0)) {
        U low[8];
        /* Only the bottom 54 bits participate. The entry discarded by
         * the first arithmetic shift is included in every comparison. */
        WRITE(low, ADD(a.lo, _mm512_slli_epi64(a.mid, 31)));
        unsigned up = 0;
        do {
            unsigned j = __builtin_ctz(tied);
            up |= (unsigned)(((low[j] & TAILMASK) + suffix(tape, at + j)) >> REST) << j;
            tied &= tied - 1;
        } while (tied);
        base = _mm512_mask_add_epi64(base, (__mmask8)up, base, EACH(1));
    }
    return base;
}
#endif
