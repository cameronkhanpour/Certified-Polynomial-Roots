/* Modular forward differences for Taylor polynomials on consecutive integers.
 * Interleaved x,y. Each coordinate uses m unsigned limbs, low word first.
 * Keep the top two limbs of the value. Each emitted signed coordinate is
 * proved to fit in the pre-truncation range by the caller. */
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#if defined(_WIN32)
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

static inline void increment(uint64_t *a, const uint64_t *b, size_t m) {
    uint64_t carry = 0;
    for (size_t i = 0; i < m; ++i) {
        uint64_t u = a[i] + b[i], v = u + carry;
        carry = (u < a[i]) | (v < u);
        a[i] = v;
    }
}

static void expand(uint64_t *state, uint64_t *out, size_t count, size_t order, size_t m) {
    for (size_t i = 0; i < count; ++i) {
        memcpy(out, state + m - 2, 16);
        memcpy(out + 2, state + 2*m - 2, 16);
        out += 4;
        if (i + 1 < count)
            for (size_t k = 0; k < 2*(order-1); ++k)
                increment(state + k*m, state + (k+2)*m, m);
    }
}

/* One private writable state array per arc. The caller owns both buffers. */
EXPORT int certified_roots_arc_expand(uint64_t *state, uint64_t *out, size_t count, size_t order, size_t m) {
    if (!state || !out || !count || !order || m < 2 || m > 128 ||
        count > SIZE_MAX/32 || order > SIZE_MAX/(16*m)) return 0;
    switch (m) {
#define SPECIALIZE(L) case L: expand(state, out, count, order, L); break
        SPECIALIZE(2); SPECIALIZE(3); SPECIALIZE(4); SPECIALIZE(5);
        SPECIALIZE(6); SPECIALIZE(7); SPECIALIZE(8); SPECIALIZE(9); SPECIALIZE(10);
#undef SPECIALIZE
        default: expand(state, out, count, order, m);
    }
    return 1;
}
