/* Strict binary64 product-plus-add for the disk certificates.
 *
 * Some Windows libm builds lose bits in fma(a,b,-(a*b)). That is
 * precisely the residual a compensated product must retain. Use the
 * native instruction when enabled. The alternative below rounds the
 * exact real result, including at the subnormal boundary. It assumes
 * round-to-nearest-even and does not try to reproduce exception flags.
 */
#ifndef CERTIFIED_ROOTS_STRICT_FMA_H
#define CERTIFIED_ROOTS_STRICT_FMA_H
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

#if (defined(__FMA__) || defined(__ARM_FEATURE_FMA) || defined(__aarch64__)) &&                    \
    !defined(CERTIFIED_ROOTS_SOFT_FMA)
#define strict_fma fma
#elif defined(__SIZEOF_INT128__)

typedef __uint128_t Wide;
_Static_assert(sizeof(double) == sizeof(uint64_t) && DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024,
               "binary64 required");

static inline uint64_t ieee_bits(double v) {
    uint64_t w;
    memcpy(&w, &v, sizeof(w));
    return w;
}
static inline double ieee_value(uint64_t w) {
    double v;
    memcpy(&v, &w, sizeof(v));
    return v;
}

/* Decompose a finite nonzero magnitude as M * 2^(e-52). */
static inline uint64_t significand53(uint64_t w, int *e) {
    const uint64_t one_bit = UINT64_C(1) << 52;
    uint64_t m = w & (one_bit - 1);
    int E = (int)((w >> 52) & 2047);
    if (E) {
        *e = E - 1023;
        return m | one_bit;
    }
    int shift = __builtin_clzll(m) - 11;
    *e = -1022 - shift;
    return m << shift;
}

/* Shift the term of smaller magnitude. Bit 0 records any discarded
 * nonzero suffix. The other term has at least 15 trailing zero bits. */
static inline Wide align_sticky(Wide m, unsigned shift) {
    if (!shift)
        return m;
    if (shift >= 128)
        return 1;
    return (m >> shift) | ((m << (128 - shift)) != 0);
}

static inline double strict_fma(double a, double b, double c) {
    const uint64_t negbit = UINT64_C(1) << 63;
    const uint64_t infbits = UINT64_C(2047) << 52;
    uint64_t x = ieee_bits(a), y = ieee_bits(b), z = ieee_bits(c);
    uint64_t u = x & ~negbit, v = y & ~negbit, w = z & ~negbit;
    if (u >= infbits || v >= infbits || !u || !v)
        return a * b + c;
    if (w >= infbits)
        return c;
    if (!w)
        return a * b;

    int i, j, k;
    uint64_t ax = significand53(u, &i), by = significand53(v, &j);
    uint64_t cz = significand53(w, &k);
    Wide p = (Wide)ax * by;
    int extra = (int)(p >> 105);
    int e = i + j + extra;
    p <<= 16 - extra;
    Wide q = (Wide)cz << 68;
    if (e > k)
        q = align_sticky(q, (unsigned)(e - k));
    if (k > e) {
        p = align_sticky(p, (unsigned)(k - e));
        e = k;
    }
    uint64_t sign = (x ^ y) & negbit;
    Wide r;
    if (sign == (z & negbit))
        r = p + q;
    else if (p > q)
        r = p - q;
    else if (q > p) {
        r = q - p;
        sign ^= negbit;
    } else
        return 0.;

    uint64_t high = (uint64_t)(r >> 64);
    int top = high ? 127 - __builtin_clzll(high) : 63 - __builtin_clzll((uint64_t)r);
    int exp = e + top - 120;
    if (exp > 1023)
        return ieee_value(sign | infbits);
    if (exp < -1075)
        return ieee_value(sign);
    int out_exp = exp < -1022 ? -1022 : exp;
    int drop = top - 52 + (out_exp - exp);
    uint64_t m;
    if (drop <= 0)
        m = (uint64_t)(r << -drop);
    else {
        Wide half = (Wide)1 << (drop - 1);
        Wide rem = r & ((half << 1) - 1);
        m = (uint64_t)(r >> drop);
        m += rem > half || (rem == half && (m & 1));
    }
    /* The significand includes the implicit leading bit. A rounding
     * carry produces the next exponent, possibly infinity. */
    return ieee_value(sign | (((uint64_t)(out_exp + 1022) << 52) + m));
}
#else
#error "disk certification requires a fused instruction or 128-bit integers"
#endif
#endif
