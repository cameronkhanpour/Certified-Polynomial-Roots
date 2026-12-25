/* Finite 4 x 3 x 5 grid. Every interior leaf has 32 inputs and 60
 * complex outputs. The Python compiler supplies rigorously rounded
 * columns and their mixed power sums. The fast path uses neither a
 * floating-point transform nor an unbounded exact product to find
 * carries. */
#include <math.h>
#include <stdint.h>
#include <string.h>

#if defined(__AVX512IFMA__) && !defined(CERTIFIED_ROOTS_PORTABLE)
#include <immintrin.h>
#define IFMA
#endif
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
enum { BLOCK = 32, SITES = 60, MIXED = 10, MOD = 257 };
typedef uint64_t Word;
typedef struct {
    double x, y;
} Point;
typedef struct {
    Word lo, hi;
} Pair;
typedef struct {
    Word v[4];
} Residue;
typedef struct {
    Word v[3];
} Triple;
typedef struct {
    Word v[8];
} Product;
#define MASK ((UINT64_C(1) << 52) - 1)

/* Return a*b + c + d exactly. The upper bound is 2^128-1. */
static inline Pair multiply(Word a, Word b, Word c, Word d) {
#if defined(__SIZEOF_INT128__) && !defined(CERTIFIED_ROOTS_FORCE_LIMBS)
    __uint128_t p = (__uint128_t)a * b + c + d;
    return (Pair){(Word)p, (Word)(p >> 64)};
#else
    const Word lo = UINT32_MAX;
    Word a0 = a & lo, b0 = b & lo, a1 = a >> 32, b1 = b >> 32;
    Word l = a0 * b0, t = a1 * b0 + (l >> 32), u = a0 * b1 + (t & lo);
    Word h = a1 * b1 + (t >> 32) + (u >> 32);
    l = (u << 32) | (l & lo);
    l += c;
    h += l < c;
    l += d;
    h += l < d;
    return (Pair){l, h};
#endif
}

static inline int low_bit(Word bits) {
#if defined(__GNUC__)
    return __builtin_ctzll(bits);
#else
    int i = 0;
    while (!(bits & 1)) {
        bits >>= 1;
        ++i;
    }
    return i;
#endif
}

/* The minimal denominator is part of the final dyadic convention. */
static int denominator(double x) {
    Word b;
    memcpy(&b, &x, sizeof(b));
    int e = (int)((b >> 52) & 2047u);
    Word m = (b & MASK) | ((Word)(e != 0) << 52);
    return m ? (e ? 1075 - e : 1074) - low_bit(m) : 0;
}

/* Choose a common binary shift t. A real energy estimate is used to
 * choose the first trial. Only integer bounds authorize the lift. */
static int scale(const Point *a, int real, Pair *x, int32_t *rx, int *places, int *t, int allow_short) {
    int columns = real ? BLOCK : 2 * BLOCK;
    double energy = 0.;
    int p = 0, live = 0;
    for (int j = 0; j < BLOCK; ++j) {
        double u = a[j].x, v = a[j].y;
        if (!isfinite(u) || !isfinite(v) || (real && v != 0.))
            return -1;
        live |= u != 0. || v != 0.;
        int b = denominator(u);
        if (b > p)
            p = b;
        if (!real) {
            b = denominator(v);
            if (b > p)
                p = b;
        }
        energy += u * u + v * v;
    }
    *places = p;
    if (!live)
        return 0;
    if (!(energy > 0x1p-900 && energy < 0x1p150))
        return 1;
    int e;
    frexp(energy, &e);
    int shift = 76 - (e + (e > 0)) / 2;
    if (scalbn(energy, 2 * shift - 152) > .74)
        --shift;
    if ((!allow_short && shift < p) || shift < 0 || shift - p > 76)
        return 1;
    Word upper = 0;
    double gain = scalbn(1., shift);
    for (int j = 0; j < columns; ++j) {
        double z = gain * (j < BLOCK ? a[j].x : a[j - BLOCK].y);
        if (!(fabs(z) < 0x1p76))
            return 1;
        int64_t hi = (int64_t)(z * 0x1p-52);
        int64_t lo = (int64_t)(z - hi * 0x1p52);
        if (lo < 0) {
            --hi;
            lo += INT64_C(1) << 52;
        }
        Word up = hi < 0 ? (Word)(-hi) : (Word)(hi + (lo != 0));
        upper += up * up;
        x[j] = (Pair){(Word)lo, (Word)(hi + (INT64_C(1) << 24))};
        rx[j] = (int32_t)((lo + hi * 16) % MOD);
    }
    /* ||X||^2 <= upper*2^104. Squared norm of the 180-bit matrix
     * is at most (1+2^-30)*2^360, checked at compilation. */
    if (upper > (UINT64_C(3) << 46) - (UINT64_C(1) << 30))
        return 1;
    *t = shift;
    return 2;
}

/* Fixed-width unsigned digit products. At most 1+4*64 terms below
 * 2^52 enter any accumulator. The two call sites request three digits
 * (modulo 2^156) or five (only for an inconclusive interval). */
static inline void apply(const Word a[][8], const Pair *x, int real, int width, Word digits[][8]) {
    int columns = real ? 32 : 64;
    memcpy(digits, a + (real ? 64 : 65) * width, (size_t)width * 8 * sizeof(Word));
#ifdef IFMA
    __m512i acc[5];
    for (int t = 0; t < width; ++t)
        acc[t] = _mm512_loadu_si512(digits[t]);
    for (int j = 0; j < columns; ++j) {
        __m512i l = _mm512_set1_epi64((long long)x[j].lo);
        __m512i h = _mm512_set1_epi64((long long)x[j].hi);
        for (int s = 0; s < width; ++s) {
            __m512i y = _mm512_loadu_si512(a[j * width + s]);
            acc[s] = _mm512_madd52lo_epu64(acc[s], l, y);
            if (s + 1 < width) {
                acc[s + 1] = _mm512_madd52hi_epu64(acc[s + 1], l, y);
                acc[s + 1] = _mm512_madd52lo_epu64(acc[s + 1], h, y);
            }
            if (s + 2 < width)
                acc[s + 2] = _mm512_madd52hi_epu64(acc[s + 2], h, y);
        }
    }
    for (int s = 0; s < width; ++s)
        _mm512_storeu_si512(digits[s], acc[s]);
#else
    for (int j = 0; j < columns; ++j)
        for (int s = 0; s < width; ++s)
            for (int k = 0; k < 8; ++k) {
                Word d = a[j * width + s][k];
                Pair l = multiply(x[j].lo, d, 0, 0);
                digits[s][k] += l.lo & MASK;
                if (s + 1 < width) {
                    Pair h = multiply(x[j].hi, d, 0, 0);
                    digits[s + 1][k] += ((l.hi << 12) | (l.lo >> 52)) + (h.lo & MASK);
                    if (s + 2 < width)
                        digits[s + 2][k] += (h.hi << 12) | (h.lo >> 52);
                }
            }
#endif
    for (int t = 1; t < width; ++t) {
        for (int k = 0; k < 8; ++k) {
            digits[t][k] += digits[t - 1][k] >> 52;
            digits[t - 1][k] &= MASK;
        }
    }
    for (int k = 0; k < 8; ++k)
        digits[width - 1][k] &= MASK;
}

static void short_product(const Word matrix[][8], const Pair *x, int real, Word y[3][120]) {
    Word digits[3][8];
    for (int row = 0; row < 15; ++row) {
        apply(matrix + row * 66 * 3, x, real, 3, digits);
        for (int s = 0; s < 3; ++s)
            memcpy(y[s] + row * 8, digits[s], 8 * sizeof(Word));
    }
}

static inline int sym(int x) {
    int v = x % MOD;
    return v > 128 ? v - MOD : v < -128 ? v + MOD : v;
}

/* Three CRT coordinates identify a site. Recovering the first point
 * determines the second by the first moments. Test the six remaining
 * quadratic moments against it. This loop is needed only for two hits. */
static int decode(const int32_t *h, const int32_t *w, int32_t *q) {
    for (int t = 0; t < MIXED; ++t)
        if (h[t] < -32 || h[t] > 32)
            return -1;
    memset(q, 0, SITES * sizeof(*q));
    if (!h[0] && !h[1] && !h[2] && !h[3]) {
        for (int i = 4; i < MIXED; ++i)
            if (h[i])
                return -1;
        return 0;
    }
    if (h[0] < -2 || h[0] > 2)
        return -1;
    int first = h[0] < 0 ? -1 : 1, second = h[0] - first;
    for (int i = 0; i < SITES; ++i) {
        int u = h[1] - first * (i % 4), v = h[2] - first * (i % 3), t = h[3] - first * (i % 5);
        if (!second && (u || v || t))
            continue;
        /* CRT basis 45, 40, 36 for the three frequency residues. */
        int j = (second * (45 * u + 40 * v + 36 * t)) % 60;
        if (j < 0)
            j += 60;
        if (second && i == j)
            continue;
        int k = 1;
        for (; k < MIXED; ++k) {
            if (first * w[k * SITES + i] + second * w[k * SITES + j] != h[k])
                break;
        }
        if (k == MIXED) {
            q[i] = first;
            if (second)
                q[j] = second;
            return 1 + (second != 0);
        }
    }
    return -1;
}

static int valid_weights(const int32_t *w) {
    for (int j = 0; j < SITES * MIXED; ++j)
        if (w[j] < 0 || w[j] > 16)
            return 0;
    return 1;
}

API int certified_roots_tensor_decode(const int32_t *moments, const int32_t *w, int32_t *q) {
    if (!moments || !w || !q || !valid_weights(w))
        return -1;
    return decode(moments, w, q);
}

static int lifts(const Word y[3][120], const int32_t *rx, int real, const int32_t *w, const int32_t *wa,
                 int32_t *q) {
    int total = 0, cols = real ? BLOCK : 2 * BLOCK;
    for (int half = 0; half < 2; ++half) {
        int32_t v[SITES], h[MIXED];
        for (int j = 0; j < SITES; ++j) {
            int k = half * SITES + j;
            /* 2^52 = 16, 2^104 = -1, 2^156 = -16 (mod 257). */
            int l = (int)(y[0][k] % MOD), m = (int)(y[1][k] % MOD), b = (int)(y[2][k] % MOD);
            v[j] = sym(l + 16 * m - b + 16 * (int)(y[2][k] >> 51));
        }
        for (int t = 0; t < MIXED; ++t) {
            const int32_t *row = wa + (half * MIXED + t) * 64;
            int sum = 0;
            for (int k = 0; k < cols; ++k)
                sum += rx[k] * row[k];
            for (int k = 0; k < SITES; ++k)
                sum -= v[k] * w[t * SITES + k];
            h[t] = sym(16 * sum); /* 16 is the inverse of 2^156 modulo 257 */
        }
        int result = decode(h, w, q + half * SITES);
        if (result < 0 || result + total > 2)
            return -1;
        total += result;
    }
    return total;
}

/* A lifted coordinate has absolute value below 2^256. The exact dyadic
 * tensor is within 2^78 integer units because ||X||_1 < 2^79. Accept a
 * floor only when bits 78 through min(D-1,127) are neither all 0 nor all 1. */
static int truncate_one(const Residue *y, int q, int d, Triple *out) {
    int bits = d < 128 ? d - 64 : 64;
    Word mask = (UINT64_MAX >> (64 - bits)) & ~((UINT64_C(1) << 14) - 1);
    if (!(y->v[1] & mask) || !((~y->v[1]) & mask))
        return 0;
    int sign = q - (int)(y->v[3] >> 63);
    if (sign != 0 && sign != -1)
        return -1;
    Word x[6] = {y->v[0], y->v[1], y->v[2], y->v[3], (Word)sign, (Word)sign};
    int h = d / 64, s = d % 64;
    for (int j = 0; j < 3; ++j)
        out->v[j] = s ? (x[j + h] >> s) | (x[j + h + 1] << (64 - s)) : x[j + h];
    return 1;
}

static inline void negate(Word *a, int n) {
    Word c = 1;
    for (int i = 0; i < n; ++i) {
        a[i] = ~a[i] + c;
        c &= a[i] == 0;
    }
}

static inline void product(const Triple *x, const Word *scalar, int negative, Product *result) {
    memset(result, 0, sizeof(*result));
    for (int j = 0; j < 3; ++j) {
        Word carry = 0;
        for (int k = 0; k < 5; ++k) {
            Pair t = multiply(x->v[j], scalar[k], result->v[j + k], carry);
            result->v[j + k] = t.lo;
            carry = t.hi;
        }
        result->v[j + 5] = carry;
    }
    if (negative)
        negate(result->v, 8);
}

static inline int high_zeros(Word x) {
#if defined(__GNUC__)
    return __builtin_clzll(x);
#else
    int j = 0;
    while (!(x >> 63)) {
        x <<= 1;
        ++j;
    }
    return j;
#endif
}

/* Round the signed sum to the nearest integer after division by 2^270,
 * ties toward +infinity. Convert it to binary64 with guard and sticky
 * bits so this matches Python integer conversion before ldexp. */
static double finish(Product *a, const Product *b, int places) {
    Word carry = 0;
    for (int i = 0; i < 8; ++i) {
        Word s = a->v[i] + b->v[i];
        Word t = s + carry;
        carry = (s < a->v[i]) | (t < s);
        a->v[i] = t;
    }
    /* Only bit 269 controls rounding. Arithmetic right shift needs
     * exactly three limbs after the sign extension above. */
    Triple z;
    carry = (a->v[4] >> 13) & 1;
    for (int i = 0; i < 3; ++i) {
        Word x = (a->v[4 + i] >> 14) | (a->v[5 + i] << 50);
        z.v[i] = x + carry;
        carry = z.v[i] < x;
    }
    int neg = (int)(z.v[2] >> 63);
    if (neg)
        negate(z.v, 3);
    int top = z.v[2] ? 2 : z.v[1] ? 1 : 0;
    Word leading = z.v[top];
    int scale = -82 - places;
    if (top) {
        int k = high_zeros(leading);
        Word rest = z.v[top - 1];
        leading = (leading << k) | (k ? rest >> (64 - k) : 0);
        leading |= (rest << k) != 0 || (top == 2 && z.v[0]);
        scale += top * 64 - k;
    }
    double v = (double)leading;
    return scalbn(neg ? -v : v, scale);
}

static Point apply_gamma(Triple *u, Triple *v, const Word *gamma, int places) {
    /* gamma = (gamma[0:5] - i*gamma[5:10])/2^270. */
    int su = (int)(u->v[2] >> 63), sv = (int)(v->v[2] >> 63);
    if (su)
        negate(u->v, 3);
    if (sv)
        negate(v->v, 3);
    Product x, y, z, t;
    product(u, gamma, su, &x);
    product(v, gamma + 5, sv, &y);
    product(v, gamma, sv, &z);
    product(u, gamma + 5, !su, &t);
    return (Point){finish(&x, &y, places), finish(&z, &t, places)};
}

/* z is the signed, scaled sample. The target integer, in the same
 * units, differs from z by < 2^79. The two cells adjacent to each
 * binary64 midpoint are rejected. Any accepted odd truncation is on
 * the same side of every midpoint as the entire target interval. */
static inline int convert(const Word y[3][120], int j, int q, int t, double *value, int extra) {
    int sign = q - (int)(y[2][j] >> 51);
    if (sign != 0 && sign != -1)
        return -1;
    int64_t top = (int64_t)y[2][j] + (int64_t)sign * (INT64_C(1) << 52);
    Word mag = (Word)top ^ (Word)sign;
    if (mag < (UINT64_C(1) << (30 + extra)))
        return 0;
    int b = 36 - high_zeros(mag); /* spacing in this binade is 2^(79+b) */
    Word fragment = ((Word)top << 25) | (y[1][j] >> 27);
    Word low = fragment & ((UINT64_C(1) << b) - 1);
    Word guard = UINT64_C(1) << extra;
    if (((low + guard) >> (1 + extra)) == (UINT64_C(1) << (b - 2 - extra)))
        return 0;

    int shift = b > 9 ? b - 9 : 0;
    int64_t prefix = top * (INT64_C(1) << (25 - shift)) + (int64_t)(y[1][j] >> (27 + shift));
    prefix |= 1;
    Word raw = (Word)(1022 + shift - t) << 52;
    double scale;
    memcpy(&scale, &raw, sizeof scale);
    *value = (double)prefix * scale;
    return 1;
}

/* Independent rounding-cell checks use this scalar entry point. It runs
 * the same filter as the full kernel, including the signed boundary. */
API int certified_roots_tensor_cell(const Word *digits, int q, int t, double *value) {
    if (!digits || !value || t < 0 || t > 526 || q < -1 || q > 1)
        return -1;
    Word y[3][120];
    for (int k = 0; k < 3; ++k) {
        if (digits[k] > MASK)
            return -1;
        y[k][0] = digits[k];
    }
    return convert(y, 0, q, t, value, 0);
}

/* For an ambiguous component use the wider product before the final
 * scalar. Five digits now determine the signed value uniquely. */
static int recover(const Word wide[][8], const Pair *x, int real, int group, int d, int places,
                   const Word *gamma, Point *out) {
    Word digits[5][8];
    apply(wide + group * 66 * 5, x, real, 5, digits);
    for (int i = 0; i < 4; ++i) {
        Triple uv[2];
        for (int k = 0; k < 2; ++k) {
            int j = 2 * i + k;
            Word a = digits[0][j], b = digits[1][j], c = digits[2][j], e = digits[3][j],
                 f = digits[4][j];
            Residue y = {
                {a | (b << 52), (b >> 12) | (c << 40), (c >> 24) | (e << 28), (e >> 36) | (f << 16)}};
            int high = (int)(f >> 48);
            if (high && high != 15)
                return -1;
            int carry = (int)(y.v[3] >> 63) - (high != 0);
            int ok = truncate_one(&y, carry, d, uv + k);
            if (ok != 1)
                return ok;
        }
        out[i] = apply_gamma(uv, uv + 1, gamma, places);
    }
    return 1;
}

static inline int permute(int k) {
    return k == 1 ? 30 : k == 30 ? 1 : k;
}

#include "arc_tensor_exact.h"

/* Status for one leaf: zero, full range check, or uncertain inner floor.
 * The optional raw matrix lets us complete individual sample coordinates
 * without re-running the full 128-location reference decoder. */
static int tensor(const Point *data, int count, int real, const Word matrix[][8], const Word wide[][8],
                  const int32_t *weights, const int32_t *forward, const Word *gamma, Point *out,
                  int32_t *log, const Word *raw, int32_t *sites, int exact) {
    if (!data || !matrix || !wide || !weights || !forward || !gamma || !out || !log || count < 1 ||
        count > 32768 || (real != 0 && real != 1) || !valid_weights(weights))
        return -1;
    for (int i = 0; i < 2 * MIXED * 2 * BLOCK; ++i)
        if (forward[i] < 0 || forward[i] >= MOD)
            return -1;
    for (int row = 0; row < count; ++row, data += BLOCK, out += SITES, log += 4) {
        Pair x[2 * BLOCK];
        int32_t rx[2 * BLOCK], q[2 * SITES];
        Word y[3][2 * SITES];
        int places = 0, t = 0;
        if (sites)
            sites[row] = 0;
        memset(log, 0, 4 * sizeof(*log));
        int active = scale(data, real, x, rx, &places, &t, raw != NULL);
        if (active < 0)
            return -2;
        log[0] = places;
        if ((exact || (raw && places > 940)) && active)
            active = 1;
        Word rejected = 0;
        if (active < 2) {
            memset(out, 0, SITES * sizeof(*out));
            log[3] = active;
            if (!raw || !active)
                continue;
            rejected = (UINT64_C(1) << SITES) - 1;
        } else {
            short_product(matrix, x, real, y);
            int hits = lifts(y, rx, real, weights, forward, q);
            if (hits < 0)
                return -3;
            log[1] = 1;
            log[2] = hits;
            if (t < places) {
                /* Rounding X toward zero costs at most 8 in 2-norm.
                 * Use a 32-fold wider guard in the same integer units. */
                log[3] = 1;
                for (int j = 0; j < SITES; ++j) {
                    int a = convert(y, j, q[j], t, &out[j].x, 5);
                    int b = convert(y, j + SITES, q[j + SITES], t, &out[j].y, 5);
                    if (a < 0 || b < 0)
                        return -4;
                    if (!a || !b)
                        rejected |= UINT64_C(1) << j;
                    else if (places > 800 && (!isfinite(scalbn(out[j].x, places + 82)) ||
                                              !isfinite(scalbn(out[j].y, places + 82))))
                        return -7;
                }
            } else {
                for (int g = 0; g < 15; ++g) {
                    int sure = 1;
                    for (int k = 0; k < 4; ++k) {
                        int j = permute(4 * g + k);
                        int a = convert(y, j, q[j], t, &out[j].x, 0);
                        int b = convert(y, j + SITES, q[j + SITES], t, &out[j].y, 0);
                        if (a < 0 || b < 0)
                            return -4;
                        if (!a || !b) {
                            sure = 0;
                            break;
                        }
                    }
                    if (sure)
                        continue;
                    Point tile[4];
                    int ok = recover(wide, x, real, g, 98 + t - places, places, gamma, tile);
                    if (ok < 0)
                        return -5;
                    if (!ok) {
                        log[3] = 2;
                        if (!raw) {
                            memset(out, 0, SITES * sizeof(*out));
                            break;
                        }
                        for (int k = 0; k < 4; ++k)
                            rejected |= UINT64_C(1) << permute(4 * g + k);
                    } else {
                        for (int k = 0; k < 4; ++k)
                            out[permute(4 * g + k)] = tile[k];
                    }
                }
            }
        }
        while (rejected) {
            int j = low_bit(rejected);
            if (!complete_site(data, real, places, raw + j * 2 * COLUMN * BLOCK, gamma, out + j))
                return -6;
            ++sites[row];
            rejected &= rejected - 1;
        }
    }
    return 0;
}

API int certified_roots_tensor(const Point *data, int count, int real, const Word matrix[][8],
                     const Word wide[][8], const int32_t *weights, const int32_t *forward,
                     const Word *gamma, Point *out, int32_t *log) {
    return tensor(data, count, real, matrix, wide, weights, forward, gamma, out, log, NULL, NULL, 0);
}

API int certified_roots_tensor_sites(const Point *data, int count, int real, const Word matrix[][8],
                           const Word wide[][8], const int32_t *weights, const int32_t *forward,
                           const Word *gamma, Point *out, int32_t *log, const Word *raw, int32_t *sites,
                           int exact) {
    if (!raw || !sites || (exact != 0 && exact != 1))
        return -1;
    return tensor(data, count, real, matrix, wide, weights, forward, gamma, out, log, raw, sites,
                  exact);
}
