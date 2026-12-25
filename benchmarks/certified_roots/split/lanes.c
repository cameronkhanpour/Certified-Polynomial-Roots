/* Finite packet experiment. Every normalized butterfly is computed with
 * exact integer products before a single stochastic grid round per output.
 */
#include "enclose_kernels.h"
#include <limits.h>

#if !defined(__SIZEOF_INT128__)
#error "The scalar reference needs signed 128-bit integers."
#endif
#if defined(__AVX512F__) && defined(__AVX512DQ__) && !defined(CERTIFIED_ROOTS_PLAIN)
#define EIGHT 1
#else
#define EIGHT 0
#endif

typedef int64_t I;
typedef uint64_t U;
typedef __int128 T128;
enum { BITS = 62, MAX_LOG = 24 };
#define UNIT (INT64_C(1) << BITS)
#define LIMIT (INT64_C(1) << 61)
#define HALF_ROOT INT64_C(3260954456333195553)
_Static_assert((-1 >> 1) == -1, "arithmetic right shift required");

static inline int escaped(I x) { return (U)x + LIMIT >= 2 * (U)LIMIT; }
static inline int valid_length(int n) { return 2 <= n && n <= (1 << MAX_LOG) && !(n & (n - 1)); }
static inline int valid_team(int team) {
#ifdef _OPENMP
    return 1 <= team && team <= 64;
#else
    return team == 1;
#endif
}

/* The seeded mode is a reproducible simulation. The input-tape mode reads
 * one supplied random word per rounding. No packing-dependent offsets. */
static inline U mix(U x) {
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}
static inline U draw(const U *tape, U seed, U i) {
    return tape ? tape[i] : mix(seed + UINT64_C(0x9e3779b97f4a7c15) * (i + 1));
}
static inline I rounded(T128 v, U offset) { return (I)((v + (offset & (UNIT - 1))) >> BITS); }

API int certified_roots_lane_width(void) { return EIGHT ? 8 : 1; }

/* Normalize both legs by 1/sqrt(2). Form exp(2 pi i j/n) as a product of
 * two short powers. The n-1 dyadics in each plane are in butterfly order.
 * All arithmetic affecting a phase follows the strict Focus assumptions. */
static inline I snap_phase(D a) {
    I h = (I)(a.h * UNIT);
    return h + (I)nearbyint(((a.h * UNIT) - (double)h) + a.l * UNIT);
}
API int certified_roots_lane_phases(I *data, int n, int team) {
    if (!data || !valid_length(n) || !valid_team(team) || !supported())
        return -1;
    const D half = {0x1.6a09e667f3bcdp-1, -0x1.bdd3413b26456p-55};
    const D pi = {0x1.921fb54442d18p+1, 0x1.1a62633145c07p-53};
    Tables tab;
    for (int k = 1; k <= 20; ++k)
        tab.inv[k] = inverse(line(k));
    int width = 1 << (__builtin_ctz(n) / 2);
    int rows = n / (2 * width);
    C *a = malloc((size_t)(width + rows) * sizeof(*a));
    if (!a)
        return -102;
    for (int part = 0; part < 2; ++part) {
        C *v = a + (part ? width : 0);
        int len = part ? rows : width;
        v[0] = one();
        for (int b = 1; b < len; b <<= 1) {
            double t = (2. * b / n) * (part ? width : 1);
            C factor = exponential((C){line(0), by(pi, t)}, 5, &tab);
            for (int j = 0; j < b; ++j)
                v[j + b] = mul(v[j], factor);
        }
    }
    I *x = data, *y = data + n - 1;
    int h = n / 2;
#ifdef _OPENMP
#pragma omp parallel for num_threads(team) schedule(static) if (n >= 16384 && team > 1)
#endif
    for (int r = 0; r < rows; ++r) {
        C w = scale(a[width + r], half);
        for (int i = 0; i < width; ++i) {
            C t = mul(w, a[i]);
            x[h - 1 + r * width + i] = snap_phase(t.x);
            y[h - 1 + r * width + i] = snap_phase(t.y);
        }
    }
    free(a);
    for (h /= 2; h; h /= 2)
        for (int j = 0; j < h; ++j) {
            x[h - 1 + j] = x[2 * h - 1 + 2 * j];
            y[h - 1 + j] = y[2 * h - 1 + 2 * j];
        }
    return x[0] == HALF_ROOT && y[0] == 0 ? 0 : -2;
}

/* A contiguous strip in one SoA butterfly. For a negative transform use
 * conjugated phases. The table always uses the positive convention. */

#ifdef CERTIFIED_ROOTS_BYTE
#include "byte_lane.h"
#else
typedef const U TapeInput;
typedef const U *Tape;
#define INIT_POOL(name, count) ((void)0)
#define BEGIN_READER(name) Tape tape = (name)
#define END_READER() ((void)0)
#define END_POOL(name) ((void)0)
#define bit_draw draw
static inline I round_one(T128 v, Tape tape, U seed, U at) {
    return rounded(v, draw(tape, seed, at));
}
#endif

static inline int scalar(I *x, I *y, int i, int h, I c, I d, Tape tape, U seed, U at, int n) {
    T128 a = (T128)x[i] * HALF_ROOT, b = (T128)y[i] * HALF_ROOT;
    T128 s = (T128)x[i + h] * c - (T128)y[i + h] * d;
    T128 t = (T128)y[i + h] * c + (T128)x[i + h] * d;
    x[i] = round_one(a + s, tape, seed, at);
    y[i] = round_one(b + t, tape, seed, at + n);
    x[i + h] = round_one(a - s, tape, seed, at + h);
    y[i + h] = round_one(b - t, tape, seed, at + h + n);
    return escaped(x[i]) | escaped(y[i]) | escaped(x[i + h]) | escaped(y[i + h]);
}

#if EIGHT
#ifdef _WIN32
/* The Win64 OpenMP entry point guarantees only 16-byte stack alignment. */
typedef __m512i_u J;
#else
typedef __m512i J;
#endif
typedef struct {
    J lo, hi;
} Parts;
typedef struct {
    J lo, mid, hi;
} Acc;
#define LIMB (INT64_C(1) << 31)
#define EACH(a) _mm512_set1_epi64((I)(a))
#define ADD(a, b) _mm512_add_epi64((a), (b))
#define SUB(a, b) _mm512_sub_epi64((a), (b))
#define MUL(a, b) _mm512_mul_epi32((a), (b))
#define MUL64(a, b) _mm512_mullo_epi64((a), (b))
#define LO(v) _mm512_and_si512(v, EACH(LIMB - 1))
#define HI(v) _mm512_srai_epi64(v, 31)
#define READ(p) _mm512_loadu_si512((const void *)(p))
#define WRITE(p, v) _mm512_storeu_si512((void *)(p), v)

#ifdef CERTIFIED_ROOTS_BYTE
#include "byte_lane_simd.h"
#else
static inline J random8(Tape tape, U seed, U index) {
    if (tape)
        return READ(tape + index);
    const U step = UINT64_C(0x9e3779b97f4a7c15);
    J diff = _mm512_setr_epi64(0, step, 2 * step, 3 * step, 4 * step, 5 * step, 6 * step, 7 * step);
    J x = ADD(EACH(seed + step * (index + 1)), diff);
    x = MUL64(_mm512_xor_si512(x, _mm512_srli_epi64(x, 30)), EACH(UINT64_C(0xbf58476d1ce4e5b9)));
    x = MUL64(_mm512_xor_si512(x, _mm512_srli_epi64(x, 27)), EACH(UINT64_C(0x94d049bb133111eb)));
    return _mm512_xor_si512(x, _mm512_srli_epi64(x, 31));
}

#endif
static inline Parts split31(J v) {
    J bias = EACH(LIMB / 2);
    J t = ADD(v, bias);
    return (Parts){SUB(LO(t), bias), HI(t)};
}
/* Sum at most three signed products before propagating carries. The
 * centered low digit has magnitude <= 2^30. In the high digit the data
 * have magnitude <= 2^30 and the phases <= 1.52e9. Even three middle
 * limbs therefore have sum of absolute values < 8.36e18. */
static inline Acc prod(Parts a, Parts b) {
    return (Acc){MUL(a.lo, b.lo), ADD(MUL(a.lo, b.hi), MUL(a.hi, b.lo)), MUL(a.hi, b.hi)};
}
static inline Acc more(Acc a, Acc b) {
    return (Acc){ADD(a.lo, b.lo), ADD(a.mid, b.mid), ADD(a.hi, b.hi)};
}
static inline Acc less(Acc a, Acc b) {
    return (Acc){SUB(a.lo, b.lo), SUB(a.mid, b.mid), SUB(a.hi, b.hi)};
}
#ifndef CERTIFIED_ROOTS_BYTE
static inline J round_eight(Acc a, Tape tape, U seed, U at) {
    J bits = random8(tape, seed, at);
    J low = HI(ADD(a.lo, LO(bits)));
    return ADD(a.hi, HI(ADD(ADD(a.mid, LO(HI(bits))), low)));
}
#endif
static inline unsigned large8(J v) {
    return _mm512_cmp_epu64_mask(ADD(v, EACH(LIMIT)), EACH(2 * LIMIT), _MM_CMPINT_NLT);
}

/* Pass addresses rather than wide vector arguments. In instrumented
 * MinGW builds the compiler can decline to inline this hot path. */
static inline int butterfly8(I *x, I *y, int i, int h, const I *u, const I *v, int inv, Tape tape,
                             U seed, U at, int n) {
    J c = READ(u), d = READ(v);
    if (inv)
        d = SUB(EACH(0), d);
    Parts f = split31(c), g = split31(d), base = split31(EACH(HALF_ROOT));
    Parts p = split31(READ(x + i + h)), q = split31(READ(y + i + h));
    Acc a = prod(split31(READ(x + i)), base), b = prod(split31(READ(y + i)), base);
    Acc s = less(prod(p, f), prod(q, g)), t = more(prod(q, f), prod(p, g));
    J xp = round_eight(more(a, s), tape, seed, at);
    J yp = round_eight(more(b, t), tape, seed, at + n);
    J xm = round_eight(less(a, s), tape, seed, at + h);
    J ym = round_eight(less(b, t), tape, seed, at + h + n);
    WRITE(x + i, xp);
    WRITE(y + i, yp);
    WRITE(x + i + h, xm);
    WRITE(y + i + h, ym);
    return large8(xp) | large8(yp) | large8(xm) | large8(ym);
}
#endif

static inline int strip(I *x, I *y, const I *ph, int n, int h, int j, int take, int inv, Tape tape,
                        U seed, U start) {
    int bad = 0;
    const I *c = ph + h - 1, *d = c + n - 1;
    int k = j & (h - 1);
    int r = 0;
#if EIGHT
    for (; r + 8 <= take; r += 8) {
        bad |= butterfly8(x, y, j + r, h, c + k + r, d + k + r, inv, tape, seed, start + j + r, n);
    }
#endif
    for (; r < take; ++r)
        bad |= scalar(x, y, j + r, h, c[k + r], inv ? -d[k + r] : d[k + r], tape, seed,
                      start + j + r, n);
    return bad;
}

/* All loops have a fixed trip count determined by n. Scratch and input
 * use distinct planes, with bit reversal fused into the first scatter. */
API int certified_roots_lane_fft(const I *in, I *out, int n, const I *ph, int inv, TapeInput *src, U seed,
                       int team) {
    if (!valid_length(n) || !valid_team(team) || !in || !out || in == out || !ph)
        return -1;
    INIT_POOL(src, 2 * (U)n * __builtin_ctz(n));
    I *x = out, *y = out + n;
    int bad = 0;
    const int small = n < 1024 ? n : 1024;
#ifdef _OPENMP
#pragma omp parallel num_threads(team) if (n >= 16384 && team > 1) reduction(| : bad)
#endif
    {
        BEGIN_READER(src);
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
        for (int b = 0; b < n; b += small) {
            int err = 0;
            for (int j = b; j < b + small; ++j) {
                unsigned k = bitrev((unsigned)j, (unsigned)n);
                x[j] = in[k];
                y[j] = in[n + k];
                err |= escaped(x[j]) | escaped(y[j]);
            }
            if (err) {
                bad |= 1;
                memset(x + b, 0, sizeof(I) * small);
                memset(y + b, 0, sizeof(I) * small);
            }
            U start = 0;
            for (int h = 1; h < small; h *= 2, start += 2 * (U)n)
                for (int j = b; j < b + small; j += 2 * h)
                    bad |= strip(x, y, ph, n, h, j, h, inv, tape, seed, start);
        }
        for (int h = small; h < n; h *= 2) {
            U start = (U)__builtin_ctz(h) * 2 * n;
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
            for (int t = 0; t < n / 2; t += 1024) {
                int j = 2 * t - (t & (h - 1));
                bad |= strip(x, y, ph, n, h, j, 1024, inv, tape, seed, start);
            }
        }
        END_READER();
    }
    END_POOL(src);
    return bad ? -3 : 0;
}

/* Synchronized 3 x 2^k case. Extend U_3 by identity on one extra
 * coordinate. Six H-pairs on that axis align with the first six bits
 * of U_(2^k). Each paired Walsh is exactly half a signed four-term sum.
 * The diagonal tables are independently generated on 64 addresses.
 * Rounding on the padded coordinate is included, even at zeros. */

static inline I lane_guard(I v, int *bad) {
    if (escaped(v)) {
        *bad = 1;
        return 0;
    }
    return v;
}

#if EIGHT
/* Keep all eight lanes busy for the short legs too. For h<8 the pair
 * exchange is a permutation within one vector. The random bits stay
 * attached to the physical output coordinates. */
static inline J walsh_leg(J v, int h) {
    J col = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);
    J pair = _mm512_permutexvar_epi64(_mm512_xor_si512(col, EACH(h)), v);
    __mmask8 second = _mm512_test_epi64_mask(col, EACH(h));
    return _mm512_mask_sub_epi64(ADD(v, pair), second, pair, v);
}

static inline void half8(I *dst, J u, Tape tape, U seed, U at, int *bad) {
    J bit = _mm512_and_si512(random8(tape, seed, at), EACH(1));
    J value = _mm512_srai_epi64(ADD(u, bit), 1);
    *bad |= large8(value);
    WRITE(dst, value);
}
static inline int walsh_span(I *a, I *b, int base, int count, int h, int span, Tape tape, U seed,
                             U at) {
    int bad = 0;
    for (int j = base; j < base + count; j += 8) {
        if (h < 8) {
            J p = walsh_leg(READ(a + j), h), q = walsh_leg(READ(b + j), h);
            half8(a + j, ADD(p, q), tape, seed, at + j, &bad);
            half8(b + j, SUB(p, q), tape, seed, at + j + span, &bad);
        } else {
            if (j & h)
                continue;
            J v = READ(a + j), w = READ(a + j + h), x = READ(b + j), y = READ(b + j + h);
            J p = ADD(v, w), q = SUB(v, w), r = ADD(x, y), s = SUB(x, y);
            half8(a + j, ADD(p, r), tape, seed, at + j, &bad);
            half8(a + j + h, ADD(q, s), tape, seed, at + j + h, &bad);
            half8(b + j, SUB(p, r), tape, seed, at + j + span, &bad);
            half8(b + j + h, SUB(q, s), tape, seed, at + j + h + span, &bad);
        }
    }
    return bad;
}

static inline int diag_span(I *x, I *y, const I *ph, int base, int count, int full, Tape tape,
                            U seed, U at) {
    int bad = 0;
    for (int j = base; j < base + count; j += 8) {
        const I *r = ph + 2 * (j & 63);
        J a = READ(r), b = READ(r + 8);
        J u = _mm512_permutex2var_epi64(a, _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), b);
        J v = _mm512_permutex2var_epi64(a, _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15), b);
        J s = READ(x + j), t = READ(y + j);
        /* Unit phases can have high digit +2^31. Negate both
         * factors before splitting so that every digit fits int32. */
        J bound = EACH(UNIT - LIMB / 2);
        __mmask8 neg = _mm512_cmpge_epi64_mask(u, bound) | _mm512_cmpge_epi64_mask(v, bound);
        J zero = EACH(0);
        Parts c = split31(_mm512_mask_sub_epi64(u, neg, zero, u));
        Parts d = split31(_mm512_mask_sub_epi64(v, neg, zero, v));
        Parts p = split31(_mm512_mask_sub_epi64(s, neg, zero, s));
        Parts q = split31(_mm512_mask_sub_epi64(t, neg, zero, t));
        J re = round_eight(less(prod(c, p), prod(d, q)), tape, seed, at + j);
        J im = round_eight(more(prod(c, q), prod(d, p)), tape, seed, at + j + full);
        WRITE(x + j, re);
        WRITE(y + j, im);
        bad |= large8(re) | large8(im);
    }
    return bad;
}
#else
static inline int walsh_pair(I *a, I *b, int j, int h, int span, Tape tape, U seed, U at) {
    int bad = 0;
    for (int u = j; u < j + h; ++u) {
        I p = a[u] + a[u + h], q = a[u] - a[u + h], r = b[u] + b[u + h], s = b[u] - b[u + h];
        U k = at + u;
        /* The two sums of pairs are in [-2^63,2^63-4]. */
        a[u] = (p + r + (I)(bit_draw(tape, seed, k) & 1)) >> 1;
        a[u + h] = (q + s + (I)(bit_draw(tape, seed, k + h) & 1)) >> 1;
        b[u] = (p - r + (I)(bit_draw(tape, seed, k + span) & 1)) >> 1;
        b[u + h] = (q - s + (I)(bit_draw(tape, seed, k + span + h) & 1)) >> 1;
        bad |= escaped(a[u]) | escaped(a[u + h]) | escaped(b[u]) | escaped(b[u + h]);
    }
    return bad;
}

static inline int walsh_span(I *a, I *b, int base, int count, int h, int span, Tape tape, U seed,
                             U at) {
    int bad = 0;
    for (int j = base; j < base + count; j += 2 * h)
        bad |= walsh_pair(a, b, j, h, span, tape, seed, at);
    return bad;
}
static inline int diag_span(I *x, I *y, const I *ph, int base, int count, int full, Tape tape,
                            U seed, U at) {
    int bad = 0;
    for (int j = base; j < base + count; ++j) {
        int z = 2 * (j & 63);
        I c = ph[z], d = ph[z + 1], u = x[j], v = y[j];
        x[j] = lane_guard(round_one((T128)c * u - (T128)d * v, tape, seed, at + j), &bad);
        y[j] = lane_guard(round_one((T128)c * v + (T128)d * u, tape, seed, at + full + j), &bad);
    }
    return bad;
}
#endif

API int certified_roots_lane_sync(const I *in, I *out, int m, const I *ph, const I *diagonal, int inv,
                        TapeInput *src, U seed, int team) {
    if (!valid_length(m) || m < 64 || !valid_team(team) || !in || !out || !ph || !diagonal)
        return -1;
    INIT_POOL(src, 8 * (U)m * (__builtin_ctz(m) + 6));
    int full = 4 * m;
    int r = m % 3, v3 = (1 + (3 - r) * m) / 3;
    I *x = malloc((size_t)2 * full * sizeof(I));
    if (!x)
        return -102;
    I *y = x + full;
    int bad = 0;
    int block = m < 1024 ? m : 1024;
#ifdef _OPENMP
#pragma omp parallel num_threads(team) if (m >= 4096 && team > 1) reduction(| : bad)
#endif
    {
        BEGIN_READER(src);
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
        for (int b = 0; b < m; b += block) {
            for (int j = b; j < b + block; ++j) {
                int k = (int)bitrev(j, m);
                for (int a = 0; a < 3; ++a) {
                    int t = k + (((a + 3 - k % 3) * r) % 3) * m;
                    x[a * m + j] = lane_guard(in[t], &bad);
                    y[a * m + j] = lane_guard(in[t + 3 * m], &bad);
                }
                x[3 * m + j] = y[3 * m + j] = 0;
            }
            for (int layer = 0; layer < 6; ++layer) {
                int h = 1 << layer;
                const I *table = diagonal + layer * 4 * 64 * 2;
                U at = 4 * (U)full * layer;
                for (int a = 0; a < 4; ++a)
                    bad |= diag_span(x + a * m, y + a * m, table + 128 * a, b, block, full, tape,
                                     seed, at + a * m);
                at += 2 * full;
                int mid = layer == 2 || layer == 3;
                for (int side = 0; side < 2; ++side) {
                    int lo = mid ? 2 * side : side;
                    int hi = mid ? lo + 1 : 3 - side;
                    for (int part = 0; part < 2; ++part) {
                        int a = lo * m + part * full, e = hi * m + part * full;
                        bad |= walsh_span(x + a, x + e, b, block, h, e - a, tape, seed, at + a);
                    }
                }
            }
            for (int j = b + 2 * m; j < b + 2 * m + block; ++j) {
                I z = x[j];
                x[j] = y[j];
                y[j] = -z;
            }
            for (int a = 0; a < 4; ++a)
                for (int h = 64; h < block; h *= 2) {
                    U at = (U)full * 2 * (__builtin_ctz(h) + 6) + 2 * a * m;
                    for (int j = b; j < b + block; j += 2 * h)
                        bad |= strip(x + a * m, y + a * m, ph, m, h, j, h, 0, tape, seed, at);
                }
        }
        for (int h = block; h < m; h *= 2) {
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
            for (int w = 0; w < full / 2; w += 1024) {
                int a = w / (m / 2), t = w % (m / 2), j = 2 * t - (t & (h - 1));
                U at = (U)full * 2 * (__builtin_ctz(h) + 6) + 2 * a * m;
                bad |= strip(x + a * m, y + a * m, ph, m, h, j, 1024, 0, tape, seed, at);
            }
        }
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
        for (int j = 0; j < 3 * m; ++j) {
            int z = inv && j ? 3 * m - j : j;
            int t = (z * r % 3) * m + (int)(((U)z * v3) & (m - 1));
            out[j] = x[t];
            out[3 * m + j] = y[t];
        }
        END_READER();
    }
    free(x);
    END_POOL(src);
    return bad ? -3 : 0;
}

/* Fast materialized experiment. Binary64 inputs are first truncated at
 * 64 places below the working grid, then rounded with one random word.
 * Any approximation here is charged by a check against the original row. */
static inline U raw64(double d) {
    U value;
    memcpy(&value, &d, sizeof(value));
    return value;
}
static inline double real64(U u) {
    double d;
    memcpy(&d, &u, sizeof(d));
    return d;
}
static inline I initial_digit(double v, int power, U r, int *bad) {
    U w = raw64(v);
    int e = (int)((w >> 52) & 2047);
    U m = w & ((UINT64_C(1) << 52) - 1);
    if (e)
        m |= UINT64_C(1) << 52;
    int d = 1075 - (e ? e : 1) - power;
    U z = 0;
    if (d <= 0) {
        if (d <= -9) {
            *bad = 1;
            return 0;
        }
        z = m << (-d);
    } else if (d < 64) {
        U mask = (UINT64_C(1) << d) - 1;
        z = (m >> d) + ((r & mask) < (m & mask));
    } else if (d < 117)
        z = r < (m >> (d - 64));
    if (z >= (U)LIMIT) {
        *bad = 1;
        return 0;
    }
    return (w >> 63) ? -(I)z : (I)z;
}

API int certified_roots_lane_load(const double *src, int complex_row, int length, int power, int first,
                        int size, I *out, const U *tape, U seed) {
    if (!src || !out || size < 1 || size > (3 << MAX_LOG) || length < 1 || length > size ||
        first < 0 || first >= size || power < -4096 || power > 4096)
        return -1;
    int bad = 0;
    memset(out, 0, sizeof(I) * 2 * size);
    for (int j = 0; j < length; ++j) {
        int t = first + j;
        if (t >= size)
            t -= size;
        out[t] = initial_digit(src[complex_row ? 2 * j : j], power, draw(tape, seed, j), &bad);
        if (complex_row)
            out[size + t] =
                initial_digit(src[2 * j + 1], power, draw(tape, seed, j + length), &bad);
    }
    return bad ? -3 : 0;
}

/* floor(v 2^power) on an explicitly guarded range. */
static inline T128 below(double v, int power) {
    U bits = raw64(v);
    int e = (int)((bits >> 52) & 2047);
    I m = (I)(bits & ((UINT64_C(1) << 52) - 1));
    if (!e)
        return v < 0 ? -1 : 0;
    m |= INT64_C(1) << 52;
    int s = e - 1075 + power;
    if (s >= 0) {
        T128 z = (T128)m << s;
        return (bits >> 63) ? -z : z;
    }
    if (bits >> 63)
        m = -m;
    return m >> (-s > 53 ? 53 : -s);
}

static inline D coarse_digit(D a, int power, int bits, int extra, int guard, U random, int full,
                             int *left, int *queries, int *drops) {
    T128 approx = below(a.h, power + guard) + below(a.l, power + guard);
    T128 v = approx + (random >> (64 - guard));
    T128 result = v >> guard;
    I mask = (INT64_C(1) << guard) - 1;
    int ambiguous = (v & mask) >= mask - 1;
    if (full || ambiguous) {
        if (*left > 0) {
            *left -= 1;
            *queries += 1;
            T128 fine = below(a.h, power + extra) + below(a.l, power + extra);
            result = (fine + (random >> (64 - extra))) >> extra;
        } else
            *drops += 1;
    }
    /* Return a pair whose sum is exactly the rounded grid coordinate. */
    double h = bits <= 62 ? (double)(I)result : (double)result;
    double l = (double)(result - (T128)h);
    double scale = real64((U)(1023 - power) << 52);
    return (D){h * scale, l * scale};
}

static int output_range(const C *centers, int first, int end, int bits, int guard, const U *tape,
                        U seed, int full, int cap, C *out, int *read, int *overflow) {
    int extra = bits <= 62 ? 64 : 126 - bits;
    int queries = 0, drops = 0;
    for (int i = first; i < end; ++i) {
        C a = centers[i];
        if (!isfinite(a.x.h) || !isfinite(a.y.h))
            return -4;
        double top = fmax(fabs(a.x.h), fabs(a.y.h));
        int e = (int)((raw64(top) >> 52) & 2047) - 1023;
        if (e < -64 || e > 64)
            return -4;
        double allowance = real64((U)(1023 + e - 53) << 52);
        if (!(fabs(a.x.l) <= allowance && fabs(a.y.l) <= allowance))
            return -4;
        out[i].x = coarse_digit(a.x, bits - e, bits, extra, guard, draw(tape, seed, 2 * i), full,
                                &cap, &queries, &drops);
        out[i].y = coarse_digit(a.y, bits - e, bits, extra, guard, draw(tape, seed, 2 * i + 1),
                                full, &cap, &queries, &drops);
    }
    *read += queries;
    *overflow += drops;
    return 0;
}

API int certified_roots_lane_round(const C *centers, int n, int bits, int guard, const U *tape, U seed,
                         int full, int cap, C *out, int *counts, int team) {
    if (!centers || !out || !counts || n < 1 || n > (1 << MAX_LOG) || cap < -1 || bits < 16 ||
        bits > 96 || guard < 4 || guard > 24 || !supported() || !valid_team(team))
        return -1;
    int queries = 0, drops = 0, status = 0;
    /* With an explicit global cap the ordering is fixed. Otherwise each
     * block gets a separate quota and is independent of thread timing. */
    int groups = cap >= 0 || n < 16384 ? 1 : team;
#ifdef _OPENMP
#pragma omp parallel for num_threads(groups) schedule(static) if (groups > 1)                      \
    reduction(+ : queries, drops) reduction(min : status)
#endif
    for (int j = 0; j < groups; ++j) {
        int first = n * j / groups, end = n * (j + 1) / groups;
        int left = cap >= 0 ? cap : 52 + ((32 * (end - first) + (1 << guard) - 1) >> guard);
        int rc = output_range(centers, first, end, bits, guard, tape, seed, full, left, out,
                              &queries, &drops);
        status = rc < status ? rc : status;
    }
    counts[0] = queries;
    counts[1] = drops;
    return status;
}

/* The finite fast readout replaces angular convolutions by one extra
 * stochastic transform on each band. Project before the local search.
 * Real input takes the real part. The approximation, overlap and tap errors
 * are all included in the direct difference measurement. */
API int certified_roots_lane_add(const I *row, int size, int first, int len, int side, const double *weights,
                       int power, int complex_row, double *dest) {
    if (!row || !dest || size < 1 || size > (3 << MAX_LOG) || first < 0 || first >= size ||
        len < 1 || len > size || side < 0 || side > (size - len) / 2 || power < -900 ||
        power > 900 || (side && !weights))
        return -1;
    double scale = real64((U)(1023 - power) << 52);
    for (int k = 0; k < len + 2 * side; ++k) {
        int i = k + first - side;
        if (i < 0)
            i += size;
        if (i >= size)
            i -= size;
        double f = scale;
        if (k < side)
            f *= weights[k];
        if (k >= len + side)
            f *= weights[len + 2 * side - 1 - k];
        if (complex_row) {
            dest[2 * k] += (double)row[i] * f;
            dest[2 * k + 1] += (double)row[i + size] * f;
        } else
            dest[k] += (double)row[i] * f;
    }
    return 0;
}

API int certified_roots_lane_check(const double *a, const double *b, int count, int complex_row,
                         double *result) {
    if (!a || !b || !result || count < 2 || count > (1 << MAX_LOG) || !supported())
        return -1;
    int n = complex_row ? 2 * count : count;
    double p = fabs(a[0]), q = fabs(a[n - 1]);
    if (complex_row) {
        p = fmax(p, fabs(a[1]));
        q = fmax(q, fabs(a[n - 2]));
    }
    double lower = fmin(p, q);
    if (!(lower >= 0x1p-400))
        return -4;
    double a2 = 0., d2 = 0., peak = 0.;
    for (int j = 0; j < n; ++j) {
        double u = a[j], t = u - b[j];
        a2 += u * u;
        d2 += t * t;
        if (fabs(t) > peak)
            peak = fabs(t);
    }
    if (!(a2 >= .249 && a2 <= 4. * n && d2 >= 0. && d2 < a2))
        return -4;
    const double factor = 1. + 0x1p-24;
    result[0] = (sqrt(d2 / a2) + 0x1p-450) * factor;
    result[1] = (complex_row ? 1.415 : 1.) * (peak + 0x1p-950) / lower * factor;
    return 0;
}
