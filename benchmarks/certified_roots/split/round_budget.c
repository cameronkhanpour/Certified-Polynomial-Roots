/* Squared relative displacement budget for every possible final offset.
 *
 * Each row contains binary64 high, low for the real and imaginary parts.
 * The proof uses only their bit patterns. The output is an integer in
 * units of 2^(-2*width-24), including a ceiling for each point.
 */
#include <float.h>
#include <stdint.h>
#include <string.h>

#if DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024 || FLT_RADIX != 2
#error "requires IEEE binary64"
#endif
_Static_assert(sizeof(double) == sizeof(uint64_t), "binary64 size");
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

typedef uint64_t U;
enum { DENOM = 12, UNITS = 24, MAX_PREFIX = 10 };
#define ONE (UINT64_C(1) << 52)
#define MAG ((UINT64_C(1) << 63) - 1)

static inline U raw(const double *p) {
    U a;
    memcpy(&a, p, sizeof a);
    return a;
}

/* Absolute high part in units of 2^(e-DENOM), rounded down.
 * Subtract one for the low limb, which is at most 2^(e-53). */
static inline U lower_component(U a, int e) {
    int h = (int)((a & MAG) >> 52);
    int s = 52 - DENOM + (e - h);
    if (s > 52)
        return 0;
    return (((a & (ONE - 1)) | ONE) >> s) - 1;
}

/* Low bits of floor(a * 2^(width+g-e)). Magnitudes do not have to
 * fit in a machine word after scaling. Only the residue mod 2^g enters
 * the next calculation. The exponent e includes the binary64 bias. */
static inline U prefix(U a, int e, int width, int g) {
    U b = a & MAG;
    int h = (int)(b >> 52);
    int s = h - e + width + g - 52;
    if (s >= g)
        return 0;
    U m = (b & (ONE - 1)) | ONE;
    if (s >= 0) {
        U v = m << s;
        return a >> 63 ? 0 - v : v;
    }
    /* This case includes every subnormal and both signed zeros. */
    if (s <= -53)
        return (a >> 63 && b) ? UINT64_MAX : 0;
    return a >> 63 ? ~((m - 1) >> -s) : m >> -s;
}

static inline U displacement(U x, U lo, int e, int width, int g) {
    U size = UINT64_C(1) << g;
    U f = (prefix(x, e, width, g) + prefix(lo, e, width, g)) & (size - 1);
    U d = f + 2, v = size - f;
    return d > v ? d : v;
}

/* The same grid exponent and low-limb condition as lanes.c. Do not
 * rely on signed shifts, the rounding mode or floating-point reductions. */
API int certified_roots_round_budget(const double *points, int n, int width, int guard, int workers,
                           U *result) {
    if (!points || !result || n < 1 || n > (1 << 20) || width < 16 || width > 96 || guard < 4 ||
        guard > 24 || workers < 1 || workers > 64)
        return -1;
    int g = guard < MAX_PREFIX ? guard : MAX_PREFIX;
    int shift = UNITS + 2 * DENOM - 2 * g;
    U sum = 0;
    int bad = 0;
#ifdef _OPENMP
#pragma omp parallel for num_threads(workers) schedule(static) if (workers > 1 && n >= 16384)      \
    reduction(+ : sum) reduction(| : bad)
#endif
    for (int j = 0; j < n; ++j) {
        const double *z = points + 4 * j;
        U x = raw(z), l = raw(z + 1), y = raw(z + 2), r = raw(z + 3);
        U a = x & MAG, b = y & MAG;
        int e = (int)((a > b ? a : b) >> 52);
        if (e < 1023 - 64 || e > 1023 + 64 || (l & MAG) > ((U)(e - 53) << 52) ||
            (r & MAG) > ((U)(e - 53) << 52)) {
            bad = 1;
            continue;
        }
        U ax = lower_component(x, e), ay = lower_component(y, e);
        U d = ax * ax + ay * ay;
        U dx = displacement(x, l, e, width, g);
        U dy = displacement(y, r, e, width, g);
        U top = (dx * dx + dy * dy) << shift;
        sum += (top + d - 1) / d;
    }
    if (bad)
        return -2;
    *result = sum;
    return 0;
}
