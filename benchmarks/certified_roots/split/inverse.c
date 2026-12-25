/* Independent binary64 inverse error certificate. Only the exact binary64
 * target and integer vector enter this computation.
 * gcc/clang -O3 -ffp-contract=off -fno-math-errno. No fast math. */
#include <stdint.h>
#include <float.h>
#include <fenv.h>
#include <math.h>
#include <stddef.h>

#if defined(__FAST_MATH__) || DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024 || FLT_EVAL_METHOD != 0
#error "requires strict binary64 arithmetic"
#endif
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC optimize("fp-contract=off")
#elif defined(__clang__)
#pragma clang fp contract(off)
#endif
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API __attribute__((visibility("default")))
#endif

typedef struct {
    double x, y;
} IZ;
_Static_assert(sizeof(IZ) == 2 * sizeof(double), "expected interleaved complex storage");

/* exp(-2*pi*i/2^k) for k=2,...,20. Tested separately using Arb. */
static const IZ roots[] = {
    {0., -1.},
    {0x1.6a09e667f3bcdp-1, -0x1.6a09e667f3bcdp-1},
    {0x1.d906bcf328d46p-1, -0x1.87de2a6aea963p-2},
    {0x1.f6297cff75cb0p-1, -0x1.8f8b83c69a60bp-3},
    {0x1.fd88da3d12526p-1, -0x1.917a6bc29b42cp-4},
    {0x1.ff621e3796d7ep-1, -0x1.91f65f10dd814p-5},
    {0x1.ffd886084cd0dp-1, -0x1.92155f7a3667ep-6},
    {0x1.fff62169b92dbp-1, -0x1.921d1fcdec784p-7},
    {0x1.fffd8858e8a92p-1, -0x1.921f0fe670071p-8},
    {0x1.ffff621621d02p-1, -0x1.921f8becca4bap-9},
    {0x1.ffffd88586ee6p-1, -0x1.921faaee6472ep-10},
    {0x1.fffff62161a34p-1, -0x1.921fb2aecb360p-11},
    {0x1.fffffd8858675p-1, -0x1.921fb49ee4ea6p-12},
    {0x1.ffffff621619cp-1, -0x1.921fb51aeb57cp-13},
    {0x1.ffffffd885867p-1, -0x1.921fb539ecf31p-14},
    {0x1.fffffff62161ap-1, -0x1.921fb541ad59ep-15},
    {0x1.fffffffd88586p-1, -0x1.921fb5439d73ap-16},
    {0x1.ffffffff62162p-1, -0x1.921fb544197a1p-17},
    {0x1.ffffffffd8858p-1, -0x1.921fb544387bap-18},
};

static inline IZ product(IZ a, IZ b) { return (IZ){a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x}; }

static inline uint32_t backwards(uint32_t x) {
    x = ((x & 0x55555555u) << 1) | ((x >> 1) & 0x55555555u);
    x = ((x & 0x33333333u) << 2) | ((x >> 2) & 0x33333333u);
    x = ((x & 0x0f0f0f0fu) << 4) | ((x >> 4) & 0x0f0f0f0fu);
    x = ((x & 0x00ff00ffu) << 8) | ((x >> 8) & 0x00ff00ffu);
    return (x << 16) | (x >> 16);
}

/* DIF with one table per length, contiguous at every pass. */
static void transform(IZ *a, unsigned n, const IZ *phases) {
    for (unsigned m = n; m > 1; m >>= 1) {
        unsigned h = m / 2;
        const IZ *w = phases + h - 1;
        for (unsigned i = 0; i < n; i += m) {
            for (unsigned j = 0; j < h; ++j) {
                IZ u = a[i + j], v = a[i + j + h];
                a[i + j] = (IZ){u.x + v.x, u.y + v.y};
                a[i + j + h] = product(w[j], (IZ){u.x - v.x, u.y - v.y});
            }
        }
    }
}

/* q = p + i*r contains n Gaussian integers. target = x*2^bits. The
 * caller supplies distinct arrays of n entries, including each scratch.
 * Return a negative value on any refusal. */
API double certified_roots_inverse(unsigned n, const IZ *x, unsigned bits, const int64_t *p, const int64_t *r,
                         IZ *a, IZ *phases) {
    volatile double normal = 0x1p-1022, subnormal = normal * 0.5;
    if (!n || n > (1u << 20) || (n & (n - 1)) || bits > 50 || !x || !p || !r || !a || !phases ||
        fegetround() != FE_TONEAREST || subnormal + subnormal != normal)
        return -1;
    unsigned k = 0;
    for (unsigned h = 1; h < n; h *= 2) {
        ++k;
        IZ *w = phases + h - 1;
        w[0] = (IZ){1., 0.};
        if (h > 1) {
            const IZ *prev = phases + h / 2 - 1;
            for (unsigned i = 0; i < h / 2; ++i) {
                w[2 * i] = prev[i];
                w[2 * i + 1] = product(roots[k - 2], prev[i]);
            }
        }
    }
    double ss = 0;
    for (unsigned i = 0; i < n; i++) {
        double u = (double)p[i], v = (double)r[i];
        if (fabs(u) > 0x1p52 || fabs(v) > 0x1p52)
            return -1;
        ss += u * u + v * v;
        a[i] = (IZ){u, v};
    }
    transform(a, n, phases);
    double scale = ((k & 1) ? 0x1.6a09e667f3bcdp-1 : 1.) / (double)(1u << (k / 2));
    double change = (double)(UINT64_C(1) << bits);
    double peak = 0;
    for (unsigned i = 0; i < n; i++) {
        unsigned j = k ? backwards(i) >> (32 - k) : 0;
        double re = x[i].x * change, im = x[i].y * change;
        if (!(fabs(re) < 0x1p80 && fabs(im) < 0x1p80))
            return -1;
        double u = a[j].x * scale - re, v = a[j].y * scale - im;
        double err = u * u + v * v;
        if (err > peak)
            peak = err;
    }
    return (1. + 0x1p-45) * sqrt(peak) + 0x1p-39 * sqrt(ss) + 0x1p-450;
}
