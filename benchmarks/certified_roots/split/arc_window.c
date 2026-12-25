/* Read a uniformly finer grid directly from transformed block columns.
 * Each group of lanes uses different interpolation offsets r/rate. All
 * callers must supply reach halo rows at both ends, including reflection
 * of the frequency index for a real input. This only proposes roots. */
#include <stddef.h>
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

#if defined(__AVX512F__) && !defined(CERTIFIED_ROOTS_PORTABLE)
#include <immintrin.h>
#define WINDOW_SIMD
#endif

typedef struct { double re, im; } Point;

static inline Point times(Point a, Point b) {
    return (Point){a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re};
}

static inline Point one(const Point *p, const double *w, int stride, int taps) {
    Point z = {0., 0.};
    for (int l = 0; l < taps; l++) {
        int at = l * stride;
        z.re += p[2*at].re * w[at];
        z.im += p[2*at].im * w[at];
    }
    return z;
}

#ifdef WINDOW_SIMD
static inline void chunk(const Point *p, const double *w, int stride, int taps, Point *out) {
    __m512d a = _mm512_setzero_pd(), b = a, c = a, d = a;
    const __m512i lo = _mm512_setr_epi64(0, 0, 1, 1, 2, 2, 3, 3);
    const __m512i hi = _mm512_setr_epi64(4, 4, 5, 5, 6, 6, 7, 7);
    for (int l = 0; l < taps; l++) {
        int at = l * stride;
        const Point *t = p + 2*at;
        __m512d x = _mm512_loadu_pd(w + at), y = _mm512_loadu_pd(w + at + 8);
        a = _mm512_fmadd_pd(_mm512_permutexvar_pd(lo, x), _mm512_loadu_pd(t), a);
        b = _mm512_fmadd_pd(_mm512_permutexvar_pd(hi, x), _mm512_loadu_pd(t + 4), b);
        c = _mm512_fmadd_pd(_mm512_permutexvar_pd(lo, y), _mm512_loadu_pd(t + 8), c);
        d = _mm512_fmadd_pd(_mm512_permutexvar_pd(hi, y), _mm512_loadu_pd(t + 12), d);
    }
    _mm512_storeu_pd(out, a);
    _mm512_storeu_pd(out + 4, b);
    _mm512_storeu_pd(out + 8, c);
    _mm512_storeu_pd(out + 12, d);
}
#endif

API int certified_roots_window(const Point *restrict grid, const double *restrict w,
                     const Point *restrict coarse, const Point *restrict fine,
                     Point *restrict result, int height, int rate, int reach, int real) {
    if (!grid || !w || !coarse || !fine || !result ||
        real < 0 || real > 1 || rate < 1 || rate > 16384 ||
        height < 2 || (int64_t)height*rate > (1 << 24) ||
        reach < 1 || reach > 8192 || reach >= height)
        return -1;
    const int taps = 2*reach+1;
    for (int j = 0; j < height; j++) {
        const Point *p = grid + (2*j + (j & 1))*rate;
        int width = real && j+1 == height ? 1 : rate;
        Point *out = result + j*rate;
        int k = 0;
#ifdef WINDOW_SIMD
        for (; k+16 <= width; k += 16)
            chunk(p+k, w+k, rate, taps, out+k);
#endif
        for (; k < width; k++)
            out[k] = one(p+k, w+k, rate, taps);
        for (int i = 0; i < width; i++)
            out[i] = times(out[i], times(coarse[j], fine[i]));
    }
    return 0;
}
