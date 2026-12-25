/* A twofold angular lift with a fixed real odd-site interpolant.
 * The caller supplies a periodic halo, conjugate-reflected on real rows.
 * Each output is added to a fresh angular band. No coefficients are read. */
#include <stddef.h>
#include <stdint.h>

#ifdef _WIN32
# define API __declspec(dllexport)
#else
# define API
#endif
#if defined(__AVX512F__) && !defined(CERTIFIED_ROOTS_PORTABLE)
# include <immintrin.h>
# define LIFT_SIMD
#endif

typedef struct { double re, im; } Point;
_Static_assert(sizeof(Point) == 2*sizeof(double), "complex layout");

static inline Point plus(Point a, Point b) {
    return (Point){a.re + b.re, a.im + b.im};
}
static inline Point times(Point a, Point b) {
    return (Point){a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re};
}

#ifdef LIFT_SIMD
static inline void eight(const Point *p, const double *taps, int radius, Point *q) {
    __m512d a = _mm512_setzero_pd(), b = a;
    for (int t = 0; t < radius; t++) {
        __m512d w = _mm512_set1_pd(taps[t]);
        __m512d x = _mm512_add_pd(_mm512_loadu_pd(p-t), _mm512_loadu_pd(p+t+1));
        __m512d y = _mm512_add_pd(_mm512_loadu_pd(p-t+4), _mm512_loadu_pd(p+t+5));
        a = _mm512_fmadd_pd(w, x, a);
        b = _mm512_fmadd_pd(w, y, b);
    }
    const __m512i lo = _mm512_setr_epi64(0, 1, 8, 9, 2, 3, 10, 11);
    const __m512i hi = _mm512_setr_epi64(4, 5, 12, 13, 6, 7, 14, 15);
    __m512d x = _mm512_loadu_pd(p), y = _mm512_loadu_pd(p+4);
    __m512d z0 = _mm512_permutex2var_pd(x, lo, a);
    __m512d z1 = _mm512_permutex2var_pd(x, hi, a);
    __m512d z2 = _mm512_permutex2var_pd(y, lo, b);
    __m512d z3 = _mm512_permutex2var_pd(y, hi, b);
    _mm512_storeu_pd(q, _mm512_add_pd(_mm512_loadu_pd(q), z0));
    _mm512_storeu_pd(q+4, _mm512_add_pd(_mm512_loadu_pd(q+4), z1));
    _mm512_storeu_pd(q+8, _mm512_add_pd(_mm512_loadu_pd(q+8), z2));
    _mm512_storeu_pd(q+12, _mm512_add_pd(_mm512_loadu_pd(q+12), z3));
}
#endif

/* Write the upper or complete circle of 2*size sites. The last even site
 * for a real row is the old negative-real-axis value. */
API int certified_roots_arc_lift(const Point *restrict halo, const double *restrict taps,
                       Point *restrict out, int size, int radius, int real) {
    if (!halo || !taps || !out || size < 4 || size > (1 << 23) || (size & 1)
        || radius < 1 || radius > 192 || (unsigned)real > 1) return -1;
    int pairs = real ? size / 2 : size;
    const Point *p = halo + radius;
    int j = 0;
#ifdef LIFT_SIMD
    for (; j+8 <= pairs; j+=8) eight(p+j, taps, radius, out+2*j);
#endif
    for (; j < pairs; j++) {
        Point a = {0., 0.};
        for (int l = 0; l < radius; l++) {
            Point v = plus(p[j-l], p[j+l+1]);
            a.re += taps[l]*v.re;
            a.im += taps[l]*v.im;
        }
        out[2*j] = plus(out[2*j], p[j]);
        out[2*j+1] = plus(out[2*j+1], a);
    }
    if (real) out[size] = plus(out[size], p[pairs]);
    return 0;
}

/* Reference phases every 256 steps plus a 256-entry table avoid recurrence drift. */
API int certified_roots_lift_phase(Point *restrict x, const Point *restrict low,
                         const Point *restrict high, int count, int quarter) {
    if (!x || count < 1 || count > (1 << 24)) return -1;
    if (quarter) {
        for (int j = 0; j < count; j++) {
            Point p = x[j];
            if (j & 1) p = (Point){p.im, -p.re};
            if (j & 2) p = (Point){-p.re, -p.im};
            x[j] = p;
        }
    } else {
        if (!low || !high) return -1;
        for (int k = 0; k < count; k += 256) {
            Point h = high[k >> 8];
            const int n = count-k < 256 ? count-k : 256;
            for (int j = 0; j < n; j++)
                x[k+j] = times(x[k+j], times(h, low[j]));
        }
    }
    return 0;
}
