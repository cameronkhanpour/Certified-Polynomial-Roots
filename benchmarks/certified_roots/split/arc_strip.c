/* Keep two short strips of adjacent angles through interpolation.
 * A row is split into its even and odd sites so that one scalar window
 * weight applies to an entire vector. No root decision is made here. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if defined(__AVX512F__) && !defined(CERTIFIED_ROOTS_PORTABLE)
#include <immintrin.h>
#endif
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

typedef struct {
    double x, y;
} Point;
enum { COLS = 64, HALF = COLS / 2 };
typedef struct {
    Point site[2][COLS];
} Window;
typedef struct {
    const Point *data, *rot;
    int height, real, count, start;
} Angular;

static inline Point times(Point a, Point b) {
    return (Point){a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x};
}
static inline Point add(Point a, Point b) {
    return (Point){a.x + b.x, a.y + b.y};
}
static inline Point sub(Point a, Point b) {
    return (Point){a.x - b.x, a.y - b.y};
}

static void fetch(const Angular *q, int row, Window *dst) {
    Point *a = dst->site[0] + HALF, *b = dst->site[1] + HALF;
    if (row >= q->count) {
        memset(a, 0, HALF * sizeof(Point));
        memset(b, 0, HALF * sizeof(Point));
        return;
    }
    const Point *v = q->data + (size_t)row * q->height;
    if (q->start >= 0 && q->start + COLS <= q->height) {
        v += q->start;
        for (int i = 0; i < HALF; ++i) {
            a[i] = v[2 * i];
            b[i] = v[2 * i + 1];
        }
    } else {
        int m = q->real ? 2 * (q->height - 1) : q->height;
        for (int i = 0; i < COLS; ++i) {
            int j = q->start + i;
            if (j < 0)
                j += m;
            if (j >= m)
                j -= m;
            Point p;
            if (j < q->height)
                p = v[j];
            else {
                p = v[m - j];
                p.y = -p.y;
            }
            dst->site[i & 1][HALF + i / 2] = p;
        }
    }
}

static inline void join4(Window *restrict A, Window *restrict B, Window *restrict C, Window *restrict D,
                         Point w1, Point w2, Point w3) {
    for (int j = 0; j < 2; ++j) {
        Point *a = A->site[j], *b = B->site[j], *c = C->site[j], *d = D->site[j];
        for (int i = HALF; i < COLS; ++i) {
            Point y = times(b[i], w1), z = times(c[i], w2), u = times(d[i], w3);
            Point even = add(a[i], z), odd = add(y, u);
            Point diff = sub(a[i], z), shift = {u.y - y.y, y.x - u.x};
            a[i] = add(even, odd);
            b[i] = add(diff, shift);
            c[i] = sub(even, odd);
            d[i] = sub(diff, shift);
        }
    }
}

static void transform(const Angular *q, int start, int stride, int n, Window *out) {
    if (n == 1) {
        fetch(q, start, out);
        return;
    }
    if (n == 2) {
        fetch(q, start, out);
        fetch(q, start + stride, out + 1);
        for (int j = 0; j < 2; ++j)
            for (int i = HALF; i < COLS; ++i) {
                Point a = out[0].site[j][i], b = out[1].site[j][i];
                out[0].site[j][i] = add(a, b);
                out[1].site[j][i] = sub(a, b);
            }
        return;
    }
    int h = n / 4;
    for (int j = 0; j < 4; ++j)
        transform(q, start + j * stride, 4 * stride, h, out + j * h);
    for (int j = 0; j < h; ++j) {
        int l = j * stride;
        join4(out + j, out + j + h, out + j + 2 * h, out + j + 3 * h, q->rot[l], q->rot[2 * l],
              q->rot[3 * l]);
    }
}

static inline void convolve(const Window *g, const double *w, int parity, int reach, Point *out) {
    int start = HALF - reach;
    const Point *a = g->site[parity] + start;
    const Point *b = g->site[1 - parity] + start + parity;
#if defined(__AVX512F__) && !defined(CERTIFIED_ROOTS_PORTABLE)
    __m512d v[HALF / 4];
    for (int j = 0; j < HALF / 4; ++j)
        v[j] = _mm512_setzero_pd();
    for (int i = 0; i < reach; ++i) {
        __m512d x = _mm512_set1_pd(w[2 * i]), y = _mm512_set1_pd(w[2 * i + 1]);
        for (int j = 0; j < HALF / 4; ++j) {
            v[j] = _mm512_fmadd_pd(x, _mm512_loadu_pd(a + 4 * j + i), v[j]);
            v[j] = _mm512_fmadd_pd(y, _mm512_loadu_pd(b + 4 * j + i), v[j]);
        }
    }
    for (int j = 0; j < HALF / 4; ++j)
        _mm512_storeu_pd(out + 4 * j, _mm512_fmadd_pd(_mm512_set1_pd(w[2 * reach]),
                                                      _mm512_loadu_pd(a + 4 * j + reach), v[j]));
#else
    for (int j = 0; j < HALF; ++j) {
        Point p = {0., 0.};
        for (int i = 0; i < reach; ++i) {
            p.x += a[i + j].x * w[2 * i] + b[i + j].x * w[2 * i + 1];
            p.y += a[i + j].y * w[2 * i] + b[i + j].y * w[2 * i + 1];
        }
        out[j] = (Point){p.x + a[j + reach].x * w[2 * reach], p.y + a[j + reach].y * w[2 * reach]};
    }
#endif
}

API int certified_roots_strip(const Point *restrict samples, const double *restrict weights,
                    const Point *restrict roots, const Point *restrict coarse,
                    const Point *restrict fine, Point *restrict result, int height, int rate, int rows,
                    int reach, int real) {
    if (!samples || !weights || !roots || !coarse || !fine || !result || height < 2 * COLS ||
        height > (1 << 22) || rate < 1 || rate > 512 || (rate & (rate - 1)) || rows < 1 ||
        rows > 2 * rate || reach < 2 || reach > HALF || (reach & 1) || real < 0 || real > 1 ||
        (height - real) % COLS || (int64_t)height * rate > (1 << 24))
        return -1;
    int stop = height - real, length = 2 * rate;
    Window *cache = malloc(length * sizeof(Window));
    Point *temp = malloc(length * HALF * sizeof(Point));
    if (!cache || !temp) {
        free(cache);
        free(temp);
        return -2;
    }
    /* New columns start at low+reach. The previous strip holds the
     * preceding COLS angles, so the 2*reach+1 taps about any of the
     * COLS requested outputs are available without a second FFT. */
    Angular q = {samples, roots, height, real, rows, reach - COLS};
    transform(&q, 0, 1, length, cache);
    for (int low = 0; low < stop; low += COLS) {
        for (int k = 0; k < length; ++k)
            for (int h = 0; h < 2; ++h)
                memcpy(cache[k].site[h], cache[k].site[h] + HALF, HALF * sizeof(Point));
        q.start = low + reach;
        transform(&q, 0, 1, length, cache);
        for (int h = 0; h < 2; ++h)
            for (int i = 0; i < rate; ++i) {
                int k = h * rate + i;
                convolve(cache + k, weights + (size_t)i * (2 * reach + 1), h, reach, temp + k * HALF);
            }
        for (int j = 0; j < COLS; ++j) {
            const Point *t = temp + (j & 1) * rate * HALF + j / 2;
            Point *dest = result + (size_t)(low + j) * rate;
            for (int i = 0; i < rate; ++i)
                dest[i] = times(t[i * HALF], times(coarse[low + j], fine[i]));
        }
    }
    if (real) {
        /* The real axis endpoint has angular offset zero and even coarse
         * index. Its block phases are all one. Positive shifts reflect. */
        Point p = {0., 0.};
        for (int i = -reach; i <= reach; ++i) {
            double w = weights[i + reach];
            if (!w)
                continue;
            Point u = {0., 0.};
            int j = stop - abs(i);
            for (int b = 0; b < rows; ++b)
                u = add(u, samples[(size_t)b * height + j]);
            p.x += w * u.x;
            p.y += i > 0 ? -w * u.y : w * u.y;
        }
        result[(size_t)stop * rate] = times(p, times(coarse[stop], fine[0]));
    }
    free(cache);
    free(temp);
    return 0;
}
