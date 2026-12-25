/* Transforms across blocks. There are 16 independent local frequencies.
 * Reuse the phase and the traversal for all of them. The two self-conjugate
 * columns of a real row form one ordinary complex transform. */
#ifndef CERTIFIED_ROOTS_ARC_FFT_H
#define CERTIFIED_ROOTS_ARC_FFT_H
#include <stdlib.h>

static inline Point pair_sum(Point a, Point b) {
    return (Point){a.x + b.x, a.y + b.y};
}
static inline Point pair_difference(Point a, Point b) {
    return (Point){a.x - b.x, a.y - b.y};
}

/* A radix-four split keeps the outputs contiguous for the following
 * interpolation. No full-size permutation or bit-reversed readout. */
static inline void join_four(Point *restrict a, Point *restrict b, Point *restrict c,
                             Point *restrict d, int width, Point phase1, Point phase2,
                             Point phase3) {
    for (int q = 0; q < width; q++) {
        Point y = rotate(b[q], phase1);
        Point z = rotate(c[q], phase2);
        Point u = rotate(d[q], phase3);
        Point even = pair_sum(a[q], z), odd = pair_sum(y, u);
        Point r = pair_difference(a[q], z), v = {u.y - y.y, y.x - u.x};
        a[q] = pair_sum(even, odd);
        b[q] = pair_sum(r, v);
        c[q] = pair_difference(even, odd);
        d[q] = pair_difference(r, v);
    }
}

static inline void join_three(Point *restrict a, Point *restrict b, Point *restrict c,
                              int width, Point w, Point u) {
    const double s = 0x1.bb67ae8584caap-1; /* sqrt(3)/2 */
    for (int q = 0; q < width; q++) {
        Point y = rotate(b[q], w);
        Point z = rotate(c[q], u);
        Point sum = pair_sum(y, z);
        Point v = {a[q].x - .5 * sum.x, a[q].y - .5 * sum.y};
        Point t = {s * (z.y - y.y), s * (y.x - z.x)};
        a[q] = pair_sum(a[q], sum);
        b[q] = pair_sum(v, t);
        c[q] = pair_difference(v, t);
    }
}

static inline void join_two(Point *restrict a, Point *restrict b, int width) {
    for (int q = 0; q < width; q++) {
        Point x = a[q];
        a[q] = pair_sum(x, b[q]);
        b[q] = pair_difference(x, b[q]);
    }
}

static void outer(const Point *y, int stride, int n, int width, const Point *roots,
                  Point *out) {
    if (n % 3 == 0) {
        int h = n / 3, pitch = h * width;
        for (int t = 0; t < 3; t++)
            outer(y + t * stride * B, 3 * stride, h, width, roots, out + t * pitch);
        for (int k = 0; k < h; k++) {
            Point *a = out + k * width;
            int i = k * stride;
            join_three(a, a + pitch, a + 2 * pitch, width, roots[i], roots[2 * i]);
        }
        return;
    }
    if (n <= 4) {
        for (int r = 0; r < n; r++) {
            const Point *src = y + r * stride * B;
            Point *dst = out + r * width;
            memcpy(dst, src, width * sizeof(Point));
            if (width == B / 2)
                dst[0].y = src[B / 2].x;
        }
        if (n == 2)
            join_two(out, out + width, width);
        if (n == 4) {
            const Point one = {1., 0.};
            join_four(out, out + width, out + 2 * width, out + 3 * width, width, one, one, one);
        }
        return;
    }
    const int h = n / 4, pitch = h * width;
    for (int t = 0; t < 4; t++)
        outer(y + t * stride * B, 4 * stride, h, width, roots, out + t * pitch);
    for (int k = 0; k < h; k++) {
        Point *a = out + k * width;
        int i = k * stride;
        join_four(a, a + pitch, a + 2 * pitch, a + 3 * pitch, width,
                  roots[i], roots[2 * i], roots[3 * i]);
    }
}

API int certified_roots_arc_outer(const Point *y, int r, int real, Point *out) {
    if (!y || !out || r < 1 || r > (1 << 19) || real < 0 || real > 1)
        return -1;
    int power = r % 3 == 0 ? r / 3 : r;
    if (power & (power - 1))
        return -1;
    Point *roots = malloc((size_t)r * sizeof(Point));
    if (!roots)
        return -2;
    double step = 0x1.921fb54442d18p+2 / r;
    Point jump = phase(step);
    for (int j = 0; j < r; j++)
        roots[j] = (j & 63) ? rotate(roots[j - 1], jump) : phase(j * step);
    outer(y, 1, r, real ? B / 2 : B, roots, out);
    free(roots);
    return 0;
}

static inline void unpack_real(const Point *u, int k, int r, Point *v) {
    const Point *a = u + k * (B / 2);
    const Point *b = u + (k ? r - k : 0) * (B / 2);
    v[0] = (Point){.5 * (a[0].x + b[0].x), .5 * (a[0].y - b[0].y)};
    v[B/2] = (Point){.5 * (a[0].y + b[0].y), .5 * (b[0].x - a[0].x)};
    for (int j = 1; j < B/2; j++) {
        v[j] = a[j];
        v[B-j] = (Point){b[j].x, -b[j].y};
    }
}
#endif
