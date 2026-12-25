/* Short dyadic grids for degree 32..4095. Build all samples before
 * invoking the reader. Its interface has no coefficient argument.
 * This library produces guesses only. The disk library starts over
 * from the original coefficients under strict floating-point rules. */
#ifndef CERTIFIED_ROOTS_ARC_MINI_H
#define CERTIFIED_ROOTS_ARC_MINI_H
enum { MINI_JOBS = 32, MINI_FAR = 256 };

typedef struct {
    int m, size, rev, shared, reach;
    double r, a, R;
    const double *weights;
} MiniSpec;

typedef struct {
    const Z *samples[MINI_JOBS];
    const Z *end[2];
    int jobs, n, real, full;
    const Z *phase;
} MiniSource;

static void mini_grid(Z *y, const Z *a, int n, int back, int len, int count, int center, const Z *phase,
                      int full) {
    int j = 0;
    for (int i = 0; i < len; ++i) {
        int k = (i + center) & (len - 1);
        y[j] = k < count ? a[back ? n - k : k] : (Z){0., 0.};
        int b = len >> 1;
        while (b && (j & b)) {
            j ^= b;
            b >>= 1;
        }
        j ^= b;
    }
    for (int h = 1; h < len; h *= 2) {
        int stride = full / (2 * h);
        for (int i = 0; i < len; i += 2 * h) {
            for (int t = 0; t < h; ++t) {
                Z f = y[i + t], g = mul(y[i + h + t], phase[stride * t]);
                y[i + t] = add(f, g);
                y[i + h + t] = sub(f, g);
            }
        }
    }
}

static void mini_prepare(MiniSource *s, const Z *a, const MiniSpec *rows, Z *pool) {
    int n = s->n;
    for (int i = 0; i < s->jobs; ++i) {
        const MiniSpec *r = rows + i;
        if (r->shared) {
            s->samples[i] = s->samples[0];
            continue;
        }
        if (i >= 2 && !rows[i - 2].shared && rows[i - 2].a && rows[i - 2].size == r->size &&
            rows[i - 2].rev == r->rev) {
            s->samples[i] = s->samples[i - 2];
            continue;
        }
        int m = r->size, center = r->a ? m / 4 : n / 2;
        int count = r->a && n > m / 2 ? m / 2 + 1 : n + 1;
        mini_grid(pool, a, n, r->rev, m, count, center, s->phase, s->full);
        s->samples[i] = pool;
        pool += m;
    }
    /* Include the low powers on each end in their original order. */
    for (int k = 0; k <= 1; ++k) {
        int count = n < MINI_FAR ? n + 1 : MINI_FAR;
        mini_grid(pool, a, n, k, MINI_FAR, count, 0, s->phase, s->full);
        s->end[k] = pool;
        pool += MINI_FAR;
    }
}

/* Newton on the Cauchy sum P(z)/(1-z^L). Only the samples of the
 * local prefix are required. Truncation and iteration errors do not
 * enter the independent product guarantee. */
static Z mini_deep(const MiniSource *s, Z root, int back) {
    Z one = {1., 0.};
    Z z = back ? divide(one, root) : root;
    for (int k = 0; k < 2; ++k) {
        Z f = {0., 0.}, d = {0., 0.};
        for (int j = 0; j < MINI_FAR; ++j) {
            Z pole = s->phase[j * (s->full / MINI_FAR)];
            pole.y = -pole.y;
            Z t = divide(one, sub(one, mul(z, pole)));
            Z p = mul(t, s->end[back][j]);
            f = add(f, p);
            d = add(d, mul(p, mul(t, pole)));
        }
        if (!(sq(d) > 0.))
            break;
        z = sub(z, divide(f, d));
    }
    return back ? divide(one, z) : z;
}

static int mini_read(const MiniSource *s, const MiniSpec *rows, Z *out, uint64_t *stats) {
    int used = 0, n = s->n;
    for (int i = 0; i < s->jobs; ++i) {
        const MiniSpec *r = rows + i;
        int delta = r->shared ? (r->rev ? n - n / 2 : n / 2) - r->size / 4 : 0;
        int v = r->a ? 17 : 11 + (int)nearbyint(4.25 * n / r->m);
        int got = certified_roots_arc_read(s->samples[i], r->weights, r->reach, r->size, r->m, s->real,
                                 r->shared && r->rev, delta, r->rev, r->r, r->a, r->R, v, out + used,
                                 n + 2 - used, stats, NULL, 0);
        if (got < 0)
            return got;
        used += got;
        if (used > n + 2)
            return used;
    }
    for (int i = 0; i < used; ++i) {
        double r = sq(out[i]);
        if (r < .65 || r > 1. / .65)
            out[i] = mini_deep(s, out[i], r > 1.);
    }
    return used;
}

API int certified_roots_mini_read(const Z *a, int n, int real, const MiniSpec *rows, int jobs, const Z *phase,
                        int full, Z *out, uint64_t *stats) {
    if (!a || !rows || !phase || !out || !stats || n < 32 || n > 4095 || real < 0 || real > 1 ||
        jobs < 1 || jobs > MINI_JOBS || full < MINI_FAR || full > 8192 || (full & (full - 1)))
        return -3;
    int count = 2 * MINI_FAR;
    for (int j = 0; j < jobs; ++j) {
        const MiniSpec *r = rows + j;
        if (!r->weights || r->m < 4 || r->m > 1024 || r->size < 16 || r->size > full ||
            (r->size & (r->size - 1)) || r->m > r->size || r->rev < 0 || r->rev > 1 ||
            !(r->a >= 0. && r->a < 40.) || r->reach < 1 || r->reach > ARC_TAPS ||
            2 * r->reach > r->size || (!j && (r->shared || r->a || r->rev || r->size < 2 * n)) ||
            (j && !r->a) || (r->shared && r->size != rows[0].size))
            return -3;
        if (!r->shared)
            count += r->size;
    }
    Z *pool = malloc((size_t)count * sizeof(Z));
    if (!pool)
        return -1;
    MiniSource src = {.jobs = jobs, .n = n, .real = real, .full = full, .phase = phase};
    mini_prepare(&src, a, rows, pool);
    int got = mini_read(&src, rows, out, stats);
    free(pool);
    return got;
}

#endif
