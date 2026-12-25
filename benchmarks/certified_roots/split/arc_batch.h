/* Read all the consecutive local angular grids of one radial scale.
 * No coefficient input. The kernel shares the phases and interpolation
 * weights across the rows. Input samples are unitary 16-site grids.
 * Included in arc_leaf.c after the shared short FFT and resampler. */
#ifndef CERTIFIED_ROOTS_ARC_BATCH_H
#define CERTIFIED_ROOTS_ARC_BATCH_H

/* Caching all interval masks costs only seventeen prefix matrices.
 * The difference of two prefixes implements any one interior range. */
static void restrict_leaf(const Point *input, const Point *mask, int left, int right, Point *v) {
    Point row[B] = {{0}};
    const Point *l = mask + left * B * B;
    const Point *r = mask + right * B * B;
    for (int k = 0; k < B; ++k) {
        Point x = input[k];
        for (int j = 0; j < B; ++j) {
            Point z = rotate(x, pair_difference(r[k * B + j], l[k * B + j]));
            row[j] = pair_sum(row[j], z);
        }
    }
    memcpy(v, row, sizeof row);
}

static void batch_plan(int r, Point *roots, double *weights) {
    double pi = 0x1.921fb54442d18p+1;
    double cs[B + 1], sn[B + 1];
    for (int j = 0; j < B; ++j) {
        Point v = phase(pi * j / B);
        cs[j] = v.x;
        sn[j] = v.y;
    }
    cs[B] = -1.;
    sn[B] = 0.;
    roots[0] = (Point){1., 0.};
    memset(weights, 0, 2 * B * sizeof(double));
    weights[B] = 4.;
    for (int k = 1; k < r; ++k) {
        int high = k > r / 2;
        double t = pi * (k - high * r) / r;
        Point u = phase(t / B);
        double a = .25 * fabs(sin(t));
        roots[k] = phase(2 * t);
        double *w = weights + 2 * B * k;
        for (int q = 0; q < B; ++q) {
            double z = a / (cs[q + high] * u.y + sn[q + high] * u.x);
            w[q] = -z;
            w[B + q] = z;
        }
    }
}

static void shifts(int r, int offset, Point *angular, Point *post) {
    double pi = 0x1.921fb54442d18p+1;
    int period = B * r;
    for (int j = 0; j < B; ++j)
        post[j] = phase(pi * (2 * (offset % B) - 1) * j / B);
    for (int k = 0; k < r; ++k) {
        int phase0 = (int)((int64_t)offset * k % period);
        angular[k] = phase((pi / period) * ((B - 1) * k + 2 * phase0));
    }
}

static void batch_merge(const Point *u, int real, int rev, int r, const double *weights, const Point *w,
                        const Point *post, const Point *angular, Point *out) {
    const int count = real ? B / 2 : B;
    for (int k = 0; k < r; ++k) {
        Point tmp[B];
        if (real)
            unpack_real(u, k, r, tmp);
        const Point *row = real ? tmp : u + k * B;
        double x[B] = {0}, y[B] = {0};
        const double *f = weights + 2 * B * k;
        if (real && k)
            circulate(row, w, f, B / 2, x, y);
        else
            circulate(row, w, f, B, x, y);
        for (int q = 0; q < count + (real && !k); ++q) {
            Point z = rotate(rotate((Point){x[q], y[q]}, post[q]), angular[k]);
            if (rev && real)
                z.y = -z.y;
            int i = q * r + k;
            out[rev && !real && i ? B * r - i : i] = z;
        }
    }
}

API int certified_roots_arc_batches(const Point *samples, const Point *masks, int n, int prefix, int sites,
                          int real, int rev, Point *out) {
    if (!samples || !masks || !out || n < 1 || n > (1 << 20) + 1 || prefix < 1 || prefix > n ||
        sites < 4 * B || sites > (1 << 18) || sites % (2 * B) || (real != 0 && real != 1) ||
        (rev != 0 && rev != 1))
        return -1;
    int r = sites / B, power = r % 3 == 0 ? r / 3 : r;
    if (power & (power - 1))
        return -1;
    const int count = real ? B / 2 : B;
    const int stride = real ? sites / 2 + 1 : sites;
    const int width = sites / 2;
    Point *work = malloc((size_t)(2 + B + count) * r * sizeof(Point));
    double *weights = malloc((size_t)2 * sites * sizeof(double));
    if (!work || !weights) {
        free(work);
        free(weights);
        return -2;
    }
    Point *roots = work, *angular = roots + r, *y = angular + r, *u = y + r * B;
    Point post[B], pre[B];
    for (int j = 0; j < B; ++j)
        pre[j] = phase(0x1.921fb54442d18p+1 * j / B);
    batch_plan(r, roots, weights);
    /* For all except the last interval, the first sample has the
     * same offset modulo B. Recompute the phase only if it changes. */
    int last = INT_MAX;
    int nonempty = 0;
    memset(y, 0, (size_t)sites * sizeof(Point));
    for (int j = 0; j < prefix; j += width, out += stride) {
        int len = prefix - j < width ? prefix - j : width;
        int first = rev ? n - j - len : j;
        int end = first + len;
        int start = first / B;
        int rows = (end + B - 1) / B - start;
        int left = first - start * B;
        int right = end - (start + rows - 1) * B;
        memcpy(y, samples + start * B, (size_t)rows * B * sizeof(Point));
        if (rows < nonempty)
            memset(y + rows * B, 0, (size_t)(nonempty - rows) * B * sizeof(Point));
        nonempty = rows;
        if (rows == 1) {
            if (left || right < B)
                restrict_leaf(y, masks, left, right, y);
        } else {
            if (left)
                restrict_leaf(y, masks, left, B, y);
            if (right < B)
                restrict_leaf(y + (rows - 1) * B, masks, 0, right, y + (rows - 1) * B);
        }
        int delta = (rev ? end - 1 - start * B : -left) - sites / 4;
        int offset = rev ? -delta : delta;
        if (offset != last) {
            shifts(r, offset, angular, post);
            last = offset;
        }
        outer(y, 1, r, count, roots, u);
        batch_merge(u, real, rev, r, weights, pre, post, angular, out);
    }
    free(weights);
    free(work);
    return 0;
}
#endif
