/* Search two oriented coefficient prefixes for a few tight groups.
 * All decisions are heuristic. No jet or multiplicity test certifies a root.
 * This header shares the four-lane positive transform with tiles.c. */
#ifndef CERTIFIED_ROOTS_EDGE_PEAKS_H
#define CERTIFIED_ROOTS_EDGE_PEAKS_H

enum { EDGE_WIDTH = 4096, EDGE_JETS = 40, EDGE_STARTS = 10 };

typedef struct {
    int ring;
    Z phase;
    double score;
} EdgePeak;

/* Rank local minima of (|Y_0|^2+|Y_1|^2)/|Y_2|^2. A small tie bias
 * favors a deeper local zero. An FFT is needed only for these low orders. */
static void edge_screen(EdgePeak *seeds, int *count, const Z *row, int stride, int real, int ring,
                        int m, const double *basis, int terms, const Z *tw, Batch *grid,
                        double *score) {
    memset(grid, 0, (size_t)m * sizeof(*grid));
    for (int j = 0; j < terms; ++j) {
        Batch *t = grid + (j & (m - 1));
        Z x = row[j * stride];
        for (int k = 0; k < 4; ++k) {
            t->x[k] += x.x * basis[4 * j + k];
            t->y[k] += x.y * basis[4 * j + k];
        }
    }
    fft(grid, m, tw, EDGE_WIDTH);
    for (int j = 0; j < m; ++j) {
        const Batch *t = &grid[j];
        double num = 0;
        for (int k = 0; k < 2; k++)
            num += t->x[k] * t->x[k] + t->y[k] * t->y[k];
        double den = t->x[2] * t->x[2] + t->y[2] * t->y[2];
        score[reverse(j, m)] = num / fmax(1.e-64, den);
    }
    for (int j = 0; j < (real ? m / 2 + 1 : m); ++j) {
        double u = score[j];
        if (!(u < .1 && u < score[(j + m - 1) & (m - 1)] && u <= score[(j + 1) & (m - 1)]))
            continue;
        const Batch *t = &grid[reverse(j, m)];
        u *= pow(fmax(1.e-34, t->x[0] * t->x[0] + t->y[0] * t->y[0]), .03);
        if (*count == EDGE_STARTS && !(u < seeds[EDGE_STARTS - 1].score))
            continue;
        if (*count < EDGE_STARTS)
            ++*count;
        int i = *count - 1;
        while (i > 0 && u < seeds[i - 1].score) {
            seeds[i] = seeds[i - 1];
            --i;
        }
        seeds[i] = (EdgePeak){ring, tw[j * (EDGE_WIDTH / m)], u};
    }
}

/* In the chart z=phase*(r+w)/(1+r*w) the real table for radius r
 * works for every phase by rotating the input monomials once. */
static void edge_sample(const Z *row, int stride, const double *basis, int length, Z shift,
                        Z *out) {
    double x[EDGE_JETS] = {0}, y[EDGE_JETS] = {0};
    Z phase = {1., 0.};
    for (int i = 0; i < length; i++) {
        Z t = mul(phase, row[i * stride]);
        phase = mul(phase, shift);
        const double *b = basis + (size_t)EDGE_JETS * i;
        for (int j = 0; j < EDGE_JETS; ++j) {
            x[j] += t.x * b[j];
            y[j] += t.y * b[j];
        }
    }
    for (int j = 0; j < EDGE_JETS; ++j)
        out[j] = (Z){x[j], y[j]};
}
static inline void edge_shift(const Z *v, int count, Z w, Z *tmp) {
    for (int i = 0; i < count; i++)
        tmp[i] = v[i];
    for (int i = 1; i < count; i++)
        for (int j = count - 2; j >= i - 1; --j)
            tmp[j] = add(tmp[j], mul(w, tmp[j + 1]));
}
/* Newton on the (k-1)-st derivative of the short series, retaining
 * the smallest relative energy of all lower orders. Each pass reuses
 * the preceding derivative and may reuse its center. */
static int edge_locate(const Z *v, double tol, Z *pos, double *res, double *quality) {
    Z deriv[EDGE_JETS], shifted[EDGE_JETS];
    memcpy(deriv, v, sizeof(deriv));
    int count = 0;
    Z init = {0., 0.};
    double best = 1.e-4;
    for (int k = 2; k <= 12; ++k) {
        for (int j = 1; j < EDGE_JETS - k + 2; ++j)
            deriv[j - 1] = scale(deriv[j], (double)j / (k - 1));
        int high = EDGE_JETS - k;
        Z w = init;
        for (int iter = 0; iter < 10; ++iter) {
            Z Y = deriv[high], Z1 = {0., 0.};
            for (int j = high - 1; j >= 0; --j) {
                Z1 = add(Y, mul(w, Z1));
                Y = add(deriv[j], mul(w, Y));
            }
            if (!(sq(Z1) > 1.e-40))
                break;
            Z dw = divide(Y, Z1);
            w = sub(w, dw);
            if (!(sq(w) < .09 && sq(dw) > 1e-27))
                break;
        }
        if (!(sq(w) < .055))
            continue;
        edge_shift(v, EDGE_JETS, w, shifted);
        double a = 0;
        for (int j = 0; j < k; j++)
            a += sq(shifted[j]);
        double b = sq(shifted[k]);
        if (a < .04 * b) {
            init = w;
        } else
            init = (Z){0., 0.};
        if (a < best * b && a < tol * tol) {
            best = a / b;
            *res = sqrt(a);
            *quality = sqrt(a / b);
            *pos = w;
            count = k;
        }
    }
    return count;
}

/* Input arrays have sizes n, rings, 2*rings, rings*4096*4,
 * rings*4096*40 and 4096. The output has room for 10 rows of five
 * doubles. For reversed data row points to the last coefficient. */
API int certified_roots_edge_peaks(const Z *row, int n, int stride, int real, int rings, const double *radii,
                         const int *sizes, const double *low, const double *high, const Z *tw,
                         double tol, double *result) {
    if (!row || !radii || !sizes || !low || !high || !tw || !result || n < EDGE_WIDTH ||
        n > (1 << 20) + 1 || (stride != 1 && stride != -1) || rings < 1 || rings > 16 ||
        !(tol > 0.))
        return -1;
    for (int j = 0; j < rings; ++j) {
        int m = sizes[2 * j], length = sizes[2 * j + 1];
        if (m < 4 || m > EDGE_WIDTH || (m & (m - 1)) || length < 1 || length > EDGE_WIDTH ||
            !(radii[j] > 0 && radii[j] < 1))
            return -1;
    }
    Batch *grid = malloc(EDGE_WIDTH * sizeof(Batch));
    double *score = malloc(EDGE_WIDTH * sizeof(double));
    if (!grid || !score) {
        free(grid);
        free(score);
        return -2;
    }
    EdgePeak seeds[EDGE_STARTS];
    int count = 0;
    for (int j = 0; j < rings; ++j) {
        edge_screen(seeds, &count, row, stride, real, j, sizes[2 * j],
                    low + (size_t)j * EDGE_WIDTH * 4, sizes[2 * j + 1], tw, grid, score);
    }
    free(grid);
    free(score);
    int found = 0;
    for (int i = 0; i < count; ++i) {
        Z y[EDGE_JETS], w = {0., 0.}, ph = seeds[i].phase;
        int j = seeds[i].ring;
        double r = radii[j];
        edge_sample(row, stride, high + (size_t)j * EDGE_WIDTH * EDGE_JETS, sizes[2 * j + 1], ph,
                    y);
        double err = 0, quality = 0;
        int k = edge_locate(y, tol, &w, &err, &quality);
        if (!k)
            continue;
        Z z = mul(ph, divide(add(w, (Z){r, 0}), add(scale(w, r), (Z){1, 0})));
        double *dest = result + 5 * found++;
        dest[0] = k;
        dest[1] = z.x;
        dest[2] = z.y;
        dest[3] = quality;
        dest[4] = err;
    }
    return found;
}
#endif
