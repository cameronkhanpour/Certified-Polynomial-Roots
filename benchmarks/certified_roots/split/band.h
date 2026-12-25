/* One centered stochastic band in an otherwise ordinary Focus grid.
 * The band uses M/4 samples. Its
 * contribution at M places is a short Gaussian sum at each phase.
 * The optional inverse is a separate measurement of the coefficients.
 */
enum { PACKET_SPAN = 32, PACKET_TAPS = 2 * PACKET_SPAN + 1 };
typedef struct {
    int m;
    const Z *edge;
    const double *forward, *reverse;
    const C *taps;
    const double *correction;
    double peak;
} Band;

static inline Samples band_planes(const double *base, int size) {
    int width = size + 2 * PACKET_SPAN;
    /* All readers of this view take const data. The buffer is allocated and
       owned by the caller, which writes through the view during preparation. */
    double *p = (double *)base + PACKET_SPAN;
    return (Samples){p, p + width, p + 2 * width, p + 3 * width};
}

static int band_team(int team) {
#ifndef _OPENMP
    return team == 1;
#else
    return team >= 1 && team <= 64;
#endif
}

/* Input at signed indices -3M/64,...,3M/64. The multipliers are exp(2048 x^2)
 * with x the signed index divided by M. The final weighted row is binary64. */
API int certified_roots_band_weight(const Z *input, Z *scaled, C *precise, int m, int team) {
    if (!input || !scaled || m < 8192 || m > (1 << 21) || (m & (m - 1)) || !band_team(team) ||
        !supported())
        return -1;
    Tables tab;
    for (int i = 1; i <= SIDE; ++i)
        tab.inv[i] = inverse(line((double)i));
    int width = 3 * (m >> 6);
    D delta = line(2048. / m / m);
    D ratio = exponential((C){by(delta, 2.), line(0.)}, 0, &tab).x;
    int bad = 0;
#ifdef _OPENMP
#pragma omp parallel for num_threads(team) reduction(| : bad)
#endif
    for (int i = 0; i <= width; i += 512) {
        if (!supported())
            bad = 1;
        D a[512];
        int end = i + 512 > width ? width + 1 : i + 512;
        /* Restart each chunk at its physical index, without an out-of-object pointer. */
        for (int j = i; j < end; j += 32) {
            D w = exponential((C){by(delta, (double)j * j), line(0.)}, 8, &tab).x;
            D r = exponential((C){by(delta, 2. * j + 1.), line(0.)}, 2, &tab).x;
            for (int k = j; k < j + 32 && k < end; ++k) {
                a[k - i] = w;
                w = times(w, r);
                r = times(r, ratio);
            }
        }
        for (int j = i; j < end; ++j) {
            double w = a[j - i].h;
            for (int sign = 1; sign > -2; sign -= 2) {
                int k = width + sign * j;
                Z v = input[k];
                scaled[k] = (Z){w * v.x, w * v.y};
                if (precise)
                    precise[k] = scale(with(v), a[j - i]);
            }
        }
    }
    return bad ? -1 : 0;
}

static inline D band_integer(int64_t k, double unit) {
    double hi = (double)k;
    return (D){hi * unit, (double)(k - (int64_t)hi) * unit};
}

/* Store the exact lattice coordinates in high/low planes and create both
 * wrapped margins. A real coefficient row uses the Hermitian projection. */
API int certified_roots_band_prepare(const int64_t *samples, double *forward, double *reverse, int size,
                           int power, int real, int team) {
    if (!samples || !forward || !reverse || size < 2048 || size > (1 << 19) ||
        (size & (size - 1)) || power < 32 || power > 57 || !band_team(team) || !supported())
        return -1;
    double unit = ldexp(1., -power);
    int bad = 0;
#ifdef _OPENMP
#pragma omp parallel num_threads(team) reduction(| : bad)
#endif
    {
        if (!supported())
            bad = 1;
        Samples f = band_planes(forward, size);
        Samples r = band_planes(reverse, size);
#ifdef _OPENMP
#pragma omp for
#endif
        for (int i = -PACKET_SPAN; i < size + PACKET_SPAN; ++i) {
            int j = (unsigned)i & (size - 1);
            int k = (unsigned)-i & (size - 1);
            int64_t x = samples[j], y = samples[j + size];
            if (x < -(1LL << 61) || x >= (1LL << 61) || y < -(1LL << 61) || y >= (1LL << 61)) {
                bad = 1;
                f.rh[i] = f.rl[i] = f.ih[i] = f.il[i] = 0.;
                continue;
            }
            if (real) {
                if (samples[k] < -(1LL << 61) || samples[k] >= (1LL << 61) ||
                    samples[k + size] < -(1LL << 61) || samples[k + size] >= (1LL << 61)) {
                    bad = 1;
                    f.rh[i] = f.rl[i] = f.ih[i] = f.il[i] = 0.;
                    continue;
                }
                x += samples[k];
                y -= samples[k + size];
            }
            D a = band_integer(x, real ? .5 * unit : unit);
            D b = band_integer(y, real ? .5 * unit : unit);
            f.rh[i] = a.h;
            f.rl[i] = a.l;
            f.ih[i] = b.h;
            f.il[i] = b.l;
        }
#ifdef _OPENMP
#pragma omp for
#endif
        for (int i = -PACKET_SPAN; i < size + PACKET_SPAN; ++i) {
            int k = (unsigned)-i & (size - 1);
            r.rh[i] = f.rh[k];
            r.rl[i] = f.rl[k];
            r.ih[i] = f.ih[k];
            r.il[i] = f.il[k];
        }
    }
    return bad ? -1 : 0;
}

static inline B band_load(Samples z, int i) {
    return (B){{loadv(z.rh + i), loadv(z.rl + i)}, {loadv(z.ih + i), loadv(z.il + i)}};
}

static inline void band_interval(Samples y, const C *taps, int i, int side, D *real, D *imag) {
    /* The four residue classes use the same contiguous input reads. */
    for (int r = 0; r < 4; ++r) {
        B a = {pzero(), pzero()};
        for (int d = -PACKET_SPAN; d <= PACKET_SPAN; ++d) {
            B z = band_load(y, i + d);
            C w = taps[r * PACKET_TAPS + d + PACKET_SPAN];
            if (side)
                a = bplus(a, rotate(z, w));
            else {
                P weight = pack(w.x);
                a.x = padd(a.x, pmul(z.x, weight));
                a.y = padd(a.y, pmul(z.y, weight));
            }
        }
        D x[LANES], v[LANES];
        part(x, norm(a.x));
        part(v, norm(a.y));
        for (int b = 0; b < LANES; ++b) {
            real[r + 4 * b] = x[b];
            imag[r + 4 * b] = v[b];
        }
    }
}

static inline B band_phase(const C *w, int center, int origin, int mask) {
    D x[LANES], y[LANES];
    for (int t = 0; t < LANES; ++t) {
        C f = w[((unsigned)center * (origin + t)) & mask];
        x[t] = f.x;
        y[t] = f.y;
    }
    return (B){gather(x), gather(y)};
}

/* Add a short direct Gaussian convolution to each grid sample, including
 * the replicated ends used by the local disk calculation. */
static void band_insert(const Band *band, int n, int side, int rev, int both, const C *w,
                        Samples sm, int i) {
    int m = band->m, center = rev ? (n + 1) / 2 : n / 2;
    int start = side ? 1 + rev : 0;
    Samples y = band_planes(rev ? band->reverse : band->forward, m / 4);
    D x[4 * LANES], v[4 * LANES], u[4 * LANES], h[4 * LANES];
    band_interval(y, band->taps + start * 4 * PACKET_TAPS, i, side, x, v);
    if (both)
        band_interval(band_planes(band->reverse, m / 4), band->taps + 8 * PACKET_TAPS, i, 1, u, h);
    for (int t = 0; t < 4 * LANES; t += LANES) {
        int j = 4 * i + t;
        B a = {gather(x + t), gather(v + t)};
        if (side)
            a = product_b(a, band_phase(w, center, j, m - 1));
        if (both) {
            B b = {gather(u + t), gather(h + t)};
            b = product_b(b, band_phase(w, (n + 1) / 2, j, m - 1));
            a = bplus(a, (B){pneg(b.y), b.x});
        }
        B result = bplus(band_load(sm, j), a);
        write_sample(sm, j, result);
        if (j < SIDE_REACH)
            write_sample(sm, j + m, result);
        if (j >= m - SIDE_REACH)
            write_sample(sm, j - m, result);
    }
}

/* In the residual implementation the original coefficients are all used
 * in the ordinary grid. Only the roundoff correction is interpolated.
 * Three independent summation chains shorten the dependency path. */
static inline void band_adjust(const Band *q, Samples sm, int i) {
    int m = q->m, size = m / 4;
    const double *x = q->correction + PACKET_SPAN;
    const double *y = x + size + 2 * PACKET_SPAN;
    double real[4 * LANES], imag[4 * LANES];
    for (int r = 0; r < 4; ++r) {
        const C *w = q->taps + r * PACKET_TAPS + PACKET_SPAN;
        V u[3] = {SPLAT(0.), SPLAT(0.), SPLAT(0.)};
        V v[3] = {SPLAT(0.), SPLAT(0.), SPLAT(0.)};
        for (int k = -19; k <= 19; k += 3)
            for (int t = 0; t < 3; ++t) {
                V z = SPLAT(w[k + t].x.h);
                u[t] = VFMA(loadv(x + i + k + t), z, u[t]);
                v[t] = VFMA(loadv(y + i + k + t), z, v[t]);
            }
        V a = (u[0] + u[1]) + u[2], b = (v[0] + v[1]) + v[2];
#if LANES == 8
        /* Place the four phases in natural order without an aligned
           temporary spill on the Windows x64 stack. */
        __m256i at = _mm256_setr_epi32(0, 4, 8, 12, 16, 20, 24, 28);
        _mm512_i32scatter_pd(real + r, at, a, 8);
        _mm512_i32scatter_pd(imag + r, at, b, 8);
#else
        real[r] = a;
        imag[r] = b;
#endif
    }
    for (int t = 0; t < 4 * LANES; t += LANES) {
        int j = 4 * i + t;
        B a = band_load(sm, j);
        a.x.l += loadv(real + t);
        a.y.l += loadv(imag + t);
        write_sample(sm, j, a);
        if (j < SIDE_REACH)
            write_sample(sm, j + m, a);
        if (j >= m - SIDE_REACH)
            write_sample(sm, j - m, a);
    }
}

/* There are two separate calls using the same positive transform.
 * For the optional deterministic guard take the reversed plane, perform
 * the mathematical inverse and compare with the binary64 target.
 * When correction is supplied transform the precise weighted input and
 * compare with the forward plane. Store the small angular differences. */
API int certified_roots_band_compare(const double *plane, const Z *target, int size, int team,
                           const D *normalization, double *error, const C *precise,
                           double *correction) {
    if (!normalization || !target || !plane || !error || (correction && !precise) || size < 2048 ||
        size > (1 << 19) || (size & (size - 1)) || !band_team(team) || !supported())
        return -1;
    Tables tab;
    for (int i = 1; i <= SIDE; ++i)
        tab.inv[i] = inverse(line((double)i));
    void *raw = malloc(size * sizeof(C) + 63);
    C *w = malloc(size * sizeof(C));
    double *data = malloc((size + 2 * SIDE_REACH) * sizeof(C));
    if (!raw || !w || !data) {
        free(raw);
        free(w);
        free(data);
        return -102;
    }
    B *grid = (B *)(((uintptr_t)raw + 63) & ~(uintptr_t)63);
    twiddles(w, size, &tab);
    Samples y = band_planes(plane, size);
    int stride = size + 2 * SIDE_REACH;
    double *h = data + SIDE_REACH;
    Samples sm = {h, h + stride, h + 2 * stride, h + 3 * stride};
    double peak = 0.;
    int bad = 0;
#ifdef _OPENMP
#pragma omp parallel num_threads(team) reduction(max : peak) reduction(| : bad)
#endif
    {
        if (!supported())
            bad = 1;
#ifdef _OPENMP
#pragma omp for
#endif
        for (int i = 0; i < size; i += LANES) {
            if (correction) {
                int width = 3 * size / 16;
                D x[LANES], v[LANES];
                for (int j = 0; j < LANES; ++j) {
                    int k = i + j;
                    if (k >= size / 2)
                        k -= size;
                    C z = abs(k) <= width ? precise[k + width] : with((Z){0., 0.});
                    x[j] = z.x;
                    v[j] = z.y;
                }
                grid[i / LANES] = (B){gather(x), gather(v)};
            } else
                grid[i / LANES] = band_load(y, i);
        }
        transform_grid(grid, size / LANES, w, size);
#ifdef _OPENMP
#pragma omp for
#endif
        for (int i = 0; i < size / LANES; i += LANES)
            finish_samples(grid, w, size, sm, i);
#ifdef _OPENMP
#pragma omp for
#endif
        for (int k = -size / 2; k < size / 2; ++k) {
            int j = k & (size - 1);
            C p = {{sm.rh[j], sm.rl[j]}, {sm.ih[j], sm.il[j]}};
            p = scale(p, *normalization);
            int width = 3 * size / 16;
            if (correction) {
                p.x = plus((D){y.rh[j], y.rl[j]}, neg(p.x));
                p.y = plus((D){y.ih[j], y.il[j]}, neg(p.y));
                double *x = correction + PACKET_SPAN;
                double *u = x + size + 2 * PACKET_SPAN;
                x[j] = p.x.h;
                u[j] = p.y.h;
                if (j < PACKET_SPAN) {
                    x[j + size] = p.x.h;
                    u[j + size] = p.y.h;
                }
                if (j >= size - PACKET_SPAN) {
                    x[j - size] = p.x.h;
                    u[j - size] = p.y.h;
                }
            } else if (abs(k) <= width) {
                Z v = target[k + width];
                p.x = plus(p.x, line(-v.x));
                p.y = plus(p.y, line(-v.y));
            }
            double value = fabs(p.x.h) + fabs(p.x.l) + fabs(p.y.h) + fabs(p.y.l);
            if (!(value < 1.))
                bad = 1;
            if (peak < value)
                peak = value;
        }
    }
    free(data);
    free(w);
    free(raw);
    *error = (peak + (correction ? 0x1p-65 : 0x1p-56)) * 1.000001;
    return bad ? -1 : 0;
}
