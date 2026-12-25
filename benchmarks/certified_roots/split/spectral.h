/* Compensated synthesis of the exact polynomial from the finite packet
 * experiment. Included only by the CERTIFIED_ROOTS_SPECTRAL build of focus.c.
 * Every frequency transform has the positive sign. Reversing the sample
 * order here implements the synthesis with the opposite sign. */
typedef struct {
    const C *values;
    double charge;
    int left, right;
} Spectral;

static int spectral_team(int team) {
#ifdef _OPENMP
    return team >= 1 && team <= 64;
#else
    return team == 1;
#endif
}

/* The short sweep uses the standard synthesis library. Its disk kernel
 * has a different phase layout and must never run the full-table inverse. */
#ifndef CERTIFIED_ROOTS_SHORT_SWEEP
/* First h values of the convolution of a plateau of ones with the two
 * families of probability boxes. Exactly the shoulder used by packets.py.
 * Use compensated prefix differences and an exact power of two per pass. */
API int certified_roots_spectral_shoulder(int b, int q, int a, int extra, int h, D *taper) {
    if (!taper || !supported() || h < 0 || h > (1 << 19) || b < 1 || b > (1 << 20) ||
        a < 1 || a > (1 << 20) || (b & (b - 1)) || (a & (a - 1)) || q < 1 || q > 21 ||
        extra < 0 || extra > 3 || h != (b - 1) * q + (a - 1) * extra)
        return -1;
    if (!h)
        return 0;
    D *sums = malloc((size_t)h * sizeof(D));
    if (!sums)
        return -102;
    for (int i = 0; i < h; ++i)
        taper[i] = line(1.);
    for (int t = 0; t < q + extra; ++t) {
        int length = t < q ? b : a;
        if (length == 1)
            continue;
        double unit = 1. / length;
        D total = line(0.);
        for (int i = 0; i < h; ++i) {
            total = plus(total, taper[i]);
            sums[i] = total;
        }
        for (int i = 0; i < h; ++i) {
            D u = sums[i];
            if (i >= length)
                u = plus(u, neg(sums[i - length]));
            taper[i] = (D){u.h * unit, u.l * unit};
        }
    }
    free(sums);
    return 0;
}

/* Normalized binary64 pair for k times an exact power of two. Guard the
 * signed cast even if a malformed tape is supplied directly to the ABI. */
static inline D spectral_value(int64_t k, double unit, int *bad) {
    if (k < -(1LL << 61) || k >= (1LL << 61)) {
        *bad = 1;
        return line(0.);
    }
    double hi = (double)k;
    return (D){hi * unit, (double)(k - (int64_t)hi) * unit};
}

static inline C spectral_sample(Samples samples, int j) {
    return (C){{samples.rh[j], samples.rl[j]}, {samples.ih[j], samples.il[j]}};
}

static inline Samples spectral_planes(double *raw, int r, int a) {
    int d = r + 2 * SIDE_REACH;
    double *base = raw + 4 * a * d + SIDE_REACH;
    return (Samples){base, base + d, base + 2 * d, base + 3 * d};
}

/* table[0].x = 1/sqrt(size), table[1] = exp(-2 pi i/3).
 * table[2+j] is exp(2 pi i 2^j/r). The driver checks the tiny table
 * against Arb. Use it instead of the longer exponential recurrence here. */
API int certified_roots_spectral_add(const int64_t *samples, int r, int axes, int power, const C *table,
                           int n, int start, int length, int h, const D *taper, int real,
                           int team, C *row, double *energy) {
    if (!samples || !table || !taper || !row || !energy || !supported() || !spectral_team(team) ||
        r < 64 || r > (1 << 21) || (r & (r - 1)) || (axes != 1 && axes != 3) ||
        power < 1 || power > 96 || n < 4096 || n > (1 << 20) || h < 0 || h > n ||
        start <= h || start > n || length < 1 || length > n || start + length + h > n ||
        length + 2 * h > axes * r || real < 0 || real > 1)
        return -1;
    int size = axes * r;
    void *raw = malloc((size_t)r * sizeof(C) + 63);
    C *w = malloc((size_t)r * sizeof(C));
    double *data = malloc((size_t)axes * (r + 2 * SIDE_REACH) * sizeof(C));
    if (!raw || !w || !data) {
        free(raw);
        free(w);
        free(data);
        return -102;
    }
    B *grid = (B *)(((uintptr_t)raw + 63) & ~(uintptr_t)63);
    w[0] = one();
    for (int level = 0, b = 1; b < r; ++level, b *= 2)
        for (int i = 0; i < b; ++i)
            w[i + b] = mul(w[i], table[level + 2]);
    Samples f = spectral_planes(data, r, 0), g = f, v = f;
    if (axes == 3) {
        g = spectral_planes(data, r, 1);
        v = spectral_planes(data, r, 2);
    }
    const double unit = ldexp(1., -power);
    const C third = table[1], other = {third.x, neg(third.y)};
    int bad = 0;
    /* Accumulation uses identical contiguous blocks on every team. */
    enum { PARCEL_N = 4096 };
    double parts[3 * (1 << 21) / PARCEL_N];
    int blocks = (size + PARCEL_N - 1) / PARCEL_N;
#ifdef _OPENMP
#pragma omp parallel num_threads(team) reduction(| : bad)
#endif
    {
        if (!supported())
            bad = 1;
#ifdef _OPENMP
#pragma omp for
#endif
        for (int b = 0; b < blocks; ++b) {
            double ss = 0.;
            int stop = (b + 1) * PARCEL_N;
            if (stop > size)
                stop = size;
            for (int j = b * PARCEL_N; j < stop; ++j) {
                double x = (double)samples[j] * unit;
                double y = (double)samples[j + size] * unit;
                ss += x * x + y * y;
            }
            parts[b] = ss;
        }
        for (int a = 0; a < axes; ++a) {
            Samples z = spectral_planes(data, r, a);
#ifdef _OPENMP
#pragma omp for
#endif
            for (int i = 0; i < r; i += LANES) {
                D xs[LANES], ys[LANES];
                for (int l = 0; l < LANES; ++l) {
                    int j = a * r - axes * (i + l);
                    if (j < 0)
                        j += size;
                    xs[l] = spectral_value(samples[j], unit, &bad);
                    ys[l] = spectral_value(samples[j + size], unit, &bad);
                }
                grid[i / LANES] = (B){gather(xs), gather(ys)};
            }
            transform_grid(grid, r / LANES, w, r);
#ifdef _OPENMP
#pragma omp for
#endif
            for (int i = 0; i < r / LANES; i += LANES)
                finish_samples(grid, w, r, z, i);
        }
#ifdef _OPENMP
#pragma omp for
#endif
        for (int j = start - h; j < start + length + h; ++j) {
            int k = j & (r - 1);
            C z = spectral_sample(f, k);
            if (axes == 3) {
                C left = spectral_sample(g, k), right = spectral_sample(v, k);
                int u = j % 3;
                if (u) {
                    left = mul(left, u == 1 ? third : other);
                    right = mul(right, u == 1 ? other : third);
                }
                z = add(z, add(left, right));
            }
            z = scale(z, table[0].x);
            if (real)
                z.y = line(0.);
            if (j < start || j >= start + length) {
                if (!(mass(mainpart(z)) < 0x1p-24))
                    bad = 1;
                int pos = j < start ? j - start + h : start + length + h - 1 - j;
                z = scale(z, taper[pos]);
            }
            row[j] = add(row[j], z);
        }
    }
    double total = 0.;
    for (int b = 0; b < blocks; ++b)
        total += parts[b];
    *energy = total;
    free(raw);
    free(w);
    free(data);
    return bad ? -3 : 0;
}


#endif

/* With the input scaled into the unit box, the caller adds
 * 2^79 times the uniform synthesis error to the mass of each changed
 * coefficient. Thus half the new 2^-74 W allowance covers the 13-fold
 * interpolation amplification. */
static inline double spectral_mass(const Spectral *s, int j) {
    double base = mass(mainpart(s->values[j]));
    return j < s->left || j > s->right ? base : base + s->charge;
}

static inline double spectral_fill(B *grid, const Spectral *s, const D *weights, int n,
                                   int m, int last, int i, int side, int reverse, int both) {
    D xs[LANES], ys[LANES];
    double total = 0.;
    for (int b = 0; b < LANES; ++b) {
        int j = side ? i + b : (i + b + n / 2) & (m - 1);
        if (j <= last) {
            int k = reverse ? n - j : j;
            D w = weights[side ? j : abs(j - n / 2)];
            C z = s->values[k];
            double a = spectral_mass(s, k);
            if (both) {
                z.y = s->values[n - j].x;
                a += spectral_mass(s, n - j);
            }
            xs[b] = times(w, z.x);
            ys[b] = times(w, z.y);
            total += a * w.h;
        } else {
            xs[b] = ys[b] = line(0.);
        }
    }
    grid[i / LANES] = (B){gather(xs), gather(ys)};
    return total;
}

/* Compare to the input row in the common scale, using both limbs. The
 * output entries are upper bounds for the norm and the largest component
 * difference, together with a lower bound for the norm of the input. */
API int certified_roots_spectral_compare(const Z *orig, const C *values, int n, int real, int left,
                              int right, double *report) {
    if (!orig || !values || !report || !supported() || n < 4096 || n > (1 << 20) ||
        left < 320 || right > n - 320 || right < left || (real != 0 && real != 1))
        return -1;
    double dd = 0., peak = 0., aa = 0.;
    for (int j = 0; j <= n; ++j) {
        Z a = orig[j];
        C z = values[j];
        if (!(fabs(a.x) <= 1. && fabs(a.y) <= 1.) ||
            (real && (a.y != 0. || z.y.h != 0. || z.y.l != 0.)))
            return -1;
        if ((j < left || j > right) &&
            (z.x.h != a.x || z.y.h != a.y || z.x.l != 0. || z.y.l != 0.))
            return -1;
        /* The low term is included in absolute value after subtraction
         * of the high. An exact TwoSum makes this safe at cancellation. */
        D dx = sum(z.x.h, -a.x), dy = sum(z.y.h, -a.y);
        double x = fabs(dx.h) + fabs(dx.l) + fabs(z.x.l);
        double y = fabs(dy.h) + fabs(dy.l) + fabs(z.y.l);
        if (!(x + y < 0x1p-26))
            return -3;
        peak = fmax(peak, fmax(x, y));
        dd += x * x + y * y;
        aa += a.x * a.x + a.y * a.y;
    }
    report[0] = (1. + 0x1p-24) * sqrt(dd) + 0x1p-450;
    report[1] = (1. + 0x1p-24) * peak + 0x1p-950;
    report[2] = (1. - 0x1p-24) * sqrt(aa);
    return 0;
}
