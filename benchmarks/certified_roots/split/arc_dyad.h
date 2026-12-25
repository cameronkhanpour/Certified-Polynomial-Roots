/* Local pairs followed by two short transform axes.
 *
 * At positions i=2(b*K+j), store (a_i+a_{i+1},a_i-a_{i+1}).
 * These samples stay live through the proposal and certificate readout.
 * Only the mixed columns are unpaired.
 */
#ifndef CERTIFIED_ROOTS_ARC_DYAD_H
#define CERTIFIED_ROOTS_ARC_DYAD_H
#if defined(_OPENMP) || !defined(CERTIFIED_ROOTS_ARC_LOCAL)
#error the dyadic layout is for the local serial build
#endif

static inline void dyad_put(B *dst, B a, B b) {
#if LANES == 8
    const __m512i even = _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0);
    const __m512i odd = _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1);
    B l, r;
#define DYAD_SHUFFLE(f)                                                                                \
    l.f = _mm512_permutex2var_pd(a.f, even, b.f);                                                      \
    r.f = _mm512_permutex2var_pd(a.f, odd, b.f)
    DYAD_SHUFFLE(x.h);
    DYAD_SHUFFLE(x.l);
    DYAD_SHUFFLE(y.h);
    DYAD_SHUFFLE(y.l);
#undef DYAD_SHUFFLE
#else
    B l = a, r = b;
#endif
    dst[0] = bplus(l, r);
    dst[1] = bminus(l, r);
}

static void dyad_samples(B *restrict pairs, const B *restrict a, int m) {
    /* All loads after the optional endpoint are from padded zeros. */
    for (int i = 0; i <= m / (2 * LANES); i += 2)
        dyad_put(pairs + i, a[i], a[i + 1]);
}

/* Quarter turns are exact shuffles. Eagerly separate neighboring
 * four-point grids to keep their butterfly values in registers. */
static inline void dyad_fourier(B *restrict f, int m, const C *restrict w, int full) {
    for (int s = m; s > 4; s >>= 1) {
        int h = s / 2, step = full / s;
        for (int b = 0; b < m; b += s) {
            B x = f[b], y = f[b + h];
            f[b] = bplus(x, y);
            f[b + h] = bminus(x, y);
            for (int i = 1; i < h; ++i) {
                B a = f[b + i], v = f[b + h + i];
                f[b + i] = bplus(a, v);
                f[b + i + h] = rotate(bminus(a, v), w[step * i]);
            }
        }
        if (s >= 512) {
            for (int j = 0; j < m; j += h)
                dyad_fourier(f + j, h, w, full);
            return;
        }
    }
    for (int j = 0; j < m; j += 4) {
        B u = bplus(f[j], f[j + 2]), v = bplus(f[j + 1], f[j + 3]);
        B x = bminus(f[j], f[j + 2]), y = bminus(f[j + 1], f[j + 3]);
        B iy = {pneg(y.y), y.x};
        f[j] = bplus(u, v);
        f[j + 1] = bminus(u, v);
        f[j + 2] = bplus(x, iy);
        f[j + 3] = bminus(x, iy);
    }
}

static void dyad_across(const B *restrict pairs, B *restrict out, B *restrict tmp, int length, int k,
                        const C *w) {
    /* The first length/2 blocks are full. The next has at most one
     * coefficient, and the remainder are identically zero. */
    B *x = tmp, *y = tmp + length;
    for (int j = 0; j < k; j += LANES) {
        int h = length / 2, off = 2 * j / LANES;
        B a = pairs[off], v = pairs[off + 1];
        if (!j) {
            B a1 = pairs[length * k / LANES], v1 = pairs[length * k / LANES + 1];
            x[0] = bplus(a, a1);
            x[h] = bminus(a, a1);
            y[0] = bplus(v, v1);
            y[h] = bminus(v, v1);
        } else {
            x[0] = x[h] = a;
            y[0] = y[h] = v;
        }
        for (int b = 1; b < h; ++b) {
            int i = 2 * ((b * k + j) / LANES);
            B l = pairs[i], r = pairs[i + 1];
            x[b] = l;
            y[b] = r;
            x[b + h] = rotate(l, w[b]);
            y[b + h] = rotate(r, w[b]);
        }
        dyad_fourier(x, h, w, length);
        dyad_fourier(x + h, h, w, length);
        dyad_fourier(y, h, w, length);
        dyad_fourier(y + h, h, w, length);
        for (int t = 0; t < length; t += LANES) {
            B *left = out + 2 * (t / LANES) * k + j;
            B *right = left + k;
#if LANES == 8
            P xr[LANES], xi[LANES], yr[LANES], yi[LANES];
            for (int l = 0; l < LANES; ++l) {
                int h = bitrev(t + l, length);
                xr[l] = x[h].x;
                xi[l] = x[h].y;
                yr[l] = y[h].x;
                yi[l] = y[h].y;
            }
            fast_put(left, xr, xi);
            fast_put(right, yr, yi);
#else
            int h = bitrev(t, length);
            *left = x[h];
            *right = y[h];
#endif
        }
    }
}

static inline B dyad_half(B a) {
    return (B){{a.x.h * SPLAT(.5), a.x.l * SPLAT(.5)}, {a.y.h * SPLAT(.5), a.y.l * SPLAT(.5)}};
}

static B dyad_fine(const C *w, int j, int m) {
    C c[LANES];
    for (int l = 0; l < LANES; ++l)
        c[l] = phase_at(w, (l * j) & (m - 1), m);
    return assemble(c);
}

static void dyad_join(B *restrict matrix, B *restrict phase, Samples out, int m, int length, int k,
                      const C *w) {
    B last = dyad_fine(w, 1, m);
    for (int j = 0; j < k; ++j)
        phase[j] = dyad_fine(w, 2 * j, m);
    for (int t = 0; t < length; t += LANES) {
        B *x = matrix + 2 * (t / LANES) * k, *y = x + k;
        for (int j = 0; j < k; ++j) {
            B angle = renorm(rotate(phase[j], w[2 * j * (t / LANES)]));
            x[j] = product_b(x[j], angle);
            y[j] = product_b(y[j], angle);
        }
        dyad_fourier(x, k, w, m / LANES);
        dyad_fourier(y, k, w, m / LANES);
        for (int h = 0; h < k; ++h) {
            int j = bitrev(h, k), target = h * length + t;
            B a = dyad_half(bplus(x[j], y[j]));
            B b = dyad_half(bminus(x[j], y[j]));
            B angle = renorm(rotate(last, w[target / LANES]));
            b = product_b(b, angle);
            ac_store(out, target, bplus(a, b));
            ac_store(out, target + m / 2, bminus(a, b));
        }
    }
}

static int ac_transform(const Workspace *q, int m, Samples sm, int center, double weight) {
    if (!(weight >= 1. && weight < 0x1p100) || m < 1024 || m > (1 << 21) || (m & (m - 1)) ||
        q->workers != 1 || !q->pairs)
        return -100;
    int length = 2 * ac_rate(m), k = m / (2 * length);
    if (length < 8 || k < 8 || length > 2 * AC_RATE)
        return -100;
    size_t count = k > 2 * length ? k : 2 * length;
    size_t bytes = count * sizeof(B) + 63;
    void *raw = malloc(bytes);
    if (!raw)
        return -102;
    B *tmp = (B *)(((uintptr_t)raw + 63) & ~(uintptr_t)63);
    C w[2 * AC_RATE];
    for (int j = 0; j < length; ++j)
        w[j] = q->w[j * (m / (length * LANES))];
    q->stats[2] += bytes + sizeof(w);
    q->stats[8] += m / 4 + LANES;
    dyad_samples(q->pairs, q->grid, m);
    dyad_across(q->pairs, q->grid, tmp, length, k, w);
    dyad_join(q->grid, tmp, sm, m, length, k, q->w);
    if (center)
        ac_shift(sm, center, m, q->w);
    pair_wrap(sm, m);
    free(raw);
    return 0;
}
#endif
