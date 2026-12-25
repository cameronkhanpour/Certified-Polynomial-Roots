/* A compensated merge from contiguous, half-filled Fourier grids.
 * Included by focus.c after the compact kernels. All shifts and rotations
 * are non-rigorous only in the proposal. The verifier includes both
 * interpolation and rounding in its error budget. */
#if !defined(CERTIFIED_ROOTS_ARC_MIXED) || !defined(CERTIFIED_ROOTS_RETAINED) || defined(_OPENMP)
#error "the local-grid certificate uses the serial retained mixed profile"
#endif
#ifdef CERTIFIED_ROOTS_ARC_DYAD
enum { AC_RATE = 128 };
#else
#include <arc_check_weights.h>

enum { AC_COLS = 128, AC_HALF = AC_COLS / 2, AC_LEFT = 40 };
_Static_assert((int)AC_REACH <= (int)AC_HALF && AC_REACH % 2 == 0, "tap layout");
_Static_assert(AC_LEFT % LANES == 0 && (int)AC_LEFT >= (int)AC_REACH, "strip alignment");
_Static_assert(AC_RATE == 128 && AC_REACH == 36, "table profile");

typedef struct {
    /* Vary the cache-set offset between successive rows. */
    double xh[AC_COLS + 8], xl[AC_COLS + 8], yh[AC_COLS + 8], yl[AC_COLS + 8];
} AcLane;

typedef struct {
    AcLane lane[2];
} AcRow;
#endif

static void pair_wrap(Samples s, int m);

#if LANES == 8
#define ac_read _mm512_loadu_pd
#else
#define ac_read loadv
#endif

static inline void ac_store(Samples s, int k, B z) {
#if LANES == 8
    z = renorm(z);
    _mm512_storeu_pd(s.rh + k, z.x.h);
    _mm512_storeu_pd(s.rl + k, z.x.l);
    _mm512_storeu_pd(s.ih + k, z.y.h);
    _mm512_storeu_pd(s.il + k, z.y.l);
#else
    write_sample(s, k, z);
#endif
}

static inline B ac_load(Samples s, int k) {
    return (B){{ac_read(s.rh + k), ac_read(s.rl + k)}, {ac_read(s.ih + k), ac_read(s.il + k)}};
}

#ifndef CERTIFIED_ROOTS_ARC_DYAD
/* A block of d=p/2 coefficients is centered at d/2 on a p-site
 * grid. The last block may have one extra coefficient at +d/2.
 * Process rows backwards. The p outputs of one row can overwrite
 * only inputs already consumed, including the optional endpoint. */
static void ac_blocks(B *grid, int p, int rate, B *scratch, C *local, Samples s, const Tables *tab) {
    int size = p / LANES, width = size / 4;
    short_table(local, p, tab);
#if LANES == 8
    phase_grid(scratch + size, local, p);
#endif
    for (int b = rate - 1; b >= 0; --b) {
        const B *in = grid + b * size / 2;
        memcpy(scratch + 3 * width, in, width * sizeof(B));
        memcpy(scratch, in + width, width * sizeof(B));
        memset(scratch + width, 0, 2 * width * sizeof(B));
        if (b + 1 == rate) {
            const B end = in[2 * width];
#if LANES == 8
            scratch[width] = (B){{_mm512_maskz_mov_pd(1, end.x.h), _mm512_maskz_mov_pd(1, end.x.l)},
                                 {_mm512_maskz_mov_pd(1, end.y.h), _mm512_maskz_mov_pd(1, end.y.l)}};
#else
            scratch[width] = end;
#endif
        }
        fourier(scratch, size, local, size);
        for (int i = 0; i < size; i += LANES)
            finish_samples(scratch, local, p, s, i);
        for (int i = 0; i < size; ++i)
            grid[b * size + i] = ac_load(s, i * LANES);
    }
}

#if LANES == 8
static inline void ac_split(V v, double *a, double *b) {
    V p = _mm512_permutexvar_pd(_mm512_set_epi64(7, 5, 3, 1, 6, 4, 2, 0), v);
    memcpy(a, &p, 4 * sizeof(double));
    memcpy(b, (const double *)&p + 4, 4 * sizeof(double));
}
#endif

/* The last 128 columns are new. Keep the adjacent strip, including
 * its low limbs, across all consecutive output arcs. Complete the
 * zero-padded FFT on the block axis before taking any tap. */
static void ac_next(AcRow *out, const B *samples, const C *w, B *f, int p, int rate, int start,
                    int half) {
    for (int j = 0; j < AC_COLS; j += LANES) {
        int at = (j + start) & (p - 1);
        for (int b = 0; b < rate; ++b)
            f[b] = samples[(b * p + at) / LANES];
        memset(f + rate, 0, rate * sizeof(B));
        fourier(f, 2 * rate, w, 4 * rate);
        for (int k = 0; k < 2 * rate; ++k) {
            B z = renorm(f[bitrev(k, 2 * rate)]);
            int i = half * AC_HALF + j / 2;
#if LANES == 8
            AcLane *a = out[k].lane;
            ac_split(z.x.h, a[0].xh + i, a[1].xh + i);
            ac_split(z.x.l, a[0].xl + i, a[1].xl + i);
            ac_split(z.y.h, a[0].yh + i, a[1].yh + i);
            ac_split(z.y.l, a[0].yl + i, a[1].yl + i);
#else
            AcLane *a = &out[k].lane[j & 1];
            a->xh[i] = z.x.h;
            a->xl[i] = z.x.l;
            a->yh[i] = z.y.h;
            a->yl[i] = z.y.l;
#endif
        }
    }
}

/* A real linear combination of normalized complex samples. Keep
 * eight angular sites per vector and accumulate two vectors at once. */
/* Start at 8W, with total tap mass below 2.33. Every subtraction
 * of consecutive high accumulators is exact by Sterbenz's lemma.
 * Recover its missing increment with the second fused operation. */
static inline P ac_increment(P s, P x, P w) {
    V z = VFMA(x.h, w.h, s.h);
    V r = VFMA(x.h, w.h, s.h - z);
    V d = VFMA(x.l, w.h, VFMA(x.h, w.l, r));
    return (P){z, s.l + d};
}
static inline B ac_update(B u, const AcLane *a, int i, P w) {
    P x = {ac_read(a->xh + i), ac_read(a->xl + i)}, y = {ac_read(a->yh + i), ac_read(a->yl + i)};
    return (B){ac_increment(u.x, x, w), ac_increment(u.y, y, w)};
}

static inline B ac_phase(B v, C w, int j) {
    v = rotate(renorm(v), w);
#if LANES == 8
    (void)j;
    V sign = _mm512_set_pd(-1., 1., -1., 1., -1., 1., -1., 1.);
#else
    V sign = (j & 1) ? -1. : 1.;
#endif
    return (B){{sign * v.x.h, sign * v.x.l}, {sign * v.y.h, sign * v.y.l}};
}

static void ac_filter(const AcRow *r, B *u, int parity, int t, int rate, C w, double bias) {
    const D *tap = ac_table[t * (AC_RATE / rate)];
    for (int j = 0; j < AC_HALF; j += 2 * LANES) {
        B x = {pack(line(bias)), pack(line(bias))}, y = x;
        for (int k = 0; k <= 2 * AC_REACH; ++k) {
            int h = parity + k;
            int i = j + h / 2 + (AC_LEFT - AC_REACH) / 2;
            P c = pack(tap[k]);
            x = ac_update(x, r->lane + (h & 1), i, c);
            y = ac_update(y, r->lane + (h & 1), i + LANES, c);
        }
        x.x.h -= SPLAT(bias);
        x.y.h -= SPLAT(bias);
        y.x.h -= SPLAT(bias);
        y.y.h -= SPLAT(bias);
        u[j / LANES] = ac_phase(x, w, j);
        u[j / LANES + 1] = ac_phase(y, w, j + LANES);
    }
}

static void ac_write(Samples s, int start, int rate, const B *temp) {
    for (int j = 0; j < AC_HALF; j += LANES) {
        int t = 0;
#if LANES == 8
        for (; t + LANES <= rate; t += LANES) {
            P x[LANES], y[LANES];
            for (int i = 0; i < LANES; ++i) {
                B v = temp[((t + i) * AC_HALF + j) / LANES];
                x[i] = v.x;
                y[i] = v.y;
            }
            B rows[LANES];
            fast_put(rows, x, y);
            for (int i = 0; i < LANES; ++i)
                ac_store(s, (start + 2 * (j + i)) * rate + t, rows[i]);
        }
#endif
        for (; t < rate; ++t) {
            B v = renorm(temp[(t * AC_HALF + j) / LANES]);
            D x[LANES], y[LANES];
            part(x, v.x);
            part(y, v.y);
            for (int i = 0; i < LANES; ++i) {
                int k = (start + 2 * (j + i)) * rate + t;
                s.rh[k] = x[i].h;
                s.rl[k] = x[i].l;
                s.ih[k] = y[i].h;
                s.il[k] = y[i].l;
            }
        }
    }
}

#endif

static void ac_shift(Samples s, int center, int m, const C *w) {
    C phase[LANES];
    for (int i = 0; i < LANES; ++i)
        phase[i] = phase_at(w, (-center * i) & (m - 1), m);
    B fine = assemble(phase);
    for (int j = 0; j < m; j += LANES) {
        int u = (int)((-(int64_t)center * j) & (m - 1));
        B weight = renorm(rotate(fine, phase_at(w, u, m)));
        ac_store(s, j, product_b(ac_load(s, j), weight));
    }
}

static int ac_rate(int m) {
    /* The smallest period is 256. Use O(log^2 m) blocks. */
    int ell = __builtin_ctz(m) + 1, rate = 1;
    while (4 * rate < ell * ell && rate < AC_RATE && 512 * rate <= m)
        rate *= 2;
    return rate;
}

#ifdef CERTIFIED_ROOTS_ARC_DYAD
#include "arc_dyad.h"
#else
static int ac_transform(const Workspace *q, int m, Samples sm, int center, double weight) {
    if (!(weight >= 1. && weight < 0x1p100) || m < 1024 || m > (1 << 21) || (m & (m - 1)) ||
        q->workers != 1)
        return -100;
    int rate = ac_rate(m), p = m / rate;
    size_t rowbytes = (size_t)(2 * rate) * sizeof(AcRow);
    size_t localbytes = (size_t)(p / LANES + LANES) * sizeof(C);
    size_t forward = (size_t)p * sizeof(C) + EXTRA_BYTES;
    size_t merge = (size_t)rate * (2 * sizeof(B) + AC_HALF * sizeof(C));
    size_t bytes = (forward > merge ? forward : merge) + 63;
    void *raw = malloc(bytes);
    AcRow *cache = malloc(rowbytes);
    C *local = malloc(localbytes);
    if (!raw || !cache || !local) {
        free(local);
        free(cache);
        free(raw);
        return -102;
    }
    C w[4 * AC_RATE];
    size_t extra = bytes + rowbytes + localbytes + sizeof(w);
    /* Include all interpolation scratch. The reported upper bound
     * charges the allocations again for each ring and orientation. */
    q->stats[2] += extra;
    q->stats[8] += (uint64_t)(m / 2) * (__builtin_ctz(rate) + 2);
    q->stats[8] += (uint64_t)AC_COLS * rate * (__builtin_ctz(rate) + 1);
    B *f = (B *)(((uintptr_t)raw + 63) & ~(uintptr_t)63);
    ac_blocks(q->grid, p, rate, f, local, sm, q->tab);
    twiddles(w, 4 * rate, q->tab);
    B *temp = f + 2 * rate;
    ac_next(cache, q->grid, w, f, p, rate, -AC_LEFT, 0);
    for (int lo = 0; lo < p; lo += AC_COLS) {
        ac_next(cache, q->grid, w, f, p, rate, lo + AC_COLS - AC_LEFT, 1);
        for (int h = 0; h < 2; ++h) {
            for (int t = 0; t < rate; ++t) {
                int k = h * rate + t;
                ac_filter(cache + k, temp + t * (AC_HALF / LANES), h, t, rate, w[k], 8. * weight);
            }
            ac_write(sm, lo + h, rate, temp);
        }
        for (int k = 0; k < 2 * rate; ++k) {
            for (int h = 0; h < 2; ++h) {
                AcLane *a = cache[k].lane + h;
#define AC_SAVE(v) memcpy(a->v, a->v + AC_HALF, AC_HALF * sizeof(double))
                AC_SAVE(xh);
                AC_SAVE(xl);
                AC_SAVE(yh);
                AC_SAVE(yl);
#undef AC_SAVE
            }
        }
    }
    free(local);
    free(cache);
    free(raw);
    if (center)
        ac_shift(sm, center, m, q->w);
    pair_wrap(sm, m);
    return 0;
}

#endif
#undef ac_read

/* The primary grid has two consumers. Its two-site rows can also
 * supply the endpoint windows for the proposal. Subsequent grids
 * are private to the verifier and need no row access after the FFT. */
static inline int ac_finish_grid(const Workspace *q, int m, Samples sm, int center, double weight,
                                 int primary, const C *w) {
#ifdef CERTIFIED_ROOTS_ARC_CENTER_ONLY
    if (!primary) {
        transform_grid(q->grid, m / LANES, w, m / LANES);
        for (int i = 0; i < m / LANES; i += LANES)
            finish_samples(q->grid, w, m, sm, i);
        return 0;
    }
#else
    (void)primary;
    (void)w;
#endif
    return ac_transform(q, m, sm, center, weight);
}
