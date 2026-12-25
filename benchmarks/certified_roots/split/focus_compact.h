/* Optional compact realization of the Focus grids.
 * The exponentials are the same truncated series as in enclose_kernels.h.
 * No low limb is discarded when forming the weights or the grid. */

#if LANES == 8
static inline P exp_real8(P t, int folds, const Tables *tab) {
    /* Same real series, normalization and squaring steps as exponential. */
    P z = norm(pby(t, SPLAT(ldexp(1., -folds))));
    P unit = pack(line(1.)), y = unit;
    for (int i = 20; i >= 1; --i) {
        P u = norm(pmul(z, y));
        P v = norm(pmul(u, pack(tab->inv[i])));
        y = norm(padd(unit, v));
    }
    for (int i = 0; i < folds; ++i)
        y = norm(pmul(y, y));
    return y;
}

static void fast_weights(D *dst, int start, int end, D delta, D ratio, double bias,
                         const Tables *tab) {
    /* Each lane advances through one 32-entry segment. */
    int i = start;
    for (; i + 8 * 32 <= end; i += 8 * 32) {
        V j = SPLAT((double)i) + _mm512_set_pd(224, 192, 160, 128, 96, 64, 32, 0);
        P d = pack(delta);
        P u = norm(padd(norm(pby(d, j * j)), (P){j * SPLAT(bias), SPLAT(0.)}));
        P v = norm(padd(norm(pby(d, j + j + SPLAT(1.))), pack(line(bias))));
        P a = exp_real8(u, 8, tab), b = exp_real8(v, 2, tab);
        for (int h = 0; h < 32; ++h) {
            D z[8];
            part(z, a);
            for (int t = 0; t < 8; ++t)
                dst[i + 32 * t + h] = z[t];
            a = norm(pmul(a, b));
            b = norm(pmul(b, pack(ratio)));
        }
    }
    grow_weights(dst, i, end, delta, ratio, bias, tab);
}
#else
#define fast_weights grow_weights
#endif

#if LANES == 8
static inline void swap8(V *v) {
    V a[8], b[8];
    for (int i = 0; i < 8; i += 2) {
        a[i] = _mm512_unpacklo_pd(v[i], v[i + 1]);
        a[i + 1] = _mm512_unpackhi_pd(v[i], v[i + 1]);
    }
    for (int i = 0; i < 8; i += 4) {
        for (int j = i; j < i + 2; ++j) {
            b[j] = _mm512_shuffle_f64x2(a[j], a[j + 2], 0x44);
            b[j + 2] = _mm512_shuffle_f64x2(a[j], a[j + 2], 0xee);
        }
    }
    for (int j = 0; j < 2; ++j) {
        V r0 = _mm512_shuffle_f64x2(b[j], b[j + 4], 0x88);
        V r1 = _mm512_shuffle_f64x2(b[j], b[j + 4], 0xdd);
        V r2 = _mm512_shuffle_f64x2(b[j + 2], b[j + 6], 0x88);
        V r3 = _mm512_shuffle_f64x2(b[j + 2], b[j + 6], 0xdd);
        v[j] = r0;
        v[j + 2] = r1;
        v[j + 4] = r2;
        v[j + 6] = r3;
    }
}
static inline void fast_put(B *rows, const P *xr, const P *yi) {
    V v[8];
#define FIELD(a, f, g)                                                                             \
    for (int i = 0; i < 8; ++i)                                                                    \
        v[i] = (a)[i].f;                                                                           \
    swap8(v);                                                                                      \
    for (int i = 0; i < 8; ++i)                                                                    \
    rows[i].g.f = v[i]
    FIELD(xr, h, x);
    FIELD(xr, l, x);
    FIELD(yi, h, y);
    FIELD(yi, l, y);
#undef FIELD
}
#endif

static void short_table(C *w, int m, const Tables *tab) {
    twiddles(w, m / LANES, tab);
#if LANES == 8
    for (int i = 1; i < LANES; ++i)
        w[m / LANES + i] = exponential((C){line(0.), by(focus_pi, (2. * i) / m)}, 0, tab);
#endif
}

/* Split the phase index into an octet and a lane. */
static inline C phase_at(const C *w, int j, int m) {
    int off = j % LANES;
    return off ? mul(w[j / LANES], w[m / LANES + off]) : w[j / LANES];
}

#if LANES == 8
enum { PHASE_STEP = 512, EXTRA_BYTES = 2 * PHASE_STEP * sizeof(B) };
#if !defined(CERTIFIED_ROOTS_ARC_DYAD) || defined(CERTIFIED_ROOTS_ARC_CENTER_ONLY)
/* For t = a + PHASE_STEP * b store all lane multiples of a and b.
 * Two aligned reads per octet replace eight strided complex gathers. */
static void phase_grid(B *tw, const C *w, int m) {
    int length = m / LANES;
    int high = (length + PHASE_STEP - 1) / PHASE_STEP;
    for (int j = 0; j < PHASE_STEP + high; ++j) {
        int t = j < PHASE_STEP ? j : (j - PHASE_STEP) * PHASE_STEP;
        if (t >= length)
            continue;
        D x[LANES], y[LANES];
        for (int r = 0; r < LANES; ++r) {
            C u = phase_at(w, r * t, m);
            x[r] = u.x;
            y[r] = u.y;
        }
        tw[j] = (B){gather(x), gather(y)};
    }
}
#endif

#else
enum { EXTRA_BYTES = 0 };
#endif
