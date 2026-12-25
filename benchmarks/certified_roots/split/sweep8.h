/* AVX-512 only. Eight independent directions share a Horner loop.
   Inactive lanes never update counts or contribute points. Retry a stalled
   lane on its own and replay the original disk if the retry fails. */
typedef __m512d D8;
typedef struct {
    D8 x, y;
} C8;
static inline C8 add8(C8 a, C8 b) { return (C8){a.x + b.x, a.y + b.y}; }
static inline C8 sub8(C8 a, C8 b) { return (C8){a.x - b.x, a.y - b.y}; }
static inline C8 mul8(C8 a, C8 b) { return (C8){a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x}; }
static inline C8 sum8(C8 a, C8 b, C8 c) {
    return (C8){_mm512_fnmadd_pd(a.y, b.y, _mm512_fmadd_pd(a.x, b.x, c.x)),
                _mm512_fmadd_pd(a.x, b.y, _mm512_fmadd_pd(a.y, b.x, c.y))};
}
static inline C8 scale8(C8 a, D8 v) { return (C8){a.x * v, a.y * v}; }
static inline C8 sel8(unsigned k, C8 a, C8 b) {
    return (C8){_mm512_mask_blend_pd(k, b.x, a.x), _mm512_mask_blend_pd(k, b.y, a.y)};
}
static inline C8 zero8(void) { return (C8){_mm512_setzero_pd(), _mm512_setzero_pd()}; }
static inline D8 cn8(double x) { return _mm512_set1_pd(x); }
static inline D8 sq8(C8 a) { return a.x * a.x + a.y * a.y; }
static inline C8 div8(C8 a, C8 b) {
    b.y = -b.y;
    D8 den = sq8(b);
    D8 inv = _mm512_maskz_div_pd(_mm512_cmp_pd_mask(den, cn8(0), _CMP_GT_OQ), cn8(1.), den);
    return scale8(mul8(a, b), inv);
}
static inline C8 sqrt8(C8 z) {
    D8 r = _mm512_sqrt_pd(cn8(.5) * (_mm512_sqrt_pd(sq8(z)) + _mm512_abs_pd(z.x)));
    D8 h = _mm512_maskz_div_pd(_mm512_cmp_pd_mask(r, cn8(0), _CMP_GT_OQ), cn8(.5) * z.y, r);
    return sel8(_mm512_cmp_pd_mask(z.x, cn8(0), _CMP_GE_OQ), (C8){r, h}, (C8){h, r});
}
static inline unsigned lt8(D8 a, double v) { return _mm512_cmp_pd_mask(a, cn8(v), _CMP_LT_OQ); }
static inline unsigned gt8(D8 a, double v) { return _mm512_cmp_pd_mask(a, cn8(v), _CMP_GT_OQ); }
/* Simultaneous unscaled value and first two normalized derivatives. */
static inline C8 vstep(const C8 *f, int d, C8 z, int lag) {
    C8 v = f[d], a = zero8(), b = zero8();
    for (int j = d - 1; j >= 0; j--) {
        if (lag)
            b = sum8(z, b, a);
        a = sum8(z, a, v);
        v = sum8(z, v, f[j]);
    }
    if (!lag)
        return div8(v, a);
    double c = 1. - 1. / d;
    C8 t = sqrt8(sub8(scale8(mul8(a, a), cn8(c * c)), scale8(mul8(v, b), cn8(2 * c))));
    C8 h = scale8(a, cn8(1. / d));
    return div8(v, sel8(gt8(h.x * t.x + h.y * t.y, 0), add8(h, t), sub8(h, t)));
}
/* Recompute power sums from the local model in each SIMD iteration.
   The caller never runs this loop below degree KSUM. */
static inline unsigned vguess(const C8 *f, C8 *seed) {
    C8 inv = div8((C8){cn8(1), cn8(0)}, f[0]), a[KSUM + 1];
    D8 top = cn8(0);
    C8 best = zero8(), old = best;
    for (int j = 1; j <= KSUM; j++) {
        C8 u = scale8(f[j], cn8(-j));
        for (int i = 1; i < j; i++)
            u = sub8(u, mul8(f[i], a[j - i]));
        a[j] = mul8(u, inv);
        if (j > KSUM / 2) {
            D8 val = sq8(a[j]);
            unsigned m = _mm512_cmp_pd_mask(val, top, _CMP_GT_OQ);
            best = sel8(m, a[j], best);
            old = sel8(m, a[j - 1], old);
            top = _mm512_mask_blend_pd(m, top, val);
        }
    }
    C8 z = div8(old, best);
    *seed = sel8(lt8(sq8(z), 1.5), z, zero8());
    return gt8(top, .82 * .82);
}

/* The grid reader supplies eight local models directly in angle order.
   Keep the power sums, safeguarded iteration and replay decision common. */
static unsigned sweep_models(const C8 *g, int m, int v, double R, double r0, double a, int h,
                             uint64_t *stats, Z out[8][SWEEP_CENTER], int *len) {
    C8 f[SWEEP_CENTER];
    memcpy(f, g, (v + 1) * sizeof(C8));
    unsigned active = 255, redo = 0;
    double half = TURN * .5 / m;
    for (int d = v; d >= KSUM && active; d--) {
        C8 z;
        stats[0] += __builtin_popcount(active);
        unsigned go = vguess(f, &z);
        redo |= active & (lt8(sq8(f[0]), 1e-100) | (~lt8(sq8(f[0]), 1e100)));
        active &= go & ~redo;
        if (!active)
            break;
        stats[1] += __builtin_popcount(active);
        unsigned move = active;
        for (int t = 0; t < 6 && move; t++) {
            C8 dz = vstep(f, d, z, 1);
            stats[2] += __builtin_popcount(move);
            z = sel8(move, sub8(z, dz), z);
            move &= ~lt8(sq8(dz), 1e-8);
        }

        unsigned fail = move | (active & ~lt8(sq8(z), 2.));
        for (unsigned rest = fail; rest; rest &= rest - 1) {
            int lane = __builtin_ctz(rest);
            Z local[SWEEP_CENTER], r = {0, 0};
            for (int l = 0; l <= d; l++)
                local[l] = (Z){f[l].x[lane], f[l].y[lane]};
            if (sweep_search(local, d, &r, 0, 1, 5, stats)) {
                z.x[lane] = r.x;
                z.y[lane] = r.y;
            } else
                redo |= 1u << lane;
        }
        active &= ~redo;
        C8 val = f[d];
        for (int j = d - 1; j >= 0; j--) {
            C8 u = sum8(z, val, f[j]);
            f[j] = val;
            val = u;
        }
        unsigned ok = active & lt8(_mm512_abs_pd(z.x), r0 / R + .02) &
                      lt8(_mm512_abs_pd(z.y), half / R + .02) & lt8(sq8(z), 1.04);
        if (a) {
            /* Undo the Cayley map only for lanes that found a candidate. */
            ok = 0;
            for (unsigned left = active; left; left &= left - 1) {
                int lane = __builtin_ctz(left);
                if (sweep_near((Z){z.x[lane], z.y[lane]}, r0, half, a, R))
                    ok |= 1u << lane;
            }
        }
        move = ok;
        for (int t = 0; t < 6 && move; t++) {
            C8 dz = vstep(g, h - 1, z, 0);
            stats[3] += __builtin_popcount(move);
            z = sel8(move, sub8(z, dz), z);
            move &= ~lt8(sq8(dz), 1e-18);
        }
        ok &= lt8(sq8(z), 1.00001);
        for (int k = 0; k < 8; k++)
            if (ok & (1u << k))
                out[k][len[k]++] = (Z){z.x[k], z.y[k]};
    }
    /* A still active lane could contain more roots below degree KSUM.
       Replay before writing any results for this lane. */
    redo |= active;
    return redo;
}

static void sweep_eight(const Z *w, const Z *lo, Batch *grid, int i, int m, int stride, int v,
                        int ref, double R, double r0, uint64_t *stats, int *counts, int h, int full,
                        double a, int rev) {
    /* In bit-reversed order the upper half-circle is exactly the even
       positions, plus position 1 (the self-conjugate frequency m/2).
       Only the odd positions above 1 can be mirrors of another worker. */
    if (ref) {
        for (int k = 1; k < 16; k += 2)
            counts[i + k] = 0;
        if (!i)
            counts[1] = emit(1, 1, w, lo, full, grid, 1, m, stride, h, v, rev, 1, a, R, r0, stats);
    }
    const int jump = 1 + ref;
    C8 g[SWEEP_CENTER];
    if (ref) {
        for (int k = 0; k < 8; k++) {
            int row = i + 2 * k, j = reverse(row, m);
            int twin = reverse((m - j) & (m - 1), m);
            for (int l = 0; l < h; l += 8) {
                const Batch *b = grid + (size_t)(l / 8) * stride + row;
                const Batch *c = grid + (size_t)(l / 8) * stride + twin;
                for (int u = 0; u < 4; u++) {
                    g[l + u].x[k] = .5 * (b->x[u] + c->x[u]);
                    g[l + u].y[k] = .5 * (b->y[u] - c->y[u]);
                    g[l + 4 + u].x[k] = .5 * (b->y[u] + c->y[u]);
                    g[l + 4 + u].y[k] = .5 * (c->x[u] - b->x[u]);
                }
            }
        }
    } else
        for (int l = 0; l < h; l++) {
            const Batch *b = grid + (size_t)(l / 4) * stride + i;
            for (int k = 0; k < 8; k++) {
                g[l].x[k] = b[k].x[l % 4];
                g[l].y[k] = b[k].y[l % 4];
            }
        }
    int len[8] = {0};
    Z out[8][SWEEP_CENTER];
    unsigned redo = sweep_models(g, m, v, R, r0, a, h, stats, out, len);
    for (int k = 0; k < 8; k++) {
        int row = i + jump * k;
        if (redo & (1u << k)) {
            counts[row] =
                emit(1, 1, w, lo, full, grid, row, m, stride, h, v, rev, ref, a, R, r0, stats);
            stats[4]++;
        } else {
            counts[row] = place(1, w, lo, full, grid, row, reverse(row, m), m, stride, h, rev, ref,
                                a, R, r0, out[k], len[k]);
        }
    }
}
