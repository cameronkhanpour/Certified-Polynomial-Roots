#ifndef POLYROOTS_SWEEP_FIELD_H
#define POLYROOTS_SWEEP_FIELD_H

/* Reuse the angular partition geometry across iterations. Rebuild all
 * memberships, moments, local expansions and near lists each time.
 * The interaction term proposes a step. No certificate uses it.
 *
 * Neighbor lists have a full vector of zeros after the last element.
 * Convert small lists only after subtracting the target cell center. */
static inline void pack_float8(double *x, cpx c, int count, float *r, float *s, int width) {
    ProposalVec a = prop_fill(c.re), b = prop_fill(c.im);
    for (int k = 0; k < count; k += 8) {
        _mm256_storeu_ps(r + k, _mm512_cvtpd_ps(prop_load(x + k) - a));
        _mm256_storeu_ps(s + k, _mm512_cvtpd_ps(prop_load(x + k + width) - b));
    }
    for (int k = 0; k < 16; k++) r[count + k] = s[count + k] = 0.;
}
/* The target itself should be the only close source. Redo crowded
 * neighborhoods in double precision, as well as long or coarse lists. */
static inline cpx near_float(int n, const float *x, const float *y, cpx h, int level) {
    int hits = 0;
    __m512 cut = _mm512_set1_ps(1.e-7f / (level * (double)level));
    __m512 a = _mm512_set1_ps(h.re), b = _mm512_set1_ps(h.im);
    __m512 u = _mm512_setzero_ps(), v = u;
    for (int k = 0; k < n; k += 16) {
        __m512 dx = a - _mm512_loadu_ps(x + k), dy = b - _mm512_loadu_ps(y + k);
        __m512 d = _mm512_fmadd_ps(dx, dx, dy * dy);
        unsigned mask = _mm512_cmp_ps_mask(d, cut, _CMP_GE_OQ);
        unsigned valid = (n - k < 16) ? ((1u << (n - k)) - 1) : 65535u;
        hits += __builtin_popcount(valid & ~mask);
        mask &= valid;
        __m512 q = _mm512_maskz_rcp14_ps(mask, d);
        u = _mm512_fmadd_ps(dx, q, u);
        v = _mm512_fnmadd_ps(dy, q, v);
    }
    if (hits != 1) return (cpx){NAN, NAN};
    return (cpx){_mm512_reduce_add_ps(u), _mm512_reduce_add_ps(v)};
}
static int bins_alloc(FrozenCells *f, int n) {
    if (f->tried) return f->tree != NULL;
    f->tried = 1;
    int m = 8;
    while (m * POLAR_BLOCK < n) m *= 2;
    f->tree = calloc((size_t)2 * m + 1, sizeof(*f->tree));
    f->work = malloc((size_t)2 * n * sizeof(int));
    f->xy = malloc((size_t)2 * (n + PROPOSAL_WIDTH) * sizeof(double));
    if (!f->tree || !f->work || !f->xy) {
        frozen_end(f);
        return 0;
    }
    f->m = m;
    for (int s = 8; s <= m; s *= 2)
        for (int i = s; i < 2 * s; i++) {
            double th = (TWO_PI / s) * (i - s + .5);
            f->tree[i].center = (cpx){cos(th), sin(th)};
        }
    return 1;
}

static inline int stream_keys(int n, const cpx *z, int m, int *start) {
    int j = 0;
    for (; j <= n - 8; j += 8) {
        PropComplex pts = prop_coefficients(z + j);
        ProposalVec x = pts.x.h, y = pts.y.h;
        ProposalVec r = _mm512_sqrt_pd(prop_fma(x, x, y * y));
        ProposalVec t = stream_angle(x, y, r);
        __m256i q = _mm512_cvttpd_epi32(prop_fma(t, prop_fill(m / TWO_PI), prop_fill(m)));
        q = _mm256_or_si256(_mm256_and_si256(q, _mm256_set1_epi32(m - 1)), _mm256_set1_epi32(m));
        _mm256_storeu_si256((__m256i *)(start + j), q);
        unsigned outside = _mm512_cmp_pd_mask(_mm512_abs_pd(r - prop_fill(1.)),
                                              prop_fill(POLAR_RADIUS * TWO_PI / m), _CMP_NLE_UQ);
        while (outside) {
            int k = j + __builtin_ctz(outside);
            int b = polar_index(z[k], m);
            if (b < 0 || !(fc_abs2(z[k]) < 0x1p100)) return 0;
            start[k] = b;
            outside &= outside - 1;
        }
    }
    for (; j < n; j++)
        if ((start[j] = polar_index(z[j], m)) < 0 || !(fc_abs2(z[j]) < 0x1p100)) return 0;
    return 1;
}
static inline __attribute__((always_inline)) int sweep_interact(int n, const cpx *z, int p,
                                                                const unsigned char *active,
                                                                cpx *out, FrozenCells *scratch) {
    if (p < 1 || p > POLAR_P || n < 321 || n > (1 << 22)) return 0;
    if (!bins_alloc(scratch, n)) return 0;
    int m = scratch->m;
    PolarCell *tree = scratch->tree;
    int *start = scratch->work, *order = start + n;
#if defined(POLYROOTS_SWEEP)
    /* For level s >= 256, at most three cells per coarser
     * level, 6*m/s finer cells and cell zero contribute. Each
     * has at most 128 points. Use private slices of existing space. */
#else
    double *x = scratch->xy, *y = x + n + PROPOSAL_WIDTH;
#endif
    if (!stream_keys(n, z, m, start)) return 0;
#if defined(POLYROOTS_SWEEP)
    #pragma omp parallel for schedule(static) if(m >= 1024)
#endif
    for (int i = 0; i <= 2 * m; i++) {
        tree[i].count = tree[i].needed = 0;
        for (int t = 0; t < p; t++) tree[i].moment[t] = tree[i].local[t] = (cpx){0., 0.};
    }
    for (int i = 0; i < n; i++) {
        int idx = start[i];
        if (++tree[idx].count > 128) return 0;
        tree[idx].needed |= active[i];
    }
    int total = 0;
    for (int i = 0; i <= 2 * m; ++i) {
        tree[i].first = total;
        total += tree[i].count;
        tree[i].count = 0;
    }
    for (int i = 0; i < n; ++i) {

        PolarCell *c = tree + start[i];
        order[c->first + c->count++] = i;
    }
    for (int s = m; s >= 8; s /= 2) {
#if defined(POLYROOTS_SWEEP)
        #pragma omp parallel for schedule(static) if(s >= 256)
#endif
        for (int i = s; i < 2 * s; ++i) {
            PolarCell *a = tree + i;
            if (s < m) {
                polar_up(a, tree + 2 * i, p);
                polar_up(a, tree + 2 * i + 1, p);
            }
            a->moment[0].re += a->count;
            for (int k = a->first; k < a->first + a->count; ++k) {
                cpx v = fc_sub(z[order[k]], a->center), q = v;
                for (int t = 1; t < p; ++t) {
                    polar_add(a->moment + t, q);
                    q = fc_mul(q, v);
                }
            }
        }
    }

    for (int s = 4; s <= m; s *= 2) {
        int begin = s == 4 ? 0 : s, end = s == 4 ? 1 : 2 * s;
#if defined(POLYROOTS_SWEEP)
        int stride = n + PROPOSAL_WIDTH, workers = 1;
        if (s >= 256) {
            int levels = 1;
            for (int k = 8; k < s; k *= 2) ++levels;
            int bound = 128 * (1 + 3*levels + 6*(m/s)) + PROPOSAL_WIDTH;
            if (bound < stride) {
                if (stride / bound >= omp_get_max_threads()) {
                    workers = omp_get_max_threads();
                    stride = bound;
                }
            }
        }
        #pragma omp parallel for schedule(static) num_threads(workers) if(workers > 1)
#endif
        for (int i = begin; i < end; ++i) {
            PolarCell *a = tree + i;
            if (!a->needed) continue;
            int mask = s - 1;
            if (s == 8) {
                for (int j = 2; j <= 6; ++j) polar_far(a, tree + s + ((i + j) & mask), p);
            } else if (s > 8) {
                polar_down(a, tree + i / 2, p);
                polar_far(a, tree + s + ((i - 2) & mask), p);
                polar_far(a, tree + s + ((i + 2) & mask), p);
                polar_far(a, tree + s + ((i + (i & 1 ? -3 : 3)) & mask), p);
            }
            if (!a->count) continue;
#if defined(POLYROOTS_SWEEP)
            double *x = scratch->xy + (size_t)omp_get_thread_num() * stride;
            double *y = x + n + PROPOSAL_WIDTH;
#endif
            int len = polar_neighbors(tree, m, s, i, order, z, x, y);
            float xx[272], yy[272];
            int fast = len <= 256 && s >= 16 && a->count > 8;
            if (fast) pack_float8(x, a->center, len, xx, yy, n + PROPOSAL_WIDTH);
            for (int k = a->first; k < a->first + a->count; ++k) {
                int j = order[k];
                if (active && !active[j]) continue;
                cpx h = fc_sub(z[j], a->center);
                cpx sum = a->local[p - 1];
                for (int t = p - 2; t >= 0; --t) sum = fc_add(a->local[t], fc_mul(h, sum));
                cpx v = {NAN, NAN};
                if (fast) v = near_float(len, xx, yy, h, s);
                if (!(isfinite(v.re) && isfinite(v.im))) v = proposal_near(len, x, y, z[j]);
                out[j] = fc_add(sum, v);
            }
        }
    }
    return 1;
}

static int sweep_field(int n, const cpx *z, int p, const unsigned char *active, cpx *out,
                       FrozenCells *scratch) {
    switch (p) {
    case 3:
        return sweep_interact(n, z, 3, active, out, scratch);
    case 4:
        return sweep_interact(n, z, 4, active, out, scratch);
    case 5:
        return sweep_interact(n, z, 5, active, out, scratch);
    default:
        return sweep_interact(n, z, p, active, out, scratch);
    }
}

#endif
