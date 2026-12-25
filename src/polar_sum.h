#ifndef POLYROOTS_POLAR_SUM_H
#define POLYROOTS_POLAR_SUM_H

/* Approximation for the interaction term of the numerical proposal
 * only. A certified solve still tests the final polynomial separately.
 * Most iterates move in a thin annulus. Place each at the finest
 * angular level matching its radial distance from the unit circle.
 * Points outside the annulus are evaluated directly, with a strict
 * limit on the number of direct points at every node. */
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
#define POLAR_BLOCK 40
#define POLAR_RADIUS 0.375
#define POLAR_P 9

typedef struct {
    cpx center, moment[POLAR_P], local[POLAR_P];
    int first, count, needed;
} PolarCell;

static inline __attribute__((always_inline)) void polar_add(cpx *v, cpx x) {
    v->re += x.re;
    v->im += x.im;
}

/* Translate raw power sums by Pascal recurrences. */
static inline __attribute__((always_inline)) void polar_up(PolarCell *a, const PolarCell *b,
                                                           int p) {
    cpx h = fc_sub(b->center, a->center);
    cpx x[POLAR_P];
    for (int k = 0; k < p; ++k) x[k] = b->moment[k];
    for (int j = 1; j < p; ++j)
        for (int k = p - 1; k >= j; --k) polar_add(x + k, fc_mul(x[k - 1], h));
    for (int k = 0; k < p; ++k) polar_add(a->moment + k, x[k]);
    a->needed |= b->needed;
}

/* Taylor translation of the parent's far field. */
static inline __attribute__((always_inline)) void polar_down(PolarCell *a, const PolarCell *b,
                                                             int p) {
    cpx h = fc_sub(a->center, b->center);
    for (int k = 0; k < p; ++k) a->local[k] = b->local[k];
    for (int j = 1; j < p; ++j)
        for (int k = p - 1; k >= j; --k) polar_add(a->local + k - 1, fc_mul(a->local[k], h));
}

/* Transform the source moments to a local expansion at the target.
 * Repeated suffix sums supply the binomial coefficients. */
static inline __attribute__((always_inline)) void polar_far(PolarCell *a, const PolarCell *b,
                                                            int p) {
    cpx v = fc_sub(a->center, b->center);
    double h = 1. / fc_abs2(v);
    cpx q = {v.re * h, -v.im * h}, t = q;
    cpx w[POLAR_P];
    for (int j = 0; j < p; ++j) {
        w[j] = fc_mul(b->moment[j], t);
        t = fc_mul(t, q);
    }
    q = (cpx){-q.re, -q.im};
    t = (cpx){1., 0.};
    for (int j = 0; j < p; ++j) {
        for (int k = p - 1; k > 0; --k) polar_add(w + k - 1, w[k]);
        polar_add(a->local + j, fc_mul(w[0], t));
        t = fc_mul(t, q);
    }
}

static void polar_copy(const PolarCell *tree, int first, int last, const int *order, const cpx *z,
                       double *x, double *y, int *length) {
    int n = *length;
    for (int k = tree[first].first; k < tree[last].first; ++k) {
        cpx a = z[order[k]];
        x[n] = a.re;
        y[n++] = a.im;
    }
    *length = n;
}

/* At any pair of levels, elements in the same or adjacent cells at
 * the coarser level have no far interaction. Gather them exactly once. */
static int polar_neighbors(const PolarCell *tree, int m, int level, int j, const int *order,
                           const cpx *z, double *x, double *y) {
    int count = 0;
    if (!j) {
        polar_copy(tree, 0, 2 * m, order, z, x, y, &count);
    } else {
        polar_copy(tree, 0, 8, order, z, x, y, &count);
        for (int s = 8; s <= m; s *= 2) {
            int step = s > level ? s / level : 1;
            int mid = s < level ? (j - level) / (level / s) : (j - level) * step;
            int lo = mid - step, hi = mid + 2 * step;
            if (lo < 0) {
                polar_copy(tree, s, s + hi, order, z, x, y, &count);
                polar_copy(tree, 2 * s + lo, 2 * s, order, z, x, y, &count);
            } else if (hi > s) {
                polar_copy(tree, s, hi, order, z, x, y, &count);
                polar_copy(tree, s + lo, 2 * s, order, z, x, y, &count);
            } else
                polar_copy(tree, s + lo, s + hi, order, z, x, y, &count);
        }
    }
    for (int j = 0; j < PROPOSAL_WIDTH; ++j) x[count + j] = y[count + j] = 0.;
    return count;
}

typedef struct {
    PolarCell *tree;
    int *work;
    double *xy;
    int count, m;
    cpx *points, *sums;
    unsigned char *mask;
    int tried;
} FrozenCells;

static void frozen_end(FrozenCells *f) {
    free(f->tree);
    free(f->work);
    free(f->xy);
    free(f->points);
    free(f->sums);
    free(f->mask);
    *f = (FrozenCells){0};
    f->tried = 1;
}

static inline int polar_index(cpx z, int m) {
    double r = proposal_abs(z);
    if (!(r < 0x1p160)) return -1;
    int s = m;
    double e = fabs(r - 1.);
    while (s >= 8 && s * e > POLAR_RADIUS * TWO_PI) s /= 2;
    if (s < 8) return 0;
    double phase = proposal_phase(z, r);
    int j = (int)(s * (phase * (1. / TWO_PI) + 1.));
    return s + (j & (s - 1));
}

static inline __attribute__((always_inline)) int
polar_run(int n, const cpx *z, int p, const unsigned char *active, cpx *out, FrozenCells *frozen) {
    if (p < 1 || p > POLAR_P || n < 321 || n > (1 << 22)) return 0;
    int m = 8;
    while (m * POLAR_BLOCK < n) m *= 2;
    int ok = 0;
    PolarCell *tree = calloc((size_t)2 * m + 1, sizeof(*tree));
    int *start = malloc((size_t)2 * n * sizeof(int));
    double *xy = malloc((size_t)2 * (n + PROPOSAL_WIDTH) * sizeof(*xy));
    if (!tree || !start || !xy) goto done;
    int *order = start + n;
    double *x = xy, *y = x + n + PROPOSAL_WIDTH;
    for (int i = 0; i < n; ++i) {
        if (frozen && active[i]) {
            start[i] = -1;
            continue;
        }
        int idx = polar_index(z[i], m);
        if (idx < 0) goto done;
        start[i] = idx;
        if (++tree[idx].count > 128) goto done;
        tree[idx].needed |= !active || active[i];
    }
    int total = 0;
    for (int i = 0; i <= 2 * m; ++i) {
        tree[i].first = total;
        total += tree[i].count;
        tree[i].count = 0;
    }
    for (int i = 0; i < n; ++i) {
        if (frozen && start[i] < 0) continue;
        PolarCell *c = tree + start[i];
        order[c->first + c->count++] = i;
    }
    for (int s = m; s >= 8; s /= 2) {
        for (int i = s; i < 2 * s; ++i) {
            PolarCell *a = tree + i;
            double th = (TWO_PI / s) * (i - s + .5);
            a->center = (cpx){cos(th), sin(th)};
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
        for (int i = begin; i < end; ++i) {
            PolarCell *a = tree + i;
            if (!frozen && !a->needed) continue;
            int mask = s - 1;
            if (s == 8) {
                for (int j = 2; j <= 6; ++j) polar_far(a, tree + s + ((i + j) & mask), p);
            } else if (s > 8) {
                polar_down(a, tree + i / 2, p);
                polar_far(a, tree + s + ((i - 2) & mask), p);
                polar_far(a, tree + s + ((i + 2) & mask), p);
                polar_far(a, tree + s + ((i + (i & 1 ? -3 : 3)) & mask), p);
            }
            if (frozen || !a->count) continue;
            int len = polar_neighbors(tree, m, s, i, order, z, x, y);
            for (int k = a->first; k < a->first + a->count; ++k) {
                int j = order[k];
                if (active && !active[j]) continue;
                cpx h = fc_sub(z[j], a->center);
                cpx sum = a->local[p - 1];
                for (int t = p - 2; t >= 0; --t) sum = fc_add(a->local[t], fc_mul(h, sum));
                out[j] = fc_add(sum, proposal_near(len, x, y, z[j]));
            }
        }
    }
    if (frozen) {
        frozen->tree = tree;
        frozen->m = m;
        frozen->xy = xy;
        frozen->work = start;
        return 1;
    }
    ok = 1;
done:
    free(tree);
    free(start);
    free(xy);
    return ok;
}

static int polar_sum(int n, const cpx *z, int p, const unsigned char *active, cpx *out) {
    switch (p) {
    case 3:
        return polar_run(n, z, 3, active, out, NULL);
    case 4:
        return polar_run(n, z, 4, active, out, NULL);
    case 5:
        return polar_run(n, z, 5, active, out, NULL);
    default:
        return polar_run(n, z, p, active, out, NULL);
    }
}
#endif
#endif
