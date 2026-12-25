#ifndef POLYROOTS_PROPOSAL_GRID_H
#define POLYROOTS_PROPOSAL_GRID_H

/* Each of four lanes transforms a different Taylor coefficient. Two
 * consecutive real sequences share one complex transform. Store all
 * orders for an angle together to make the later local sweeps cheap. */
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
typedef struct {
    double r[4], i[4];
} GridBatch;

static int proposal_grid_start(CoverShell *sh, int len) {
    int n = sh->N;
    if (sh->tilted) {
        free(sh->xpow);
        sh->xpow = malloc((size_t)2 * len * sizeof(double));
        if (!sh->xpow) return 0;
    }
    sh->reverse = malloc((size_t)n * sizeof(*sh->reverse));
    sh->scratch = malloc((size_t)n * sizeof(GridBatch));
    sh->grids = malloc((size_t)grid_width(sh) * sh->stride * sizeof(*sh->grids));
    if (!sh->reverse || !sh->scratch || !sh->grids) return 0;
    sh->reverse[0] = 0;
    for (int i = 1; i < n; ++i) sh->reverse[i] = (sh->reverse[i / 2] >> 1) + (i & 1) * (n / 2);
    for (int j = 0; j < len; ++j) {
        sh->xk[j] = (sh->kmin + j - sh->kc) / sh->half_L;
        sh->xpow[j] = 1.;
        if (sh->tilted) {
            sh->xk[j] = 2 * sh->s0 * (sh->kc - sh->kmin - j);
            sh->xpow[j + len] = 0.;
        }
    }
    sh->batch = 1;
    sh->materialized = 1;
    return 1;
}

static void proposal_grid_fft(int n, GridBatch *restrict g, const cpx *restrict w) {
    for (int h = 1; h < n; h *= 2) {
        int step = n / (h + h);
        for (int j = 0; j < n; j += h + h) {
            for (int k = 0; k < h; ++k) {
                GridBatch *a = g + j + k, *b = a + h;
                __m256d u = _mm256_loadu_pd(a->r), v = _mm256_loadu_pd(a->i);
                __m256d x = _mm256_loadu_pd(b->r), y = _mm256_loadu_pd(b->i);
                __m256d c = _mm256_set1_pd(w[k * step].re), s = _mm256_set1_pd(w[k * step].im);
                __m256d r = _mm256_fmsub_pd(x, c, y * s), i = _mm256_fmadd_pd(y, c, x * s);
                _mm256_storeu_pd(a->r, u + r);
                _mm256_storeu_pd(a->i, v + i);
                _mm256_storeu_pd(b->r, u - r);
                _mm256_storeu_pd(b->i, v - i);
            }
        }
    }
}

/* Generate four real Laguerre recurrences at once, then transpose
 * into 4 Taylor columns at bit-reversed Fourier indices. */
static inline void grid_deposit(double *a, double *b, double *c, double *d, __m256d x, __m256d y,
                                __m256d z, __m256d w) {
    __m256d x0 = _mm256_unpacklo_pd(x, y), x1 = _mm256_unpackhi_pd(x, y);
    __m256d y0 = _mm256_unpacklo_pd(z, w), y1 = _mm256_unpackhi_pd(z, w);
    _mm256_storeu_pd(a, _mm256_loadu_pd(a) + _mm256_permute2f128_pd(x0, y0, 0x20));
    _mm256_storeu_pd(b, _mm256_loadu_pd(b) + _mm256_permute2f128_pd(x1, y1, 0x20));
    _mm256_storeu_pd(c, _mm256_loadu_pd(c) + _mm256_permute2f128_pd(x0, y0, 0x31));
    _mm256_storeu_pd(d, _mm256_loadu_pd(d) + _mm256_permute2f128_pd(x1, y1, 0x31));
}

static inline __attribute__((always_inline)) int
lag_grid(CoverShell *sh, GridBatch *g, int real, int len, int n, int m, const double *inv) {
    int j, step = real ? 8 : 4;
    for (j = 0; j + 4 <= len; j += 4) {
        __m256d x = _mm256_loadu_pd(sh->xk + j);
        __m256d a = _mm256_loadu_pd(sh->xpow + j), b = _mm256_loadu_pd(sh->xpow + j + len);
        __m256d seq[8];
        for (int k = 0; k < step; ++k) {
            seq[k] = a;
            __m256d f = _mm256_set1_pd(2. * (m + k)) - x;
            __m256d u =
                _mm256_fmsub_pd(a, f, b * _mm256_set1_pd(m + k - 1.)) * _mm256_set1_pd(inv[k]);
            b = a;
            a = u;
        }
        _mm256_storeu_pd(sh->xpow + j, a);
        _mm256_storeu_pd(sh->xpow + j + len, b);
        int base = sh->kmin + j - sh->kc;
        GridBatch *s = g + sh->reverse[base & (n - 1)], *t = g + sh->reverse[(base + 1) & (n - 1)];
        GridBatch *u = g + sh->reverse[(base + 2) & (n - 1)],
                  *v = g + sh->reverse[(base + 3) & (n - 1)];
        __m256d bl, bh;
        memcpy(&bl, sh->b + j, sizeof(bl));
        memcpy(&bh, sh->b + j + 2, sizeof(bh));
        __m256d r = _mm256_permute4x64_pd(_mm256_unpacklo_pd(bl, bh), 0xd8);
        if (real) {
            grid_deposit(s->r, t->r, u->r, v->r, r * seq[0], r * seq[2], r * seq[4], r * seq[6]);
            grid_deposit(s->i, t->i, u->i, v->i, r * seq[1], r * seq[3], r * seq[5], r * seq[7]);
        } else {
            __m256d i = _mm256_permute4x64_pd(_mm256_unpackhi_pd(bl, bh), 0xd8);
            grid_deposit(s->r, t->r, u->r, v->r, r * seq[0], r * seq[1], r * seq[2], r * seq[3]);
            grid_deposit(s->i, t->i, u->i, v->i, i * seq[0], i * seq[1], i * seq[2], i * seq[3]);
        }
    }
    return j;
}

static void proposal_grid_grow(CoverShell *sh, int count) {
    int len = sh->kmax - sh->kmin + 1, n = sh->N;
    int real = sh->real, step = real ? 8 : 4;
    GridBatch *g = (GridBatch *)sh->scratch;
    int m = sh->M_built;
    for (; m < count; m += step) {
        double inv[8];
        for (int k = 0; k < 8; ++k) inv[k] = 1. / (m + k + 1.);
        __m256d odd = _mm256_setr_pd(inv[0], inv[2], inv[4], inv[6]);
        double p1 = real ? inv[0] * inv[1] : inv[0];
        double p2 = real ? p1 * inv[2] * inv[3] : p1 * inv[1];
        double p3 = real ? p2 * inv[4] * inv[5] : p2 * inv[2];
        double p4 = real ? p3 * inv[6] * inv[7] : p3 * inv[3];
        memset(g, 0, (size_t)n * sizeof(*g));
        int first = 0;
        if (sh->tilted)
            first = real ? lag_grid(sh, g, 1, len, n, m, inv) : lag_grid(sh, g, 0, len, n, m, inv);
        for (int j = first; j < len; ++j) {
            int dk = sh->kmin + j - sh->kc;
            GridBatch *cell = g + sh->reverse[dk & (n - 1)];
            if (sh->tilted) {
                double v = sh->xpow[j], u = sh->xpow[j + len], x = sh->xk[j], seq[8];
                for (int i = 0; i < step; ++i) {
                    seq[i] = v;
                    double w = ((2 * (m + i) - x) * v - (m + i - 1) * u) * inv[i];
                    u = v;
                    v = w;
                }
                sh->xpow[j] = v;
                sh->xpow[j + len] = u;
                double br = sh->b[j].re, bi = sh->b[j].im;
                if (real) {
                    for (int i = 0; i < 4; ++i) {
                        cell->r[i] += br * seq[2 * i];
                        cell->i[i] += br * seq[2 * i + 1];
                    }
                } else {
                    for (int i = 0; i < 4; ++i) {
                        cell->r[i] += br * seq[i];
                        cell->i[i] += bi * seq[i];
                    }
                }
                continue;
            }
            double v = sh->xpow[j], x = sh->xk[j], y = real ? x * x : x;
            double y2 = y * y;
            __m256d c = _mm256_setr_pd(v, v * y * p1, v * y2 * p2, v * y * y2 * p3);
            sh->xpow[j] = v * y2 * y2 * p4;
            __m256d r = _mm256_set1_pd(sh->b[j].re) * c;
            __m256d i = real ? r * (_mm256_set1_pd(x) * odd) : _mm256_set1_pd(sh->b[j].im) * c;
            _mm256_storeu_pd(cell->r, r + _mm256_loadu_pd(cell->r));
            _mm256_storeu_pd(cell->i, i + _mm256_loadu_pd(cell->i));
        }
        proposal_grid_fft(n, g, sh->twiddles);
        if (real) {
            for (int q = 0; q <= n / 2; ++q) {
                int j = -q & (n - 1);
                cpx *out = sh->grids + (size_t)q * grid_width(sh) + m;
                for (int k = 0; k < 4; ++k) {
                    out[2 * k] = (cpx){.5 * (g[q].r[k] + g[j].r[k]), .5 * (g[q].i[k] - g[j].i[k])};
                    out[2 * k + 1] =
                        (cpx){.5 * (g[q].i[k] + g[j].i[k]), .5 * (g[j].r[k] - g[q].r[k])};
                }
            }
        } else {
            for (int q = 0; q < n; ++q) {
                cpx *out = sh->grids + (size_t)q * grid_width(sh) + m;
                for (int k = 0; k < 4; ++k) out[k] = (cpx){g[q].r[k], g[q].i[k]};
            }
        }
    }
    sh->M_built = m;
    if (m >= MAX_MODES + sh->extra && sh->xk) {
        free(sh->scratch);
        sh->scratch = NULL;
        free(sh->reverse);
        sh->reverse = NULL;
        free(sh->xk);
        sh->xk = NULL;
        free(sh->xpow);
        sh->xpow = NULL;
        free(sh->b);
        sh->b = NULL;
    }
}
#endif
#endif
