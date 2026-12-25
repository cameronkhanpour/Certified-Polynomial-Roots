/* Numerical tests only. Acceptance tests are in test_select.py and test_lattice.c. */
#include "sweep_trial.c"
#include <assert.h>
#include <stdio.h>

#if defined(POLYROOTS_HAVE_PROPOSAL_SIMD) && PROPOSAL_WIDTH == 8
static uint32_t state = 14761;
static double sample_component(void) {
    state = 1664525u * state + 1013904223u;
    return state * 0x1p-31 - 1.;
}

/* The returned (p,zp') can be multiplied by a common nonzero scale.
 * Compare directions. Evaluate the untruncated input independently in
 * the disk, in extended precision when available. */
static double direction(int n, const cpx *a, cpx z, cpx p, cpx d) {
    long double u = z.re, v = z.im, t = u * u + v * v;
    int rev = t > 1;
    if (rev) {
        u /= t;
        v /= -t;
    }
    long double x = 0., y = 0., dx = 0., dy = 0.;
    for (int k = 0; k <= n; k++) {
        int q = rev ? k : n - k;
        long double m = u * x - v * y + a[q].re;
        y = u * y + v * x + a[q].im;
        x = m;
        m = u * dx - v * dy + (long double)q * a[q].re;
        dy = u * dy + v * dx + (long double)q * a[q].im;
        dx = m;
    }
    long double r = x * d.re - y * d.im - dx * p.re + dy * p.im;
    long double i = x * d.im + y * d.re - dx * p.im - dy * p.re;
    long double mass = hypotl(x, y) * hypotl(d.re, d.im) + hypotl(dx, dy) * hypotl(p.re, p.im);
    assert(mass > 0. && isfinite((double)mass));
    return (double)(hypotl(r, i) / mass);
}

static void test_points(int n, int real) {
    cpx *a = malloc((size_t)(n + 1) * sizeof(cpx));
    cpx *z = calloc((size_t)n, sizeof(cpx)), *p = calloc((size_t)n, sizeof(cpx));
    cpx *d = calloc((size_t)n, sizeof(cpx));
    double *logs = malloc(((size_t)n * 3 + 1) * sizeof(double));
    int *ids = malloc((size_t)4 * n * sizeof(int));
    assert(a && z && p && d && logs && ids);
    for (int j = 0; j <= n; j++) a[j] = (cpx){sample_component(), real ? 0. : sample_component()};
    int observed = -1;
    double norm;
    int length = sweep_hull(n, a, logs, ids, &norm, &observed);
    assert(length >= 2 && observed == real);
    AnnularCover cover = {0};
    assert(cover_build(&cover, n, logs, length, ids, 0, 1));
    assert(sweep_center(&cover, n, a, norm, real));
    CoverShell *mid = cover.shells + cover_find_shell(&cover, 0.);
    const double samples[] = {0,      0x1p-50, 1,   7.9,     8.1,     21,  38,  51.999,
                              52.001, 55,      76,  103.999, 104.001, 122, 180, 207.99,
                              208.01, 300,     413, 651,     875,     1504};
    int size = sizeof(samples) / sizeof(*samples);
    LagFamily f = {0};
    double worst = 0;
    int count = 4 * size;
    for (int j = 0; j < count + 8; j++) {
        int i = ids[j] = n - 1 - 3 * j;
        assert(i >= 0);
        double rho = exp((j & 1 ? 1. : -1.) * samples[(j / 2) % size] / (n + 1.));
        double t = TWO_PI * (j * 0.617031 + .417);
        if (j >= 2 * size) t = (1 + j / 2 + .5) * (TWO_PI / mid->N);
        z[i] = (cpx){rho * cos(t), rho * sin(t)};
    }
    for (int k = 0; k < 8; k++) {
        for (int j = 0; j < count + k; j++) {
            p[ids[j]].re = NAN;
            d[ids[j]].im = NAN;
        }
        assert(stream_eval(n, a, logs, &cover, count + k, ids, z, MAX_MODES, p, d, logs + n + 1,
                           logs + 2 * n + 1, ids + n, &f));
        for (int j = k ? count + k - 1 : 0; j < count + k; j++) {
            int i = ids[j];
            double err = direction(n, a, z[i], p[i], d[i]);
            worst = fmax(worst, err);
            assert(err < 5.e-10);
        }
    }
    assert((f.levels > 0) == (n >= FAMILY_START));
    int quota = 0;
    assert(!family_refine(&f, n, a, z[ids[19]], p, d, &quota));
    quota = 2 * n;
    for (int k = 18; k <= 19; k++) {
        cpx w = z[ids[k]];
        assert(family_refine(&f, n, a, w, p, d, &quota));
        assert(direction(n, a, w, *p, *d) < 3.e-12);
    }
    z[0] = (cpx){0., 0.};
    ids[0] = 0;
    assert(!ep_side(n, a, 1, ids, z, MAX_MODES, p, d, ids + n));
    if (n >= 2048) {
        for (int k = 0; k < n; k++) {
            ids[k] = k;
            z[k] = (cpx){1., 0.};
        }
        assert(!ep_side(n, a, n, ids, z, MAX_MODES, p, d, ids + n));
    }
    printf("sweep n=%d %s direction %.4g levels %d\n", n, real ? "real" : "complex", worst,
           f.levels);
    family_end(&f);
    cover_free(&cover);
    free(a);
    free(p);
    free(z);
    free(d);
    free(logs);
    free(ids);
}

/* Verify membership repair on a new step, double fallback on a close
 * pair, padded last packet, and the work guard in an overfull cell. */
static void test_field(void) {
    enum { N = 2049 };
    cpx z[N], v[N];
    unsigned char live[N];
    double xy[64] = {0};
    xy[1] = 0x1p-34;
    xy[2] = .01;
    float x[32], y[32];
    pack_float8(xy, (cpx){0, 0}, 3, x, y, 32);
    assert(!isfinite(near_float(3, x, y, (cpx){0., 0.}, 64).re));
    assert(isfinite(near_float(3, x, y, (cpx){.01, 0.}, 64).re));
    FrozenCells field = {0};
    double worst = 0;
    for (int step = 0; step < 3; step++) {
        for (int k = 0; k < N; k++) {
            double a = TWO_PI * (k + .23 + .61 * step + .04 * sample_component()) / N;
            double r = 1. + .4 * sample_component() / N;
            if (k == 34) r = 1.16;
            if (k == 700) r = .36;
            z[k] = (cpx){r * cos(a), r * sin(a)};
            live[k] = step == 0 || k % 2 == 0;
            v[k] = (cpx){NAN, NAN};
        }
        assert(sweep_field(N, z, step + 3, live, v, &field));
        for (int j = 0; j < N; j += 14) {
            assert(live[j]);
            cpx u = {0, 0};
            double scale = 0.;
            for (int k = 0; k < N; k++)
                if (k != j) {
                    cpx val = fc_div((cpx){1., 0.}, fc_sub(z[j], z[k]));
                    u = fc_add(u, val);
                    scale += fc_abs(val);
                }
            double err = fc_abs(fc_sub(u, v[j])) / scale;
            assert(err < .01);
            worst = fmax(worst, err);
        }
    }
    printf("polar scaled error %.4g\n", worst);
    z[N - 1].im = NAN;
    assert(!sweep_field(N, z, 3, live, v, &field));
    for (int k = 0; k < N; k++) z[k] = (cpx){1., 0.};
    assert(!sweep_field(N, z, 3, live, v, &field));
    frozen_end(&field);
}
#endif

int main(void) {
#if defined(POLYROOTS_HAVE_PROPOSAL_SIMD) && PROPOSAL_WIDTH == 8
    const int sizes[] = {320, 513, 1025, 4095, 4096, 4099, 8192, 8195, 32771};
    for (size_t j = 0; j < sizeof(sizes) / sizeof(*sizes); ++j)
        for (int kind = 0; kind < 2; kind++) test_points(sizes[j], kind);
    test_field();
#else
    puts("eight-lane sweep disabled");
#endif
    assert(!polyroots_sweep_propose(0, NULL, NULL));
    return 0;
}
