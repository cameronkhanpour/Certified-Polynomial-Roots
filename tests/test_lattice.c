/* Direct access to the certificate kernels under the production
 * floating-point assumptions. Link in place of select_native.c. */
#include "select_native.c"

#include <assert.h>
#include <gmp.h>
#include <stdio.h>

#ifdef POLYROOTS_HAVE_ARC
#if ARC_LANES > 1
static void exact_parts(mpq_t result, double hi, double lo, mpq_t tmp) {
    mpq_set_d(result, hi);
    mpq_set_d(tmp, lo);
    mpq_add(result, result, tmp);
}

static void test_lattice_leaves(void) {
    enum { W = ARC_LANES, size = LAT_LEAF, rows = (3 * size + 16) * W };
    double *data = malloc((size_t)4 * rows * sizeof(*data));
    assert(data);
    ArcArray output = arc_array(data, rows);
    cpx z[W * size], low[W * size];
    int sizes[] = {7, 8, 9, 13, 16, 23, 31, 39, 47, 63, 64, 95, 96, size - 1, size};
    mpq_t a[size + 1], b[size + 1], x, y, u, v, s, t, err, bound;
    for (int i = 0; i <= size; ++i) mpq_inits(a[i], b[i], NULL);
    mpq_inits(x, y, u, v, s, t, err, bound, NULL);
    for (size_t f = 0; f < sizeof(sizes) / sizeof(sizes[0]); ++f) {
        int n = sizes[f], count = n * W - (int)(f % W);
        for (int j = 0; j < count; ++j) {
            double theta = 6.283185307179586 * j / count;
            int e = j % W == 1 ? ((j / W) % 2 ? 3 : -3) : 0;
            z[j] = (cpx){ldexp(cos(theta), e), ldexp(sin(theta), e)};
            if (j % W == 2) z[j] = (cpx){nextafter(1., 0.), 0x1p-75};
            if (j % W == 3) z[j] = (cpx){1., (j / W) % 2 ? 1. : -1.};
            low[j] = (cpx){0x1p-60 * (j % 13), -0x1p-62 * (j % 91)};
        }
        ArcV mass, errors;
        assert(lat_batch_product(z, low, count, 1, 0, W, n, output, 0, n * W, &mass, &errors));
        double limits[W];
        arc_store(limits, errors);
        int lane = (int)(f % W);
        if ((f % 3) == 0) lane = W - 1;
        int d = (count - lane + W - 1) / W;
        for (int i = 0; i <= d; ++i) {
            mpq_set_ui(a[i], i == 0, 1);
            mpq_set_ui(b[i], 0, 1);
        }
        for (int i = 0; i < d; ++i) {
            int j = i * W + lane;
            exact_parts(x, z[j].re, low[j].re, s);
            exact_parts(y, z[j].im, low[j].im, s);
            for (int k = i + 1; k >= 0; --k) {
                mpq_mul(u, y, b[k]);
                mpq_mul(t, x, a[k]);
                mpq_sub(u, u, t);
                mpq_mul(v, y, a[k]);
                mpq_mul(t, x, b[k]);
                mpq_add(v, v, t);
                mpq_neg(v, v);
                if (k) {
                    mpq_add(u, u, a[k - 1]);
                    mpq_add(v, v, b[k - 1]);
                }
                mpq_set(a[k], u);
                mpq_set(b[k], v);
            }
        }
        mpq_set_ui(err, 0, 1);
        for (int k = 0; k < d; ++k) {
            Coeff val = arc_at(output, (k + n - d) * W + lane);
            exact_parts(x, val.re.h, val.re.l, s);
            exact_parts(y, val.im.h, val.im.l, s);
            mpq_sub(x, x, a[k]);
            mpq_sub(y, y, b[k]);
            mpq_abs(x, x);
            mpq_abs(y, y);
            mpq_add(err, err, x);
            mpq_add(err, err, y);
        }
        mpq_set_d(bound, limits[lane]);
        assert(mpq_cmp(err, bound) <= 0);
    }
    mpq_clears(x, y, u, v, s, t, err, bound, NULL);
    for (int i = 0; i <= size; ++i) mpq_clears(a[i], b[i], NULL);
    free(data);
}
#endif

static double difference(Pair x, Pair y) {
    Pair a = two_sum(x.h, -y.h);
    return a.h + (a.l + (x.l - y.l));
}

/* Independent double-double transform as reference. In the half-step
 * case use the odd entries of an ordinary twice-as-long transform. */
static void test_lattice_grid(ArcPlan *p, int n, int form, int mode) {
    int m = mode == 1 ? 2 * n : n;
    int step = p->length / m;
    double sum = 0., norm = 0.;
    for (int k = 0; k < m; ++k) {
        Coeff z = {{0., 0.}, {0., 0.}};
        if (k < n) {
            int e = form == 2 ? (k * 37) % 1133 - 1040 : form == 3 ? -47 : 0;
            double a = ldexp(form ? sin(k * .714) : 1., e);
            double b = ldexp(form ? cos(k * .491) : -1., e);
            if (form == 3 && !k) a = 1.;
            z = (Coeff){{a, 0x1p-54 * a}, {b, -0x1p-54 * b}};
            sum += hypot(a, b);
            norm += a * a + b * b;
            arc_set(p->x, mode == 2 ? k : p->reverse[k * (p->length / n)], z);
        }
        arc_set(p->y, p->reverse[k * step], z);
    }
    double S = 1.125 * fmax(sum, 1.), K = lat_bias(S);
    arc_fft(p, p->y, m);
    if (mode == 2) {
        for (int i = 0; i < n; i += ARC_LANES)
            arc_put(p->x, i, lat_enter(arc_get(p->x, i), arc_broadcast(K)));
        lat_dif(p, p->x, n, K);
    } else
        lat_dit(p, p->x, n, K, mode);
    double squares = 0.;
    for (int j = 0; j < n; ++j) {
        Coeff x = arc_at(p->x, mode == 2 ? p->reverse[j * step] : j);
        Coeff y = arc_at(p->y, mode == 1 ? 2 * j + 1 : j);
        double r = difference(x.re, y.re), i = difference(x.im, y.im);
        squares += r * r + i * i;
    }
    /* Include a full separate allowance for the reference transform. */
    double budget = n * lat_norm(n, S) + 0x1p-89 * sqrt(m * norm) + ARC_DUST;
    assert(sqrt(squares) <= budget);
}

/* Force both outcomes of the inverse scale trial. A period-four row
 * (+,+,+,-) has four coefficients of absolute value one half. */
static void test_lattice_trial(void) {
    int m = 8192;
    ArcPlan p = {0};
    assert(arc_plan(&p, 2 * m, 1, 1));
    for (int pass = 0; pass < 2; ++pass) {
        ArcNode c;
        assert(arc_node(&c, m - 1, m, m));
        c.even = arc_array((double *)(c.c + m), m);
        for (int i = 0; i < m; ++i) {
            arc_set(p.x, i, (Coeff){{pass && i % 4 == 3 ? -1. : 1., 0.}, {0., 0.}});
            arc_set(p.y, i, (Coeff){{1., 0.}, {0., 0.}});
        }
        double scale = 1.125 * m, trial = pass ? .75 * m : 0x1p-14 * scale;
        double used = lat_inverse(&p, &c, p.x, p.y, NULL, NULL, scale, trial);
        assert(used == (pass ? trial : scale));
        Coeff z = arc_coeff(&p, &c, 0);
        assert(z.re.h == (pass ? .5 : 1.) && !z.im.h);
        free(c.c);
    }
    free(p.data);
    free(p.reverse);
}

static void test_lattice_inputs(void) {
    int sizes[] = {129, 145,  192,  385,  511,  512,  513,   528,  529,
                   769, 1023, 1031, 1041, 4096, 8208, 16384, 16401};
    PolyRootsBounds b;
    for (size_t i = 0; i < sizeof(sizes) / sizeof(sizes[0]); ++i) {
        int n = sizes[i];
        cpx *a = calloc((size_t)n + 1, sizeof(*a)), *z = malloc((size_t)n * sizeof(*z));
        assert(a && z);
        a[0].re = -1.;
        a[n].re = 1.;
        for (int j = 0; j < n; ++j) {
            double theta = 6.283185307179586 * j / n;
            z[j] = (cpx){cos(theta), sin(theta)};
        }
        assert(!polyroots_check_lattice(n, a, z, 1.e-9, &b));
        assert(b.first_bits == -23 && b.normwise <= 1.e-9 && b.envelope <= 1.e-9);
        assert(!fesetround(FE_UPWARD));
        assert(polyroots_check_lattice(n, a, z, 1.e-9, &b) == POLYROOTS_NOT_VERIFIED);
        assert(!fesetround(FE_TONEAREST));
        z[1] = z[0];
        assert(polyroots_check_lattice(n, a, z, 1.e-9, &b) == POLYROOTS_NOT_VERIFIED);
        z[1].im = INFINITY;
        assert(polyroots_check_lattice(n, a, z, 1.e-9, &b) == POLYROOTS_NOT_VERIFIED);
        free(z);
        free(a);
    }
}
#endif

int main(void) {
    assert(polyroots_check_lattice(1, NULL, NULL, .1, NULL) == POLYROOTS_BAD_INPUT);
#ifdef POLYROOTS_HAVE_ARC
#if ARC_LANES > 1
    test_lattice_leaves();
#endif
    int maximum = getenv("POLYROOTS_TEST_LARGE_FFT") ? 20 : 17;
    for (int l = 4; l <= maximum; ++l) {
        int n = 1 << l;
        int m = l >= 20 ? n : 2 * n;
        if (m < 512) m = 512;
        ArcPlan p = {0};
        assert(arc_plan(&p, m, 1, 1));
        for (int k = 0; k < 4; ++k) {
            test_lattice_grid(&p, n, k, 0);
            if (m >= 2 * n) test_lattice_grid(&p, n, k, 1);
            test_lattice_grid(&p, n, k, 2);
        }
        free(p.data);
        free(p.reverse);
    }
    test_lattice_trial();
    test_lattice_inputs();
    printf("Lattice certificate tests passed (%d lanes)\n", ARC_LANES);
#else
    puts("Lattice certificate unavailable on this target. Entry guards passed.");
#endif
    return 0;
}
