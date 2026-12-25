/* Exact rational checks of the centers and propagated radii. Included
 * only by test_accelerated.c, which has access to private join kernels. */
#include <gmp.h>

static void wide_exact_component(mpq_t out, Pair p, double tail) {
    mpq_t v;
    mpq_init(v);
    mpq_set_d(out, p.h);
    mpq_set_d(v, p.l);
    mpq_add(out, out, v);
    mpq_set_d(v, tail);
    mpq_add(out, out, v);
    mpq_clear(v);
}

static void wide_exact_term(mpq_t dst, const mpq_t x, const mpq_t y, int shift, int sign) {
    mpq_t v;
    mpq_init(v);
    mpq_mul(v, x, y);
    if (shift >= 0)
        mpq_mul_2exp(v, v, shift);
    else
        mpq_div_2exp(v, v, -shift);
    if (sign > 0)
        mpq_add(dst, dst, v);
    else
        mpq_sub(dst, dst, v);
    mpq_clear(v);
}

/* Reconstruct in the units chosen by the implementation, without
 * clamping exponents, dropping any limbs or truncating the diagonal. */
static void wide_exact_diagonal(WideRow v, WideRow a, WideRow b, int l, int r, int k, int third,
                                int propagated) {
    mpq_t ax, ay, bx, by, re, im, prop, diff, margin;
    mpq_inits(ax, ay, bx, by, re, im, prop, diff, margin, NULL);
    for (int i = k > r ? k - r : 0; i <= l && i <= k; ++i) {
        int j = k - i;
        int shift = (int)(a.scale[i] + b.scale[j] - v.scale[k]);
        Coeff x = arc_at(a.c, i), y = arc_at(b.c, j);
        wide_exact_component(ax, x.re, third ? a.tr[i] : 0.);
        wide_exact_component(ay, x.im, third ? a.ti[i] : 0.);
        wide_exact_component(bx, y.re, third ? b.tr[j] : 0.);
        wide_exact_component(by, y.im, third ? b.ti[j] : 0.);
        wide_exact_term(re, ax, bx, shift, 1);
        wide_exact_term(re, ay, by, shift, -1);
        wide_exact_term(im, ax, by, shift, 1);
        wide_exact_term(im, ay, bx, shift, 1);
        if (propagated) {
            mpq_set_d(ax, a.mass[i]);
            mpq_set_d(ay, a.error[i]);
            mpq_set_d(bx, b.mass[j]);
            mpq_set_d(by, b.error[j]);
            mpq_add(ax, ax, ay);
            wide_exact_term(prop, ax, by, shift, 1);
            wide_exact_term(prop, ay, bx, shift, 1);
        }
    }
    Coeff q = arc_at(v.c, k);
    wide_exact_component(ax, q.re, third ? v.tr[k] : 0.);
    wide_exact_component(ay, q.im, third ? v.ti[k] : 0.);
    mpq_sub(re, re, ax);
    mpq_sub(im, im, ay);
    mpq_mul(re, re, re);
    mpq_mul(im, im, im);
    mpq_add(diff, re, im);
    mpq_set_d(margin, v.error[k]);
    mpq_sub(margin, margin, prop);
    assert(mpq_sgn(margin) >= 0);
    mpq_mul(margin, margin, margin);
    assert(mpq_cmp(diff, margin) <= 0);
    mpq_clears(ax, ay, bx, by, re, im, prop, diff, margin, NULL);
}

static void wide_test_data(WideRow a, int n, int salt, double slope, int precise, int err) {
    for (int j = 0; j <= n; ++j) {
        double x = .56 * cos(salt + j * .712), y = .48 * sin(salt - j * .995);
        if (j % 37 == 1) x = ldexp(x, -780);
        if (j % 43 == 1) y = ldexp(y, -1055);
        Coeff c = {{x, 0x1p-54 * x}, {y, -0x1p-54 * y}};
        arc_set(a.c, j, c);
        a.tr[j] = precise ? -0x1p-106 * x : 0.;
        a.ti[j] = precise ? 0x1p-106 * y : 0.;
        a.scale[j] = -nearbyint(slope * j);
        if (j % 13 == 3) a.scale[j] -= 281;
        if (j % 19 == 7) a.scale[j] -= 550;
        a.mass[j] = wide_mass(c);
        a.error[j] = err ? ldexp(.51, err - (j + salt) % 29) : 0.;
    }
}

static void check_wide_exact(void) {
    /* Includes the maximum third-limb degree. Use both cyclic and
     * zero-padded transforms and both signs of fractional slopes. */
    const double slopes[] = {0., -.375, 3.57125, -63.921875, 63.999999, 0x1p-22};
    for (int trial = 0; trial < 6; ++trial) {
        int n = trial == 5 ? 4096 : 512 + trial % 2, l = (n + 1) / 2, r = n / 2;
        int stride = 9 * (n + 1 + 2 * ARC_LANES);
        double *memory = calloc((size_t)3 * stride, sizeof(double));
        assert(memory);
        WideRow a = wide_row(memory, l), b = wide_row(memory + stride, r),
                v = wide_row(memory + 2 * stride, n);
        double slope = slopes[trial];
        int sites[] = {1, n / 8, n / 2 - 1, n / 2, n / 2 + 1, n - 1};
        wide_test_data(a, l, 1, slope, 1, trial % 2 ? -144 : 0);
        wide_test_data(b, r, 3, slope, 1, trial % 2 ? -135 : 0);
        assert(wide_join(v, a, b, l, r, 1, 0));
        for (int j = 0; j < 6; ++j) wide_exact_diagonal(v, a, b, l, r, sites[j], 1, 1);

        WideWeight *w = malloc((size_t)(n + 1) * sizeof(*w));
        int m = 1;
        while (m < n) m *= 2;
        ArcPlan plan = {0};
        assert(w && arc_plan(&plan, m, 1, 0));
        assert(!wide_weights(w, 64.1, n));
        assert(wide_weights(w, slope, n));
        for (int pass = 0; pass < 3; ++pass) {
            int err = pass == 0 ? 0 : pass == 1 ? -37 : -340;
            wide_test_data(a, l, 5, slope, 0, err);
            wide_test_data(b, r, 1, slope, 0, err);
            for (int k = 0; k <= n; ++k) {
                v.scale[k] = -nearbyint(slope * k) + 2;
                v.error[k] = v.mass[k] = 0.;
            }
            wide_transform(&plan, v, a, b, l, r, slope ? w : NULL, pass != 0);
            assert(!v.error[0] && !v.error[n]);
            for (int j = 1; j <= 4; ++j) {
                int k = sites[j];
                assert(v.error[k] > 0. && (v.mass[k] > 0.) == (pass != 0));
                /* The real join inflates all radii after this call. */
                v.error[k] *= ARC_PAD;
                wide_exact_diagonal(v, a, b, l, r, k, 0, pass != 0);
            }
        }
        free(plan.data);
        free(plan.reverse);
        free(w);
        free(memory);
    }
}
