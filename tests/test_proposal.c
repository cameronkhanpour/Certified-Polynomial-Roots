/* Check internal proposal kernels against direct sums and the scalar
 * high-precision evaluator, without adding entries to the shared ABI. */
#include "fast_ea_fmm.c"
#include <stdio.h>

#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
static int check_interactions(int n) {
    cpx *z = malloc((size_t)n * sizeof(*z));
    cpx *out = calloc((size_t)n, sizeof(*out));
    unsigned char *active = malloc((size_t)n);
    if (!z || !out || !active) return 1;
    for (int j = 0; j < n; ++j) {
        double phase = (j + .25 + .1 * sin(j)) * (TWO_PI / n);
        double r = 1. + .6 * sin(13. * j) / n;
        if (!(j % 19)) r += (j % 3 ? -.082 : .175);
        if (!(j % 257)) r = .25;
        z[j] = (cpx){r * cos(phase), r * sin(phase)};
        active[j] = (j % 7) == 0;
    }
    if (!polar_sum(n, z, 9, active, out)) return 2;
    for (int i = 0; i < n; ++i) {
        if (!active[i]) {
            if (out[i].re || out[i].im) return 3;
            continue;
        }
        cpx exact = {0., 0.};
        for (int j = 0; j < n; ++j)
            if (j != i) exact = fc_add(exact, fc_div((cpx){1., 0.}, fc_sub(z[i], z[j])));
        double err = fc_abs(fc_sub(out[i], exact)) / n;
        if (!(err < 2.e-3)) {
            printf("direct interaction check failed n=%d i=%d err=%.6g\n", n, i, err);
            return 4;
        }
    }
    for (int i = 0; i < n; ++i) z[i] = (cpx){.25, 0.};
    if (polar_sum(n, z, 3, NULL, out)) return 5;
    for (int i = 0; i < n; ++i) z[i] = (cpx){1., 0.};
    if (polar_sum(n, z, 5, NULL, out)) return 6;
    free(z);
    free(active);
    free(out);
    return 0;
}

/* The roots have a common radial scale. Normalize the test independently
 * by an exact substitution z=2^q w, comparing against the unscaled
 * monomial-weighted Horner recurrence. A deliberately short last batch
 * exercises the linked list with a nontrivial permutation. */
static int check_tilt(int q) {
    enum { LEN = 247, COUNT = 19, FIRST = 17 };
    cpx a[LEN], normalized[LEN], z[COUNT], w[COUNT], p[COUNT], dp[COUNT];
    int index[COUNT], links[COUNT];
    int h = (LEN / 2) * q;
    for (int j = 0; j < LEN; ++j) {
        cpx t = {sin(.37 * j), cos(.71 * j)};
        a[j] = (cpx){ldexp(t.re, h - j * q), ldexp(t.im, h - j * q)};
        normalized[j] = t;
    }
    for (int j = 0; j < COUNT; ++j) {
        double r = exp(.017 * cos(.31 * j));
        w[j] = (cpx){r * cos(2.31 * j), r * sin(2.31 * j)};
        z[j] = (cpx){ldexp(w[j].re, q), ldexp(w[j].im, q)};
        index[j] = (7 * j) % COUNT;
        links[j] = j == COUNT - 1 ? -1 : j + 1;
    }
    double s0 = q * log(2.);
    if (!tilt_batch(FIRST, LEN, s0, (h + q * FIRST) * log(2.), a, 0, links, index, z, p, dp))
        return 20;
    for (int j = 0; j < COUNT; ++j) {
        cpx v = {0}, d = {0};
        for (int k = LEN - 1; k >= 0; --k) {
            v = fc_add(fc_mul(v, w[j]), normalized[k]);
            cpx t = {normalized[k].re * (k + FIRST), normalized[k].im * (k + FIRST)};
            d = fc_add(fc_mul(d, w[j]), t);
        }
        if (!(fc_abs(fc_sub(p[j], v)) < 1.e-11 * (1. + fc_abs(v))) ||
            !(fc_abs(fc_sub(dp[j], d)) < 1.e-11 * (1. + fc_abs(d))))
            return 21;
    }
    return 0;
}

/* Use an explicit Laurent sum for p and z p', including both signs
 * of the log radius, complex inputs and reflected angular columns. */
static int check_mapped(int real, int len, int sign) {
    const int first = 7;
    CoverShell sh = {.kmin = first, .kmax = first + len - 1, .s0 = sign * 50. / len};
    cpx *a = calloc((size_t)first + len, sizeof(*a));
    double *height = calloc((size_t)first + len, sizeof(*height));
    if (!a || !height) return 30;
    for (int k = first; k < first + len; ++k) {
        a[k] = (cpx){.7 + sin(.915 * k), real ? 0. : cos(.333 * k)};
        height[k] = log(fc_abs(a[k]));
    }
    shell_prepare_b(&sh, a, height, height, 1);
    if (!sh.b || !shell_materialize_fft(&sh, 1) || !sh.tilted || sh.real != real) return 31;
    memcpy(a + first, sh.b, (size_t)len * sizeof(*a));
    shell_ensure_modes(&sh, 14);
    shell_ensure_modes(&sh, 20);
    shell_ensure_modes(&sh, MAX_MODES);
    for (int j = 0; j < 59; ++j) {
        double phi = TWO_PI * (j + .5) / 59.;
        double s = sh.s0 + 4.5 * sin(3.7 * j) / len, r = exp(s);
        cpx z = {r * cos(phi), r * sin(phi)}, p, d;
        double e, de;
        shell_eval_point(&sh, first + len - 1, MAX_MODES, z, s, phi, 1, &p, &d, &e, &de);
        cpx v = {0}, dv = {0};
        double mag = 1., dmag = 1.;
        for (int k = first; k < first + len; ++k) {
            double t = (k - sh.kc) * phi;
            double scale = exp((k - sh.kc) * (s - sh.s0));
            cpx q = fc_mul(a[k], (cpx){scale * cos(t), scale * sin(t)});
            v = fc_add(v, q);
            dv = fc_add(dv, (cpx){q.re * k, q.im * k});
            mag += fc_abs(q);
            dmag += fc_abs(q) * k;
        }
        if (!(fc_abs(fc_sub(v, p)) <= 2.e-11 * mag && fc_abs(fc_sub(dv, d)) <= 2.e-11 * dmag))
            return 32;
    }
    shell_free(&sh);
    free(a);
    free(height);
    return 0;
}

static int check_frozen(void) {
    enum { N = 4103 };
    int active[N], count = 0;
    unsigned char moving[N] = {0};
    cpx z[N], s[N];
    FrozenCells f = {0};
    for (int k = 0; k < N; ++k) {
        double theta = TWO_PI * (k + .25) / N;
        double r = 1. + .0003 * cos(2.7 * k);
        if (!(k % 317)) r = .3;
        z[k] = (cpx){r * cos(theta), r * sin(theta)};
        if (!(k % 19)) {
            moving[k] = 1;
            active[count++] = k;
        }
    }
    for (int trial = 0; trial < 5; ++trial) {
        if (!frozen_sum(&f, N, z, count, active, moving, s)) return 33;
        for (int j = 0; j < count; ++j) {
            int k = active[j];
            cpx exact = {0};
            for (int i = 0; i < N; ++i)
                if (i != k) exact = fc_add(exact, fc_div((cpx){1, 0}, fc_sub(z[k], z[i])));
            if (!(fc_abs(fc_sub(exact, s[k])) < .002 * N)) return 34;
        }
        while (count > 215 - 40 * trial) moving[active[--count]] = 0;
        for (int j = 0; j < count; ++j) z[active[j]].re += .00003 * cos(j);
    }
    frozen_end(&f);
    return 0;
}

static int check_grid(int real, int len) {
    enum { BATCH = 103 };
    PreciseSlice s = {0};
    s.batch = 1;
    s.extra = 84;
    cpx *a = malloc((size_t)len * sizeof(*a));
    if (!a) return 10;
    for (int k = 0; k < len; ++k) a[k] = (cpx){sin(k * .13), real ? 0. : cos(k * .37)};
    int active[BATCH], links[BATCH];
    double th[BATCH];
    cpx z[BATCH], pv[BATCH], dp[BATCH];
    for (int j = 0; j < BATCH; ++j) {
        active[j] = BATCH - 1 - j;
        links[j] = j == BATCH - 1 ? -1 : j + 1;
        th[j] = j % 2 ? .03 * j / BATCH : TWO_PI - .06 * j / BATCH;
    }
    if (!precise_batch(&s, len, a, 0., BATCH, 0, links, th) || !s.grid) return 11;
    /* Force a miss for the sparse grid and exercise the last partial packet. */
    th[7] = 2.;
    for (int j = 0; j < BATCH; ++j) {
        double r = exp(7. * sin(283. * j) / len);
        z[active[j]] = (cpx){r * cos(th[j]), r * sin(th[j])};
    }
    if (!proposal_packet(&s, len, 3, a, 0., active, 0, links, th, z, pv, dp, len + 3)) return 12;
    if (s.hits != BATCH) return 13;
    for (int j = 0; j < BATCH; ++j) {
        int i = active[j];
        cpx p, d;
        double e, de;
        if (!precise_eval(&s, len, 3, a, 0., z[i], th[j], &p, &d, &e, &de, len + 3)) return 14;
        if (!(fc_abs(fc_sub(p, pv[i])) < 1.e-12 * (1. + fc_abs(p))) ||
            !(fc_abs(fc_sub(d, dp[i])) < 1.e-12 * (1. + fc_abs(d))))
            return 15;
    }
    free(a);
    precise_free(&s);
    return 0;
}
#endif

int main(void) {
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    for (int q = -8; q <= 8; q += 4) {
        int failed = check_tilt(q);
        if (failed) return failed;
    }
    int cache = check_frozen();
    if (cache) return cache;
    for (int sign = -1; sign <= 1; sign += 2)
        for (int real = 0; real <= 1; ++real)
            for (int r = 0; r < 4; ++r) {
                int failed = check_mapped(real, 1024 + r, sign);
                if (failed) return failed;
            }
    const int sizes[] = {321, 769, 1297, 4097, 8192};
    for (size_t i = 0; i < sizeof(sizes) / sizeof(*sizes); ++i) {
        int failed = check_interactions(sizes[i]);
        if (failed) return failed;
    }
    for (int real = 0; real <= 1; ++real) {
        int failed = check_grid(real, 733);
        if (!failed) failed = check_grid(real, 2302);
        if (failed) return failed;
    }
    puts("Interaction and angular packet tests passed");
#else
    puts("SIMD proposals unavailable in this build");
#endif
    return 0;
}
