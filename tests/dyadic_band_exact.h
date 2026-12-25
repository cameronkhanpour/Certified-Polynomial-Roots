/* Included by test_accelerated.c with the same floating-point flags and
 * feature set as the solver. wide_exact_component converts the exact
 * sum of the limbs into a rational number. */
static void band_exact_dot(void) {
    enum { m = 256 };
    BandRow v;
    assert(band_row(&v, m));
    double scratch[4 * m], hi[m], lo[m], err[m];
    mpq_t sum, prop, x, y, h, u;
    mpq_inits(sum, prop, x, y, h, u, NULL);
    for (int trial = 0; trial < 7; ++trial) {
        double scale = ldexp(1., 20 * trial);
        for (int j = 0; j < m; ++j) {
            double r = cos(j * 415.355 + trial);
            if (trial == 1) r = j % 2 ? 1. : -1.;
            if (trial == 2) r = (j % 3 - 1) * 0x1p-1040;
            if (trial == 3) r = (j % 5 - 2) * 0x1p-50;
            if (trial == 4) r = copysign(nextafter(1., 0.), r);
            if (trial == 5) r = (j - 128.5) * 0x1p-48;
            v.x.rh[j] = scale * r;
            v.x.rl[j] = v.x.rh[j] * ((j & 2) ? 0x1p-54 : -0x1p-54);
            v.x.ih[j] = v.x.il[j] = 0;
            v.r[j] = (trial & 1) ? 0. : ldexp(.71, trial * 18 - 74 - j % 29);
        }
        assert(band_seal(&v, m));
        band_component(v.x.rh, v.x.rl, hi, lo, scratch, m, v.scale);
        band_radii(v.r, err, m, v.scale);
        int points[] = {0, 1, 3, 7, 8, 17, 39, 40, 71, 88, 110, 128, 199, 216, 249, 255};
        for (unsigned q = 0; q < sizeof(points) / sizeof(points[0]); ++q) {
            int i = points[q];
            mpq_set_ui(sum, 0, 1);
            mpq_set_ui(prop, 0, 1);
            for (int j = 0; j < BAND_ORDER; ++j) {
                int left = (i - j + m) % m, right = (i + 1 + j) % m;
                wide_exact_component(x, arc_at(v.x, left).re, 0.);
                wide_exact_component(y, arc_at(v.x, right).re, 0.);
                wide_exact_component(h, (Pair){band_weights[j].high, band_weights[j].low}, 0.);
                mpq_add(x, x, y);
                mpq_mul(x, x, h);
                mpq_add(sum, sum, x);
                mpq_abs(h, h);
                mpq_set_d(x, v.r[left]);
                mpq_set_d(y, v.r[right]);
                mpq_add(x, x, y);
                mpq_mul(x, x, h);
                mpq_add(prop, prop, x);
            }
            wide_exact_component(u, (Pair){hi[i], lo[i]}, 0.);
            mpq_sub(u, u, sum);
            mpq_abs(u, u);
            mpq_set_d(x, v.scale * 0x1p-87);
            assert(mpq_cmp(u, x) <= 0);
            mpq_set_d(x, v.scale * BAND_DEFECT);
            mpq_add(prop, prop, x);
            mpq_set_d(y, err[i]);
            assert(mpq_cmp(prop, y) <= 0);
        }
    }
    mpq_clears(sum, prop, x, y, h, u, NULL);
    free(v.memory);
}

/* p->w[m+j] holds the jth power on the 2m-point circle for 0<=j<m. */
static Coeff band_mode(const ArcPlan *p, int m, int j) {
    j = (j % (2 * m) + 2 * m) % (2 * m);
    Coeff c = arc_at(p->w, m + j % m);
    if (j >= m) {
        c.re.h = -c.re.h;
        c.re.l = -c.re.l;
        c.im.h = -c.im.h;
        c.im.l = -c.im.l;
    }
    return c;
}

static void band_frequencies(void) {
    enum { m = 1024 };
    ArcPlan p = {0};
    BandRow v;
    assert(arc_plan(&p, 2 * m, 1, 0));
    assert(band_row(&v, m));
    int modes[] = {-256, -255, -1, 0, 1, 93, 255, 256, 257, 258};
    for (unsigned q = 0; q < sizeof(modes) / sizeof(modes[0]); ++q) {
        int k = modes[q];
        for (int j = 0; j < m; ++j) {
            arc_set(v.x, j, band_mode(&p, m, k * (2 * j)));
            v.r[j] = 0.;
        }
        assert(band_seal(&v, m));
        band_extend(&p, &v, p.x, p.y.rh, m);
        for (int j = 0; j < m; ++j) {
            Coeff a = band_mode(&p, m, k * (2 * j + 1)), b = arc_at(p.x, j);
            double x = (a.re.h - b.re.h) + (a.re.l - b.re.l);
            double y = (a.im.h - b.im.h) + (a.im.l - b.im.l);
            assert(fabs(x) + fabs(y) < 0.5 * p.y.rh[j]);
        }
    }
    free(v.memory);
    free(p.data);
    free(p.reverse);
}

static void band_products(void) {
    const int sizes[] = {256,  257,  769,  1024, 1025, 1028,  1029, 2047,
                         2049, 4112, 4113, 8192, 8193, 16448, 16449};
    PolyRootsBounds b;
    for (unsigned j = 0; j < sizeof(sizes) / sizeof(sizes[0]); ++j) {
        int n = sizes[j];
        cpx *z = malloc((size_t)n * sizeof(*z));
        cpx *a = calloc((size_t)n + 1, sizeof(*a));
        assert(a && z);
        a[0].re = -1.;
        a[n].re = 1.;
        for (int k = 0; k < n; ++k) {
            double theta = 6.2831853071795864769 * k / n;
            z[k] = (cpx){cos(theta), sin(theta)};
        }
        /* Force several filter levels, the slim row with its maximum
         * spectrum, the cyclic leading coefficient and both seams. */
        assert(band_check(n, a, z, NULL, 1.e-9, &b, 512) == ARC_ACCEPT);
        assert(b.first_bits == -10 && b.last_bits == -10);
        assert(polyroots_check_band_accelerated(n, a, z, 1.e-9, &b) == 0);
        assert(polyroots_check_arcs_accelerated(n, a, z, 1.e-9, &b) == 0);
        z[0] = z[1];
        assert(band_check(n, a, z, NULL, 1.e-9, &b, 512) != ARC_ACCEPT);
        assert(polyroots_check_band_accelerated(n, a, z, 1.e-9, &b) == POLYROOTS_NOT_VERIFIED);
        free(a);
        free(z);
    }
}

/* Exactly mirrored lists with and without a central singleton. A
 * tiny limb is part of the equality check, just like the high limb. */
static void band_mirrors(void) {
    for (int n = 4096; n <= 4097; ++n) {
        cpx *z = calloc(n, sizeof(*z)), *lo = calloc(n, sizeof(*lo));
        cpx *a = calloc(n + 1, sizeof(*a));
        assert(a && z && lo);
        a[n].re = 1.;
        a[0].re = n & 1 ? -1. : 1.;
        for (int j = 0; j < n / 2; ++j) {
            double t = 6.2831853071795864769 * ((j + .5) / n - .5);
            z[j] = (cpx){cos(t), sin(t)};
            z[n - 1 - j] = (cpx){z[j].re, -z[j].im};
            lo[j] = (cpx){(j % 3 - 1) * 0x1p-59, 0x1p-60};
            lo[n - 1 - j] = (cpx){lo[j].re, -lo[j].im};
        }
        if (n & 1) z[n / 2].re = 1.;
        PolyRootsBounds b;
#ifndef POLYROOTS_NO_MIRROR
        Mirror r = {0};
        assert(mirror_build(&r, z, lo, n, 16));
        assert(r.share[2] == !(n & 1));
        assert(r.share[3] == !(n & 1));
        mirror_close(&r, 1);
#endif
        assert(band_check(n, a, z, lo, 1.e-9, &b, 128) == ARC_ACCEPT);
        assert(b.first_bits == -11 && b.last_bits == -11);
        assert(arc_standard(n, a, z, lo, 1, 1.e-9, &b, ARC_FOURIER_ONLY) == ARC_ACCEPT);
        /* Damage the later member. A cache hit based only on the
         * matching high array would miss the changed coefficient. */
        lo[n - 1].im += 0x1p-12;
#ifndef POLYROOTS_NO_MIRROR
        assert(mirror_build(&r, z, lo, n, 16));
        assert(!r.share[2] && !r.share[3] && !r.share[16]);
        mirror_close(&r, 0);
#endif
        assert(band_check(n, a, z, lo, 1.e-9, &b, 128) != ARC_ACCEPT);
        assert(arc_standard(n, a, z, lo, 1, 1.e-9, &b, ARC_FOURIER_ONLY) != ARC_ACCEPT);
        lo[n - 1].im -= 0x1p-12;
        z[n - 2].im += 0x1p-12;
        assert(band_check(n, a, z, NULL, 1.e-9, &b, 128) != ARC_ACCEPT);
        assert(arc_standard(n, a, z, NULL, 1, 1.e-9, &b, ARC_FOURIER_ONLY) != ARC_ACCEPT);
        free(a);
        free(z);
        free(lo);
    }
}
