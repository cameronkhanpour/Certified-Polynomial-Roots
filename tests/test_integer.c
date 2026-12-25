#include <stdio.h>
#include <assert.h>
#include <math.h>
#include "integer_disks.c"
#include "forward_word.h"

#ifdef POLYROOTS_FORWARD_WORD
static void match_export(mpz_t z, MatchInt x) {
    MatchUInt magnitude = (MatchUInt)match_abs(x);
    mpz_import(z, 1, -1, sizeof(magnitude), 0, 0, &magnitude);
    if (x < 0) mpz_neg(z, z);
}

/* Check the signed two-limb multiplication and input quantization
 * directly, including very small components and negative roundoff. */
static void test_match_integer(void) {
    mpz_t z, v;
    mpz_inits(z, v, NULL);
    mpq_t q;
    mpq_init(q);
    uint64_t state = UINT64_C(235711131719);
    for (int j = 0; j < 16000; ++j) {
        state = state * UINT64_C(6364136223846793005) + 1;
        MatchInt x = (MatchInt)state;
        state = state * UINT64_C(6364136223846793005) + 1;
        x = (x << 61) + (state >> 3);
        if (j % 11 == 0) x = 1;
        if (j & 1) x = -x;
        int e = (j % 19 == 0 ? 1074 : (j / 4) % 199);
        double y = ldexp((double)(state >> 11), -52 - e);
        if (j & 2) y = -y;
        if (j % 137 == 0) y = 0.;
        mpq_set_d(q, y);
        match_export(z, x);
        mpz_mul(z, z, mpq_numref(q));
        mpz_fdiv_q(z, z, mpq_denref(q));
        match_export(v, match_multiply(x, match_dyadic(y)));
        assert(mpz_cmp(z, v) == 0);
        mpz_mul_2exp(z, mpq_numref(q), 105);
        mpz_tdiv_q(z, z, mpq_denref(q));
        match_export(v, match_input(y, 105));
        assert(mpz_cmp(z, v) == 0);
    }
    mpq_clear(q);
    mpz_clears(z, v, NULL);
    cpx poly[65] = {{-1., 0.}};
    poly[64].re = 1.;
    assert(forward_word(64, poly, (cpx){1., 0.}, 1, 35, 7));
    assert(forward_word(64, poly, (cpx){0., 1.}, 1, 35, 7));
    assert(!forward_word(64, poly, (cpx){1. - 0x1p-30, 0.}, 1, 35, 7));
    puts("16000 exact location products and input conversions passed");
}
#endif

#ifdef POLYROOTS_NEWTON_IFMA
/* Stress signed full-width limbs, both orientations, fractional parts
 * near zero and near one, and partial batches. Compare raw integers. */
static void random_signed(mpz_t a, gmp_randstate_t r, int bits, int index) {
    if (index % 7 == 0)
        mpz_set_ui(a, 0);
    else if (index % 7 == 1) {
        mpz_set_ui(a, 0);
        mpz_setbit(a, bits);
        mpz_sub_ui(a, a, 1);
    } else if (index % 7 == 2)
        mpz_set_ui(a, 1);
    else
        mpz_urandomb(a, r, bits);
    if (index & 1) mpz_neg(a, a);
}

static int compare(gmp_randstate_t r, int n, int s, int trial) {
    int p = s * 52;
    int count = trial + 27;
    Gaussian *a = malloc((size_t)(n + 1) * sizeof(*a));
    Gaussian *z = malloc((size_t)count * sizeof(*z));
    Gaussian *jet = malloc((size_t)count * 2 * sizeof(*z));
    unsigned char *flags = calloc((size_t)count, 3);
    unsigned char *ready = flags + count, *inv = ready + count;
    assert(a && z && jet && flags);
    DiskWork w;
    w.bits = p;
    mpz_inits(w.x, w.y, w.den, w.unit, w.square, NULL);
    mpz_setbit(w.unit, p);
    mpz_setbit(w.square, 2 * p);
    init_pair(&w.value);
    init_pair(&w.slope);
    for (int i = 0; i <= n; ++i) {
        init_pair(a + i);
        random_signed(a[i].x, r, p + 16, i + trial);
        random_signed(a[i].y, r, p + 16, 3 * i + 2 * trial);
    }
    for (int i = 0; i < count; ++i) {
        inv[i] = (i + trial) & 1;
        init_pair(z + i);
        init_pair(jet + 2 * i);
        init_pair(jet + 2 * i + 1);
        random_signed(z[i].x, r, p - (i % 3 == 0), trial + i);
        random_signed(z[i].y, r, p - (i % 3 != 0), 3 * i + 2 * trial);
        norm2(w.den, z + i);
        if (mpz_cmp(w.den, w.square) > 0) mpz_set_ui(z[i].y, 0);
    }
    NExact *c = newton_coeffs(a, n, &w);
    assert(c);
    newton_batch(c, n, z, count, inv, ready, jet, flags, &w);
    for (int i = 0; i < count; ++i) {
        assert(flags[i]);
        value_and_slope(a, n, inv[i], z + i, &w);
        Gaussian *v = jet + 2 * i, *d = v + 1;
        assert(!mpz_cmp(v->x, w.value.x) && !mpz_cmp(v->y, w.value.y));
        assert(!mpz_cmp(d->x, w.slope.x) && !mpz_cmp(d->y, w.slope.y));
    }
    for (int i = 0; i < count; ++i) {
        clear_pair(z + i);
        clear_pair(jet + 2 * i);
        clear_pair(jet + 2 * i + 1);
    }
    for (int i = 0; i <= n; ++i) clear_pair(a + i);
    clear_pair(&w.value);
    clear_pair(&w.slope);
    mpz_clears(w.x, w.y, w.den, w.unit, w.square, NULL);
    free(a);
    free(z);
    free(c);
    free(jet);
    free(flags);
    return count;
}
#endif

/* Compare complete and truncated Pascal shifts with an exact independent
 * binomial expansion. Exercise both one-edge and long displacements. */
static void test_depth_shifts(void) {
    gmp_randstate_t gen;
    gmp_randinit_default(gen);
    gmp_randseed_ui(gen, 314329);
    CellWork s = {0};
    init_pair(&s.w.diff);
    mpz_inits(s.a, s.b, NULL);
    Gaussian z, power, next, product, expected;
    init_pair(&z);
    init_pair(&power);
    init_pair(&next);
    init_pair(&product);
    init_pair(&expected);
    mpz_t f;
    mpz_init(f);
    int total = 0;
    for (int t = 0; t < 60; ++t) {
        int d = 1 + (17 * t) % 49;
        int r = t % 3 == 1 ? 1 : t % 3 == 2 ? 3 + t : 132;
        int high = t % 2 ? d : d / 2;
        CellLevel u = {.degree = d}, v = {.degree = high};
        u.v = cell_rows(d + 1);
        v.v = cell_rows(d + 1);
        assert(u.v && v.v);
        init_pair(&u.center);
        init_pair(&v.center);
        mpz_set_si(u.center.x, 231 - 11 * t);
        mpz_set_si(u.center.y, 51 + 2 * t);
        mpz_urandomb(z.x, gen, r);
        mpz_urandomb(z.y, gen, r);
        mpz_setbit(z.x, 0);
        mpz_setbit(z.y, 0);
        v.sx = (t & 1) ? 1 : -1;
        v.sy = (t & 2) ? 1 : -1;
        if (v.sx < 0) mpz_neg(z.x, z.x);
        if (v.sy < 0) mpz_neg(z.y, z.y);
        mpz_mul_2exp(v.center.x, u.center.x, r);
        mpz_mul_2exp(v.center.y, u.center.y, r);
        mpz_add(v.center.x, v.center.x, z.x);
        mpz_add(v.center.y, v.center.y, z.y);
        for (int j = 0; j <= d; ++j) {
            mpz_urandomb(u.v[j].x, gen, 1021 + t);
            mpz_urandomb(u.v[j].y, gen, 513 + t);
            if (j & 1) mpz_neg(u.v[j].x, u.v[j].x);
            if (j & 2) mpz_neg(u.v[j].y, u.v[j].y);
        }
        depth_move(&v, &u, r, &s);
        for (int j = 0; j <= high; ++j) {
            reset_pair(&expected);
            reset_pair(&power);
            mpz_set_ui(power.x, 1);
            for (int k = j; k <= d; ++k) {
                mpz_bin_uiui(f, k, j);
                mpz_mul_2exp(f, f, (r + 7) * (d - k));
                reset_pair(&product);
                cell_muladd(&product, u.v + k, &power, 0);
                mpz_addmul(expected.x, product.x, f);
                mpz_addmul(expected.y, product.y, f);
                reset_pair(&next);
                cell_muladd(&next, &power, &z, 0);
                set_pair(&power, &next);
            }
            int shift = (r + 7) * (d - j) + r * j;
            mpz_fdiv_q_2exp(expected.x, expected.x, shift);
            mpz_fdiv_q_2exp(expected.y, expected.y, shift);
            assert(!mpz_cmp(expected.x, v.v[j].x) && !mpz_cmp(expected.y, v.v[j].y));
            ++total;
        }
        cell_release(u.v, d + 1);
        cell_release(v.v, d + 1);
        clear_pair(&u.center);
        clear_pair(&v.center);
    }
    mpz_clear(f);
    clear_pair(&z);
    clear_pair(&power);
    clear_pair(&next);
    clear_pair(&product);
    clear_pair(&expected);
    clear_pair(&s.w.diff);
    mpz_clears(s.a, s.b, NULL);
    gmp_randclear(gen);
    printf("%d exact multiscale shift coefficients passed\n", total);
}

int main(void) {
    test_depth_shifts();
#ifdef POLYROOTS_FORWARD_WORD
    test_match_integer();
#endif
#ifdef POLYROOTS_NEWTON_IFMA
    gmp_randstate_t r;
    gmp_randinit_default(r);
    gmp_randseed_ui(r, 713186);
    int total = 0;
    for (int s = 2; s <= 6; ++s) {
        for (int j = 0; j < 16; ++j) total += compare(r, 16 + 3 * j, s, j);
        total += compare(r, 4096, s, 4);
    }
    gmp_randclear(r);
    printf("%d exact integer value and derivative checks passed\n", total);
#else
    puts("IFMA unavailable");
#endif
    return 0;
}
