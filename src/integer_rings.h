#ifndef POLYROOTS_INTEGER_RINGS_H
#define POLYROOTS_INTEGER_RINGS_H

/* Native subdivision models. Private to integer_disks.c. These are
 * arithmetic operations, not an acceptance test. The precision, truncation
 * proof, and twiddle construction live in benchmarks/dyadic_rings.py.
 * mode_fft and the byte format are shared with integer_modes.h. */

/* v[j] encloses no interval. It is an integer below the exact nonnegative
 * weight 2^bits * binom(k,j) * r^(k-j) / sigma^j. Multiply the preceding
 * truncated weight polynomial by (radial+2X)/(2 sigma), rounding down.
 * All contributions are accumulated BEFORE normalizing by a_0. */
static void ring_fold(Gaussian *buckets, mpz_t *v, const unsigned char *coeff, int n, int m,
                      int degree, int radial, int stride, int high, DiskWork *w) {
    Gaussian *z = &w->value;
    size_t step = 2 * (size_t)stride;
    unsigned int shift = 0;
    for (int u = m / 4; u > 1; u /= 2) ++shift;
    mpz_setbit(v[0], w->bits);
    /* Keep the weights in consecutive memory. Buckets are frequency
     * major so all contributions from the current input are adjacent. */
    int width = degree + 1;
    for (int k = 0; k <= n; ++k) {
        int top = k < degree ? k : degree;
        if (k) {
            for (int j = top; j > 0; --j) {
                mpz_mul_ui(v[j], v[j], radial);
                mpz_addmul_ui(v[j], v[j - 1], 2);
                mpz_fdiv_q_2exp(v[j], v[j], shift);
            }
            mpz_mul_ui(v[0], v[0], radial);
            mpz_fdiv_q_2exp(v[0], v[0], shift);
        }
        read_pair(z, coeff + step * k, stride);
        if (!mpz_sgn(z->x) && !mpz_sgn(z->y)) continue;
        Gaussian *b = buckets + (size_t)(k & (m - 1)) * width;
        if (k == n && high) {
            /* The high endpoint has a dyadic multiplier. Only here
             * may a product have to be floored before the accumulation. */
            for (int j = 0; j <= top; ++j) {
                if (!mpz_sgn(v[j])) continue;
                mpz_mul(w->x, v[j], z->x);
                mpz_mul(w->y, v[j], z->y);
                mpz_fdiv_q_2exp(w->x, w->x, high);
                mpz_fdiv_q_2exp(w->y, w->y, high);
                mpz_add(b[j].x, b[j].x, w->x);
                mpz_add(b[j].y, b[j].y, w->y);
            }
        } else {
            int imag = mpz_sgn(z->y);
            for (int j = 0; j <= top; ++j) {
                if (!mpz_sgn(v[j])) continue;
                mpz_addmul(b[j].x, v[j], z->x);
                if (imag) mpz_addmul(b[j].y, v[j], z->y);
            }
        }
    }
}

/* Inputs are signed integers. Return m jets with (degree+1) pairs
 * per angle, each component on the 2^-outbits grid. The caller adds
 * the exactly representable constant parameter after the transform. */
int polyroots_integer_ring(const int *args, const unsigned char *input, const unsigned char *directions,
                      unsigned char *output) {
    if (!args || !input || !directions || !output) return -4;
    int n = args[0], m = args[1], radial = args[2], degree = args[3];
    int bits = args[4], outbits = args[5], stride = args[6], high = args[7];
    if (n < 1 || n >= (1 << 26) || m < 16 || m > (1 << 20) || (m & (m - 1)) || args[8] != m / 8 ||
        (radial != m / 4 - 3 && radial != m / 4 - 1) || degree < 1 || degree > n ||
        degree > 65536 || bits < 1 || bits > 65536 || outbits < 1 || outbits > bits || stride < 2 ||
        stride > 16384 || high < 0 || high > 65536 || degree + 1 > (1 << 24) / m)
        return -4;
    size_t count = (size_t)m * (degree + 1), total = count + 2 * m;
    size_t step = (size_t)2 * stride;
    if ((size_t)(n + 1) > SIZE_MAX / step || count > SIZE_MAX / step ||
        total > SIZE_MAX / sizeof(Gaussian))
        return -4;
    Gaussian *all = malloc(total * sizeof(*all));
    mpz_t *weights = malloc((size_t)(degree + 1) * sizeof(*weights));
    if (!all || !weights) {
        free(all);
        free(weights);
        return -1;
    }
    for (size_t i = 0; i < total; ++i) init_pair(all + i);
    for (int j = 0; j <= degree; ++j) mpz_init(weights[j]);
    Gaussian *table = all + count, *values = table + m;
    DiskWork w;
    w.bits = bits;
    mpz_inits(w.x, w.y, w.den, NULL);
    init_pair(&w.diff);
    init_pair(&w.value);
    init_pair(&w.sum);
    int rc = -4;
    read_pair(&w.sum, input, stride);
    norm2(w.den, &w.sum);
    if (!mpz_sgn(w.den)) goto done;
    for (int i = 0; i < m; ++i) read_pair(table + i, directions + step * i, stride);
    ring_fold(all, weights, input, n, m, degree, radial, stride, high, &w);
    for (int j = 0; j <= degree; ++j) {
        for (int i = 0; i < m; ++i) {
            Gaussian *a = all + (size_t)i * (degree + 1) + j, *b = values + i;
            if (!mpz_sgn(a->x) && !mpz_sgn(a->y)) {
                reset_pair(b);
                continue;
            }
            mpz_mul(w.x, a->x, w.sum.x);
            mpz_addmul(w.x, a->y, w.sum.y);
            mpz_mul(w.y, a->y, w.sum.x);
            mpz_submul(w.y, a->x, w.sum.y);
            mpz_fdiv_q(b->x, w.x, w.den);
            mpz_fdiv_q(b->y, w.y, w.den);
        }
        mode_fft(values, table, m, &w);
        for (int i = 0; i < m; ++i) {
            Gaussian *a = values + mode_address((unsigned)i, m);
            mpz_fdiv_q_2exp(a->x, a->x, bits - outbits);
            mpz_fdiv_q_2exp(a->y, a->y, bits - outbits);
            size_t idx = (size_t)i * (degree + 1) + j;
            if (!write_pair(output + step * idx, a, stride)) goto done;
        }
    }
    rc = 0;
done:
    clear_pair(&w.sum);
    clear_pair(&w.value);
    clear_pair(&w.diff);
    mpz_clears(w.den, w.y, w.x, NULL);
    for (int j = 0; j <= degree; ++j) mpz_clear(weights[j]);
    for (size_t i = 0; i < total; ++i) clear_pair(all + i);
    free(weights);
    free(all);
    return rc;
}

#endif
