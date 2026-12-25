#ifndef POLYROOTS_INTEGER_AUDIT_H
#define POLYROOTS_INTEGER_AUDIT_H

/* Private to integer_disks.c. Exact counterparts of the fixed-grid
 * recurrences in dyadic_moments.py and dyadic_logarithm.py. Panel ownership,
 * precision, all distance tests and the final comparison stay in Python.
 * No unproved float-to-integer conversion enters these kernels.
 *
 * Inputs and outputs use the common little-endian signed component
 * format. A nonzero return other than the explicit sample size guard
 * means no result. The caller can always run the portable recurrence.
 */

static void audit_add(Gaussian *a, const Gaussian *b) {
    mpz_add(a->x, a->x, b->x);
    mpz_add(a->y, a->y, b->y);
}

static void audit_half(Gaussian *a, const Gaussian *b, DiskWork *w) {
    mpz_fdiv_q_2exp(w->x, b->x, 1);
    mpz_fdiv_q_2exp(w->y, b->y, 1);
    mpz_add(a->x, a->x, w->x);
    mpz_add(a->y, a->y, w->y);
}

/* Adjacent rows of (h+X/2)^j or binom(j+r-1,r)*w^(j+r).
 * The across translation uses the new entry on its left. The upward
 * translation needs the old left neighbor. Hence opposite loop orders. */
static void audit_translate(Gaussian *out, const Gaussian *src, Gaussian *row, const Gaussian *v,
                            int k, int across, DiskWork *w) {
    Gaussian *term = &w->value;
    mpz_setbit(row[0].x, w->bits);
    for (int j = 1; j <= k; ++j) {
        int last = across ? k : j;
        for (int i = 0; i <= last; ++i) {
            int r = across ? i : j - i;
            Gaussian *c = row + r;
            if (across && r) audit_add(c, c - 1);
            times(c, c, v, w);
            if (!across && r) audit_half(c, c - 1, w);
            times(term, c, src + r, w);
            audit_add(out + j, term);
        }
    }
}

static void audit_down(Gaussian *out, const Gaussian *src, const Gaussian *h, int k, DiskWork *w) {
    set_pair(out, src + k);
    for (int j = 1; j <= k; ++j) {
        for (int r = j; r > 0; --r) {
            times(out + r, out + r, h, w);
            audit_half(out + r, out + r - 1, w);
        }
        times(out, out, h, w);
        audit_add(out, src + k - j);
    }
}

/* op 0 input is count displacements. For ops 1,2,3 the input is a
 * translation parameter followed by k+1 coefficients. Return k+1
 * entries. Moment 0 is maintained separately by the caller. */
int polyroots_integer_series(const int *args, const unsigned char *input, unsigned char *output) {
    if (!args || !input || !output) return -4;
    int op = args[0], k = args[1], p = args[2], stride = args[3], count = args[4];
    if (op < 0 || op > 3 || k < 1 || k > 65536 || p < 1 || p > 65536 || stride < 2 ||
        stride > 16384 || count < 1 || count > (1 << 26) || (op && count != k + 2))
        return -4;
    size_t step = 2 * (size_t)stride;
    if ((size_t)count > SIZE_MAX / step || (size_t)(k + 1) > SIZE_MAX / step) return -4;
    int num = (op == 0 ? 1 : op == 3 ? 2 : 3) * (k + 1);
    Gaussian *out = malloc(num * sizeof(*out));
    if (!out) return -1;
    for (int i = 0; i < num; ++i) init_pair(out + i);
    DiskWork w;
    w.bits = p;
    mpz_inits(w.x, w.y, NULL);
    init_pair(&w.value);
    init_pair(&w.diff);
    if (!op) {
        for (int i = 0; i < count; ++i) {
            read_pair(&w.diff, input + i * step, stride);
            set_pair(&w.value, &w.diff);
            audit_add(out + 1, &w.value);
            for (int j = 2; j <= k; ++j) {
                times(&w.value, &w.value, &w.diff, &w);
                audit_add(out + j, &w.value);
            }
        }
    } else {
        Gaussian *src = out + k + 1;
        read_pair(&w.diff, input, stride);
        for (int i = 0; i <= k; ++i) read_pair(src + i, input + (i + 1) * step, stride);
        if (op == 3)
            audit_down(out, src, &w.diff, k, &w);
        else
            audit_translate(out, src, src + k + 1, &w.diff, k, op == 2, &w);
    }
    int rc = 0;
    for (int j = 0; j <= k; ++j) {
        if (!write_pair(output + j * step, out + j, stride)) {
            rc = -4;
            break;
        }
    }
    clear_pair(&w.diff);
    clear_pair(&w.value);
    mpz_clears(w.x, w.y, NULL);
    for (int i = 0; i < num; ++i) clear_pair(out + i);
    free(out);
    return rc;
}

/* Shift out arbitrarily tiny nonzero values towards -infinity.
 * Saturating at the component length also handles 32-bit mp_bitcnt_t. */
static void audit_scale(Gaussian *a, int64_t e) {
    if (e < 0) {
        mp_bitcnt_t k = e < -1000000 ? 1000000 : (mp_bitcnt_t)(-e);
        mpz_fdiv_q_2exp(a->x, a->x, k);
        mpz_fdiv_q_2exp(a->y, a->y, k);
    } else {
        mpz_mul_2exp(a->x, a->x, (mp_bitcnt_t)e);
        mpz_mul_2exp(a->y, a->y, (mp_bitcnt_t)e);
    }
}

/* Compute the exact product before the one sign-sensitive floor.
 * a and b may coincide. The represented value is a * 2^(e-p). */
static int64_t audit_product(Gaussian *a, const Gaussian *b, int64_t e, DiskWork *w) {
    mpz_mul(w->x, a->x, b->x);
    mpz_submul(w->x, a->y, b->y);
    mpz_mul(w->y, a->x, b->y);
    mpz_addmul(w->y, a->y, b->x);
    mpz_swap(a->x, w->x);
    mpz_swap(a->y, w->y);
    if (!mpz_sgn(a->x) && !mpz_sgn(a->y)) return 0;
    int bits = (int)mpz_sizeinbase(mpz_cmpabs(a->x, a->y) > 0 ? a->x : a->y, 2);
    audit_scale(a, w->bits - bits);
    return e + bits - 2 * w->bits;
}

/* Exponential of a logarithmic variation. At each step
 * floor(floor(x/2^p)/j) = floor(x/(j*2^p)), since j is positive. */
static int64_t audit_exponential(Gaussian *v, Gaussian *arg, int t, int degree, DiskWork *w) {
    reset_pair(v);
    mpz_setbit(v->x, w->bits);
    if (!mpz_sgn(arg->x) && !mpz_sgn(arg->y)) return 0;
    audit_scale(arg, -t - 2);
    for (int j = degree; j > 0; --j) {
        times(v, v, arg, w);
        mpz_fdiv_q_ui(v->x, v->x, j);
        mpz_fdiv_q_ui(v->y, v->y, j);
        mpz_add(v->x, v->x, w->unit);
    }
    int64_t e = 0;
    for (int j = 0; j < t + 2; ++j) e = audit_product(v, v, 2 * e, w);
    return e;
}

/* Input in order: scaled product mantissa, center, optional logarithm
 * (k+1 entries or none if k=0), length targets, count direct roots.
 * All spatial inputs carry the same 2^-p scale. Exponents are bounded
 * externally by the number of factors times their maximum bit length.
 * The initial data are internal fixed-grid operands from the Python
 * model, which has already bounded the norm of the expansion. */
int polyroots_integer_samples(const int *args, int64_t exponent, const unsigned char *input,
                         unsigned char *output) {
    if (!args || !input || !output) return -4;
    int k = args[0], p = args[1], stride = args[2], length = args[3], count = args[4];
    int offset = args[5], t = args[6], degree = args[7], limit = args[8];
    if (k < 0 || k > 65536 || p < 1 || p > 65536 || stride < 2 || stride > 16384 || length < 1 ||
        length > 65536 || count < 0 || count > (1 << 26) || offset < -3 || offset > 26 || t < 1 ||
        t > 26 || degree < 1 || degree > p || limit < 1 || limit > 65536 ||
        exponent < -(INT64_C(1) << 48) || exponent > (INT64_C(1) << 48))
        return -4;
    int n = 2 + (k ? k + 1 : 0) + length + count;
    size_t step = 2 * (size_t)stride;
    if ((size_t)n > SIZE_MAX / step || (size_t)n > SIZE_MAX / sizeof(Gaussian)) return -4;
    Gaussian *all = malloc(n * sizeof(*all));
    if (!all) return -1;
    for (int j = 0; j < n; ++j) {
        init_pair(all + j);
        read_pair(all + j, input + j * step, stride);
    }
    Gaussian *h = all + 2, *sites = h + (k ? k + 1 : 0), *z = sites + length;
    DiskWork w;
    w.bits = p;
    mpz_inits(w.x, w.y, w.unit, NULL);
    mpz_setbit(w.unit, p);
    init_pair(&w.value);
    init_pair(&w.step);
    init_pair(&w.sum);
    init_pair(&w.diff);
    int rc = 0;
    for (int i = 0; i < length; ++i) {
        int64_t e = exponent;
        set_pair(&w.value, all);
        if (k) {
            subtract(&w.diff, sites + i, all + 1);
            audit_scale(&w.diff, offset);
            if (mpz_cmpabs(w.diff.x, w.unit) > 0 || mpz_cmpabs(w.diff.y, w.unit) > 0) {
                rc = -4;
                break;
            }
            set_pair(&w.sum, h + k);
            for (int j = k - 1; j >= 0; --j) {
                times(&w.sum, &w.sum, &w.diff, &w);
                audit_add(&w.sum, h + j);
            }
            if (mpz_sizeinbase(w.sum.x, 2) > (size_t)(p + t + 1) ||
                mpz_sizeinbase(w.sum.y, 2) > (size_t)(p + t + 1)) {
                rc = -4;
                break;
            }
            int64_t delta = audit_exponential(&w.step, &w.sum, t, degree, &w);
            e = audit_product(&w.value, &w.step, e, &w) + delta;
        }
        for (int j = 0; j < count; ++j) {
            subtract(&w.diff, sites + i, z + j);
            e = audit_product(&w.value, &w.diff, e, &w);
        }
        if (e > limit) {
            rc = -2;
            break;
        }
        audit_scale(&w.value, e);
        if (!write_pair(output + i * step, &w.value, stride)) {
            rc = -4;
            break;
        }
    }
    clear_pair(&w.diff);
    clear_pair(&w.sum);
    clear_pair(&w.step);
    clear_pair(&w.value);
    mpz_clears(w.x, w.y, w.unit, NULL);
    for (int j = 0; j < n; ++j) clear_pair(all + j);
    free(all);
    return rc;
}

#endif
