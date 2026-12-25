#ifndef POLYROOTS_FORWARD_FIXED_H
#define POLYROOTS_FORWARD_FIXED_H

#include <gmp.h>
#include "forward_word.h"

/* Rare, difficult single centers. Expand the original polynomial in
 * the selected orientation on an exact grid. Keep a few derivatives
 * so that a large global bound on the curvature cannot hide a small
 * but well-resolved linear term. This never changes an output point. */
static int forward_fixed(int n, const cpx *a, cpx w, double target) {
    enum { P = 320, Z = 180, J = 8 };
    if (n < 8 || n > (1 << 20) || !(target >= 0x1p-44 && target <= 0x1p-26) ||
        !(magnitude(w) >= 0x1p-98 && magnitude(w) <= 1. + 0x1p-46))
        return 0;
    double high = 0.;
    for (int i = 0; i <= n; ++i) high = fmax(high, magnitude(a[i]));
    if (!(high >= 0x1p-98 && high <= 0x1p96)) return 0;
    int scale, et, ew;
    frexp(high, &scale);
    frexp(target, &et);
    frexp(magnitude(w), &ew);
    int bits = 0;
    for (int i = n; i; i /= 2) ++bits;

#ifdef POLYROOTS_FORWARD_WORD
    if (forward_word(n, a, w, scale, 4 - et - ew, bits)) return 1;
#endif
    mpz_t x[J + 1], y[J + 1], u, v, left, right, bound, error;
    mpz_inits(u, v, left, right, bound, error, NULL);
    for (int j = 0; j <= J; ++j) mpz_inits(x[j], y[j], NULL);
    mpz_set_d(u, ldexp(w.re, Z));
    mpz_set_d(v, ldexp(w.im, Z));
    int ok = 0;
    /* Also enforce the radius needed in the arithmetic estimates. */
    mpz_mul(left, u, u);
    mpz_addmul(left, v, v);
    mpz_setbit(right, 2 * Z);
    mpz_setbit(right, 2 * Z - 45);
    if (mpz_cmp(left, right) > 0) goto cleanup;
    for (int i = n; i >= 0; --i) {
        for (int j = J; j >= 0; --j) {
            mpz_mul(left, x[j], u);
            mpz_submul(left, y[j], v);
            mpz_mul(right, x[j], v);
            mpz_addmul(right, y[j], u);
            mpz_fdiv_q_2exp(x[j], left, Z);
            mpz_fdiv_q_2exp(y[j], right, Z);
            if (j) {
                mpz_add(x[j], x[j], x[j - 1]);
                mpz_add(y[j], y[j], y[j - 1]);
            }
        }
        mpz_set_d(left, ldexp(a[i].re, P - scale));
        mpz_set_d(right, ldexp(a[i].im, P - scale));
        mpz_add(x[0], x[0], left);
        mpz_add(y[0], y[0], right);
    }
    for (int j = 0; j <= J; ++j) {
        mpz_abs(x[j], x[j]);
        mpz_abs(y[j], y[j]);
        if (j == 1) {
            if (mpz_cmp(y[j], x[j]) > 0) mpz_set(x[j], y[j]);
        } else
            mpz_add(x[j], x[j], y[j]);
        mpz_set_ui(error, 0);
        mpz_setbit(error, (bits + 1) * (j + 1) + 5);
        if (j == 1)
            mpz_sub(x[j], x[j], error);
        else
            mpz_add(x[j], x[j], error);
    }
    for (int k = 0; k <= 16; k += 2) {
        int h = 4 - et - ew + k;
        mpz_fdiv_q_2exp(left, x[1], h);
        if (mpz_cmp(left, x[0]) <= 0) break;
        int tail = P + 2 + bits + (J + 1) * (bits - h);
        mpz_set_ui(bound, 0);
        mpz_setbit(bound, tail > 0 ? tail : 0);
        mpz_add(bound, bound, x[0]);
        for (int j = 2; j <= J; ++j) {
            mpz_cdiv_q_2exp(right, x[j], j * h);
            mpz_add(bound, bound, right);
        }
        if (mpz_cmp(left, bound) > 0) {
            ok = 1;
            break;
        }
    }
cleanup:
    for (int j = 0; j <= J; ++j) mpz_clears(x[j], y[j], NULL);
    mpz_clears(u, v, left, right, bound, error, NULL);
    return ok;
}

#endif
