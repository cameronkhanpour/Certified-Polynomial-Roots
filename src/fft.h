#ifndef POLYROOTS_FFT_H
#define POLYROOTS_FFT_H

#include "amvw_baseline.h"
#include <math.h>
#include <stdlib.h>

/* Positive sign, no normalization. n must be a power of two, n >= 8.
 * Evaluate one octant, so even very long transforms have no linear
 * twiddle drift. The same table supplies the local expansion centers. */
static cpx *polyroots_twiddles(int n) {
    cpx *w = malloc((size_t)n * sizeof(*w));
    if (!w) return NULL;
    const long double turn = 6.28318530717958647692528676655900577L;
    for (int j = 0; j <= n / 8; j++) {
        long double a = turn * j / n;
        double x = (double)cosl(a), y = (double)sinl(a);
        w[j]             = (cpx){ x, y};
        w[n / 4 - j]     = (cpx){ y, x};
        w[n / 4 + j]     = (cpx){-y, x};
        w[n / 2 - j]     = (cpx){-x, y};
        w[n / 2 + j]     = (cpx){-x,-y};
        w[3 * n / 4 - j] = (cpx){-y,-x};
        w[3 * n / 4 + j] = (cpx){ y,-x};
        if (j) w[n - j]  = (cpx){ x,-y};
    }
    return w;
}

static void polyroots_fft(int n, cpx *x, const cpx *w) {
    for (int i = 1, j = 0; i < n; i++) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            cpx t = x[i]; x[i] = x[j]; x[j] = t;
        }
    }
    for (int len = 2; len <= n; len *= 2) {
        int h = len / 2, stride = n / len;
        for (int i = 0; i < n; i += len) {
            for (int j = 0; j < h; j++) {
                cpx u = x[i + j], v = x[i + j + h], a = w[j * stride];
                double vr = v.re * a.re - v.im * a.im;
                double vi = v.re * a.im + v.im * a.re;
                x[i + j]     = (cpx){u.re + vr, u.im + vi};
                x[i + j + h] = (cpx){u.re - vr, u.im - vi};
            }
        }
    }
}

#endif
