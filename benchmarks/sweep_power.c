/* Include power.c once in the Select build. Reuse its branch transport
 * for an approximate square after removing a separated linear factor.
 * This projection is a proposal. The full polynomial is used for the
 * split, and a separate product certificate is mandatory. */
#include "power.c"

int polyroots_near_projection(int n, const cpx *b, cpx *q, int real) {
    if (!b || !q || n < 64 || n > (1 << 20) || n % 2) return 0;
    int m = 8, d = n / 2;
    while (m < 2 * n) m *= 2;
    double norm = 0.;
    for (int i = 0; i <= n; ++i) norm += mag2(b[i]);
    if (!(norm > 0. && isfinite(norm)) || (real && b[n].re <= 0.)) return 0;
    if (!possible(b, 1, 2, norm) || !possible(b + n, -1, 2, norm)) return 0;
    cpx *w = polyroots_twiddles(m);
    cpx *v = calloc((size_t)3 * m, sizeof(*v));
    int ok = 0;
    if (!w || !v) goto done;
    cpx *dv = v + m, *ddv = dv + m;
    cpx half = {cos(pi / m), sin(pi / m)};
    for (int k = 0; k <= n; ++k) {
        double omega = (2. * pi / m) * (k - d);
        v[k] = mul(b[k], twist(w, half, k));
        dv[k] = (cpx){-omega * v[k].im, omega * v[k].re};
        ddv[k] = times(v[k], -omega * omega);
    }
    polyroots_fft(m, v, w);
    polyroots_fft(m, dv, w);
    polyroots_fft(m, ddv, w);
    if (!transport(v, dv, ddv, m, d, 2, norm)) goto done;
    for (int k = 0; k < m; ++k) v[k] = bar(v[k]);
    polyroots_fft(m, v, w);
    /* The negative and high Fourier modes measure the failure to
     * be a polynomial of half the degree. No acceptance uses this. */
    double in = 0., out = 0.;
    for (int k = 0; k <= d; ++k) in += mag2(v[k]);
    for (int k = d + 1; k < m; ++k) out += mag2(v[k]);
    if (!(in > 0. && out < 1.e-13 * in)) goto done;
    for (int k = 0; k <= d; ++k) {
        q[k] = times(bar(mul(v[k], twist(w, half, k))), 1. / m);
        if (real) q[k].im = 0.;
    }
    ok = 1;
done:
    free(v);
    free(w);
    return ok;
}
