/* Verify H*q against the normalized source. The columns of H are
 * externally checked two-limb enclosures of its exact coefficients.
 * Strict round-to-nearest using the same kernels as Focus. */
#ifndef CERTIFIED_ROOTS_EDGE_RESIDUAL_H
#define CERTIFIED_ROOTS_EDGE_RESIDUAL_H

enum { EDGE_STRIP = 256, EDGE_DEGREE = 64 };

/* Consecutive outputs are independent lanes. Padding is local to this
 * strip, including the partial strip at the last coefficient. */
static void edge_strip(const Z *p, const Z *q, const C *h, int n, int d, int start,
                       double allowance, double *err) {
    double qr[EDGE_STRIP + EDGE_DEGREE], qi[EDGE_STRIP + EDGE_DEGREE];
    double px[EDGE_STRIP], py[EDGE_STRIP];
    for (int j = 0; j < EDGE_STRIP + d; j++) {
        int k = start - d + j;
        Z t = (0 <= k && k <= n - d) ? q[k] : (Z){0., 0.};
        qr[j] = t.x;
        qi[j] = t.y;
    }
    for (int j = 0; j < EDGE_STRIP; j++) {
        Z t = start + j <= n ? p[start + j] : (Z){0., 0.};
        px[j] = -t.x;
        py[j] = -t.y;
    }
    for (int j = 0; j < EDGE_STRIP && start + j <= n; j += LANES) {
        B acc = {{loadv(px + j), SPLAT(0.)}, {loadv(py + j), SPLAT(0.)}};
        for (int k = 0; k <= d; k++) {
            B b = {pack(h[k].x), pack(h[k].y)};
            W a = {loadv(qr + j + d - k), loadv(qi + j + d - k)};
            acc = hh(b, a, acc);
        }
        D x[LANES], y[LANES];
        part(x, acc.x);
        part(y, acc.y);
        for (int t = 0; t < LANES && start + j + t <= n; t++) {
            double mass = fabs(x[t].h) + fabs(x[t].l) + fabs(y[t].h) + fabs(y[t].l);
            double charge = allowance;
#ifdef CERTIFIED_ROOTS_EDGE_ORDER
            /* For a small or large root the first or last coefficient
             * may be much smaller than the interior scale. Use only
             * the q entries participating in this output. */
            int i = start + j + t;
            if (i < d || i > n - d) {
                double A = 1., Dq = 0.;
                for (int k = 0; k <= d; ++k) {
                    A = fmax(A, fmax(fabs(h[k].x.h), fabs(h[k].y.h)));
                    Dq = fmax(Dq, fmax(fabs(qr[j+t+d-k]), fabs(qi[j+t+d-k])));
                }
                charge = 0x1p-79*(0x1p-200+fmax(fabs(px[j+t]),fabs(py[j+t]))+A*Dq);
            }
#endif
            err[start + j + t] = (mass + charge) * (1. + 0x1p-40);
        }
    }
}

static inline double edge_size(Z z) { return fmax(fabs(z.x), fabs(z.y)); }

/* p has degree n and largest component in [1/2,1]. q has degree n-d
 * and exactly the leading coefficient of p. For H=max(1,max high)
 * every exact factor coefficient must be within 2^-96 H of its stored
 * two-limb value in each component. Return two relative upper bounds. */
#ifdef CERTIFIED_ROOTS_EDGE_ORDER
#define EDGE_NAME certified_roots_edge_order
#else
#define EDGE_NAME certified_roots_edge_residual
#endif
API int EDGE_NAME(const Z *p, const Z *q, const C *h, int n, int d, int workers,
                            double *result) {
    if (!p || !q || !h || !result || n > 1 << 20 || d < 1 || d > EDGE_DEGREE || n <= d ||
        workers < 1 || workers > 64 || !supported())
        return -1;
    if (q[n - d].x != p[n].x || q[n - d].y != p[n].y ||
        !(edge_size(p[0]) >= 0x1p-200 && edge_size(p[n]) >= 0x1p-200))
        return -1;
    double H = 1., Q = 0.;
    for (int j = 0; j <= d; j++) {
        if (!isfinite(h[j].x.h) || !isfinite(h[j].y.h))
            return -1;
        H = fmax(H, edge_size(mainpart(h[j])));
    }
    if (H > 0x1p200)
        return -1;
    for (int j = 0; j <= d; j++) {
        if (!(fabs(h[j].x.l) <= 0x1p-51 * H && fabs(h[j].y.l) <= 0x1p-51 * H))
            return -1;
    }
    for (int i = 0; i <= n - d; i++) {
        if (!isfinite(q[i].x) || !isfinite(q[i].y))
            return -1;
        Q = fmax(Q, edge_size(q[i]));
    }
    if (Q > 0x1p200)
        return -1;
    double *storage = malloc(2 * (n + 1) * sizeof(double));
    if (!storage)
        return -2;
    double *err = storage + n + 1;
    double peak = 0., sum = 0.;
    for (int i = 0; i <= n; ++i) {
        if (!isfinite(p[i].x) || !isfinite(p[i].y)) {
            free(storage);
            return -1;
        }
        double a = edge_size(p[i]);
        sum += a * a;
        peak = fmax(peak, a);
        storage[i] = peak;
    }
    if (!(peak >= .5 && peak <= 1.)) {
        free(storage);
        return -1;
    }
#ifdef CERTIFIED_ROOTS_EDGE_ORDER
    double allowance = 0x1p-79 * (1. + H * Q);
#else
    double allowance = 0x1p-76 * (1. + H * Q);
#endif
    int bad = 0;
#ifdef _OPENMP
#pragma omp parallel num_threads(workers) reduction(| : bad)
#endif
    {
        int ok = supported();
        if (!ok)
            bad = 1;
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
        for (int j = 0; j <= n; j += EDGE_STRIP) {
            if (ok)
                edge_strip(p, q, h, n, d, j, allowance, err);
        }
    }
    if (bad) {
        free(storage);
        return -1;
    }
    double suffix = 0., envelope = 0., norm2 = 0.;
    for (int i = n; i >= 0; --i) {
        if (!isfinite(err[i])) {
            free(storage);
            return -1;
        }
        norm2 += err[i] * err[i];
        suffix = fmax(suffix, edge_size(p[i]));
        double lower = fmin(storage[i], suffix);
        envelope = fmax(envelope, err[i] / lower);
    }
#ifdef CERTIFIED_ROOTS_EDGE_ORDER
    result[2] = fmax(prefix_bounds(p,err,n,0), prefix_bounds(p,err,n,1));
#endif
    free(storage);
    result[0] = (1. + 0x1p-28) * sqrt(norm2 / sum);
    result[1] = (1. + 0x1p-28) * envelope;
    return isfinite(result[0]) && isfinite(result[1]) ? 0 : -1;
}
#undef EDGE_NAME
#endif
