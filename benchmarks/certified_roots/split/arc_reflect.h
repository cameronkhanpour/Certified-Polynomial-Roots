/* Direct experiment on one forward orientation. The second grid is
 * the reversed row on a half-length ordinary side ring. No query on
 * this interface can enter a product certificate. */
#ifndef CERTIFIED_ROOTS_ARC_REFLECT_H
#define CERTIFIED_ROOTS_ARC_REFLECT_H

typedef struct {
    D taps[55], a, ipi, normalizer;
    int width, den;
} ReflectFilter;

static ReflectFilter reflected_filter(const Tables *tab, int den) {
    ReflectFilter f;
    f.den = den;
    f.width = den == 24 ? 41 : den == 28 ? 45 : den == 32 ? 48 : 54;
    f.a = tab->inv[den];
    f.ipi = inverse(by(focus_pi, den));
    /* One Newton correction for 1/sqrt(pi * den). */
    double s = sqrt(f.ipi.h);
    f.normalizer = plus(line(s), by(plus(f.ipi, neg(times(line(s), line(s)))), .5 / s));
    for (int j = 0; j <= f.width; ++j)
        f.taps[j] = exponential((C){by(f.a, -(double)j * j), line(0.)}, 10, tab).x;
    return f;
}

static inline C rf_minus(C a, C b) {
    return (C){plus(a.x, neg(b.x)), plus(a.y, neg(b.y))};
}

static inline C rf_at(Samples s, int j) {
    return (C){{s.rh[j], s.rl[j]}, {s.ih[j], s.il[j]}};
}

/* Evaluate both quantities before any reflection. The derivative is
 * taken with respect to m log Y on the current ring, m may be halved.
 * Retain the phase index exactly in the reduction of the argument. */
static void rf_chart(const Tables *tab, const ReflectFilter *f, Samples s, int m, int c, int j, D t,
                     D r, int tilt, C *value, C *derivative) {
    C x = {t, times(plus(r, line(-tilt)), inverse(by(focus_pi, 2.)))};
    C u = exponential(scale(x, by(f->a, 2.)), 6, tab);
    int L = f->width;
    C g = scale(rf_at(s, (j + L) & (m - 1)), f->taps[L]), d = with((Z){0., 0.});
    for (int k = L - 1; k >= -L; --k) {
        C w = scale(rf_at(s, (j + k) & (m - 1)), f->taps[abs(k)]);
        d = add(mul(d, u), g);
        g = add(mul(g, u), w);
    }
    double mc = (double)c / m;
    D turn = plus(line((double)(((int64_t)c * j) & (m - 1)) / m), by(t, mc));
    C phase = {by(r, -mc), times(turn, by(focus_pi, 2.))};
    C normalize = rf_minus(phase, scale(mul(x, add(x, with((Z){2. * L, 0.}))), f->a));
    C a = scale(exponential(normalize, 11, tab), f->normalizer);
    C slope = {line(0.), neg(f->ipi)};
    C shift = rf_minus(with((Z){mc, 0.}), mul(add(x, with((Z){L, 0.})), slope));
    *value = mul(a, g);
    *derivative = mul(a, add(mul(shift, g), mul(mul(slope, u), d)));
}

/* Input queries are triples (integer angle index, angular offset,
 * nonnegative inward log radius times m). Each output holds four
 * complex two-limb numbers, first the corrected value and derivative,
 * then the two uncorrected quantities. */
API int certified_roots_arc_reflect(const Z *p, int n, int m, const double *queries, int count, C *out) {
    if (!p || !queries || !out || m < 2048 || m > (1 << 21) || (m & (m - 1)) || n <= m / 4 ||
        n > m / 2 || count < 1 || count > (1 << 22) || !supported())
        return -100;
    int den = 1000 * n >= 435 * m ? 24 : 1000 * n >= 382 * m ? 28 : 1000 * n >= 330 * m ? 32 : 40;
    int c = n / 2;
    int threshold = den == 24 ? 120 : den == 28 ? 172 : 225;
    int side = 0;
    for (int i = 0; i <= n; ++i)
        if (!(fabs(p[i].x) <= 0x1p20 && fabs(p[i].y) <= 0x1p20))
            return -101;
    for (int i = 0; i < count; ++i) {
        const double *a = queries + 3 * i;
        if (!(0 <= a[0] && a[0] < m && a[0] == (int)a[0] && fabs(a[1]) <= .5 && 0. <= a[2] &&
              a[2] <= 224.))
            return -101;
        side |= a[2] >= threshold;
    }
    Tables tab;
    for (int j = 1; j <= SIDE; ++j)
        tab.inv[j] = inverse(line(j));
    uint64_t stats[10] = {0};
    Workspace q = {.coeff = p, .n = n, .workers = 1, .tab = &tab, .stats = stats};
    void *raw = NULL;
    int rc = reserve_grid(&q, m, &raw);
    D coefficient = by(times(focus_pi, focus_pi), den);
    for (int rev = 0; rev <= side && !rc; ++rev) {
        int size = rev ? m / 2 : m;
        int d = rev ? 32 : den;
        int width = rev ? size / 2 + 1 : n - c + 1;
        D factor = by(focus_pi, 1. / size);
        D delta = by(times(factor, factor), d);
        D ratio = exponential((C){by(delta, 2.), line(0.)}, 0, &tab).x;
        short_table(q.w, size, &tab);
        fast_weights(q.weights, 0, width, delta, ratio, rev ? -168. / size : 0., &tab);
        double weight = 1.;
        for (int i = 0; i < size; i += LANES)
            weight += rev ? fill_side(q.grid, p, q.weights, n, size / 2, i, 1, 0)
                          : fill_frequency(q.grid, p, q.weights, n, size, i);
        Samples s = retained_samples(q.data, size);
        rc = ac_transform(&q, size, s, rev ? 0 : c, weight * 1.000001);
        if (rc)
            break;
        ReflectFilter filter = reflected_filter(&tab, d);
        for (int i = 0; i < count; ++i) {
            const double *a = queries + 3 * i;
            int j = (int)a[0];
            D r = line(a[2]), t = line(a[1]);
            C *z = out + 4 * i;
            if (!rev) {
                rf_chart(&tab, &filter, s, m, c, j, t, r, 0, &z[0], &z[1]);
                z[2] = z[0];
                z[3] = z[1];
            } else if (a[2] >= threshold) {
                int l = -(j / 2) - ((j & 1) && t.h > 0);
                D off = by(plus(line(j + 2 * l), t), -.5);
                D radius = plus(coefficient, by(r, -.5));
                C value, derivative;
                rf_chart(&tab, &filter, s, size, 0, l, off, radius, 168, &value, &derivative);
                double ratio_n = (double)(n - m) / m;
                D turn = plus(line((double)(((int64_t)n * j) & (m - 1)) / m), by(t, ratio_n));
                D amp = plus(by(r, -ratio_n), by(coefficient, (double)(2 * (n - c) - m) / m));
                C gamma = exponential((C){amp, times(turn, by(focus_pi, 2.))}, 11, &tab);
                z[0] = rf_minus(z[0], mul(gamma, value));
                z[1] = rf_minus(z[1], mul(gamma, rf_minus(scale(value, line(ratio_n)),
                                                          scale(derivative, line(.5)))));
            }
        }
    }
    free(raw);
    free(q.w);
    free(q.data);
    free(q.weights);
    free(q.anchors);
    return rc;
}
#endif
