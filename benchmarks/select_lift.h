#ifndef POLYROOTS_SELECT_LIFT_H
#define POLYROOTS_SELECT_LIFT_H

/* Certify q(X^m) from one degree-d product and d regular polygons.
 * The disjoint-block bound covers the actual
 * binary64 output, including the difference from exact vertex lifts. */
#ifdef POLYROOTS_HAVE_RINGS
#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif

enum { SELECT_LIFT_MAX = 64 };

/* w is the high part of the computed s^m, with its power of two kept
 * separately. Normalize every square and product. The exponent range
 * is checked before the next square, not only at the end. */
static int sl_normalize(Coeff *t, int *e) {
    int k;
    double h = sample_peak(*t);
    if (!(h >= 0x1p-140 && h <= 0x1p140)) return 0;
    frexp(h, &k);
    *t = sample_scale(*t, ldexp(1., -k));
    *e += k;
    return abs(*e) <= 4096;
}

static int sl_power(Coeff s, int m, Coeff *out, int *e) {
    int first = 1;
    while (first <= m / 2) first *= 2;
    Coeff t = s;
    *e = 0;
    if (!sl_normalize(&t, e)) return 0;
    for (int k = first / 2; k; k /= 2) {
        t = orbit_product(t, t);
        *e *= 2;
        if (!sl_normalize(&t, e)) return 0;
        if (m & k) {
            t = orbit_product(t, s);
            if (!sl_normalize(&t, e)) return 0;
        }
    }
    *out = t;
    return 1;
}

static cpx sl_mantissa(cpx x, int *e) {
    frexp(arc_peak(x), e);
    return (cpx){ldexp(x.re, -*e), ldexp(x.im, -*e)};
}

/* Just a proposal. The final center is an exact sum of two dyadics. */
static int sl_center(int m, cpx *w, int *e, Ring *p) {
    cpx a = *w;
    double r = exp((log(hypot(a.re, a.im)) + *e * 0x1.62e42fefa39efp-1) / m);
    double theta = atan2(a.im, a.re) / m;
    cpx x = {r * cos(theta), r * sin(theta)};
    int g;
    Coeff h;
    if (!sl_power(ring_value(x), m, &h, &g) || abs(g - *e) > 16) return 0;
    cpx y = {(ldexp(a.re, *e - g) - h.re.h) - h.re.l, (ldexp(a.im, *e - g) - h.im.h) - h.im.l};
    y = ring_divide(y, (cpx){h.re.h, h.im.h});
    Coeff s = {two_sum(x.re, (x.re * y.re - x.im * y.im) / m),
               two_sum(x.im, (x.re * y.im + x.im * y.re) / m)};
    if (!(isfinite(s.re.h) && isfinite(s.im.h) && isfinite(s.re.l) && isfinite(s.im.l) &&
          sample_peak(s) >= 0x1p-64 && sample_peak(s) <= 0x1p64))
        return 0;
    if (!sl_power(s, m, &h, e)) return 0;
    *w = (cpx){h.re.h, h.im.h};
    *p = (Ring){.m = m, .d = 1, .exact = 1, .change = 0., .s = s};
    return 1;
}

/* A lower bound for |w_i-w_j|/(|w_i|+|w_j|). */
static double sl_gap(cpx x, int e, cpx y, int f) {
    if (abs(e - f) > 32) return 1. - 0x1p-28;
    int shift = e > f ? e : f;
    x.re = ldexp(x.re, e - shift);
    x.im = ldexp(x.im, e - shift);
    y.re = ldexp(y.re, f - shift);
    y.im = ldexp(y.im, f - shift);
    double r = x.re - y.re, s = x.im - y.im;
    double den = sqrt(x.re * x.re + x.im * x.im) + sqrt(y.re * y.re + y.im * y.im);
    return sqrt(r * r + s * s) / den - 0x1p-48;
}

/* Optional original-polynomial location proof in the compressed
 * variable. Use disjoint disks and transfer them to all m branches. */
static int sl_located(int m, int d, const cpx *w, const int *e, double delta) {
    if (!(delta < 0x1p-12)) return 0;
    double r = fmin(0x1p-16, m * 0x1p-37);
    for (int i = 0; i < d; ++i) {
        double margin = r / (2. + r);
        for (int j = 0; j < d; ++j) {
            if (i == j) continue;
            double gap = sl_gap(w[i], e[i], w[j], e[j]);
            if (!(gap > r)) return 0;
            margin *= (gap - r) / (1. + r);
        }
        /* Factor two covers the 1/(1-delta) and arithmetic. */
        if (!(margin > 2. * (d + 1) * delta + 0x1p-500)) return 0;
    }
    return 1;
}

static int sl_blocks(int m, int d, const Ring *p, const cpx *src, cpx *dst, double tol,
                     double delta, PolyRootsBounds *b, double *max_rel) {
    double sum = 0., worst = 0.;
    for (int i = 0; i < d; ++i) {
        Coeff *v = ring_vertices(p + i);
        if (!v) return 0;
        double rel;
        PolyRootsBounds local;
        int ok = ring_compare(p + i, v, src ? src + i * m : NULL, dst ? dst + i * m : NULL, tol,
                              &local, &rel, 0);
        if (!ok && src) ok = ring_compare(p + i, v, src + i * m, NULL, tol, &local, &rel, 1);
        free(v);
        if (!ok) return 0;
        worst = fmax(worst, rel);
        /* The relative high-part power defect is at most 2^-51. */
        sum += ARC_PAD * (local.envelope + 0x1p-51);
    }
    double v = ARC_PAD * d * sum;
    if (!(sqrt((double)m) * v <= 0x1p-12)) return 0;
    double error = ARC_PAD * (delta + (1. + delta) * (1. + 0x1p-10) * v);
    if (!(error <= tol)) return 0;
    *b = (PolyRootsBounds){error, error, -22, d};
    *max_rel = worst;
    return 1;
}

/* For a shuffled list, fold its angles into one sector and compare
 * both phase and radius, so two rings can share a radius. The greedy
 * assignment is only an ordering proposal. Every index is used once
 * and the complete output is still checked by sl_blocks. */
static int sl_reorder(int m, int d, const Ring *p, const cpx *src, double tol, double delta,
                      PolyRootsBounds *b, double *rel) {
    int n = m * d;
    unsigned char *used = calloc((size_t)n, sizeof(*used));
    cpx *z = malloc((size_t)n * sizeof(*z));
    int ok = 0;
    if (!used || !z) goto finish;
    double phase[SELECT_LIFT_MAX], inv[SELECT_LIFT_MAX];
    const double step = m / 6.283185307179586;
    for (int i = 0; i < d; ++i) {
        double x = p[i].s.re.h, y = p[i].s.im.h;
        phase[i] = step * atan2(y, x);
        inv[i] = 1. / sqrt(x * x + y * y);
    }
    for (int k = 0; k < n; ++k) {
        double x = src[k].re, y = src[k].im;
        double t = step * atan2(y, x), r = sqrt(x * x + y * y);
        int chosen = -1;
        double best = 0x1p-30;
        for (int i = 0; i < d; ++i) {
            double h = step * (r * inv[i] - 1.);
            if (h * h >= best) continue;
            double j = t - phase[i], q = nearbyint(j);
            double err = h * h + (j - q) * (j - q);
            if (err < best && fabs(q) <= 2 * m) {
                int slot = i * m + ((int)q + 2 * m) % m;
                if (!used[slot]) {
                    chosen = slot;
                    best = err;
                }
            }
        }
        if (chosen < 0) goto finish;
        z[chosen] = src[k];
        used[chosen] = 1;
    }
    ok = sl_blocks(m, d, p, z, NULL, tol, delta, b, rel);
finish:
    free(used);
    free(z);
    return ok;
}

static int sl_models(int m, int d, const cpx *q, const cpx *src, cpx *dst, double tol,
                     PolyRootsBounds *b, double *relative, int adjacent) {
    cpx w[SELECT_LIFT_MAX];
    int e[SELECT_LIFT_MAX] = {0};
    Ring p[SELECT_LIFT_MAX];
    if (adjacent) {
        int f;
        cpx a = sl_mantissa(q[0], &f);
        for (int i = 0; i < d; ++i) {
            int g;
            if (!arc_peak(q[i + 1])) return 0;
            cpx y = sl_mantissa(q[i + 1], &g);
            w[i] = ring_divide((cpx){-a.re, -a.im}, y);
            e[i] = f - g;
            a = y;
            f = g;
        }
    } else {
        PolyRootsReport report;
        if (polyroots_dispatch(d, NULL, q, w, &report, POLYROOTS_PROPOSE)) return 0;
        for (int i = 0; i < d; ++i) {
            if (!(isfinite(w[i].re) && isfinite(w[i].im) && arc_peak(w[i]))) return 0;
            w[i] = sl_mantissa(w[i], e + i);
        }
    }
    for (int i = 0; i < d; ++i)
        if (!sl_center(m, w + i, e + i, p + i)) return 0;
    PolyRootsBounds compressed;
    if (wide_product_scaled(d, q, w, e, tol, &compressed) != ARC_ACCEPT) return 0;
    double delta = fmax(compressed.normwise, compressed.envelope);
    double rel;
    if (!sl_blocks(m, d, p, src, dst, tol, delta, b, &rel) &&
        !(src && d > 1 && sl_reorder(m, d, p, src, tol, delta, b, &rel)))
        return 0;
    if (relative && rel <= 0x1p-35 && sl_located(m, d, w, e, compressed.envelope))
        *relative = 0x1p-34;
    return 1;
}

static int sl_lift(int n, const cpx *a, const cpx *src, cpx *dst, double tol, PolyRootsBounds *b,
                   double *relative) {
    if (n < 16 || n > ARC_MAX || !a || (!src && !dst) || !b || !(tol > 0. && tol < 1.) ||
        fegetround() != FE_TONEAREST)
        return 0;
    volatile double tiny = DBL_MIN;
    volatile double sub = tiny * .5;
    if (sub * 2 != tiny || !arc_peak(a[0]) || !arc_peak(a[n])) return 0;
    int m = n;
    for (int i = 0; i <= n; ++i) {
        if (!(isfinite(a[i].re) && isfinite(a[i].im))) return 0;
        if (!arc_peak(a[i]) || i % m == 0) continue;
        int k = i;
        while (k) {
            int r = m % k;
            m = k;
            k = r;
        }
        if (m < 16 || n / m > SELECT_LIFT_MAX) return 0;
    }
    if (src) {
        for (int i = 0; i < n; ++i)
            if (!(fabs(src[i].re) <= 0x1p100 && fabs(src[i].im) <= 0x1p100)) return 0;
    }
    int d = n / m;
    if (d < 1 || d > SELECT_LIFT_MAX) return 0;
    cpx q[SELECT_LIFT_MAX + 1];
    for (int i = 0; i <= d; ++i) q[i] = a[i * m];
    return sl_models(m, d, q, src, dst, tol, b, relative, 1) ||
           (d > 1 && sl_models(m, d, q, src, dst, tol, b, relative, 0));
}

#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC pop_options
#endif
#endif
#endif
