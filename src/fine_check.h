#ifndef POLYROOTS_FINE_CHECK_H
#define POLYROOTS_FINE_CHECK_H

/* Re-evaluate many weak points near the unit circle in one centered
 * double-double expansion. For omega an m-th root of unity, use
 *
 *     p(omega*(1+X/s))/(1+X/s)^floor(n/2).
 *
 * We test only |X|<8<=s, so the normalization preserves the zeros.
 * Coarse and fine comparisons are independent sufficient tests.
 * Included in arc_match.h. */
#define FINE_ORDERS 96
#define FINE_JET 6

typedef struct {
    Coeff v;
    double radius, error;
    int id, q;
} FinePoint;

static int fine_coordinate(const ArcPlan *p, int n, cpx z, double target, double mass,
                           FinePoint *point) {
    double size = arc_peak(z);
    if (!(size >= .5 && size <= 1.1)) return 0;
    int m = p->length / 4;
    double s = .25 * m, angle = atan2(z.im, z.re) * (m / 6.28318530717958647693);
    if (!(fabs(angle) <= m)) return 0;
    int q = (int)floor(angle + .5) & (m - 1);
    int j = m / 2 + (q & (m / 2 - 1));
    Coeff w = arc_at(p->w, j);
    if (q >= m / 2) {
        w.re = (Pair){-w.re.h, -w.re.l};
        w.im = (Pair){-w.im.h, -w.im.l};
    }
    w.im = (Pair){-w.im.h, -w.im.l};
    Coeff v = {{-1., 0.}, {0., 0.}};
    accumulate(&v, (Coeff){{z.re, 0.}, {z.im, 0.}}, w);
    v.re = two_sum(s * v.re.h, s * v.re.l);
    v.im = two_sum(s * v.im.h, s * v.im.l);
    double h = fmin(0x1p-20, .25 * s * target * size);
    double r = sqrt(v.re.h * v.re.h + v.im.h * v.im.h) + h + 0x1p-30;
    if (!(r < 8. && h > 0.)) return 0;
    double exponent = 1.5 * ((n + 1) / 2 + FINE_ORDERS) * r / s;
    if (!(exponent < 35.)) return 0;
    point->q = q;
    point->v = v;
    point->radius = h;
    point->error = ldexp(mass, (int)ceil(exponent) - 87) + 0x1p-400;
    return 1;
}

/* Fold the coefficients modulo m and put them in transform order.
 * At order j the k-th entry is a_k binom(k-floor(n/2),j)/s^j. */
static void fine_grid(const ArcPlan *p, int n, ArcArray a, int order) {
    int m = p->length / 4;
    for (int k = 0; k < m; k += ARC_LANES) {
        ArcVec x = arc_get(a, k);
        for (int j = k + m; j <= n; j += m) {
            ArcVec y = arc_get(a, j);
            x = (ArcVec){arc_add(x.r, y.r), arc_add(x.i, y.i)};
        }
        arc_put(p->y, k, x);
    }
    for (int k = 0; k < m; ++k) arc_set(p->x, p->reverse[4 * k], arc_at(p->y, k));
    arc_fft(p, p->x, m);
    if (order + 1 == FINE_ORDERS) return;
    double den = (m / 4) * (order + 1.);
    double inv = 1. / den;
    double low = fma(-den, inv, 1.) * inv;
    ArcPair q = {arc_broadcast(inv), arc_broadcast(low)};
    double step[ARC_LANES];
    for (int i = 0; i < ARC_LANES; ++i) step[i] = i - order - n / 2;
    ArcV r = arc_load(step);
    for (int k = 0; k <= n; k += ARC_LANES) {
        ArcVec u = arc_get(a, k);
        ArcPair t = arc_mul((ArcPair){r, arc_broadcast(0.)}, q);
        ArcPair x = arc_mul(u.r, t), y = arc_mul(u.i, t);
        arc_put(a, k, (ArcVec){arc_sum(x.h, x.l), arc_sum(y.h, y.l)});
        r += arc_broadcast(ARC_LANES);
    }
}

/* Horner in the truncated ring X=v+hY modulo Y^7. The sum of
 * absolute coefficient errors is bounded on |Y|<=1. */
static void fine_batch(const Coeff *coeff, int stride, const FinePoint *points, int count,
                       PolyRootsMatchPoint *jobs) {
    double buffer[4 * (FINE_JET + 1) * ARC_LANES], radius[ARC_LANES];
    ArcArray a = arc_array(buffer, ARC_LANES);
    for (int j = 0; j < ARC_LANES; ++j) {
        const FinePoint *p = points + (j < count ? j : 0);
        arc_set(a, j, p->v);
        radius[j] = p->radius;
    }
    ArcVec v = arc_get(a, 0);
    ArcPair h = {arc_load(radius), arc_broadcast(0.)};
    ArcVec y[FINE_JET + 1] = {0};
    for (int k = FINE_ORDERS - 1; k >= 0; --k) {
        for (int j = 0; j < ARC_LANES; ++j)
            arc_set(a, j, coeff[k * stride + points[j < count ? j : 0].q]);
        for (int j = FINE_JET; j >= 1; --j) {
            ArcVec t = arc_times(y[j], v);
            y[j].r = arc_add(t.r, arc_mul(y[j - 1].r, h));
            y[j].i = arc_add(t.i, arc_mul(y[j - 1].i, h));
        }
        ArcVec t = arc_times(y[0], v), u = arc_get(a, 0);
        y[0] = (ArcVec){arc_add(t.r, u.r), arc_add(t.i, u.i)};
    }
    a = arc_array(buffer, (FINE_JET + 1) * ARC_LANES);
    for (int i = 0; i <= FINE_JET; ++i) arc_put(a, i * ARC_LANES, y[i]);
    for (int i = 0; i < count; ++i) {
        Coeff d = arc_at(a, i + ARC_LANES);
        double lhs = fmax(fabs(d.re.h), fabs(d.im.h));
        double rhs = size1(arc_at(a, i)) + points[i].error + fabs(d.re.l) + fabs(d.im.l);
        for (int j = 2; j <= FINE_JET; ++j) rhs += size1(arc_at(a, i + j * ARC_LANES));
        if (lhs > ARC_PAD * rhs) jobs[points[i].id].index = -1;
    }
}

/* The work buffers of the coarse transforms are now free to reuse.
 * Keep only the distinct requested output columns from each FFT. */
static void fine_check(const ArcPlan *p, int n, const cpx *a, const cpx *z, PolyRootsMatchPoint *jobs,
                       int count) {
    if (p->length < 4096 || count < 512) return;
    int m = p->length / 4, used = 0, size = 0;
    FinePoint *points = malloc((size_t)count * sizeof(*points));
    int *slots = calloc((size_t)m, sizeof(int));
    double *data = NULL;
    Coeff *coeff = NULL;
    if (!points || !slots) goto done;
    double mass = 0.;
    for (int j = 0; j <= n; ++j) mass += fabs(a[j].re) + fabs(a[j].im);
    mass = ARC_PAD * mass + 0x1p-400;
    for (int j = 0; j < count; ++j) {
        FinePoint *v = points + size;
        if (!fine_coordinate(p, n, z[jobs[j].index], jobs[j].target, mass, v)) continue;
        if (!slots[v->q]) slots[v->q] = ++used;
        v->q = slots[v->q] - 1;
        v->id = j;
        ++size;
    }
    if (size < 512) goto done;
    data = calloc((size_t)4 * (n + ARC_LANES), sizeof(double));
    coeff = malloc((size_t)FINE_ORDERS * used * sizeof(Coeff));
    if (!data || !coeff) goto done;
    ArcArray temp = arc_array(data, n + ARC_LANES);
    for (int i = 0; i <= n; ++i) {
        temp.rh[i] = a[i].re;
        temp.ih[i] = a[i].im;
    }
    for (int k = 0; k < FINE_ORDERS; ++k) {
        fine_grid(p, n, temp, k);
        for (int j = 0; j < m; ++j)
            if (slots[j]) coeff[k * used + slots[j] - 1] = arc_at(p->x, j);
    }
    for (int j = 0; j < size; j += ARC_LANES)
        fine_batch(coeff, used, points + j, size - j < ARC_LANES ? size - j : ARC_LANES, jobs);
done:
    free(data);
    free(coeff);
    free(slots);
    free(points);
}

#endif
