#ifndef POLYROOTS_WIDE_FFT_H
#define POLYROOTS_WIDE_FFT_H
/* One convolution may resolve a long interval of a coefficient polygon.
 * Tilt by powers of a positive binary64 number to expose other intervals.
 * An ordinary compensated sum remains available for every other term.
 * The choice of slopes is a timing heuristic only. */
#ifndef POLYROOTS_WIDE_FFT
#define POLYROOTS_WIDE_FFT 512
#endif
#ifndef POLYROOTS_WIDE_HEIGHT
#define POLYROOTS_WIDE_HEIGHT 17
#endif
#ifndef POLYROOTS_WIDE_COST
#define POLYROOTS_WIDE_COST 46
#endif
#ifndef POLYROOTS_WIDE_PASSES
#define POLYROOTS_WIDE_PASSES 10
#endif

typedef struct {
    int first, last;
} WideCut;
typedef struct {
    Pair v;
    int power;
} WideWeight;

static int wide_weights(WideWeight *w, double slope, int n) {
    if (!(fabs(slope) <= 64)) return 0;
    int shift = (int)floor(slope);
    double base = exp2(slope - shift);
    if (!(base >= 1. && base <= 2.)) return 0;
    Pair a = {1., 0.};
    int power = 0;
    w[0] = (WideWeight){a, 0};
    for (int i = 1; i <= n; ++i) {
        double high = a.h * base;
        a = two_sum(high, fma(a.h, base, -high) + a.l * base);
        power += shift;
        if (a.h >= 2) {
            a.h *= .5;
            a.l *= .5;
            ++power;
        }
        w[i] = (WideWeight){a, power};
    }
    return 1;
}

static inline Pair wide_reciprocal(Pair w) {
    double v = 1. / w.h;
    return two_sum(v, v * (fma(-w.h, v, 1.) - v * w.l));
}

static inline Pair wide_multiply(Pair x, Pair w) {
    double t = x.h * w.h;
    return two_sum(t, fma(x.h, w.h, -t) + (x.l * w.h + x.h * w.l));
}

static inline Coeff wide_weight(Coeff x, Pair w) {
    return (Coeff){wide_multiply(x.re, w), wide_multiply(x.im, w)};
}

static double wide_samples(ArcPlan *p, ArcNode *s, ArcArray x, WideRow a, int n,
                           const WideWeight *w) {
    double peak = -0x1p30, sum = 0., square = 0.;
    for (int i = 0; i <= n; ++i) peak = fmax(peak, a.scale[i] + (w ? w[i].power : 0));
    for (int i = 0; i <= n; ++i) {
        int d = (int)(a.scale[i] + (w ? w[i].power : 0) - peak);
        double f = d < -280 ? 0. : ldexp(1., d);
        Coeff c = wide_scale(arc_at(a.c, i), f);
        if (w) c = wide_weight(c, w[i].v);
        arc_set(x, p->reverse[i], c);
        double bound = a.mass[i] * f;
        sum += bound;
        square += bound * bound;
    }
    for (int i = n + 1; i < p->length; ++i) arc_set(x, p->reverse[i], (Coeff){{0, 0}, {0, 0}});
    s->n = n;
    double factor = w ? 2. * ARC_PAD : ARC_PAD;
    s->sum = factor * sum + ARC_DUST;
    s->norm = factor * sqrt(square) + ARC_DUST;
    arc_fft(p, x, p->length);
    return peak;
}

#ifndef POLYROOTS_WIDE_UNCERTAINTY
#define POLYROOTS_WIDE_UNCERTAINTY 265
#endif

/* On an interval wide enough to warrant an extra transform, use the
 * imaginary part of ((m_a+e_a)+i h e_a)(m_b+i h e_b) to propagate the
 * entire positive error. Scale h exactly so rounding the real part
 * cannot bury the imaginary signal. */
static double wide_largest(WideRow a, int n, double peak, const WideWeight *w) {
    double top = 0.;
    for (int i = 0; i <= n; ++i) {
        int d = (int)(a.scale[i] - peak) + (w ? w[i].power : 0);
        if (d >= -280) top = fmax(top, ldexp(a.error[i], d));
    }
    return top;
}

static double wide_radii(ArcPlan *p, WideRow a, int n, int left, double peak, const WideWeight *w,
                         double scale, double *x, double *y) {
    double sum = 0.;
    for (int i = 0; i <= n; ++i) {
        int d = (int)(a.scale[i] - peak) + (w ? w[i].power : 0);
        double f = d < -280 ? 0. : ldexp(w ? w[i].v.h : 1., d);
        int j = p->reverse[i];
        double r = f * (a.mass[i] + (left ? a.error[i] : 0.));
        double t = f * scale * a.error[i];
        x[j] = r;
        y[j] = t;
        sum += r * r + t * t;
    }
    for (int i = n + 1; i < p->length; ++i) x[p->reverse[i]] = y[p->reverse[i]] = 0.;
    arc_sample_fft(p, x, y, p->length);
    return sqrt(sum);
}

static double wide_uncertainty(ArcPlan *p, WideRow a, WideRow b, int l, int r, const WideWeight *w,
                               double sx, double sy, double *margin) {
    double high = fmax(wide_largest(a, l, sx, w), wide_largest(b, r, sy, w));
    int k;
    frexp(high, &k);
    double scale = ldexp(1., k < -256 ? 256 : -k);
    double *ar = p->y.rh, *ai = p->y.rl, *br = p->y.ih, *bi = p->y.il;
    double ma = wide_radii(p, a, l, 1, sx, w, scale, ar, ai);
    double mb = wide_radii(p, b, r, 0, sy, w, scale, br, bi);
    int m = p->length;
    double *x = p->z.rh, *y = p->z.ih;
    for (int i = 0; i < m; ++i) {
        int j = p->reverse[i];
        x[j] = ar[i] * br[i] - ai[i] * bi[i];
        y[j] = -(ai[i] * br[i] + ar[i] * bi[i]);
    }
    arc_sample_fft(p, x, y, m);
    *margin = 0x1p-32 * ma * mb + 0x1p-400;
    return 1. / scale;
}

static void wide_transform(ArcPlan *p, WideRow v, WideRow a, WideRow b, int l, int r,
                           const WideWeight *w, int packed) {
    int n = l + r, m = p->length;
    ArcNode x = {0}, y = {0};
    double sx = wide_samples(p, &x, p->x, a, l, w);
    double sy = wide_samples(p, &y, p->y, b, r, w);
    double power = sx + sy;
    double error = arc_local(&x, &y, m, p->x, p->y, 0) + 0x1p-220;
    if (w) error = 2 * error + 128 * (n + 1) * 0x1p-106 * x.norm * y.norm;
    for (int i = 0; i < m; i += ARC_LANES) {
        ArcVec z = arc_times(arc_get(p->x, i), arc_get(p->y, i));
        z.i = arc_neg(z.i);
        arc_put(p->x, i, z);
    }
    arc_dif(p, p->x, m);
    double inverse = 0., margin = 0.;
    if (packed) inverse = wide_uncertainty(p, a, b, l, r, w, sx, sy, &margin);
    /* The endpoints can alias each other. Always leave both to the
     * direct product. Make one decision for a full group of lanes. */
    for (int k = ARC_LANES; k + ARC_LANES <= n; k += ARC_LANES) {
        if (v.error[k]) continue;
        int d[ARC_LANES], ok = 1;
        for (int i = 0; i < ARC_LANES; ++i) {
            int j = k + i;
            d[i] = (int)(power - v.scale[j]) - (w ? w[j].power : 0);
            if (d[i] < -8 || d[i] > POLYROOTS_WIDE_HEIGHT) ok = 0;
        }
        if (!ok) continue;
        for (int i = 0; i < ARC_LANES; ++i) {
            int j = k + i;
            Coeff c = arc_at(p->x, p->reverse[j]);
            double f = ldexp(1., d[i]);
            c = wide_scale(c, f / m);
            Coeff z = {two_sum(c.re.h, c.re.l), two_sum(-c.im.h, -c.im.l)};
            if (w) z = wide_weight(z, wide_reciprocal(w[j].v));
            arc_set(v.c, j, z);
            v.error[j] = error * f + WIDE_SLACK;
            v.mass[j] = inverse;
            if (inverse) {
                double radius = fmax(-p->z.ih[j] / m, 0.) + margin;
                v.error[j] += radius * inverse * f / (w ? w[j].v.h : 1.);
            }
        }
    }
}

/* Estimate how much work a transform at each trial slope will save.
 * Never use a floating-point slope estimate to set the actual scale. */
static int wide_next(WideRow v, int n, const WideCut *cut, double *chosen) {
    int best = POLYROOTS_WIDE_COST * n;
    int width = n / 16;
    *chosen = 0.;
    int next = 0;
    double previous = -1000.;
    for (int h = -1; h < 16; ++h) {
        double slope = h < 0 ? 0. : (v.scale[h * width] - v.scale[(h + 1) * width]) / width;
        if (h >= 0 && (!slope || fabs(slope - previous) * n < 4 || fabs(slope) > 64.)) continue;
        previous = slope;
        double peak = -0x1p30;
        for (int k = 0; k <= n; k += ARC_LANES) {
            double u = v.scale[k] + slope * k;
            if (u > peak) peak = u;
        }
        int score = 0;
        for (int k = ARC_LANES; k + ARC_LANES <= n; k += ARC_LANES) {
            if (!v.error[k] && v.scale[k] + slope * k >= peak - POLYROOTS_WIDE_HEIGHT) {
                const WideCut q = cut[k / ARC_LANES];
                score += ARC_LANES * (q.last - q.first + 1);
            }
        }
        if (score > best) {
            next = 1;
            best = score;
            *chosen = slope;
        }
    }
    return next ? best : 0;
}

static void wide_transforms(WideRow v, WideRow a, WideRow b, int l, int r, const WideCut *cut) {
    int n = l + r, m = 8;
    if (n < POLYROOTS_WIDE_FFT) return;
    while (m < n) m *= 2;
    double slope;
    int score = wide_next(v, n, cut, &slope);
    if (!score) return;
    ArcPlan p = {0};
    if (!arc_plan(&p, m, 1, 0)) return;
    WideWeight *w = NULL;
    for (int pass = 0; pass < POLYROOTS_WIDE_PASSES; ++pass) {
        if (slope != 0.) {
            if (!w) w = malloc((size_t)(n + 1) * sizeof(*w));
            if (!w || !wide_weights(w, slope, n)) break;
        }
        wide_transform(&p, v, a, b, l, r, slope ? w : NULL, score > m * POLYROOTS_WIDE_UNCERTAINTY);
        double last = slope;
        score = wide_next(v, n, cut, &slope);
        if (!score || last == slope) break;
    }
    free(w);
    free(p.data);
    free(p.reverse);
}
#endif
