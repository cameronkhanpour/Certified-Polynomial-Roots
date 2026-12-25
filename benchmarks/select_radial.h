#ifndef POLYROOTS_SELECT_RADIAL_H
#define POLYROOTS_SELECT_RADIAL_H

/* Split by radius before constructing the coefficient product.
 * Transforms within each group see only the local range. Products
 * across groups use independent integer exponents per coefficient. */
#ifdef POLYROOTS_HAVE_ARC
#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif

typedef struct {
    const cpx *z;
    const int *shifts;
    Point *order, *work;
    double *prefix;
} RadialList;

#ifndef SELECT_VARIATION
#define SELECT_VARIATION 12.
#endif

static int radial_input(double x, int shift, double r, double *head, double *tail) {
    double t = ldexp(x, shift);
    if (ldexp(t, -shift) != x || !scale_point(t, r, head, tail)) return 0;
    return 1;
}

/* Recover coefficients of the unscaled monic factor. If
 * y_i = r*2^(-e)*z_i, C_k(z)=C_k(y)*2^((m-k)e)/r^(m-k).
 * Each power is carried as a two-limb number in [1,2) with a
 * separate exponent. Reuse the guarded reciprocal and final
 * componentwise scaling from the wide transform. */
static int radial_uncenter(WideRow a, const ArcNode *p, int e, double r) {
    double err = 0.;
    for (int i = 0; i < p->len; ++i) err += p->error[i];
    err = ARC_PAD * (err / p->len + p->uniform + ARC_DUST);
    if (!(err >= 0. && err <= ARC_LIMIT)) return 0;
    Pair v = {1., 0.};
    int power = 0;
    int m = p->n;
    for (int k = m; k >= 0; --k) {
        Coeff x = p->c[k];
        if (!(size1(x) <= ARC_LIMIT)) return 0;
        x.re = two_sum(x.re.h, x.re.l);
        x.im = two_sum(x.im.h, x.im.l);
        Coeff t = r == 1. ? x : wide_weight(x, wide_reciprocal(v));
        /* 2^-81 covers accumulated weight and product errors
           through the degree limit. The scale can change by one
           binary exponent per step, without rounding the powers. */
        double error = ARC_PAD * (2. * err + 0x1p-81 * size1(x) + 0x1p-385);
        double mass = wide_mass(t);
        int shift;
        double top = fmax(mass, error);
        if (!(top > 0. && top <= 0x1p124)) return 0;
        frexp(top, &shift);
        double f = ldexp(1., -shift);
        int scale = (m - k) * e - power + shift;
        if (abs(scale) >= (1 << 26)) return 0;
        arc_set(a.c, k, wide_scale(t, f));
        a.mass[k] = mass * f;
        a.error[k] = ARC_PAD * (error * f + 0x1p-420);
        a.scale[k] = scale;
        if (r != 1.) {
            double high = v.h * r;
            v = two_sum(high, fma(v.h, r, -high) + v.l * r);
            if (v.h >= 2.) {
                v.h *= .5;
                v.l *= .5;
                ++power;
            }
        }
    }
    arc_set(a.c, m, (Coeff){{1., 0.}, {0., 0.}});
    a.scale[m] = 0.;
    a.mass[m] = 1.;
    a.error[m] = 0.;
    return 1;
}

static int radial_center(WideRow a, const RadialList *list, int start, int n, double mu) {
    int e = (int)ceil(mu);
    double r = exp2(e - mu);
    if (!(r >= 1. && r <= 2.)) return 0;
    /* Rounding of exp2 changes the choice of a dyadic variable
     * and is immaterial. Both directions use the same number. */
    Point *pts = malloc((size_t)2 * n * sizeof(*pts));
    cpx *hi = malloc((size_t)2 * n * sizeof(*hi));
    int ok = 0;
    if (!pts || !hi) goto done;
    cpx *lo = hi + n;
    for (int i = 0; i < n; ++i) {
        int j = (int)list->order[start + i].z.re;
        int shift = (list->shifts ? list->shifts[j] : 0) - e;
        cpx z = list->z[j], x = {ldexp(z.re, shift), ldexp(z.im, shift)};
        if (!(arc_peak(x) > 0. && arc_peak(x) <= 0x1p64)) goto done;
        pts[i] = (Point){{j, 0.}, cheap_phase(x)};
    }
    Point *order = phase_order(pts, n);
    for (int i = 0; i < n; ++i) {
        int j = (int)order[i].z.re;
        int shift = (list->shifts ? list->shifts[j] : 0) - e;
        cpx z = list->z[j];
        if (!radial_input(z.re, shift, r, &hi[i].re, &lo[i].re) ||
            !radial_input(z.im, shift, r, &hi[i].im, &lo[i].im))
            goto done;
    }
    int length = arc_length(n);
    ArcPlan plan = {0};
    if (!arc_plan(&plan, length, 1, 1)) goto done;
    ArcNode product;
    cpx *low = r == 1. ? NULL : lo;
    ok = lat_tree(&plan, &product, hi, low, n, 1, 1);
    free(plan.data);
    free(plan.reverse);
    if (ok) {
        ok = radial_uncenter(a, &product, e, r);
        free(product.c);
    }
done:
    free(pts);
    free(hi);
    return ok;
}

static double *radial_row(int n) {
    return malloc((size_t)9 * (n + 1 + 2 * ARC_LANES) * sizeof(double));
}

/* Choose the order only. For a circle of radius R, the real part
 * of -sum h^k exp(-ik theta)/k gives the variable part of
 * log|R exp(i theta)-z| with h=z/R inside and h=R/conj(z) outside.
 * A hard cut at R can concentrate the angles of just one child.
 * Exchange nearby roots to reduce the imbalance of these moments.
 * The true product includes both children, in every case. */
enum { RADIAL_MODES = 8 };
typedef struct {
    double re[RADIAL_MODES], im[RADIAL_MODES], distance;
    int side;
} RadialChoice;

static int radial_balance(const RadialList *list, int start, int n, int split, double mu) {
    if (n < 128 || fabs(mu) > 400. || split <= 16 || split + 16 >= n) return 1;
    Point *v = list->order + start;
    if (v[split].phase - v[split - 1].phase > .6) return 1;
    double ar[RADIAL_MODES] = {0}, ai[RADIAL_MODES] = {0};
    int span = 4 * (int)sqrt(n), lo = split < span ? 0 : split - span,
        hi = split + span > n ? n : split + span;
    RadialChoice *choices = malloc((size_t)(hi - lo) * sizeof(*choices));
    if (!choices) return 0;
    int e;
    double scale = frexp(exp2(mu), &e);
    for (int j = 0; j < n; ++j) {
        int k = (int)v[j].z.re;
        cpx z = list->z[k];
        int t = (list->shifts ? list->shifts[k] : 0) - e;
        /* Large separations hardly contribute to any moment. */
        double x = 0., y = 0.;
        if (fabs(v[j].phase - mu) < 64.) {
            x = ldexp(z.re, t) / scale;
            y = ldexp(z.im, t) / scale;
            double norm = x * x + y * y;
            if (!(norm > 0. && isfinite(norm))) {
                free(choices);
                return 1;
            }
            if (norm > 1.) {
                x /= norm;
                y /= norm;
            }
        }
        int sign = j < split ? 1 : -1;
        RadialChoice *c = j >= lo && j < hi ? choices + (j - lo) : NULL;
        if (c) {
            c->distance = fabs(v[j].phase - mu);
            c->side = sign;
        }
        double re = x, im = y;
        for (int k = 0; k < RADIAL_MODES; ++k) {
            ar[k] += sign * re;
            ai[k] += sign * im;
            if (c) {
                c->re[k] = re;
                c->im[k] = im;
            }
            double tmp = re * x - im * y;
            im = re * y + im * x;
            re = tmp;
        }
    }
    int exchanged = 0;
    /* A squared 1/k weight and a soft cost for radial displacement.
     * At most O(sqrt(n)) passes through O(sqrt(n)) candidates. */
    for (int step = 0; step < span / 3; ++step) {
        double u[RADIAL_MODES], w[RADIAL_MODES], norm = 0.;
        for (int k = 0; k < RADIAL_MODES; ++k) {
            double f = 1. / ((k + 1.) * (k + 1.));
            norm += f;
            u[k] = f * ar[k];
            w[k] = f * ai[k];
        }
        double best = -INFINITY, worst = INFINITY;
        int in = -1, out = -1;
        for (int j = 0; j < hi - lo; ++j) {
            const RadialChoice *b = choices + j;
            if (!b->side) continue;
            double value = 0.;
            for (int k = 0; k < RADIAL_MODES; ++k) value += b->re[k] * u[k] + b->im[k] * w[k];
            value -= b->side * 64. * b->distance;
            if (b->side == 1 && value > best) {
                best = value;
                in = j;
            }
            if (b->side == -1 && value < worst) {
                worst = value;
                out = j;
            }
        }
        if (in < 0 || out < 0 || best - worst < 1.6 * norm) break;
        RadialChoice *a = choices + in, *b = choices + out;
        for (int k = 0; k < RADIAL_MODES; ++k) {
            ar[k] += 2. * (b->re[k] - a->re[k]);
            ai[k] += 2. * (b->im[k] - a->im[k]);
        }
        Point tmp = v[lo + in];
        v[lo + in] = v[lo + out];
        v[lo + out] = tmp;
        a->side = b->side = 0;
        exchanged = 1;
    }
    free(choices);
    if (!exchanged) return 1;
    /* Only the two short fringes can have lost radial order. */
    by_phase(v + lo, list->work, split - lo);
    by_phase(v + split, list->work, hi - split);
    double *prefix = list->prefix + start;
    for (int i = lo; i < hi; ++i) prefix[i + 1] = prefix[i] + v[i].phase;
    return 1;
}

/* The excess above the mean equals the deficit below it. Either
 * bounds log2 of the product of all normalized moduli exceeding 1.
 * Use this as a splitting heuristic, never in the error estimate. */
static int radial_tree(WideRow out, const RadialList *list, int start, int n, int depth) {
    if (n <= 48) {
        WideRoot z[48];
        for (int i = 0; i < n; ++i) {
            int j = (int)list->order[start + i].z.re;
            z[i] = (WideRoot){list->z[j], list->shifts ? list->shifts[j] : 0};
        }
        double *work = malloc((size_t)9 * (3 * n + 128 * ARC_LANES) * sizeof(double));
        if (!work) return 0;
        int ok = wide_tree(out, work, z, n, 1, 0, 1);
        free(work);
        return ok;
    }
    const double *sum = list->prefix + start;
    double mu = (sum[n] - sum[0]) / n;
    int l = 0;
    while (l < n && list->order[start + l].phase < mu) ++l;
    double variation = l * mu - (sum[l] - sum[0]);
    if (variation <= SELECT_VARIATION) {
        if (variation + n * fabs(mu) < SELECT_VARIATION + 2.) mu = 0.;
        return radial_center(out, list, start, n, mu);
    }
    if (!depth || l <= 0 || l >= n || !radial_balance(list, start, n, l, mu)) return 0;
    int r = n - l;
    double *x = radial_row(l), *y = radial_row(r);
    int ok = 0;
    if (x && y) {
        WideRow a = wide_row(x, l), b = wide_row(y, r);
        if (radial_tree(a, list, start, l, depth - 1) &&
            radial_tree(b, list, start + l, r, depth - 1)) {
            if (r > l) {
                WideRow t = a;
                a = b;
                b = t;
                int tmp = l;
                l = r;
                r = tmp;
            }
            ok = r <= 56 ? wide_diagonals(out, a, b, l, r, NULL, 0, 1)
                         : wide_join(out, a, b, l, r, 0, 1);
        }
    }
    free(x);
    free(y);
    return ok;
}

static int radial_check(int n, const cpx *a, const cpx *z, const int *shifts, double tol,
                        PolyRootsBounds *bounds) {
    if (!a || !z || !bounds || n < 129 || n > 32768 || !(tol > 0. && tol < 1.) ||
        fegetround() != FE_TONEAREST)
        return 0;
    volatile double tiny = DBL_MIN, sub = .5 * tiny;
    if (sub * 2. != tiny) return 0;
    double high = 0.;
    for (int i = 0; i <= n; ++i) {
        if (!(isfinite(a[i].re) && isfinite(a[i].im))) return 0;
        high = fmax(high, arc_peak(a[i]));
    }
    double small = fmin(arc_peak(a[0]), arc_peak(a[n]));
    if (!(small > 0.)) return 0;
    int top, bottom, bits;
    frexp(high, &top);
    frexp(small, &bottom);
    frexp(tol, &bits);
    if (n > 128 * (top - bottom + 18 - bits)) return 0;
    Point *order = malloc((size_t)2 * n * sizeof(*order));
    double *sum = malloc((size_t)(n + 1) * sizeof(*sum));
    int *hull = malloc((size_t)(n + 1) * sizeof(*hull));
    double *x = radial_row(n);
    int ok = 0;
    if (!order || !sum || !hull || !x) goto done;
    for (int i = 0; i < n; ++i) {
        int shift = shifts ? shifts[i] : 0;
        if (shift < -4096 || shift > 4096 || !isfinite(z[i].re) || !isfinite(z[i].im) ||
            !arc_peak(z[i]))
            goto done;
        double u = log2(hypot(z[i].re, z[i].im)) + shift;
        if (!(fabs(u) < 1800.)) goto done;
        order[i] = (Point){{i, 0.}, u};
    }
    by_phase(order, order + n, n);
    sum[0] = 0.;
    for (int i = 0; i < n; ++i) sum[i + 1] = sum[i] + order[i].phase;
    WideRow row = wide_row(x, n);
    RadialList list = {z, shifts, order, order + n, sum};
    if (radial_tree(row, &list, 0, n, 16) && polyroots_hull_floors(n, a, hull) &&
        wide_compare(row, n, a, hull, top, tol, bounds) == ARC_ACCEPT)
        ok = 1;
done:
    free(order);
    free(sum);
    free(hull);
    free(x);
    if (ok) bounds->first_bits = bounds->last_bits = -20;
    return ok;
}
#if defined(__clang__)
#pragma clang fp contract(on)
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif
#endif
#endif
