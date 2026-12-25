#ifndef POLYROOTS_SELECT_EDGES_H
#define POLYROOTS_SELECT_EDGES_H

/* A proposal when a Newton polygon edge is well described by two
 * short Laurent series. No size, fixed point or truncation estimate
 * is used as a certificate. All n points are checked against a. */
#ifdef POLYROOTS_HAVE_RINGS

enum { SE_WIDTH = 128, SE_LIMIT = 16, SE_MIN = 16 };

typedef struct {
    cpx a[SE_WIDTH + 1];
    int n, longer;
} SEPart;

typedef struct {
    SEPart above, below;
} SESide;

static inline cpx se_mul(cpx x, cpx y) {
    return (cpx){x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re};
}

/* A geometric tail, if present, needs a single complex division.
 * Even an incorrect fit is harmless. Acceptance uses all original
 * coefficients, including the entire tail. */
static int se_reduce(SEPart *p) {
    if (p->n < 16) return !p->longer;
    if (arc_peak(p->a[1]) > 1.e-6) {
        double den = 0., x = 0., y = 0.;
        for (int k = 2; k <= p->n; ++k) {
            cpx a = p->a[k - 1], b = p->a[k];
            den += a.re * a.re + a.im * a.im;
            x += a.re * b.re + a.im * b.im;
            y += a.re * b.im - a.im * b.re;
        }
        cpx c = {x / den, y / den};
        double r = c.re * c.re + c.im * c.im;
        if (r < .999 && r > 0.) {
            int k = 2;
            for (; k <= p->n; ++k) {
                cpx v = se_mul(p->a[k - 1], c);
                if (fabs(v.re - p->a[k].re) + fabs(v.im - p->a[k].im) > 0x1p-39) break;
            }
            if (k > p->n && ((p->longer && p->n == SE_WIDTH) || pow(r, .5 * p->n) < 1.e-13)) {
                p->a[0] = c;
                p->n = -1;
                return 1;
            }
        }
    }
    return !p->longer && p->n <= 96;
}

static inline cpx se_eval(const SEPart *p, cpx x) {
    if (p->n < 0) {
        cpx t = se_mul(p->a[0], x);
        return ring_divide(se_mul(p->a[1], x), (cpx){1. - t.re, -t.im});
    }
    cpx a = {0., 0.};
    for (int i = p->n; i > 0; --i) {
        a.re += p->a[i].re;
        a.im += p->a[i].im;
        a = se_mul(a, x);
    }
    return a;
}

static inline cpx se_side(const SESide *s, cpx x, cpx y) {
    cpx a = se_eval(&s->above, x), b = se_eval(&s->below, y);
    return (cpx){1. + (a.re + b.re), a.im + b.im};
}

/* A long edge l..h suggests the radius r where its two leading
 * terms have equal modulus. In X=r*w write the truncated equation
 * w^m = phase * A(w)/C(w), A,C close to one. Iterate each angular
 * branch independently. At real coefficients construct exact mates. */
static int se_generate(int m, const SESide *s, cpx *z, int real, int odd, double radius,
                       const Coeff *grid, double mass) {
    double inverse = 1. / m;
    for (int j = 0; j < m; ++j) {
        int mate = real ? (m - j - odd) % m : j;
        if (mate < j) continue;
        Coeff g = grid[j];
        cpx v0 = {g.re.h, g.im.h};
        cpx seed = {v0.re / radius, v0.im / radius};
        cpx x = seed, d = {0., 0.};
        if (mass) {
            for (int iter = 0; iter < 12; ++iter) {
                double b = 1. / (x.re * x.re + x.im * x.im);
                cpx y = {b * x.re, -b * x.im};
                cpx u = se_side(&s[0], x, y), v = se_side(&s[1], x, y);
                double left = u.re * u.re + u.im * u.im, right = v.re * v.re + v.im * v.im;
                if (!(left > .001 && left < 8192. && right > .001 && right < 8192.)) return 0;
                double r = expm1((.5 * inverse) * log(left / right));
                double t = inverse * atan2(u.im * v.re - u.re * v.im, u.re * v.re + u.im * v.im);
                double half = sin(.5 * t);
                d = (cpx){r - (1. + r) * 2. * half * half, (1. + r) * sin(t)};
                cpx e = se_mul(seed, d);
                cpx next = {seed.re + e.re, seed.im + e.im};
                double change = fabs(next.re - x.re) + fabs(next.im - x.im);
                x = next;
                if (change < 0x1p-51) break;
            }
        }
        /* Round the displacement and the low part of the grid only
         * once against the large part. Small angle errors in the
         * correction are divided by the length of the edge. */
        cpx h = se_mul(v0, d);
        cpx w = {v0.re + (g.re.l + h.re), v0.im + (g.im.l + h.im)};
        if (real && mate == j) w.im = 0.;
        z[j] = w;
        if (mate != j) z[mate] = (cpx){w.re, -w.im};
    }
    return 1;
}

static int se_edge(int n, const double *height, const cpx *a, int l, int h, cpx *z, int real) {
    int m = h - l;
    double rho = (height[l] - height[h]) / m;
    if (!(fabs(rho) <= 44.)) return 0;
    int shift[2];
    cpx u[2] = {sl_mantissa(a[l], shift), sl_mantissa(a[h], shift + 1)};
    cpx ratio = ring_divide((cpx){-u[0].re, -u[0].im}, u[1]);
    if (real) ratio.im = 0.;
    int e = shift[0] - shift[1], odd = ratio.re < 0.;
    Ring p;
    if (!sl_center(m, &ratio, &e, &p)) return 0;
    double radius = hypot(p.s.re.h, p.s.im.h);
    int rshift;
    double mantissa = frexp(radius, &rshift);
    SESide s[2] = {0};
    double mass = 0., slope = 0.;
    for (int k = 0; k <= n; ++k) {
        if (k == l || k == h || !arc_peak(a[k])) continue;
        int i = 2 * k > l + h, base = i ? h : l;
        int power = k - base, t = abs(power);
        double estimate = (height[k] - height[base]) + rho * power;
        if (estimate < -38.) continue;
        if (estimate > 0.) return 0;
        if (t > SE_WIDTH) {
            double r = exp(estimate);
            mass += r;
            slope += t * r;
            if (!(mass < 64. && slope < 1.5 * m)) return 0;
            (power < 0 ? &s[i].below : &s[i].above)->longer = 1;
            continue;
        }
        int g;
        cpx c = ring_divide(sl_mantissa(a[k], &g), u[i]);
        double f = ldexp(pow(mantissa, power), g - shift[i] + rshift * power);
        c = (cpx){f * c.re, f * c.im};
        double r = hypot(c.re, c.im);
        mass += r;
        slope += t * r;
        if (!(mass < 64. && slope < 1.5 * m)) return 0;
        SEPart *part = power < 0 ? &s[i].below : &s[i].above;
        if (part->n < t) part->n = t;
        part->a[t] = c;
    }
    for (int i = 0; i < 2; ++i)
        if (!se_reduce(&s[i].above) || !se_reduce(&s[i].below)) return 0;
    Coeff *grid = ring_vertices(&p);
    if (!grid) return 0;
    int ok = se_generate(m, s, z, real, odd, radius, grid, mass);
    free(grid);
    return ok;
}

static int se_short(const cpx *a, int l, int h, cpx *z) {
    if (l == h) return 1;
    if (h - l > 128) return 0;
    PolyRootsReport report;
    return !polyroots_dispatch(h - l, NULL, a + l, z + l, &report, POLYROOTS_PROPOSE);
}

static int se_propose(int n, const cpx *a, cpx *z, int real) {
    if (n < 64 || n > 32768 || !arc_peak(a[0]) || !arc_peak(a[n])) return 0;
    int *hull = malloc((size_t)(n + 1) * sizeof(*hull));
    double *height = malloc((size_t)(n + 1) * sizeof(*height));
    int ok = 0;
    if (!hull || !height) goto done;
    int count = 0;
    for (int k = 0; k <= n; ++k) {
        if (!arc_peak(a[k])) continue;
        double h = hypot(a[k].re, a[k].im);
        if (!(h > 0. && isfinite(h))) goto done;
        height[k] = log(h);
        while (count >= 2) {
            int i = hull[count - 2], j = hull[count - 1];
            if ((height[j] - height[i]) * (k - j) > (height[k] - height[j]) * (j - i)) break;
            --count;
        }
        hull[count++] = k;
    }
    int used = 0, large = 0;
    for (int i = 1; i < count; ++i) {
        int m = hull[i] - hull[i - 1];
        if (m >= SE_MIN) {
            if (++large > SE_LIMIT) goto done;
            used += m;
        }
    }
    if (used < n / 2) goto done;
    int last = 0;
    for (int i = 1; i < count; ++i) {
        int l = hull[i - 1], h = hull[i];
        if (h - l < SE_MIN) continue;
        if (!se_edge(n, height, a, l, h, z + l, real) || !se_short(a, last, l, z)) goto done;
        last = h;
    }
    if (!se_short(a, last, n, z)) goto done;
    for (int i = 0; i < n; ++i)
        if (!(isfinite(z[i].re) && isfinite(z[i].im) && arc_peak(z[i]))) goto done;
    ok = 1;
done:
    free(hull);
    free(height);
    return ok;
}

#endif
#endif
