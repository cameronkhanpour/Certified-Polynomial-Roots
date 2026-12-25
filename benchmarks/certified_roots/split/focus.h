/* Localized refinement on an angular grid, included from focus.c.
 *
 * The FFT is positive and unnormalized. Preweighting its input makes
 * one Gaussian neighborhood reproduce p at any accepted trial parameter
 * up to the explicit tail and alias bounds.
 */
enum { CENTER = 32, STANDARD_REACH = 48 };
#ifdef CERTIFIED_ROOTS_PAIRED
/* The wrapped transforms write a whole vector at each end. */
enum { WIDE_REACH = 52 };
#else
enum { WIDE_REACH = STANDARD_REACH };
#endif
enum { SIDE_REACH = (WIDE_REACH + LANES - 1) / LANES * LANES, TERMS = 2 * WIDE_REACH + 1 };
_Static_assert(SIDE_REACH % LANES == 0 && SIDE_REACH >= 48, "invalid sample padding");
typedef struct {
    double *rh, *rl, *ih, *il;
} Samples;
static const D focus_pi = {0x1.921fb54442d18p+1, 0x1.1a62633145c07p-53};

/* The input to this function is a distance from the center coefficient.
 * Reset every 32 indices to bound growth in the two geometric steps. */
static void grow_weights(D *dst, int start, int end, D delta, D ratio, double bias,
                         const Tables *tab) {
    for (int i = start; i < end; i += 32) {
        D a = exponential((C){plus(by(delta, (double)i * i), line(bias * i)), line(0.)}, 8, tab).x;
        D b = exponential((C){plus(by(delta, 2. * i + 1.), line(bias)), line(0.)}, 2, tab).x;
        for (int j = i; j < i + 32 && j < end; ++j) {
            dst[j] = a;
            a = times(a, b);
            b = times(b, ratio);
        }
    }
}

/* The central grid is the only one that serves two consumers in
 * the anchored profile. Subsequent disk grids use ordinary Focus. */
#if defined(CERTIFIED_ROOTS_ARC_CENTER_ONLY) && !(defined(CERTIFIED_ROOTS_ARC_LOCAL) && defined(CERTIFIED_ROOTS_ARC_DYAD))
#error CERTIFIED_ROOTS_ARC_CENTER_ONLY requires the local two-site transform
#endif
#if !defined(CERTIFIED_ROOTS_ARC_LOCAL) || defined(CERTIFIED_ROOTS_ARC_CENTER_ONLY)
#define CERTIFIED_ROOTS_FOCUS_SIDES
#endif
#ifdef CERTIFIED_ROOTS_COMPACT
#include "focus_compact.h"
#endif

/* Keep coefficients grouped by residue mod LANES. */
static inline double fill_frequency(B *grid, const Z *coeff, const D *weights, int n, int m,
                                    int i) {
    double mass_sum = 0.;
    D xs[LANES], ys[LANES];
    for (int t = 0; t < LANES; ++t) {
#ifdef CERTIFIED_ROOTS_ARC_LOCAL
        (void)m;
        int j = i + t;
#else
        int j = (i + t + n / 2) & (m - 1);
#endif
        if (j <= n) {
            D w = weights[abs(j - n / 2)];
            Z p = coeff[j];
            xs[t] = by(w, p.x);
            ys[t] = by(w, p.y);
            mass_sum += w.h * mass(p);
        } else {
            xs[t] = ys[t] = line(0.);
        }
    }
    grid[i / LANES] = (B){gather(xs), gather(ys)};
    return mass_sum;
}

/* Every thread enters this routine. Split the top FFT levels over
 * all threads before assigning complete cache-size subtransforms. */
#ifdef CERTIFIED_ROOTS_FOCUS_SIDES
static void transform_grid(B *f, int length, const C *w, int m) {
    int s = length;
    for (; s >= 4096; s >>= 1) {
        int h = s / 2, step = m / s;
#ifdef _OPENMP
#pragma omp for
#endif
        for (int u = 0; u < length / 2; ++u) {
            int r = u & (h - 1), i = 2 * u - r;
            B a = f[i], b = f[i + h];
            f[i] = bplus(a, b);
            f[i + h] = rotate(bminus(a, b), w[step * r]);
        }
    }
#ifdef _OPENMP
#pragma omp for
#endif
    for (int b = 0; b < length; b += s)
        fourier(f + b, s, w, m);
}

#endif

static inline B product_b(B a, B b) {
    return (B){psub(pmul(a.x, b.x), pmul(a.y, b.y)), padd(pmul(a.x, b.y), pmul(a.y, b.x))};
}

static inline void write_sample(Samples samples, int i, B a) {
    a.x = norm(a.x);
    a.y = norm(a.y);
    memcpy(samples.rh + i, &a.x.h, sizeof(V));
    memcpy(samples.rl + i, &a.x.l, sizeof(V));
    memcpy(samples.ih + i, &a.y.h, sizeof(V));
    memcpy(samples.il + i, &a.y.l, sizeof(V));
}

#if !defined(CERTIFIED_ROOTS_ARC_DYAD) || defined(CERTIFIED_ROOTS_ARC_CENTER_ONLY)
/* Mix the residue classes, undo bit reversal, then make the two
 * wrapped regions available without a branch in the Horner loops. */
static void finish_samples(const B *grid, const C *w, int m, Samples samples, int t) {
    int size = m / LANES;
#if LANES == 8
    P xr[LANES], yi[LANES];
#ifdef CERTIFIED_ROOTS_COMPACT
    const B *tw = grid + size;
    if (t + 32 < size) {
        for (int i = 0; i < LANES; ++i) {
            const B *next = grid + bitrev(t + 32 + i, size);
            __builtin_prefetch(&next->x.h, 0, 0);
            __builtin_prefetch(&next->x.l, 0, 0);
            __builtin_prefetch(&next->y.h, 0, 0);
            __builtin_prefetch(&next->y.l, 0, 0);
        }
    }
#endif
    for (int l = 0; l < LANES; ++l) {
        B a = grid[bitrev(t + l, size)];
#ifdef CERTIFIED_ROOTS_COMPACT
        B phase = product_b(tw[(t + l) % PHASE_STEP], tw[PHASE_STEP + t / PHASE_STEP]);
        phase.x = norm(phase.x);
        phase.y = norm(phase.y);
        a = product_b(a, phase);
#else
        D x[LANES], y[LANES];
        for (int r = 0; r < LANES; ++r) {
            C z = w[(r * (t + l)) & (m - 1)];
            x[r] = z.x;
            y[r] = z.y;
        }
        a = product_b(a, (B){gather(x), gather(y)});
#endif
        xr[l] = a.x;
        yi[l] = a.y;
    }
    B rows[LANES];
#ifdef CERTIFIED_ROOTS_COMPACT
    fast_put(rows, xr, yi);
    fourier(rows, LANES, w, size);
#else
    put(rows, 0, xr, yi);
    fourier(rows, LANES, w, m);
#endif
    for (int i = 0; i < LANES; ++i) {
        int j = t + i * size;
        B a = rows[bitrev(i, LANES)];
#else
    (void)w;
    {
        int j = t;
        B a = grid[bitrev(t, size)];
#endif
        write_sample(samples, j, a);
        if (j < SIDE_REACH)
            write_sample(samples, j + m, a);
        if (j >= m - SIDE_REACH)
            write_sample(samples, j - m, a);
    }
}

#endif
static inline B nearby_sample(Samples samples, const int *at, int l) {
#if LANES == 8
    __m256i ids = _mm256_loadu_si256((const __m256i_u *)at);
    return (B){
        {_mm512_i32gather_pd(ids, samples.rh + l, 8), _mm512_i32gather_pd(ids, samples.rl + l, 8)},
        {_mm512_i32gather_pd(ids, samples.ih + l, 8), _mm512_i32gather_pd(ids, samples.il + l, 8)}};
#else
    int i = at[0] + l;
    return (B){{samples.rh[i], samples.rl[i]}, {samples.ih[i], samples.il[i]}};
#endif
}

/* Precompute e^(-q/8), e^(2 pi i q / m) for q in a rectangular
 * grid, keeping the two axes separate. The real step is 1/256. */
#ifdef CERTIFIED_ROOTS_PAIRED
enum { QREAL = 129, QIMAG = 5000, EXP_TERMS = 8 };
#else
enum { QREAL = 129, QIMAG = 4891, EXP_TERMS = 8 };
#endif
typedef struct {
    D invx[2 * QREAL + 1], outy[2 * QIMAG + 1];
    C invy[2 * QIMAG + 1], outx[2 * QREAL + 1];
    C series[EXP_TERMS + 1];
    D radial;
#ifdef CERTIFIED_ROOTS_PAIRED
    C reverse_phase;
    double tilt;
#endif
} Anchors;

static void table_axis(C *phase, D *mag, int n, D angle, D rise, const Tables *tab) {
    phase[0] = one();
    mag[0] = line(1.);
    for (int s = 1; s >= -1; s -= 2) {
        for (int j = 1; j <= n; j *= 2) {
            C a = exponential((C){line(0.), by(angle, s * j)}, 3, tab);
            D b = exponential((C){by(rise, s * j), line(0.)}, 3, tab).x;
            for (int t = 0; t < j && j + t <= n; ++t) {
                phase[s * (j + t)] = mul(phase[s * t], a);
                mag[s * (j + t)] = times(mag[s * t], b);
            }
        }
    }
}
static void focus_tables(Anchors *h, int m, int side, const Tables *tab) {
    D alpha = by(focus_pi, 2. / (m * 256.));
    D rate = line(-1. / (side ? 4096 : 2048));
    h->radial = side ? exponential((C){line(-168. / m), line(0.)}, 1, tab).x : line(1.);
    table_axis(h->outx + QREAL, h->invx + QREAL, QREAL, alpha, rate, tab);
    table_axis(h->invy + QIMAG, h->outy + QIMAG, QIMAG, rate, neg(alpha), tab);
    h->series[0] = one();
    D gamma = by(focus_pi, (side ? 32. : 16.) / m);
    for (int l = 1; l <= EXP_TERMS; ++l)
        h->series[l] = scale(mul(h->series[l - 1], (C){line(1. - l), gamma}), tab->inv[l]);
}

static inline B assemble(const C *z) {
    D x[LANES], y[LANES];
    for (int i = 0; i < LANES; ++i) {
        x[i] = z[i].x;
        y[i] = z[i].y;
    }
    return (B){gather(x), gather(y)};
}
static inline B renorm(B a) { return (B){norm(a.x), norm(a.y)}; }
static inline B constant_b(C z) { return (B){pack(z.x), pack(z.y)}; }

/* side = 0 for the center, 1 for ordinary sides, and the Gaussian
 * denominator (34 or 42) for a shared first side.
 * Only the final linear model and the guard on u matter. */
static inline int focus_radius(int ix, int iy, Z v, Z b, int m, int side, double A, double weighted,
                               Z *s, double *err) {
    double B = mass(b);
    if (!(B > 0x1p-90 && B < 0x1p90 && mass(v) < 0x1p70))
        return -2;
    Z step = zdiv(v, b);
    double D1 = mass(step);
    if (!(D1 < 0x1p-17))
        return -2;
    /* Round upper bounds for exponential weights up to powers of two.
       No library exp, atan or log rounding assumption is needed. */
    double F, K;
    int shift;
    if (side) {
#ifdef CERTIFIED_ROOTS_PAIRED
        if (side > 1) {
            shift = (int)((side == 42 ? 3.60 : 4.10) * ix / 256. + 5.20) - 4;
            double dist = (double)abs(iy) / 256.;
            int damp =
                dist > .1 ? (int)((side == 42 ? .033 : .041) * (dist - .1) * (dist - .1)) : 0;
            double scaled = ldexp(A, -damp);
            F = ldexp(weighted + scaled, shift - 74);
            K = ldexp(scaled, shift + 17);
        } else
#endif
        {
            shift = (int)(4.5 * ix / 256. + 5.20) - 4;
            double dist = (double)abs(iy) / 256.;
            int damp = dist > .1 ? (int)(.043 * (dist - .1) * (dist - .1)) : 0;
            double scaled = ldexp(A, -damp);
            F = ldexp(weighted + scaled, shift - 74);
            K = ldexp(scaled, shift + 17);
        }
    } else {
#ifdef CERTIFIED_ROOTS_ARC_MIXED
        shift = (int)(3.8 * ix / 256. + 5.20) - 4;
#else
        shift = (int)(6. * ix / 256. + 5.20) - 4;
#endif
        int bin = abs(iy) / 64 + 1;
        double y = (double)bin * .25;
        int alias = -112 + (7 * bin + 3) / 4;
        int curve = (int)(2.4 * y - .087 * y * y) + 1;
        F = ldexp(0x1p-74 * weighted + ldexp(16. * A, alias), shift);
        K = ldexp(16384. * A, shift + curve);
    }
#if defined(CERTIFIED_ROOTS_COMPACT) && !defined(CERTIFIED_ROOTS_RADIAL)
/* Fresh ordinary-precision derivative, compensated function value. */
#ifdef CERTIFIED_ROOTS_PAIRED
    /* Same absolute analysis with less slack, see paired_budget.py. */
    double deriv_error = ldexp(weighted, shift - 30);
#else
    double deriv_error = ldexp(weighted, shift - 28);
#endif
    if (!(16. * deriv_error < B))
        return -3;
    double R = (4. / B) *
               (F * (1. + 16384. * D1) + deriv_error * D1 + 0x1p-46 * mass(v) + 4. * K * D1 * D1);
#else
    double R = (4. / B) * (F * (1. + 16384. * D1) + 0x1p-46 * mass(v) + 4. * K * D1 * D1);
#endif
    if (!(R > 0. && R < 0x1p-17 && 16. * K * R < B && 65536. * F < B))
        return -3;
    *s = step;
    *err = ((side == 42 ? 144. : side == 34 ? 124. : side ? 108. : 56.) / m) * R + 0x1p-82;
    if (!(*err < 0x1p-44))
        return -5;
    return 0;
}

/* The starting estimates do not enter the error calculation. Every
 * updated parameter still has to pass the anchor guard and final disk test. */
static inline W guess_step(const B *buf, int last, W v) {
    W p = top(buf[last]), q = {SPLAT(0.), SPLAT(0.)};
    for (int j = last - 1; j >= 0; --j) {
        q = basic(q, v, p);
        p = basic(p, v, top(buf[j]));
    }
    V f = SPLAT(1.) / (q.x * q.x + q.y * q.y);
    return (W){v.x - (p.x * q.x + p.y * q.y) * f, v.y - (p.y * q.x - p.x * q.y) * f};
}

#ifdef CERTIFIED_ROOTS_ARC_MIXED
#include "arc_mixed.h"
#endif

static int focus_group(const Guess *list, int count, Samples samples, const C *w, int m,
                       const Anchors *tab, const D *filter, double A, double weighted, int side,
                       int shortened, int both, C *out, double *errors) {
    int reach = side == 42 ? WIDE_REACH : side ? STANDARD_REACH : CENTER;
    int last = 2 * reach;
    double rate = side > 1 ? 2. / side : side ? 1. / 16 : 1. / 8;
#ifdef CERTIFIED_ROOTS_PAIRED
    /* All tasks in a symmetric group have one orientation. */
    /* g_rev[j+l] = phase^(j+l) g[-j-l]. Its constant multiplier
     * has modulus one, and phase^l rotates the local variable. */
    int reflected = side > 1 && list[0].reverse;
#endif
    int at[LANES], ix[LANES], iy[LANES];
    double xs[LANES], ys[LANES];
    for (int b = 0; b < LANES; ++b) {
        Guess q = list[b < count ? b : 0];
        if (!(fabs(q.x.x) <= .501 && fabs(q.x.y) <= (side > 1 ? 19.53 : side ? 19.11 : 7.65)))
            return -1;
        at[b] = q.j;
        ix[b] = (int)nearbyint(256. * q.x.x);
        iy[b] = (int)nearbyint(256. * q.x.y);
        if (abs(ix[b]) > QREAL || abs(iy[b]) > QIMAG)
            return -1;
#ifdef CERTIFIED_ROOTS_PAIRED
        if (side > 1) {
            double radial = tab->tilt + (2. * focus_pi.h / 256.) * iy[b];
            if (!(radial >= 47.5 && radial <= 224.5))
                return -1;
        } else
#endif
            if (!(side ? iy[b] >= (shortened ? -2283 : -4891) && iy[b] <= 2283
                       : abs(iy[b]) <= 1960))
            return -1;
        Z dt = {(q.x.x - ix[b] / 256.) * rate, (q.x.y - iy[b] / 256.) * rate};
        Z h = {1., 0.};
        for (int l = 4; l > 0; --l)
            h = (Z){1. + (h.x * dt.x - h.y * dt.y) / l, (h.x * dt.y + h.y * dt.x) / l};
        Z z = mainpart(tab->invy[QIMAG + iy[b]]);
        double mag = tab->invx[QREAL + ix[b]].h;
        Z start = zdiv(h, (Z){mag * z.x, mag * z.y});
#ifdef CERTIFIED_ROOTS_PAIRED
        if (reflected) {
            Z p = mainpart(tab->reverse_phase);
            start = (Z){p.x * start.x - p.y * start.y, p.x * start.y + p.y * start.x};
        }
#endif
        xs[b] = start.x;
        ys[b] = start.y;
    }
    int mirror[LANES] = {0};
    double flip[LANES] = {0};
#ifdef CERTIFIED_ROOTS_PAIRED
    if (reflected)
        for (int b = 0; b < LANES; ++b)
            mirror[b] = (-at[b]) & (m - 1);
#endif
    if (both)
        for (int b = 0; b < LANES; ++b) {
            mirror[b] = (-at[b]) & (m - 1);
            flip[b] = list[b < count ? b : 0].reverse ? .5 : 0.;
        }
    B buf[TERMS];
#if defined(CERTIFIED_ROOTS_ARC_MIXED) && LANES == 8
    int start = (!side && near_filter(buf, samples, at, filter)) ? reach + 1 : -reach;
#else
    int start = -reach;
#endif
    for (int l = start; l <= reach; ++l) {
#ifdef CERTIFIED_ROOTS_ARC_MIXED
        if (!side && abs(l) > ARC_BODY) {
            buf[l + reach] = wing_sample(samples, at, l, filter[abs(l)]);
            continue;
        }
#endif
#ifdef CERTIFIED_ROOTS_PAIRED
        B a = reflected ? nearby_sample(samples, mirror, -l) : nearby_sample(samples, at, l);
#else
        B a = nearby_sample(samples, at, l);
#endif
        if (both) {
            B other = nearby_sample(samples, mirror, -l);
            V rev = loadv(flip), fwd = SPLAT(.5) - rev;
            P re = padd(pby(padd(a.x, other.x), fwd), pby(padd(a.y, other.y), rev));
            P im = padd(pby(psub(a.y, other.y), fwd), pby(psub(other.x, a.x), rev));
            a = renorm((B){re, im});
        }
        P f = pack(filter[abs(l)]);
        buf[l + reach] = (B){pmul(a.x, f), pmul(a.y, f)};
    }
    int skip = 0;
#ifdef CERTIFIED_ROOTS_ARC_MIXED
    if (!side)
        skip = CENTER - 24;
#endif
    W v = {loadv(xs), loadv(ys)}, x = guess_step(buf + skip, last - 2*skip, v);
#ifdef CERTIFIED_ROOTS_SHORT_SWEEP
    /* A short side proposal can end up in the middle refinement grid.
       Repeat the cheap update when the initial correction was large. */
    if (!side) {
        V dx = x.x - v.x, dy = x.y - v.y;
#if LANES == 8
        int again = _mm512_cmp_pd_mask(dx * dx + dy * dy, SPLAT(0x1p-58), _CMP_GT_OQ);
#else
        int again = dx * dx + dy * dy > 0x1p-58;
#endif
        if (again)
            x = guess_step(buf + skip, last - 2*skip, x);
    }
#endif
    memcpy(xs, &x.x, sizeof(V));
    memcpy(ys, &x.y, sizeof(V));
    C inv[LANES], post[LANES];
    for (int i = 0; i < LANES; ++i) {
        inv[i] = scale(tab->invy[QIMAG + iy[i]], tab->invx[QREAL + ix[i]]);
#ifdef CERTIFIED_ROOTS_PAIRED
        if (reflected) {
            C p = tab->reverse_phase;
            inv[i] = mul(inv[i], (C){p.x, neg(p.y)});
        }
#endif
        double re = xs[i] * inv[i].x.h - ys[i] * inv[i].y.h - 1.;
        double im = ys[i] * inv[i].x.h + xs[i] * inv[i].y.h;
        if (!(fabs(re) + fabs(im) < .00055 && fabs(xs[i]) < 2. && fabs(ys[i]) < 2.))
            return -1;
        D shift = tab->outy[QIMAG + iy[i]];
        if (side)
            shift = times(shift, tab->radial);
#ifdef CERTIFIED_ROOTS_COMPACT
        C direction = phase_at(w, at[i], m);
#else
        C direction = w[at[i]];
#endif
        post[i] = mul(direction, scale(tab->outx[QREAL + ix[i]], shift));
    }
    /* Tilted radial bands can lose accuracy near either frequency
     * edge. Always use the compensated predictor in that library. */
#ifndef CERTIFIED_ROOTS_RADIAL
    if (side)
#endif
    {
        /* The trial in a shifted grid can be more ill conditioned than
           the final certified step. Improve it once before measuring. */
        B g = buf[last], d = {pzero(), pzero()};
        for (int j = last - 1; j >= 0; --j) {
            d = hh(d, x, g);
            g = hh(g, x, buf[j]);
        }
        W gp = top(renorm(g)), dp = top(renorm(d));
        V invd = SPLAT(1.) / (dp.x * dp.x + dp.y * dp.y);
        x.x -= (gp.x * dp.x + gp.y * dp.y) * invd;
        x.y -= (gp.y * dp.x - gp.x * dp.y) * invd;
        memcpy(xs, &x.x, sizeof(V));
        memcpy(ys, &x.y, sizeof(V));
        for (int i = 0; i < count; ++i) {
            double re = xs[i] * inv[i].x.h - ys[i] * inv[i].y.h - 1.;
            double im = ys[i] * inv[i].x.h + xs[i] * inv[i].y.h;
            if (!(fabs(re) + fabs(im) < .00055 && fabs(xs[i]) < 2. && fabs(ys[i]) < 2.))
                return -1;
        }
    }
    B g = buf[last];
#if defined(CERTIFIED_ROOTS_COMPACT) && !defined(CERTIFIED_ROOTS_RADIAL)
    W deriv = {SPLAT(0.), SPLAT(0.)};
#ifdef CERTIFIED_ROOTS_ARC_MIXED
    if (!side) {
        g = mixed_center(buf, x, &deriv);
    } else
#endif
    {
        for (int j = last - 1; j >= 0; --j) {
            deriv = basic(deriv, x, top(g));
            g = hh(g, x, buf[j]);
        }
    }
    B d = {{deriv.x, SPLAT(0.)}, {deriv.y, SPLAT(0.)}};
#else
    B d = {pzero(), pzero()};
    for (int j = last - 1; j >= 0; --j) {
        d = hh(d, x, g);
        g = hh(g, x, buf[j]);
    }
#endif
    D rx[LANES], ry[LANES], sx[LANES], sy[LANES];
    part(rx, norm(g.x));
    part(ry, norm(g.y));
    part(sx, norm(d.x));
    part(sy, norm(d.y));
    for (int b = 0; b < count; ++b) {
        int k = list[b].at;
        Z step;
        int rc = focus_radius(ix[b], iy[b], (Z){rx[b].h, ry[b].h}, (Z){sx[b].h, sy[b].h}, m, side,
                              A, weighted, &step, &errors[k]);
        if (rc < 0)
            return rc;
        xs[b] = step.x;
        ys[b] = step.y;
    }
    for (int b = count; b < LANES; ++b)
        xs[b] = ys[b] = 0.;
    B loc = {psum(x.x, -loadv(xs)), psum(x.y, -loadv(ys))};
    B t = renorm(bminus(renorm(product_b(loc, assemble(inv))), constant_b(one())));
    B z = constant_b(tab->series[EXP_TERMS]);
    for (int l = EXP_TERMS - 1; l >= 0; --l)
        z = renorm(bplus(renorm(product_b(z, t)), constant_b(tab->series[l])));
    z = renorm(product_b(assemble(post), z));
    part(rx, z.x);
    part(ry, z.y);
    for (int b = 0; b < count; ++b) {
        Guess u = list[b];
        int k = u.at;
        out[k] = (C){rx[b], ry[b]};
        if (u.reverse)
            out[k] = inverse_c(out[k]);
        if (!(mass(mainpart(out[k])) < 0x1p22 && mass(mainpart(out[k])) > 0x1p-22))
            return -5;
        if (u.pair) {
            out[k + 1] = (C){out[k].x, neg(out[k].y)};
            errors[k + 1] = errors[k];
        }
    }
    return 0;
}
