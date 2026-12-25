#ifndef POLYROOTS_WIDE_PRODUCT_H
#define POLYROOTS_WIDE_PRODUCT_H

/* Wide coefficient ranges. A separate binary exponent for every
 * coefficient avoids paying thousands of integer bits to add numbers
 * which are comparable locally. Included by arc_check.h.
 */
typedef struct {
    ArcArray c;
    double *scale, *mass, *error, *tr, *ti;
} WideRow;

static WideRow wide_row(double *x, int n) {
    int stride = n + 1 + 2 * ARC_LANES;
    x += ARC_LANES;
    WideRow row = {arc_array(x, stride), x + 4 * stride, x + 5 * stride,
                   x + 6 * stride,       x + 7 * stride, x + 8 * stride};
    for (int k = 1; k <= ARC_LANES; ++k) {
        for (int j = -k; j <= n + k; j += n + 2 * k) {
            arc_set(row.c, j, (Coeff){{0, 0}, {0, 0}});
            row.scale[j] = -0x1p30;
            row.mass[j] = row.error[j] = row.tr[j] = row.ti[j] = 0.;
        }
    }
    return row;
}

/* Exact power of two for x in [-512,0]. The positive error
 * recurrence overestimates any smaller weight, and we charge the
 * clamping error separately to the local additive allowance. */
static inline ArcV wide_power(ArcV x) {
#if ARC_LANES == 8
    return _mm512_scalef_pd(arc_broadcast(1.), arc_maximum(x, arc_broadcast(-512.)));
#elif ARC_LANES == 4
    x = arc_maximum(x, arc_broadcast(-512.));
    __m128i k = _mm256_cvttpd_epi32(x + arc_broadcast(1023.));
    return _mm256_castsi256_pd(_mm256_slli_epi64(_mm256_cvtepi32_epi64(k), 52));
#else
    return ldexp(1., x < -512. ? -512 : (int)x);
#endif
}

#if ARC_LANES == 1
static inline ArcPair wide_add(ArcPair s, ArcPair a, ArcPair b) {
    Pair v = {s.h, s.l};
    add_product(&v, (Pair){a.h, a.l}, (Pair){b.h, b.l});
    return (ArcPair){v.h, v.l};
}
#else
#define wide_add leaf_product
#endif

static inline Coeff wide_scale(Coeff a, double f) {
    return (Coeff){{f * a.re.h, f * a.re.l}, {f * a.im.h, f * a.im.l}};
}

static inline Coeff wide_input(cpx z, int e) {
    return (Coeff){{ldexp(z.re, -e), 0.}, {ldexp(z.im, -e), 0.}};
}

/* Keep approximately equal radii in the same group, especially for
 * roots on a few nearly concentric circles. A cut based on rank alone
 * can separate even a single circle into narrow angular sectors. */
typedef struct {
    cpx z;
    int shift;
} WideRoot;

static int wide_order(int n, const cpx *z, const int *shifts, WideRoot *sorted) {
    Point *v = malloc((size_t)(2 * n) * sizeof(*v));
    if (!v) return 0;
    double rate = n <= 2048 ? 8 : n <= 8192 ? 16 : n <= 20000 ? 32 : 64;
    for (int i = 0; i < n; ++i) {
        /* Sort indices. Keep each unscaled mantissa attached to its
         * exponent, even for roots outside the binary64 range. */
        double radius = log(hypot(z[i].re, z[i].im));
        if (shifts) radius += shifts[i] * 0x1.62e42fefa39efp-1;
        v[i] = (Point){{(double)i, 0.}, nearbyint(rate * radius)};
    }
    by_phase(v, v + n, n);
    for (int lo = 0; lo < n;) {
        int hi = lo + 1;
        while (hi < n && v[hi].phase == v[lo].phase) ++hi;
        for (int i = lo; i < hi; ++i) {
            cpx x = z[(int)v[i].z.re];
            v[i].phase = atan2(x.im, x.re);
        }
        by_phase(v + lo, v + n, hi - lo);
        lo = hi;
    }
    for (int i = 0; i < n; ++i) {
        int j = (int)v[i].z.re;
        sorted[i] = (WideRoot){z[j], shifts ? shifts[j] : 0};
    }
    free(v);
    return 1;
}

static inline double wide_mass(Coeff c) {
    return ARC_PAD *
           (sqrt(c.re.h * c.re.h + c.im.h * c.im.h + 0x1p-840) + (fabs(c.re.l) + fabs(c.im.l)));
}

#include "wide_ranges.h"
#include "wide_fft.h"
#include "wide_third.h"

/* Batch contiguous output coefficients. Every lane has its own
 * largest product exponent. Out-of-range padded products are zero. */
static int wide_diagonals(WideRow v, WideRow a, WideRow b, int l, int r, const WideCut *cut,
                          int precise, int cast) {
    int n = l + r;
    for (int k = 0; k <= n; k += ARC_LANES) {
        int first = k > r ? k - r : 0, last = k + ARC_LANES - 1 < l ? k + ARC_LANES - 1 : l;
        ArcV exponent;
        if (cut) {
            WideCut range = cut[k / ARC_LANES];
            first = range.first;
            last = range.last;
            exponent = arc_load(v.scale + k);
        } else {
            exponent = arc_broadcast(-0x1p30);
            for (int i = first; i <= last; ++i)
                exponent =
                    arc_maximum(exponent, arc_broadcast(a.scale[i]) + arc_load(b.scale + k - i));
        }
        if (precise) {
            arc_store(v.scale + k, exponent);
            wide_precise(v, a, b, k, first, last, cut != NULL);
        } else if (cut && v.error[k]) {
            if (!v.mass[k]) {
                ArcV prop = arc_broadcast(0.);
                for (int i = first; i <= last; ++i) {
                    int j = k - i;
                    ArcV f =
                        wide_power(arc_broadcast(a.scale[i]) + arc_load(b.scale + j) - exponent);
                    ArcV ma = arc_broadcast(a.mass[i]), ea = arc_broadcast(a.error[i]);
                    ArcV mb = arc_load(b.mass + j), eb = arc_load(b.error + j);
                    prop += f * ((ma + ea) * eb + ea * mb);
                }
                arc_store(v.error + k, arc_load(v.error + k) + prop);
            }
        } else {
            ArcVec z = {0};
            ArcV prop = arc_broadcast(0.), sum = arc_broadcast(0.);
            for (int i = first; i <= last; ++i) {
                int j = k - i;
                ArcV f = wide_power(arc_broadcast(a.scale[i]) + arc_load(b.scale + j) - exponent);
                ArcVec p = arc_get(b.c, j);
                p.r.h *= f;
                p.r.l *= f;
                p.i.h *= f;
                p.i.l *= f;
                ArcPair x = {arc_broadcast(a.c.rh[i]), arc_broadcast(a.c.rl[i])};
                ArcPair y = {arc_broadcast(a.c.ih[i]), arc_broadcast(a.c.il[i])};
                z.r = wide_add(wide_add(z.r, x, p.r), arc_neg(y), p.i);
                z.i = wide_add(wide_add(z.i, x, p.i), y, p.r);
                ArcV ma = arc_broadcast(a.mass[i]), ea = arc_broadcast(a.error[i]);
                ArcV mb = arc_load(b.mass + j), eb = arc_load(b.error + j);
                /* Euclidean radii propagate with constant one. The
                 * compensated dot bound uses component sums instead,
                 * hence the factor two multiplying local_factor. */
                prop += f * ((ma + ea) * eb + ea * mb);
                sum += f * (ma * mb);
            }
            ArcV e = prop + sum * arc_broadcast(2 * local_factor(2 * (last - first + 1))) +
                     arc_broadcast(cut ? WIDE_SLACK : 0x1p-420);
            arc_put(v.c, k, (ArcVec){arc_sum(z.r.h, z.r.l), arc_sum(z.i.h, z.i.l)});
            arc_store(v.error + k, e);
            arc_store(v.scale + k, exponent);
        }
        for (int j = k; j < k + ARC_LANES && j <= n; ++j) {
            Coeff c = arc_at(v.c, j);
            double mass = wide_mass(c), error = ARC_PAD * v.error[j];
            if (precise) {
                double tail = fabs(v.tr[j]) + fabs(v.ti[j]);
                if (cast || fabs(v.tr[j]) > 0x1p-103 * fabs(c.re.h) ||
                    fabs(v.ti[j]) > 0x1p-103 * fabs(c.im.h)) {
                    error = ARC_PAD * (error + tail);
                    v.tr[j] = v.ti[j] = 0.;
                } else
                    mass = ARC_PAD * (mass + tail);
            }
            double high = fmax(mass, error);
            if (!(high > 0. && high <= 0x1p24)) return 0;
            int shift;
            frexp(high, &shift);
            double f = ldexp(1., -shift);
            v.scale[j] += shift;
            if (!(fabs(v.scale[j]) < 0x1p26)) return 0;
            if (precise) {
                v.tr[j] *= f;
                v.ti[j] *= f;
            }
            v.mass[j] = mass * f;
            v.error[j] = ARC_PAD * (error * f + 0x1p-420);
            arc_set(v.c, j, wide_scale(c, f));
        }
    }
    for (int j = n + 1; j < n + ARC_LANES; ++j) {
        v.scale[j] = -0x1p30;
        v.error[j] = v.tr[j] = v.ti[j] = 0.;
    }
    /* Every product stays monic, including when the others are tilted. */
    arc_set(v.c, n, (Coeff){{1., 0.}, {0., 0.}});
    v.scale[n] = 0.;
    v.mass[n] = 1.;
    v.error[n] = v.tr[n] = v.ti[n] = 0.;
    return 1;
}

static int wide_join(WideRow v, WideRow a, WideRow b, int l, int r, int precise, int cast) {
    int n = l + r;
    if (n < POLYROOTS_WIDE_MIN) return wide_diagonals(v, a, b, l, r, NULL, precise, cast);
    /* l>=r by construction. Both hulls use the same stack of vertices. */
    int64_t *data = malloc((size_t)(n + 2) * sizeof(*data) + (size_t)(l + 1) * sizeof(int));
    if (!data) return 0;
    int *h = (int *)(data + n + 2);
    WideRange w = {data, data + l + 1, l, r, 0, 0, 0};
    wide_majorant(w.a, h, a.scale, l);
    wide_majorant(w.b, h, b.scale, r);
    WideCut *cut = malloc((size_t)(n / ARC_LANES + 1) * sizeof(*cut));
    if (!cut) {
        free(data);
        return 0;
    }
    memset(v.error, 0, (size_t)(n + 1) * sizeof(*v.error));
    for (int k = 0; k <= n; k += ARC_LANES) {
        v.scale[k] = wide_cut(&w, k);
        int first = w.first;
        for (int d = 1; d < ARC_LANES; ++d) v.scale[k + d] = k + d <= n ? wide_cut(&w, k + d) : 0.;
        cut[k / ARC_LANES] = (WideCut){first, w.last};
    }
    free(data);
    if (!precise) wide_transforms(v, a, b, l, r, cut);
    int ok = wide_diagonals(v, a, b, l, r, cut, precise, cast);
    free(cut);
    return ok;
}

/* Normalize a pair in one step. The middle coefficient is an exact
 * TwoSum except for the explicitly discarded tail of a scale < 2^-512.
 * The two real dots for the constant use one final rounded correction. */
static inline Pair wide_pair_product(double a, double b, double c, double d) {
    double p = a * b, q = c * d;
    Pair s = two_sum(p, q);
    double low = fma(a, b, -p) + fma(c, d, -q);
    return two_sum(s.h, s.l + low);
}

static int wide_pair(WideRow v, const WideRoot *a, const WideRoot *b) {
    int left, right;
    frexp(arc_peak(a->z), &left);
    frexp(arc_peak(b->z), &right);
    double l = left + (double)a->shift, r = right + (double)b->shift;
    double s = fmax(l, r) + 1;
    if (!(fabs(l) < 0x1p26 && fabs(r) < 0x1p26 && fabs(s) < 0x1p26 && fabs(l + r + 1) < 0x1p26))
        return 0;
    cpx x = {ldexp(a->z.re, -left), ldexp(a->z.im, -left)};
    cpx y = {ldexp(b->z.re, -right), ldexp(b->z.im, -right)};
    Coeff c = {wide_pair_product(x.re, y.re, -x.im, y.im),
               wide_pair_product(x.re, y.im, x.im, y.re)};
    double f = -ldexp(1., (int)fmax(l - s, -512.));
    double g = -ldexp(1., (int)fmax(r - s, -512.));
    Coeff line = {two_sum(x.re * f, y.re * g), two_sum(x.im * f, y.im * g)};
    c = wide_scale(c, 0.5);
    arc_set(v.c, 0, c);
    arc_set(v.c, 1, line);
    arc_set(v.c, 2, (Coeff){{1., 0.}, {0., 0.}});
    v.scale[0] = l + r + 1;
    v.scale[1] = s;
    v.scale[2] = 0.;
    v.mass[0] = wide_mass(c);
    v.mass[1] = wide_mass(line);
    v.mass[2] = 1.;
    v.error[0] = 0x1p-101;
    v.error[1] = 0x1p-420;
    v.error[2] = 0.;
    return 1;
}

static int wide_tree(WideRow v, double *work, const WideRoot *z, int n, int stride, int limit,
                     int cast) {
    if (n == 1) {
        int e;
        frexp(arc_peak(z->z), &e);
        Coeff c = wide_input((cpx){-z->z.re, -z->z.im}, e);
        arc_set(v.c, 0, c);
        v.scale[0] = e + (double)z->shift;
        if (!(fabs(v.scale[0]) < 0x1p26)) return 0;
        v.mass[0] = wide_mass(c);
        v.error[0] = 0x1p-420;
        v.tr[0] = v.ti[0] = v.tr[1] = v.ti[1] = 0.;
        arc_set(v.c, 1, (Coeff){{1., 0.}, {0., 0.}});
        v.scale[1] = 0;
        v.mass[1] = 1.;
        v.error[1] = 0.;
        return 1;
    }
    if (n == 2 && limit < 2) return wide_pair(v, z, z + stride);
    int l = (n + 1) / 2, r = n / 2;
    WideRow a = wide_row(work, l);
    work += 9 * (l + 1 + 2 * ARC_LANES);
    WideRow b = wide_row(work, r);
    work += 9 * (r + 1 + 2 * ARC_LANES);
    return wide_tree(a, work, z, l, 2 * stride, limit, n > limit) &&
           wide_tree(b, work, z + stride, r, 2 * stride, limit, n > limit) &&
           wide_join(v, a, b, l, r, n <= limit, cast);
}

static int wide_compare(WideRow row, int n, const cpx *a, const int *hull, int top,
                        double tolerance, PolyRootsBounds *bounds) {
    int lead;
    frexp(arc_peak(a[n]), &lead);
    Coeff h = wide_input(a[n], lead);
    double den = 0., num = 0., worst = 0.;
    int reject = 0;
    for (int k = 0; k <= n; ++k) {
        int power = lead + (int)row.scale[k];
        int level = power > hull[k] + 1 ? power : hull[k] + 1;
        if (level > hull[k] + 180) return 0;
        double f = ldexp(1., power - level);
        Coeff c = wide_scale(arc_at(row.c, k), f);
        cpx target = {ldexp(a[k].re, -level), ldexp(a[k].im, -level)};
        double v = arc_residual(h, c, target, ARC_UPPER);
        double cost = row.error[k] + 2 * local_factor(2) * row.mass[k];
        double margin = size1(h) * (cost * f + 0x1p-415) + 0x1p-410;
        double err = v + margin;
#ifndef POLYROOTS_NO_ARC_REJECTION
        /* A component height is rounded down before building the
         * log hull, and the interpolated height is floored once more.
         * Thus 8 times this power bounds the actual envelope above. */
        double upper = ldexp(8., hull[k] - level);
        if (!reject && err > tolerance * upper &&
            arc_residual(h, c, target, ARC_LOWER) > ARC_PAD * (tolerance * upper + margin))
            reject = 1;
#endif
        if (!isfinite(err)) return 0;
        double lower = fmax(arc_peak(target), ldexp(1., hull[k] - level));
        worst = fmax(worst, err / lower);
        double scaled = ldexp(err, level - top);
        double x = ldexp(a[k].re, -top), y = ldexp(a[k].im, -top);
        num += scaled * scaled;
        den += x * x + y * y;
    }
    double nb = ARC_PAD * sqrt(num / den) + 0x1p-400;
    double eb = ARC_PAD * worst + 0x1p-400;
    if (!(nb <= tolerance && eb <= tolerance) && !reject) return ARC_UNDECIDED;
    *bounds = (PolyRootsBounds){nb, eb, -9, -9};
    return reject ? ARC_REJECT : ARC_ACCEPT;
}

static int wide_product_scaled(int n, const cpx *a, const cpx *z, const int *shifts, double tol,
                               PolyRootsBounds *out) {
    if (n > 32768) return 0;
    int top;
    double high = 0;
    for (int i = 0; i <= n; ++i) high = fmax(high, arc_peak(a[i]));
    frexp(high, &top);
    int bottom, bits;
    frexp(fmin(arc_peak(a[n]), arc_peak(a[0])), &bottom);
    frexp(tol, &bits);
    /* Use the direct tree only while n is O(b + endpoint spread). */
    /* Prefer hierarchical samples on long, low-contrast lists. */
    int multiple = top - bottom >= 192 ? 128 : 64;
    if (n > multiple * (top - bottom + 18 - bits)) return 0;
    int *hull = malloc((size_t)(n + 1) * sizeof(*hull));
    double *data = malloc((size_t)9 * (3 * n + 128 * ARC_LANES) * sizeof(double));
    WideRoot *ordered = malloc((size_t)n * sizeof(*ordered));
    int ok = 0;
    if (data && ordered && hull && polyroots_hull_floors(n, a, hull)) {
        WideRow v = wide_row(data, n);
        if (wide_order(n, z, shifts, ordered)) {
            /* Start with two limbs except on very long products. A
             * wider base may contain the error accumulated across
             * many levels of coefficientwise absolute values. */
#ifdef POLYROOTS_DIRECT_WIDE
            int limit = 0, passes = 1;
#else
            int limit = n <= 8192 ? 0 : n <= 20000 ? 64 : 128;
            int passes = n < 4096 ? 1 : 2;
#endif
            double *work = data + 9 * (n + 1 + 2 * ARC_LANES);
            for (int pass = 0; pass < passes; ++pass) {
                if (!wide_tree(v, work, ordered, n, 1, limit, 1)) break;
                ok = wide_compare(v, n, a, hull, top, tol, out);
                if (ok != ARC_UNDECIDED) break;
                limit = n <= 20000 ? 1024 : 4096;
            }
        }
    }
    free(hull);
    free(data);
    free(ordered);
    return ok;
}

static int wide_product(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *out) {
    return wide_product_scaled(n, a, z, NULL, tol, out);
}
#endif
