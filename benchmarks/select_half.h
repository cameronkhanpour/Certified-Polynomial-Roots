#ifndef POLYROOTS_SELECT_HALF_H
#define POLYROOTS_SELECT_HALF_H
/* Reflection of one product instead of building two. In addition
 * to conjugate pairs this permits a small number of real factors.
 * A proposal may be symmetrized before this check. An external
 * list must match exactly and cannot be changed. */
#ifdef POLYROOTS_HAVE_ARC
#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif

enum { HALF_REAL_MAX = 32 };

/* Projected output remains separate from the caller until certified.
 * The nonreal subarray is angle ordered. Taking alternate entries
 * chooses one representative from each exact conjugate pair. */
static int half_points(int n, const cpx *z, cpx *out, cpx *half, cpx *axis) {
    Point *v = malloc((size_t)2 * n * sizeof(*v));
    if (!v) return -1;
    for (int i = 0; i < n; ++i) {
        if (!in_range(z[i].re) || !in_range(z[i].im) || !arc_peak(z[i])) {
            free(v);
            return -1;
        }
        v[i] = (Point){z[i], cheap_phase(z[i])};
    }
    Point *sorted = phase_order(v, n);
    int r = 0, l = 0;
    for (int i = 0; i < n; ++i) {
        cpx x = sorted[i].z;
        if (out && mirror_axis(x)) x.im = 0.;
        if (x.im) half[l++] = x;
        else {
            if (r == HALF_REAL_MAX || !x.re) {
                free(v);
                return -1;
            }
            axis[r++] = x;
        }
    }
    free(v);
    if (l & 1) return -1;
    for (int j = 0; j < l / 2; ++j) {
        int k = l - 1 - j;
        cpx x = half[j];
        if (mirror_equal(x, half[k])) continue;
        /* Equal angles can correspond to different radii. Try a
         * bounded number of other partners before declining. */
        int best = k;
        double distance = INFINITY;
        for (int b = k; b >= l / 2 && b >= k - 4; --b) {
            double diff = fabs(x.re - half[b].re) + fabs(x.im + half[b].im);
            if (diff < distance) {
                best = b;
                distance = diff;
            }
        }
        cpx y = half[best];
        half[best] = half[k];
        if (!mirror_equal(x, y)) {
            if (!out || !(distance <= 0x1p-40 * arc_peak(x))) return -1;
            x = (cpx){.5 * x.re + .5 * y.re, .5 * x.im - .5 * y.im};
            if (!x.im || !in_range(x.re) || !in_range(x.im)) return -1;
            half[j] = x;
            y = (cpx){x.re, -x.im};
        }
        half[k] = y;
    }
    if (out) {
        memcpy(out, half, (size_t)l * sizeof(*half));
        memcpy(out + l, axis, (size_t)r * sizeof(*axis));
    }
    for (int j = 0; j < l / 2; ++j) half[j] = half[2 * j];
    return r;
}

static inline ArcV half_reverse(ArcV x) {
#if ARC_LANES == 8
    return _mm512_permutexvar_pd(_mm512_set_epi64(0, 1, 2, 3, 4, 5, 6, 7), x);
#elif ARC_LANES == 4
    return _mm256_permute4x64_pd(x, 0x1b);
#else
    return x;
#endif
}

static inline ArcVec half_conj_reverse(ArcArray a, int i) {
    ArcVec x = arc_get(a, i);
    return (ArcVec){{half_reverse(x.r.h), half_reverse(x.r.l)},
                    {-half_reverse(x.i.h), -half_reverse(x.i.l)}};
}

static inline ArcV half_size(ArcVec z) {
    return arc_unsigned(z.r.h) + arc_unsigned(z.r.l) + arc_unsigned(z.i.h) + arc_unsigned(z.i.l);
}

/* Compute the first m+1 samples of R H conj(H), with conj acting
 * on coefficients. Include both real axes. For arcs on H a closed
 * interval and its reversed image cover the mirrored endpoints. */
static int half_samples(const ArcPlan *plan, const ArcNode *h, const cpx *axis, int r,
                        ArcNode *result) {
    ArcArray x = plan->x, y = plan->y;
    int M = plan->length, m = M / 2;
    int ratio = M / h->intervals;
    double R = 1.;
    for (int k = 0; k < r; ++k) R *= 1. + fabs(axis[k].re);
    if (!(R <= 0x1p84)) return 0;
    /* A lattice row can carry a cached even grid with its own
     * RMS enclosure. Pay sqrt(M) times that error at each point. */
    double rms = lat_forward(plan, h, x, M);
    ArcV radius = arc_broadcast(ARC_PAD * sqrt((double)M) * rms + ARC_DUST);
    ArcV noise = arc_broadcast(0x1p-91);
    ArcV zero = arc_broadcast(0.);
    ArcV largest = zero;
    for (int j = 0; j <= m; j += ARC_LANES) {
        ArcVec a = arc_get(x, j), b;
        if (j) b = half_conj_reverse(x, M - j - ARC_LANES + 1);
        else {
            /* Put the cyclic seam in a separate vector. */
            for (int i = 0; i < ARC_LANES; ++i)
                arc_set(plan->z, i, mirror_coeff(arc_at(x, (-i) & (M - 1))));
            b = arc_get(plan->z, 0);
        }
        ArcV ea = arc_children(h->error, j, ratio) + radius;
        ArcV eb = half_reverse(arc_children(h->error, M - j - ARC_LANES, ratio)) + radius;
        ArcVec product = arc_times(a, b);
        ArcV A = half_size(a), B = half_size(b);
        ArcV e = (A + ea) * eb + B * ea;
        ArcV factor = arc_broadcast(1.), bound = zero;
        if (r) {
            ArcVec w = arc_get(plan->w, j == m ? m : m + j);
            if (j == m) {
                w.r = arc_neg(w.r);
                w.i = arc_neg(w.i);
            }
            ArcVec q = {arc_add(w.r, (ArcPair){arc_broadcast(-axis[0].re), zero}), w.i};
            bound = noise * arc_broadcast(1. + fabs(axis[0].re));
            ArcV mag = half_size(q);
            for (int k = 1; k < r; ++k) {
                ArcVec t = {arc_add(w.r, (ArcPair){arc_broadcast(-axis[k].re), zero}), w.i};
                ArcV f = half_size(t);
                /* One twiddle subtraction and one multiplication,
                 * both paid from 2^-91 times the inputs. */
                bound = arc_broadcast(ARC_PAD) *
                        (bound * f + (mag + bound) * noise * arc_broadcast(1. + fabs(axis[k].re)) +
                         arc_broadcast(ARC_DUST));
                q = arc_times(q, t);
                mag = half_size(q);
            }
            factor = half_size(q);
            product = arc_times(product, q);
        }
        /* budget also covers pointwise multiplication of the three
         * approximate terms. Use the actual |R| estimate for inherited
         * error, including for samples near +1 and -1. */
        ArcV budget = bound + noise * factor;
        ArcV error = arc_broadcast(ARC_PAD) *
                     (factor * e + budget * ((A + ea) * (B + eb)) + arc_broadcast(ARC_DUST));
        if (!arc_in_range(error)) return 0;
        arc_store(result->error + j, error);
        largest = arc_maximum(largest, half_size(product));
        arc_put(y, j, product);
    }
    for (int j = m + 1; j < M; ++j) result->error[j] = result->error[M - j];
    /* At both fixed samples the exact result is real. */
    y.ih[0] = y.il[0] = y.ih[m] = y.il[m] = 0.;
    double peak;
#if ARC_LANES > 1
    peak = largest[0];
    for (int k = 1; k < ARC_LANES; ++k) peak = fmax(peak, largest[k]);
#else
    peak = largest;
#endif
    if (!(peak <= 0x1p130)) return 0;
    result->uniform = result->residual = 0x1p-82 * peak + ARC_DUST;
    return 1;
}

/* Recover coefficients of one real polynomial with one complex
 * transform of size M/2. E + i O packs its even and odd parts.
 * Use conj(E + i O) = conj(E) - i conj(O) as input to the positive
 * transform, without the common division by 2. */
static void half_inverse(const ArcPlan *plan, ArcNode *result) {
    int M = plan->length, m = M / 2, n = result->n;
    ArcArray y = plan->y, x = plan->x;
    for (int j = 0; j < m; j += ARC_LANES) {
        ArcVec a = arc_get(y, j), b = half_conj_reverse(y, m - j - ARC_LANES + 1);
        ArcVec minus = {arc_add(a.r, arc_neg(b.r)), arc_add(a.i, arc_neg(b.i))};
        minus.i = arc_neg(minus.i);
        ArcVec odd = arc_times(minus, arc_get(plan->w, m + j));
        ArcVec v = {arc_add(arc_add(a.r, b.r), odd.i), arc_neg(arc_add(arc_add(a.i, b.i), odd.r))};
        arc_put(x, j, v);
    }
    arc_dif(plan, x, m);
    double scale = 1. / M;
    for (int i = 0; i < n && i < M; i += 2) {
        int j = plan->reverse[i];
        result->c[i] = (Coeff){two_sum(x.rh[j] * scale, x.rl[j] * scale), {0., 0.}};
        result->c[i + 1] = (Coeff){two_sum(-x.ih[j] * scale, -x.il[j] * scale), {0., 0.}};
    }
    Coeff one = {{1., 0.}, {0., 0.}};
    if (n >= M) {
        /* A unit can alias into a very small sample result, even
         * when all the samples vanish. Pay an absolute allowance. */
        double charge = 0x1p-94 * (size1(result->c[n - M]) + 1.);
        result->uniform = result->residual = ARC_PAD * (result->uniform + charge);
        result->c[n - M] = arc_minus(result->c[n - M], one);
    }
    result->c[n] = one;
}

/* If n=M+t with 1<=t<=16, recover the t nonleading high
 * coefficients independently and subtract their cyclic aliases.
 * The mean arc error bounds every coefficient of H by Cauchy. */
static int half_unwrap(const ArcPlan *plan, const ArcNode *h, const cpx *axis, int r,
                       ArcNode *result) {
    int M = plan->length, n = result->n, t = n - M;
    if (t < 1) return 1;
    if (t > ARC_WRAP) return 0;
    double mean = 0.;
    for (int i = 0; i < h->intervals; ++i) mean += h->error[i];
    mean = ARC_PAD * (mean / h->intervals + ARC_DUST);
    ArcEdge a[ARC_EDGE], b[ARC_EDGE], ab[ARC_EDGE], v[ARC_EDGE], q[ARC_EDGE];
    for (int j = 0; j <= t; ++j) {
        Coeff x = arc_coeff(plan, h, h->n - j);
        a[j] = (ArcEdge){x, ARC_PAD * size1(x) + ARC_DUST, j ? mean : 0.};
        b[j] = a[j];
        b[j].z = mirror_coeff(x);
    }
    if (!arc_direct(ab, a, b, t, t, t + 1, ARC_LIMIT, ARC_DUST)) return 0;
    ArcEdge *edge = ab;
    if (r) {
        if (!arc_edge(q, axis, NULL, r, 1, t + 1, 1) ||
            !arc_direct(v, ab, q, t, r, t + 1, ARC_LIMIT, ARC_DUST))
            return 0;
        edge = v;
    }
    double unit = 0., res = 0.;
    for (int j = 1; j <= t; ++j) {
        int i = t - j;
        Coeff x = result->c[i];
        double e = edge[j].err + 0x1p-94 * (size1(x) + edge[j].mag) + ARC_DUST;
        unit = fmax(unit, e);
        res += 2. * e;
        result->c[n - j] = edge[j].z;
        result->c[i] = arc_minus(x, edge[j].z);
    }
    result->uniform = ARC_PAD * (result->uniform + unit);
    result->residual = ARC_PAD * (result->residual + res);
    return result->residual <= ARC_LIMIT;
}

static int half_check(int n, const cpx *a, const cpx *z, cpx *projected, double tol,
                      PolyRootsBounds *out) {
    if (n < 384 || n > ARC_MAX || !a || !z || !out || !(tol > 0. && tol < 1.)) return 0;
    if (fegetround() != FE_TONEAREST) return 0;
    volatile double tiny = DBL_MIN;
    volatile double sub = tiny * .5;
    if (sub * 2 != tiny) return 0;
    if (!(arc_peak(a[0]) >= 0x1p-96 && arc_peak(a[n]) >= 0x1p-96)) return 0;
    for (int i = 0; i <= n; ++i)
        if (a[i].im || !in_range(a[i].re)) return 0;
    cpx axis[HALF_REAL_MAX];
    cpx *half = malloc((size_t)n * sizeof(*half));
    if (!half) return 0;
    int r = half_points(n, z, projected, half, axis);
    int ok = 0, M = arc_length(n);
    ArcPlan plan = {0};
    ArcNode h, c;
    if (r < 0 || !arc_plan(&plan, M, 1, 1)) goto done;
#if defined(POLYROOTS_PRODUCT)
    if (!vi_tree(&plan, &h, half, NULL, (n - r) / 2, 0, 1, NULL)) goto clear;
#else
    if (!lat_tree(&plan, &h, half, NULL, (n - r) / 2, 1, 0)) goto clear;
#endif
    if (arc_node(&c, n, M, 0)) {
        if (half_samples(&plan, &h, axis, r, &c)) {
            half_inverse(&plan, &c);
            if (half_unwrap(&plan, &h, axis, r, &c) && arc_measure(&c) &&
                arc_compare(&c, a, projected ? projected : z, NULL, tol, out) == ARC_ACCEPT) {
                ok = 1;
                out->first_bits = -21;
                out->last_bits = r;
            }
        }
        free(c.c);
    }
    free(h.c);
clear:
    free(plan.data);
    free(plan.reverse);
done:
    free(half);
    return ok;
}
#if defined(__clang__)
#pragma clang fp contract(on)
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif
#endif
#endif
