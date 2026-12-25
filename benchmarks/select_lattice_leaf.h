#ifndef POLYROOTS_SELECT_LATTICE_LEAF_H
#define POLYROOTS_SELECT_LATTICE_LEAF_H
#ifdef POLYROOTS_HAVE_ARC
#if ARC_LANES > 1

#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif

/* Each lane has a separate scale. The inputs here are products
 * of two finite coefficient masses, each between 1 and 2^400.
 * Multiplication by 6 after flooring the binary exponent gives
 * precisely 1.5 * 2^(frexp_exponent + 1). */
static inline ArcV lat_head(ArcV x) {
#if ARC_LANES == 8
    __m512i bits = _mm512_set1_epi64(INT64_C(0x7ff0000000000000));
    ArcV a = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(x), bits));
#else
    __m256i bits = _mm256_set1_epi64x(INT64_C(0x7ff0000000000000));
    ArcV a = _mm256_castsi256_pd(_mm256_and_si256(_mm256_castpd_si256(x), bits));
#endif
    return arc_broadcast(6.) * a;
}

/* The accumulated high part includes the bias throughout this dot
 * product. The difference of consecutive high parts is exact. */
static inline ArcPair lat_dot(ArcPair s, ArcPair a, ArcPair b) {
    ArcV t = arc_fma(a.h, b.h, s.h);
    ArcV e = arc_fma(a.h, b.h, s.h - t);
    return (ArcPair){t, s.l + arc_fma(a.h, b.l, arc_fma(a.l, b.h, e))};
}

static inline ArcPair lat_copy(ArcPair a, ArcV bias) {
    ArcV h = bias + a.h;
    return (ArcPair){h, (a.h - (h - bias)) + a.l};
}

static inline ArcPair lat_increment(ArcPair s, ArcPair a) {
    ArcV h = s.h + a.h;
    return (ArcPair){h, s.l + ((a.h - (h - s.h)) + a.l)};
}

enum { LAT_SMALL = 6 };
static int lat_batch_product(const cpx *z, const cpx *lo, int n, int stride, int first, int step,
                             int count, ArcArray out, int begin, int work, ArcV *mass,
                             ArcV *error) {
    if (count <= LAT_SMALL)
        return batch_product(z, lo, n, stride, first, step, count, out, begin, work, mass, error);
    int l = (count + 1) / 2, r = count / 2, W = ARC_LANES;
    int a = work, b = a + l * W, next = b + r * W;
    ArcV ma, mb, ea, eb;
    if (!lat_batch_product(z, lo, n, stride, first, 2 * step, l, out, a, next, &ma, &ea) ||
        !lat_batch_product(z, lo, n, stride, first + step, 2 * step, r, out, b, next, &mb, &eb))
        return 0;
    ArcV bias = lat_head(ma * mb), zero = arc_broadcast(0.);
    ArcVec blank = {{bias, zero}, {bias, zero}};
    for (int k = 0; k < r; ++k) arc_put(out, begin + k * W, blank);
    for (int k = r; k < count; ++k) {
        ArcVec u = arc_get(out, a + (k - r) * W);
        u = (ArcVec){lat_copy(u.r, bias), lat_copy(u.i, bias)};
        if (k >= l) {
            ArcVec v = arc_get(out, b + (k - l) * W);
            u = (ArcVec){lat_increment(u.r, v.r), lat_increment(u.i, v.i)};
        }
        arc_put(out, begin + k * W, u);
    }
    for (int i = 0; i < l; ++i) {
        ArcVec x = arc_get(out, a + i * W);
        for (int j = 0; j < r; ++j) {
            ArcVec y = arc_get(out, b + j * W), q = arc_get(out, begin + (i + j) * W);
            q.r = lat_dot(lat_dot(q.r, x.r, y.r), arc_neg(x.i), y.i);
            q.i = lat_dot(lat_dot(q.i, x.r, y.i), x.i, y.r);
            arc_put(out, begin + (i + j) * W, q);
        }
    }
    ArcV sum = arc_broadcast(1.);
    for (int k = 0; k < count; ++k) {
        ArcVec q = arc_get(out, begin + k * W);
        q.r = arc_sum(q.r.h - bias, q.r.l);
        q.i = arc_sum(q.i.h - bias, q.i.l);
        arc_put(out, begin + k * W, q);
        sum += batch_mag(q);
    }
    *mass = arc_broadcast(ARC_PAD) * sum;
    /* The numbers of terms in these dots form a trapezoid.
     * Sum the linear and quadratic costs using that distribution.
     * The grid-dependent part scales with Delta/(8u) = bias/6. */
    double peak = 2. * (r + 1);
    double linear = peak * (l + 1.);
    double squares = peak * peak * (l - r + 1.) + (4. / 3.) * r * (r + 1.) * (2. * r + 1.);
    double factor = 0x1p-106 * ((4.1 * squares + 29. * linear) / 6.);
    double cross = 0x1p-106 * (3. * peak + 8.);
    *error = arc_broadcast(ARC_PAD) * (ma * eb + mb * ea + ea * eb + arc_broadcast(factor) * bias +
                                       arc_broadcast(cross) * ma * mb + arc_broadcast(0x1p-800));
    return batch_range(*mass) && batch_range(*error);
}

#if defined(__clang__)
#pragma clang fp contract(on)
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif
#endif
#endif
#endif
