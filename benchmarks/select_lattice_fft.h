#ifndef POLYROOTS_SELECT_LATTICE_FFT_H
#define POLYROOTS_SELECT_LATTICE_FFT_H

/* FMA and a positive bias round each high product to a fixed binary
 * grid. A common spacing makes addition and subtraction of the large
 * parts exact, even through cancellation. Carry the omitted parts in
 * an ordinary floating-point transform inside the same butterfly.
 * Input and output are normalized pairs, no scaling on the transform.
 */
#ifdef POLYROOTS_HAVE_ARC
#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif

static inline double lat_bias(double sum) {
    int e;
    frexp(sum, &e);
    return ldexp(1.5, e + 1);
}
static inline ArcPair lat_start(ArcPair x, ArcV bias) {
    ArcV a = (x.h + bias) - bias;
    return (ArcPair){a, (x.h - a) + x.l};
}
static inline ArcPair lat_times(ArcPair a, ArcPair w, ArcV bias) {
    ArcV h = arc_fma(a.h, w.h, bias) - bias;
    ArcV d = arc_fma(a.h, w.h, -h);
    return (ArcPair){h, arc_fma(a.h, w.l, arc_fma(a.l, w.h, d))};
}
static inline ArcPair lat_plus(ArcPair a, ArcPair b) { return (ArcPair){a.h + b.h, a.l + b.l}; }
static inline ArcPair lat_minus(ArcPair a, ArcPair b) { return (ArcPair){a.h - b.h, a.l - b.l}; }
static inline ArcVec lat_enter(ArcVec a, ArcV bias) {
    return (ArcVec){lat_start(a.r, bias), lat_start(a.i, bias)};
}
static inline ArcVec lat_finish(ArcVec a) {
    return (ArcVec){arc_sum(a.r.h, a.r.l), arc_sum(a.i.h, a.i.l)};
}
static inline ArcVec lat_rotate(ArcVec a, ArcVec w, ArcV bias) {
    return (ArcVec){lat_minus(lat_times(a.r, w.r, bias), lat_times(a.i, w.i, bias)),
                    lat_plus(lat_times(a.i, w.r, bias), lat_times(a.r, w.i, bias))};
}
static inline ArcVec lat_add(ArcVec a, ArcVec b) {
    return (ArcVec){lat_plus(a.r, b.r), lat_plus(a.i, b.i)};
}
static inline ArcVec lat_sub(ArcVec a, ArcVec b) {
    return (ArcVec){lat_minus(a.r, b.r), lat_minus(a.i, b.i)};
}

/* DIT, input in bit-reversed order. odd=1 gives the half-step grid
 * by using the odd twiddles of twice the length at each level. */
static inline void lat_dit(const ArcPlan *p, ArcArray x, int n, double scale, int odd) {
    ArcV bias = arc_broadcast(scale);
    ArcArray table = odd ? p->odd : p->w;
#if ARC_LANES > 1
    int base = odd ? p->length / 2 : p->length;
    ArcVec t1 = arc_get(table, base);
    for (int i = 0; i < n; i += ARC_LANES) {
        ArcVec a = lat_enter(arc_get(x, i), bias);
        ArcVec b = arc_side(a, 1, 1);
        if (odd) {
            ArcV s = t1.i.h;
            b = (ArcVec){{-s * b.i.h, -s * b.i.l}, {s * b.r.h, s * b.r.l}};
        } else {
            ArcV s = t1.r.h;
            b = (ArcVec){{s * b.r.h, s * b.r.l}, {s * b.i.h, s * b.i.l}};
        }
        arc_put(x, i, lat_add(arc_side(a, 1, 0), b));
    }
    for (int h = 2; h < ARC_LANES; h *= 2) {
        ArcVec w = arc_get(table, base + (h - 1) * ARC_LANES);
        for (int i = 0; i < n; i += ARC_LANES) {
            ArcVec v = arc_get(x, i), a = arc_side(v, h, 0), b = arc_side(v, h, h);
            if (h == 2 && !odd) {
                b = (ArcVec){{b.r.h * w.r.h - b.i.h * w.i.h, b.r.l * w.r.h - b.i.l * w.i.h},
                             {b.i.h * w.r.h + b.r.h * w.i.h, b.i.l * w.r.h + b.r.l * w.i.h}};
            } else
                b = lat_rotate(b, w, bias);
            arc_put(x, i, lat_add(a, b));
        }
    }
#else
    for (int i = 0; i < n; ++i) arc_put(x, i, lat_enter(arc_get(x, i), bias));
#endif
#if defined(POLYROOTS_PRODUCT)
    if (!vi_split(n) || !vi_layers(table, x, n, VI_LATTICE, scale))
#endif
    for (int h = ARC_LANES; h < n; h *= 2) {
        for (int j = 0; j < n; j += 2 * h) {
            for (int k = 0; k < h; k += ARC_LANES) {
                ArcVec a = arc_get(x, j + k);
                ArcVec b = lat_rotate(arc_get(x, j + k + h), arc_get(table, h + k), bias);
                arc_put(x, j + k, lat_add(a, b));
                arc_put(x, j + k + h, lat_sub(a, b));
            }
        }
    }
    for (int i = 0; i < n; i += ARC_LANES) arc_put(x, i, lat_finish(arc_get(x, i)));
}

/* DIF, positive sign, output in bit-reversed order. First digit
 * splitting can be fused with a preceding pointwise product. */
static void lat_dif(const ArcPlan *p, ArcArray x, int n, double scale) {
    ArcV bias = arc_broadcast(scale);
#if defined(POLYROOTS_PRODUCT)
    if (!vi_split(n) || !vi_layers(p->w, x, n, VI_LATTICE_DIF, scale))
#endif
    for (int h = n / 2; h >= ARC_LANES; h /= 2) {
        for (int i = 0; i < n; i += 2 * h) {
            for (int k = 0; k < h; k += ARC_LANES) {
                ArcVec a = arc_get(x, i + k), b = arc_get(x, i + k + h);
                arc_put(x, i + k, lat_add(a, b));
                arc_put(x, i + k + h, lat_rotate(lat_sub(a, b), arc_get(p->w, h + k), bias));
            }
        }
    }
#if ARC_LANES > 1
    ArcV t1 = arc_get(p->w, p->length).r.h;
#if ARC_LANES == 8
    ArcV t2 = _mm512_set_pd(-1., -1., 1., 1., -1., -1., 1., 1.);
    Coeff root = arc_at(p->w, 5);
    ArcVec w = {{_mm512_set_pd(-root.re.h, 0., root.re.h, 1., 1., 1., 1., 1.),
                 _mm512_set_pd(-root.re.l, 0., root.re.l, 0., 0., 0., 0., 0.)},
                {_mm512_set_pd(root.im.h, 1., root.im.h, 0., 0., 0., 0., 0.),
                 _mm512_set_pd(root.im.l, 0., root.im.l, 0., 0., 0., 0., 0.)}};
    ArcV t4 = _mm512_set_pd(-1., -1., -1., -1., 1., 1., 1., 1.);
    for (int i = 0; i < n; i += ARC_LANES) {
        ArcVec v = arc_get(x, i), a = arc_side(v, 4, 0), b = arc_side(v, 4, 4);
        b.r.h *= t4;
        b.r.l *= t4;
        b.i.h *= t4;
        b.i.l *= t4;
        arc_put(x, i, lat_rotate(lat_add(a, b), w, bias));
    }
#else
    ArcV t2 = _mm256_set_pd(-1., -1., 1., 1.);
#endif
    for (int i = 0; i < n; i += ARC_LANES) {
        ArcVec v = arc_get(x, i), a = arc_side(v, 2, 0), b = arc_side(v, 2, 2);
        b.r.h *= t2;
        b.r.l *= t2;
        b.i.h *= t2;
        b.i.l *= t2;
        v = lat_add(a, b);
#if ARC_LANES == 8
#define LAT_TURN(x, y) _mm512_mask_blend_pd(0x88, x, y)
#else
#define LAT_TURN(x, y) _mm256_blend_pd(x, y, 8)
#endif
        v = (ArcVec){{LAT_TURN(v.r.h, -v.i.h), LAT_TURN(v.r.l, -v.i.l)},
                     {LAT_TURN(v.i.h, v.r.h), LAT_TURN(v.i.l, v.r.l)}};
#undef LAT_TURN
        a = arc_side(v, 1, 0);
        b = arc_side(v, 1, 1);
        b.r.h *= t1;
        b.r.l *= t1;
        b.i.h *= t1;
        b.i.l *= t1;
        arc_put(x, i, lat_add(a, b));
    }
#endif
}

#if defined(__clang__)
#pragma clang fp contract(on)
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif
#endif
#endif
