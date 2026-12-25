#ifndef POLYROOTS_ARC_DIF_H
#define POLYROOTS_ARC_DIF_H

/* Send a product back to coefficient space without a permutation.
 * DIF is the transpose of DIT. The outputs, including the stored low
 * limbs, are in the order expected by the next half-step transform. */
static void arc_dif(const ArcPlan *p, ArcArray x, int m) {
#if defined(POLYROOTS_PRODUCT)
    if (!vi_split(m) || !vi_layers(p->w, x, m, VI_DIF, 0.))
#endif
    for (int h = m / 2; h >= ARC_LANES; h /= 2) {
        for (int i = 0; i < m; i += 2 * h) {
            for (int k = 0; k < h; k += ARC_LANES) {
                ArcVec a = arc_get(x, i + k), b = arc_get(x, i + k + h);
                ArcVec u = {arc_lazy(a.r, b.r), arc_lazy(a.i, b.i)};
                ArcVec v = {arc_lazy(a.r, arc_neg(b.r)), arc_lazy(a.i, arc_neg(b.i))};
                arc_put(x, i + k, u);
                arc_put(x, i + k + h, arc_rotate(v, arc_get(p->w, h + k)));
            }
        }
    }
#if ARC_LANES > 1
    ArcV t1 = arc_get(p->w, p->length).r.h;
#if ARC_LANES == 8
    ArcV t2 = _mm512_set_pd(-1., -1., 1., 1., -1., -1., 1., 1.);
    Coeff r = arc_at(p->w, 5);
    ArcVec w = {{_mm512_set_pd(-r.re.h, 0., r.re.h, 1., 1., 1., 1., 1.),
                 _mm512_set_pd(-r.re.l, 0., r.re.l, 0., 0., 0., 0., 0.)},
                {_mm512_set_pd(r.im.h, 1., r.im.h, 0., 0., 0., 0., 0.),
                 _mm512_set_pd(r.im.l, 0., r.im.l, 0., 0., 0., 0., 0.)}};
    ArcV t4 = _mm512_set_pd(-1., -1., -1., -1., 1., 1., 1., 1.);
    for (int i = 0; i < m; i += ARC_LANES) {
        ArcVec v = arc_get(x, i), a = arc_side(v, 4, 0), b = arc_side(v, 4, 4);
        b.r.h *= t4;
        b.r.l *= t4;
        b.i.h *= t4;
        b.i.l *= t4;
        v = (ArcVec){arc_lazy(a.r, b.r), arc_lazy(a.i, b.i)};
        arc_put(x, i, arc_rotate(v, w));
    }
#else
    ArcV t2 = _mm256_set_pd(-1., -1., 1., 1.);
#endif
    for (int i = 0; i < m; i += ARC_LANES) {
        ArcVec v = arc_get(x, i), a = arc_side(v, 2, 0), b = arc_side(v, 2, 2);
        b.r.h *= t2;
        b.r.l *= t2;
        b.i.h *= t2;
        b.i.l *= t2;
        v = (ArcVec){arc_lazy(a.r, b.r), arc_lazy(a.i, b.i)};
        /* Lane 3 in each quartet has twiddle i. */
#if ARC_LANES == 8
#define ARC_TURN(x, y) _mm512_mask_blend_pd(0x88, x, y)
#else
#define ARC_TURN(x, y) _mm256_blend_pd(x, y, 8)
#endif
        v = (ArcVec){{ARC_TURN(v.r.h, -v.i.h), ARC_TURN(v.r.l, -v.i.l)},
                     {ARC_TURN(v.i.h, v.r.h), ARC_TURN(v.i.l, v.r.l)}};
#undef ARC_TURN
        a = arc_side(v, 1, 0);
        b = arc_side(v, 1, 1);
        b.r.h *= t1;
        b.r.l *= t1;
        b.i.h *= t1;
        b.i.l *= t1;
        arc_put(x, i, (ArcVec){arc_lazy(a.r, b.r), arc_lazy(a.i, b.i)});
    }
#endif
}

/* When n>=m only the low coefficients at indices 0..n-m need
 * alias repair. The higher coefficients live after the m slots. */
static inline Coeff arc_coeff(const ArcPlan *p, const ArcNode *a, int k) {
    if (!a->folded.rh || k >= a->len) return a->c[k];
    int step = p->length / a->len;
    return arc_at(a->folded, p->reverse[k * step]);
}

static inline Coeff arc_minus(Coeff v, Coeff t) {
    Pair x = two_sum(v.re.h, -t.re.h), y = two_sum(v.im.h, -t.im.h);
    return (Coeff){two_sum(x.h, x.l + (v.re.l - t.re.l)), two_sum(y.h, y.l + (v.im.l - t.im.l))};
}

/* Interleave the half grids in angular order. */
static inline void arc_interleave(double *dst, const double *a, const double *b, int h) {
    for (int i = 0; i < h; i += ARC_LANES) {
#if ARC_LANES == 8
        ArcV x = arc_load(a + i), y = arc_load(b + i);
        arc_store(dst + 2 * i,
                  _mm512_permutex2var_pd(x, _mm512_set_epi64(11, 3, 10, 2, 9, 1, 8, 0), y));
        arc_store(dst + 2 * i + 8,
                  _mm512_permutex2var_pd(x, _mm512_set_epi64(15, 7, 14, 6, 13, 5, 12, 4), y));
#elif ARC_LANES == 4
        ArcV x = arc_load(a + i), y = arc_load(b + i);
        ArcV u = _mm256_unpacklo_pd(x, y), v = _mm256_unpackhi_pd(x, y);
        arc_store(dst + 2 * i, _mm256_permute2f128_pd(u, v, 0x20));
        arc_store(dst + 2 * i + 4, _mm256_permute2f128_pd(u, v, 0x31));
#else
        dst[2 * i] = a[i];
        dst[2 * i + 1] = b[i];
#endif
    }
}

static int arc_measure_folded(const ArcPlan *p, ArcNode *a) {
    int m = a->len;
    double sum = 0., squares = 0., second = 0.;
    ArcV S = arc_broadcast(0.), Q = S, R = S;
    double blocks[ARC_LANES];
    for (int k = 0; k < ARC_LANES; ++k) blocks[k] = p->reverse[k * (p->length / m)] - 0.5 * a->n;
    ArcV B = arc_load(blocks);
    int step = p->length / m;
    for (int k = 0; k < m; k += ARC_LANES) {
        ArcVec c = arc_get(a->folded, k);
        ArcV v = arc_square_root(c.r.h * c.r.h + c.i.h * c.i.h) +
                 (arc_unsigned(c.r.l) + arc_unsigned(c.i.l)) + arc_broadcast(0x1p-480);
        ArcV d = B + arc_broadcast(p->reverse[k * step]);
        S += v;
        Q += v * v;
        R += d * d * v;
    }
#if ARC_LANES > 1
    for (int k = 0; k < ARC_LANES; ++k) {
        sum += S[k];
        squares += Q[k];
        second += R[k];
    }
#else
    sum = S;
    squares = Q;
    second = R;
#endif
    for (int k = m; k <= a->n; ++k) {
        Coeff z = a->c[k];
        double v =
            sqrt(z.re.h * z.re.h + z.im.h * z.im.h) + (fabs(z.re.l) + fabs(z.im.l)) + 0x1p-480;
        double d = k - 0.5 * a->n;
        sum += v;
        squares += v * v;
        second += d * d * v;
    }
    a->sum = sum * ARC_PAD;
    a->norm = (sqrt(squares) + ARC_DUST) * ARC_PAD;
    a->second = second * ARC_PAD;
    return a->sum <= ARC_LIMIT;
}

#endif
