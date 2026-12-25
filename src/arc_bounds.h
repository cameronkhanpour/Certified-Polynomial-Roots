#ifndef POLYROOTS_ARC_BOUNDS_H
#define POLYROOTS_ARC_BOUNDS_H
/* Consecutive arcs are independent. The registers below hold endpoint
 * moduli and error bounds in increasing angular order, including the
 * last arc which shares the first sample. All scalar and vector paths
 * use the same nonnegative recurrence. */
#if ARC_LANES == 8
#define arc_maximum _mm512_max_pd
#define arc_minimum _mm512_min_pd
#define arc_square_root _mm512_sqrt_pd
static inline ArcV arc_unsigned(ArcV x) {
    return _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(x),
            _mm512_set1_epi64(0x7fffffffffffffffLL)));
}
static inline ArcV arc_neighbor(ArcV a, ArcV b) {
    return _mm512_permutex2var_pd(a,_mm512_set_epi64(8,7,6,5,4,3,2,1),b);
}
static inline int arc_in_range(ArcV x) {
    return _mm512_cmp_pd_mask(x,arc_broadcast(ARC_LIMIT),_CMP_LE_OQ)==255;
}
#elif ARC_LANES == 4
#define arc_maximum _mm256_max_pd
#define arc_minimum _mm256_min_pd
#define arc_square_root _mm256_sqrt_pd
static inline ArcV arc_unsigned(ArcV x) {
    return _mm256_andnot_pd(_mm256_set1_pd(-0.),x);
}
static inline ArcV arc_neighbor(ArcV a, ArcV b) {
    return _mm256_blend_pd(_mm256_permute4x64_pd(a,0x39),_mm256_permute4x64_pd(b,0),8);
}
static inline int arc_in_range(ArcV x) {
    return _mm256_movemask_pd(_mm256_cmp_pd(x,arc_broadcast(ARC_LIMIT),_CMP_LE_OQ))==15;
}
#else
#define arc_maximum fmax
#define arc_minimum fmin
#define arc_square_root sqrt
#define arc_unsigned fabs
static inline ArcV arc_neighbor(ArcV a, ArcV b) { (void)a; return b; }
static inline int arc_in_range(ArcV x) { return x<=ARC_LIMIT; }
#endif

static inline ArcV arc_children(const double *e, int j, int ratio) {
    /* Only 1, 2, 4 and larger powers of two can occur. Read exactly
     * the needed number of distinct cells, also for a one-arc leaf. */
    if (ratio==1) return arc_load(e+j);
#if ARC_LANES == 8
    if (ratio==2) {
        __m512d h = _mm512_castpd256_pd512(_mm256_loadu_pd(e+(j>>1)));
        return _mm512_permutexvar_pd(_mm512_set_epi64(3,3,2,2,1,1,0,0),h);
    }
    if (ratio==4) {
        __m512d h = _mm512_castpd128_pd512(_mm_loadu_pd(e+(j>>2)));
        return _mm512_permutexvar_pd(_mm512_set_epi64(1,1,1,1,0,0,0,0),h);
    }
#elif ARC_LANES == 4
    if (ratio==2) {
        __m256d h = _mm256_castpd128_pd256(_mm_loadu_pd(e+(j>>1)));
        return _mm256_permute4x64_pd(h,0x50);
    }
#endif
    return arc_broadcast(e[j/ratio]);
}

static inline ArcV arc_moduli(ArcArray a, const double *samples, int j) {
    if (samples) return arc_load(samples+j);
    ArcVec p = arc_get(a,j);
    return arc_square_root(p.r.h*p.r.h+p.i.h*p.i.h)
               +arc_unsigned(p.r.l)+arc_unsigned(p.i.l);
}

static double arc_transform_peak(ArcArray a, int m) {
    ArcV v = arc_broadcast(0.);
    for (int i = 0; i < m; i += ARC_LANES) {
        ArcVec z = arc_get(a,i);
        ArcV sum = arc_unsigned(z.r.h)+arc_unsigned(z.i.h)
                  +arc_unsigned(z.r.l)+arc_unsigned(z.i.l);
        v = arc_maximum(v,sum);
    }
#if ARC_LANES > 1
    double high = v[0];
    for (int k = 1; k < ARC_LANES; ++k) high = fmax(high,v[k]);
    return high;
#else
    return v;
#endif
}

static int arc_transport(ArcNode *c, const ArcNode *a, const ArcNode *b,
                         ArcArray x, ArcArray y, const double *left, const double *right,
                         double da, double db, double local) {
    int grid = c->intervals;
    int ra = grid/a->intervals, rb = grid/b->intervals;
    /* left may equal c->error. In that case read the next block of
     * samples before overwriting the current block and retain the seam. */
    ArcV first = arc_moduli(x,left,0), second = arc_moduli(y,right,0);
    ArcV va = first, vb = second;
    for (int j = 0; j < grid; j += ARC_LANES) {
        int k = j+ARC_LANES;
        ArcV wa = k<grid ? arc_moduli(x,left,k) : first;
        ArcV wb = k<grid ? arc_moduli(y,right,k) : second;
        ArcV sa = arc_maximum(va,arc_neighbor(va,wa)) + arc_broadcast(da);
        ArcV sb = arc_maximum(vb,arc_neighbor(vb,wb)) + arc_broadcast(db);
        sa = arc_minimum(sa,arc_broadcast(a->sum));
        sb = arc_minimum(sb,arc_broadcast(b->sum));
        ArcV ea = arc_children(a->error,j,ra), eb = arc_children(b->error,j,rb);
        ArcV e = arc_broadcast(ARC_PAD)*((sa+ea)*eb+sb*ea+arc_broadcast(local));
        if (!arc_in_range(e)) return 0;
        arc_store(c->error+j,e);
        va = wa;
        vb = wb;
    }
    return 1;
}

/* Interpolate on the multiplication grid or the denser error grid.
 * On [j,j+1] enclose the demodulated function by interpolation at the
 * nearest 2p nodes and an explicit derivative remainder. The weights
 * below bound the absolute Lagrange basis over the *whole* interval.
 */
#define ARC_RADIUS 16
static int arc_interpolate(const ArcPlan *p, ArcNode *c, const ArcNode *a, const ArcNode *b,
                           ArcArray x, ArcArray y, double da, double db, double local,
                           const double *m0, const double *m1) {
    int m = c->intervals, ra = m/a->intervals, rb = m/b->intervals;
    /* The inverse workspace is free until this function returns. Use
     * each pair of adjacent streams as one padded row, m+2p <= 2m. */
    double *left = p->z.rh+ARC_RADIUS, *right = p->z.ih+ARC_RADIUS;
    for (int j = 0; j < m; j += ARC_LANES) {
        arc_store(left+j,arc_moduli(x,m0,j));
        arc_store(right+j,arc_moduli(y,m1,j));
    }
    for (int j = 0; j < ARC_RADIUS; ++j) {
        left[-j-1] = left[m-j-1];    left[m+j] = left[j];
        right[-j-1] = right[m-j-1];  right[m+j] = right[j];
    }
    double q = 3.142*(a->n > b->n ? a->n : b->n)/m;
    int radius = m0 ? 10 : ARC_RADIUS;
#if defined(POLYROOTS_TIGHT)
    /* Upper bound for the product Q(1/2) on each stencil. */
    double q0 = radius == 10 ? 1.2420 : 1.25351;
#endif
    double ratio = q*q/8, remainder = 1., weight = 1., coeff[ARC_RADIUS], other[ARC_RADIUS];
    for (int k = 1; k < radius; ++k) {
        remainder *= ratio*(2*k+1)/(k+1);
        weight *= (double)(radius-k)/(radius+k);
#if defined(POLYROOTS_TIGHT)
        /* One weight is at most Q*b/(sqrt(k)+sqrt(k+1))^2 and the
         * pair has total weight at most Q*b/(2*k+1). Round up both
         * budgets before charging their difference to the minimum. */
        double d = sqrt((double)k) + sqrt((double)(k+1));
        coeff[k] = 1.00001*q0*weight/(d*d);
        other[k] = 1.00002*q0*weight/(2*k+1) - coeff[k];
#else
        coeff[k] = 0.32*weight/k;
        other[k] = coeff[k]*(2*k-1)/(2*k+1);
#endif
    }
    double allowance = m0 ? 0x1p-35 : 0x1p-76;
    double bound_a = remainder*da + allowance*a->sum + ARC_DUST;
    double bound_b = remainder*db + allowance*b->sum + ARC_DUST;
    for (int j = 0; j < m; j += ARC_LANES) {
        ArcV va = arc_maximum(arc_load(left+j),arc_load(left+j+1));
        ArcV vb = arc_maximum(arc_load(right+j),arc_load(right+j+1));
#if defined(POLYROOTS_TIGHT)
        ArcV ua = arc_minimum(arc_load(left+j),arc_load(left+j+1));
        ArcV ub = arc_minimum(arc_load(right+j),arc_load(right+j+1));
        ArcV sa = va + arc_fma(ua,arc_broadcast(q0-1),arc_broadcast(bound_a));
        ArcV sb = vb + arc_fma(ub,arc_broadcast(q0-1),arc_broadcast(bound_b));
        for (int k = 1; k < radius; ++k) {
            ArcV w = arc_broadcast(coeff[k]), v = arc_broadcast(other[k]);
            ArcV x1 = arc_load(left+j-k), x2 = arc_load(left+j+k+1);
            ArcV y1 = arc_load(right+j-k), y2 = arc_load(right+j+k+1);
            sa = arc_fma(w,arc_maximum(x1,x2),arc_fma(v,arc_minimum(x1,x2),sa));
            sb = arc_fma(w,arc_maximum(y1,y2),arc_fma(v,arc_minimum(y1,y2),sb));
#else
        ArcV sa = arc_fma(va,arc_broadcast(1.28),arc_broadcast(bound_a));
        ArcV sb = arc_fma(vb,arc_broadcast(1.28),arc_broadcast(bound_b));
        if (m0) {
            /* The two symmetric basis functions cannot both attain
             * their separate maxima. Charge the smaller sample only
             * with the remainder of their joint weight budget. */
            for (int k = 1; k < radius; ++k) {
                ArcV w = arc_broadcast(coeff[k]), v = arc_broadcast(other[k]);
                ArcV x1 = arc_load(left+j-k), x2 = arc_load(left+j+k+1);
                ArcV y1 = arc_load(right+j-k), y2 = arc_load(right+j+k+1);
                sa = arc_fma(w,arc_maximum(x1,x2),arc_fma(v,arc_minimum(x1,x2),sa));
                sb = arc_fma(w,arc_maximum(y1,y2),arc_fma(v,arc_minimum(y1,y2),sb));
            }
        } else {
            for (int k = 1; k < ARC_RADIUS; ++k) {
                ArcV w = arc_broadcast(coeff[k]);
                sa = arc_fma(w,arc_load(left+j-k)+arc_load(left+j+k+1),sa);
                sb = arc_fma(w,arc_load(right+j-k)+arc_load(right+j+k+1),sb);
            }
#endif
        }
        sa = arc_minimum(sa,arc_minimum(va+arc_broadcast(da),arc_broadcast(a->sum)));
        sb = arc_minimum(sb,arc_minimum(vb+arc_broadcast(db),arc_broadcast(b->sum)));
        ArcV ea = arc_children(a->error,j,ra), eb = arc_children(b->error,j,rb);
        ArcV e = arc_broadcast(ARC_PAD)*((sa+ea)*eb+sb*ea+arc_broadcast(local));
        if (!arc_in_range(e)) return 0;
        arc_store(c->error+j,e);
    }
    return 1;
}
#endif
