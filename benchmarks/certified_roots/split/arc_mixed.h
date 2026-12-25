/* Mixed-precision center in the optional retained-grid build.
 * All 65 terms still enter the value. The leading and trailing eleven
 * terms have small enough absolute mass for ordinary arithmetic. The
 * analytic reference is u^21 times the same bilateral Gaussian sum.
 */
#if !defined(CERTIFIED_ROOTS_RETAINED) || !defined(CERTIFIED_ROOTS_COMPACT) || !defined(CERTIFIED_ROOTS_PAIRED)
#error "mixed center requires the retained grid verifier"
#endif
enum { ARC_BODY = 21, ARC_WING = CENTER - ARC_BODY };
_Static_assert(CENTER == 32, "mixed center needs a 65-point filter");

static inline B from_high(W z) {
    return (B){{z.x, SPLAT(0.)}, {z.y, SPLAT(0.)}};
}

static inline B wing_sample(Samples a, const int *at, int l, D f) {
#if LANES == 8
    __m256i ids = _mm256_loadu_si256((const __m256i_u *)at);
    V x = _mm512_i32gather_pd(ids, a.rh + l, 8);
    V y = _mm512_i32gather_pd(ids, a.ih + l, 8);
#else
    V x = a.rh[at[0] + l], y = a.ih[at[0] + l];
#endif
    return from_high((W){x*SPLAT(f.h), y*SPLAT(f.h)});
}

/* Evaluate both wings at once. The lower one is a polynomial in
 * the reciprocal times one further reciprocal. The upper one enters
 * as the coefficient of u^(2*ARC_BODY + 1). Treating it as constant
 * in the derivative leaves a separately bounded residual. */
static inline B mixed_center(const B *buf, W x, W *derivative) {
    V q = SPLAT(1.)/(x.x*x.x+x.y*x.y);
    W inv = {q*x.x, -q*x.y}, zero = {SPLAT(0.), SPLAT(0.)};
    W low = top(buf[0]), high = top(buf[2*CENTER]);
    for (int j = 1; j < ARC_WING; ++j) {
        low = basic(low, inv, top(buf[j]));
        high = basic(high, x, top(buf[2*CENTER-j]));
    }
    low = basic(low, inv, zero);
    B g = from_high(high);
    W d = zero;
    for (int j = CENTER+ARC_BODY; j >= ARC_WING; --j) {
        d = basic(d, x, top(g));
        g = hh(g, x, buf[j]);
    }
    *derivative = d;
    return bplus(g, from_high(low));
}

#if LANES == 8
static inline V adjacent16(const double *a, __m512i lanes) {
    return _mm512_permutex2var_pd(_mm512_loadu_pd(a), lanes, _mm512_loadu_pd(a+8));
}

/* Angle-ordered guesses can address a short slice of the grid.
 * Wider ranges and seam crossings use the general gather. */
static int near_filter(B *buf, Samples a, const int *at, const D *filter) {
    int lo = at[0], hi = at[0];
    for (int i = 1; i < LANES; ++i) {
        if (at[i] < lo)
            lo = at[i];
        if (at[i] > hi)
            hi = at[i];
    }
    if (hi-lo >= 16)
        return 0;
    _Static_assert(SIDE_REACH >= CENTER+15, "sample padding");
    __m256i ids = _mm256_loadu_si256((const __m256i_u *)at);
    __m512i lanes = _mm512_cvtepi32_epi64(_mm256_sub_epi32(ids, _mm256_set1_epi32(lo)));
    for (int l = -CENTER; l <= CENTER; ++l) {
        P f = pack(filter[abs(l)]);
        V x = adjacent16(a.rh+lo+l, lanes), y = adjacent16(a.ih+lo+l, lanes);
        if (abs(l) > ARC_BODY)
            buf[l+CENTER] = from_high((W){x*f.h, y*f.h});
        else {
            V x0 = adjacent16(a.rl+lo+l, lanes), y0 = adjacent16(a.il+lo+l, lanes);
            buf[l+CENTER] = (B){pmul((P){x, x0}, f), pmul((P){y, y0}, f)};
        }
    }
    return 1;
}
#endif
