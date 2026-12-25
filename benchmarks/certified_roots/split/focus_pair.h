/* One weighted DFT for the polynomial and its reversal, with a second
 * real DFT in the unused component when the coefficients are real.
 * This header is included after the driver types in focus.c. */
#if !defined(CERTIFIED_ROOTS_COMPACT) || !defined(CERTIFIED_ROOTS_SHORT_SWEEP) || defined(CERTIFIED_ROOTS_BAND)
#error "paired refinement requires the compact short sweep"
#endif

/* For m = ceil_pow2(2n), n/m lies in (1/4,1/2]. Balance the
 * exponential tilt across [48,224]. The broader filter is used only
 * on the shorter support. */
static inline int pair_den(int n, int m) { return 5 * n <= 2 * m ? 42 : 34; }

static void pair_anchors(Anchors *t, int n, int m, int den, D delta, const C *w,
                         const Tables *tab) {
    D alpha = by(focus_pi, 2. / (m * 256.));
    D rate = by(tab->inv[den], -2. / 256.);
    D bias = by(delta, -(double)n);
    t->radial = exponential((C){bias, line(0.)}, 1, tab).x;
    t->tilt = -m * bias.h;
    t->reverse_phase = phase_at(w, n, m);
    table_axis(t->outx + QREAL, t->invx + QREAL, QREAL, alpha, rate, tab);
    table_axis(t->invy + QIMAG, t->outy + QIMAG, QIMAG, rate, neg(alpha), tab);
    t->series[0] = one();
    D gamma = by(focus_pi, (double)den / m);
    for (int l = 1; l <= EXP_TERMS; ++l)
        t->series[l] = scale(mul(t->series[l - 1], (C){line(1. - l), gamma}), tab->inv[l]);
}

/* W[j] = exp(delta*j*(j-n)). Only the first half is stored. */
static void pair_weights(D *dst, int start, int end, int n, D delta, D ratio, const Tables *tab) {
    int i = start;
#if LANES == 8
    for (; i + 8 * 32 <= end; i += 8 * 32) {
        V j = SPLAT((double)i) + _mm512_set_pd(224, 192, 160, 128, 96, 64, 32, 0);
        P d = pack(delta);
        P a = exp_real8(norm(pby(d, j * (j - SPLAT((double)n)))), 8, tab);
        P b = exp_real8(norm(pby(d, j + j + SPLAT(1. - n))), 2, tab);
        for (int h = 0; h < 32; ++h) {
            D z[8];
            part(z, a);
            for (int t = 0; t < 8; ++t)
                dst[i + 32 * t + h] = z[t];
            a = norm(pmul(a, b));
            b = norm(pmul(b, pack(ratio)));
        }
    }
#endif
    for (; i < end; i += 32) {
        D a = exponential((C){by(delta, (double)i * (i - n)), line(0.)}, 8, tab).x;
        D b = exponential((C){by(delta, 2. * i + 1. - n), line(0.)}, 2, tab).x;
        for (int j = i; j < i + 32 && j < end; ++j) {
            dst[j] = a;
            a = times(a, b);
            b = times(b, ratio);
        }
    }
}

static inline C pair_source(const Workspace *q, int i) {
#ifdef CERTIFIED_ROOTS_SPECTRAL
    return q->spectral->values[i];
#else
    return with(q->coeff[i]);
#endif
}

static inline double pair_mass(const Workspace *q, int i) {
#ifdef CERTIFIED_ROOTS_SPECTRAL
    return spectral_mass(q->spectral, i);
#else
    return mass(q->coeff[i]);
#endif
}

static inline double pair_fill(const Workspace *q, int m, int i, int shared, double gain) {
    int n = q->n;
    const D *w = q->weights, *w0 = w + n / 2 + 1;
    D re[LANES], im[LANES];
    double total = 0.;
    for (int l = 0; l < LANES; ++l) {
        int j = i + l;
        D wr = line(0.);
        C z = {{0., 0.}, {0., 0.}};
        if (j <= n) {
            wr = w[j <= n / 2 ? j : n - j];
            z = pair_source(q, j);
            total += pair_mass(q, j) * wr.h * gain;
        }
        if (shared) {
#ifdef CERTIFIED_ROOTS_ARC_LOCAL
            (void)m;
            int k = j;
#else
            int k = (j + n / 2) & (m - 1);
#endif
            im[l] = by(times(wr, z.x), gain);
            if (k <= n) {
                D a = w0[abs(k - n / 2)];
                re[l] = times(a, pair_source(q, k).x);
                total += pair_mass(q, k) * a.h;
            } else
                re[l] = line(0.);
        } else {
            re[l] = times(wr, z.x);
            im[l] = times(wr, z.y);
        }
    }
    q->grid[i / LANES] = (B){gather(re), gather(im)};
    return total;
}

static inline void pair_write(Samples s, int j, D x, D y) {
    s.rh[j] = x.h;
    s.rl[j] = x.l;
    s.ih[j] = y.h;
    s.il[j] = y.l;
}

/* Separate the two real transforms by Z[j] +/- conjugate(Z[-j]). */
static void pair_unpack(Samples mid, Samples side, int j, int m, double back) {
    int k = (-j) & (m - 1);
    D x = {mid.rh[j], mid.rl[j]}, y = {mid.ih[j], mid.il[j]};
    D u = {mid.rh[k], mid.rl[k]}, v = {mid.ih[k], mid.il[k]};
    D re = by(plus(x, u), .5), im = by(plus(y, neg(v)), .5);
    pair_write(mid, j, re, im);
    pair_write(mid, k, re, neg(im));
    re = by(plus(y, v), back);
    im = by(plus(u, neg(x)), back);
    pair_write(side, j, re, im);
    pair_write(side, k, re, neg(im));
}

#if LANES == 8
static inline P pair_reverse(P a) {
    __m512i idx = _mm512_set_epi64(0, 1, 2, 3, 4, 5, 6, 7);
    return (P){_mm512_permutexvar_pd(idx, a.h), _mm512_permutexvar_pd(idx, a.l)};
}
static inline P pair_scale(P a, double f) {
    a = norm(a);
    return (P){a.h * SPLAT(f), a.l * SPLAT(f)};
}
static inline void pair_store(P a, double *hi, double *lo, int j) {
    _mm512_storeu_pd(hi + j, a.h);
    _mm512_storeu_pd(lo + j, a.l);
}
static inline void pair_unpack8(Samples mid, Samples side, int j, int m, double back) {
    int k = m - j - (LANES - 1);
    P x = {loadv(mid.rh + j), loadv(mid.rl + j)}, y = {loadv(mid.ih + j), loadv(mid.il + j)};
    P u = pair_reverse((P){loadv(mid.rh + k), loadv(mid.rl + k)});
    P v = pair_reverse((P){loadv(mid.ih + k), loadv(mid.il + k)});
    P re = pair_scale(padd(x, u), .5), im = pair_scale(psub(y, v), .5);
    pair_store(re, mid.rh, mid.rl, j);
    pair_store(im, mid.ih, mid.il, j);
    pair_store(pair_reverse(re), mid.rh, mid.rl, k);
    pair_store(pair_reverse(pneg(im)), mid.ih, mid.il, k);
    re = pair_scale(padd(y, v), back);
    im = pair_scale(psub(u, x), back);
    pair_store(re, side.rh, side.rl, j);
    pair_store(im, side.ih, side.il, j);
    pair_store(pair_reverse(re), side.rh, side.rl, k);
    pair_store(pair_reverse(pneg(im)), side.ih, side.il, k);
}
#endif

static void pair_wrap(Samples s, int m) {
    double *base[4] = {s.rh, s.rl, s.ih, s.il};
    for (int j = 0; j < 4; ++j) {
        memcpy(base[j] - SIDE_REACH, base[j] + m - SIDE_REACH, SIDE_REACH * sizeof(double));
        memcpy(base[j] + m, base[j], SIDE_REACH * sizeof(double));
    }
}

/* The side coefficients have exactly equal weights at j and n-j.
 * Use g[-j] and a rotated local coordinate for the reverse orientation.
 * On real rows the middle samples occupy the other component. */
static int run_pair(const Workspace *q, int m, Sector inner, Sector outer, int shared) {
    int n = q->n, stride = m + 2 * SIDE_REACH;
    double *x = q->data + SIDE_REACH;
    /* After finish_samples the FFT scratch can store the separated side. */
    double *y = shared ? (double *)q->grid + SIDE_REACH : x;
    Samples sm = {x, x + stride, x + 2 * stride, x + 3 * stride};
    Samples side = {y, y + stride, y + 2 * stride, y + 3 * stride};
    D slope = by(focus_pi, 4. / m);
    int den = pair_den(n, m);
    int reach = den == 42 ? WIDE_REACH : STANDARD_REACH;
    D d0 = times(slope, slope), delta = by(d0, (double)den / 16.);
    D r0 = exponential((C){by(d0, 2.), line(0.)}, 0, q->tab).x;
    D ratio = exponential((C){by(delta, 2.), line(0.)}, 0, q->tab).x;
    /* A heuristic power-of-two scaling. The certificate charges both
     * streams together before separating and rescaling their samples. */
    int power = shared ? 2 + (int)(d0.h * (double)n * n * .36) : 0;
    double gain = ldexp(1., power);
    int blocks = m / PARCEL;
    int width = n / 2 + 1;
    double parts[(1 << 21) / PARCEL];
    double A = 1., weighted = 1.;
    for (int j = 0; j <= n; ++j)
        A += mass(q->coeff[j]);
#ifdef CERTIFIED_ROOTS_SPECTRAL
    A += 2.;
#endif
    A *= 1.000001;
    q->stats[6] += (uint64_t)(outer.count[0] + outer.count[1]) * (2 * reach + 1);
    if (shared)
        q->stats[6] += (uint64_t)inner.count[0] * (2 * CENTER + 1);
    q->stats[7] += m;
    q->stats[8] += (uint64_t)(m / 2) * __builtin_ctz(m);
    q->stats[9] += (uint64_t)(1 + shared) * (n + 1);
#if LANES == 8 && defined(CERTIFIED_ROOTS_FOCUS_SIDES)
#ifdef CERTIFIED_ROOTS_ARC_CENTER_ONLY
    if (!shared)
#endif
        phase_grid(q->grid + m / LANES, q->w, m);
#endif
    D filter[SIDE_REACH + 1];
    int bad = 0;
#ifdef _OPENMP
#pragma omp parallel num_threads(q->workers) reduction(min : bad)
#endif
    {
        if (!supported())
            bad = -100;
#ifdef _OPENMP
#pragma omp single nowait
        {
            q->stats[4] = omp_get_num_threads();
        }
#pragma omp for
#endif
        for (int i = 0; i < width + 1; i += PARCEL) {
            if (i < width)
                pair_weights(q->weights, i, i + PARCEL < width ? i + PARCEL : width, n, delta,
                             ratio, q->tab);
            if (shared) {
                int end = (n + 1) / 2 + 1;
                fast_weights(q->weights + width, i, i + PARCEL < end ? i + PARCEL : end, d0, r0, 0.,
                             q->tab);
            }
        }
#ifdef _OPENMP
#pragma omp for
#endif
        for (int b = 0; b < blocks; ++b) {
            double a = 0.;
            for (int i = b * PARCEL; i < (b + 1) * PARCEL; i += LANES)
                a += pair_fill(q, m, i, shared, gain);
            parts[b] = a;
        }
#ifdef _OPENMP
#pragma omp single
#endif
        {
            for (int b = 0; b < blocks; ++b)
                weighted += parts[b];
            weighted *= 1.000001;
        }
#ifdef CERTIFIED_ROOTS_ARC_LOCAL
        int rc = ac_finish_grid(q, m, sm, 0, weighted, shared, q->w);
        if (rc)
            return rc;
#else
        transform_grid(q->grid, m / LANES, q->w, m / LANES);
#ifdef _OPENMP
#pragma omp for
#endif
        for (int i = 0; i < m / LANES; i += LANES)
            finish_samples(q->grid, q->w, m, sm, i);
#endif
        if (shared) {
            /* j=0 and the final partial group through m/2 are handled
             * once below, after every disjoint vector pair has been read. */
#ifdef _OPENMP
#pragma omp for
#endif
            for (int j = 1; j <= m / 2 - LANES; j += LANES) {
#if LANES == 8
                pair_unpack8(sm, side, j, m, .5 / gain);
#else
                pair_unpack(sm, side, j, m, .5 / gain);
#endif
            }
#ifdef _OPENMP
#pragma omp single
#endif
            {
                pair_unpack(sm, side, 0, m, .5 / gain);
                for (int j = m / 2 + 1 - LANES; j <= m / 2; ++j)
                    pair_unpack(sm, side, j, m, .5 / gain);
#ifdef CERTIFIED_ROOTS_ARC_LOCAL
                ac_shift(sm,n/2,m,q->w);
#endif
                pair_wrap(sm, m);
                pair_wrap(side, m);
#ifdef CERTIFIED_ROOTS_ARC_QUICK
                if (!q->charge)
#endif
                {
                    focus_tables(q->anchors, m, 0, q->tab);
                    for (int i = 0; i <= CENTER; ++i)
                        filter[i] =
                            exponential((C){line(-(double)i * i / 16.), line(0.)}, 10, q->tab).x;
                }
            }
#ifdef _OPENMP
#pragma omp for
#endif
            for (int i = 0; i < inner.count[0]; i += LANES) {
                int left = inner.count[0] - i;
                int rc = focus_group(q->ordered + inner.begin[0] + i, left < LANES ? left : LANES,
                                     sm, q->w, m, q->anchors, filter, A, weighted, 0, 0, 0, q->out,
                                     q->errors);
                if (rc < bad)
                    bad = rc;
            }
        }
#ifdef _OPENMP
#pragma omp single
#endif
#ifdef CERTIFIED_ROOTS_ARC_QUICK
        if (!q->charge)
#endif
        {
            pair_anchors(q->anchors, n, m, den, delta, q->w, q->tab);
            for (int i = 0; i <= reach; ++i) {
                D arg = by(q->tab->inv[den], -(double)i * i);
                filter[i] = exponential((C){arg, line(0.)}, 10, q->tab).x;
            }
        }
        for (int rev = 0; rev < 2; ++rev) {
#ifdef _OPENMP
#pragma omp for
#endif
            for (int i = 0; i < outer.count[rev]; i += LANES) {
                int left = outer.count[rev] - i;
                int rc = focus_group(q->ordered + outer.begin[rev] + i, left < LANES ? left : LANES,
                                     side, q->w, m, q->anchors, filter, A, 1. + weighted / gain,
                                     den, 0, 0, q->out, q->errors);
                if (rc < bad)
                    bad = rc;
            }
        }
    }
#ifdef CERTIFIED_ROOTS_RETAINED
    if (q->charge && shared) {
        q->charge[0] = A;
        q->charge[1] = weighted;
    }
#endif
    return bad;
}
