#ifndef POLYROOTS_SWEEP_PAIRS_H
#define POLYROOTS_SWEEP_PAIRS_H
int polyroots_near_projection(int n, const cpx *b, cpx *q, int real);

/* For an odd degree, extract a few separated roots at the large
 * end in the chosen orientation. Estimate the number at radius 64.
 * Use the low equations to improve b and the high ones to improve
 * h, always taking h[0]=1. All this work may fail. */
enum { NEAR_FAR_MAX = 9 };
static int near_quotient(int n, const cpx *a, cpx *b, cpx *h) {
    int k = 1;
    double peak = 0., decay = 1.;
    for (int j = 1; j <= NEAR_FAR_MAX; j += 2) {
        double mass = decay * fc_abs(a[n - j]);
        if (mass > peak) {
            k = j;
            peak = mass;
        }
        decay *= 1. / 4096.;
    }
    int m = n - k;
    h[0] = (cpx){1., 0.};
    if (!(fc_abs2(a[m]) > DBL_MIN)) return 0;
    for (int i = 1; i <= k; ++i) h[i] = fc_div(a[m + i], a[m]);
    for (int iter = 0; iter < 10; ++iter) {
        double bound = 0.;
        for (int i = 1; i <= k; ++i) bound += fc_abs2(h[i]);
        if (!(bound < .0625)) return 0;
        for (int i = 0; i <= m; ++i) {
            cpx v = a[i];
            for (int j = 1; j <= k && j <= i; ++j) v = fc_sub(v, fc_mul(h[j], b[i - j]));
            b[i] = v;
        }
        if (!(fc_abs2(b[m]) > DBL_MIN)) return 0;
        int changed = 0;
        for (int i = k; i > 0; --i) {
            cpx v = a[m + i];
            for (int j = i + 1; j <= k; ++j) v = fc_sub(v, fc_mul(h[j], b[m + i - j]));
            cpx u = fc_div(v, b[m]);
            if (u.re != h[i].re || u.im != h[i].im) changed = 1;
            h[i] = u;
        }
        if (!changed) break;
    }
    return fc_abs2(h[k]) > DBL_MIN ? k : 0;
}

static int near_outliers(int k, const cpx *h, cpx *z) {
    if (k == 0) return 1;
    if (k == 1) {
        z[0] = fc_div((cpx){-1., 0.}, h[1]);
        return 1;
    }
    cpx coeff[NEAR_FAR_MAX + 1];
    double r = exp(-log(fc_abs(h[k])) / k), power = 1.;
    if (!(r >= 1. && r < 0x1p64)) return 0;
    for (int j = 0; j <= k; ++j) {
        coeff[j] = (cpx){power * h[j].re, power * h[j].im};
        if (!(fc_abs2(coeff[j]) < 0x1p128)) return 0;
        power *= r;
    }
    if (solve_pass_extended(k, coeff, z, NULL, 0, 0, 1, 1, NULL)) return 0;
    for (int j = 0; j < k; ++j) {
        z[j].re *= r;
        z[j].im *= r;
    }
    return 1;
}

/* Given an already close candidate, polish on a short reversed
 * polynomial. These few large roots can themselves be close. E.g.,
 * rounding the coefficients of h alone can spoil location accuracy.
 * The tail cutoff is only a heuristic. */
static void near_far_polish(int n, const cpx *a, int k, cpx *z) {
    for (int i = 0; i < k; ++i) {
        if (!(fc_abs2(z[i]) > 256.)) continue;
        cpx one = {1., 0.};
        cpx t = fc_div(one, z[i]);
        for (int step = 0; step < 2; ++step) {
            DDC x = dd_z(t), val = dd_z(a[n - 64]), der = dd_z((cpx){0., 0.});
            for (int j = 63; j >= 0; --j) {
                der = dd_plus(dd_times(der, x), val);
                val = dd_plus(dd_times(val, x), dd_z(a[n - j]));
            }
            cpx change = fc_div(dd_hi(val), dd_hi(der));
            if (!(fc_abs2(change) <= 1.e-6 * fc_abs2(t))) break;
            t = fc_sub(t, change);
            z[i] = fc_div(one, t);
        }
    }
}

static inline cpx near_scale(cpx x, double u) { return (cpx){x.re * u, x.im * u}; }

/* Coefficients through fifth order. Refine both branches when
 * the predicted displacement is large enough for higher terms to
 * matter. This concerns forward accuracy of a proposal only. */
static cpx near_polish(const cpx *g, cpx t) {
    for (int step = 0; step < 2; ++step) {
        cpx p = g[5], dp = {0., 0.};
        for (int j = 4; j >= 0; --j) {
            dp = fc_add(p, fc_mul(t, dp));
            p = fc_add(g[j], fc_mul(t, p));
        }
        cpx delta = fc_div(p, dp);
        if (!(fc_abs2(delta) < .01 * fc_abs2(t))) break;
        t = fc_sub(t, delta);
    }
    return t;
}

/* Form E = p - h q^2 in two-limb arithmetic so the displacement
 * of a pair can often be obtained even when p/q^2 is ill-conditioned.
 * Both the quotient and any inverse FFT of a branch choice are used
 * solely to choose q. The derivative rows use p throughout. */
static int near_residual(int n, const cpx *a, int k, const cpx *factor, const cpx *q, cpx *e,
                         cpx *h, int *extend) {
    int m = 8;
    while (m < n) m *= 2;
    DDC *g = calloc((size_t)m + 1, sizeof(*g)), *tw = malloc((size_t)m * sizeof(*tw));
    if (!g || !tw) {
        free(g);
        free(tw);
        return 0;
    }
    for (int i = 0; i <= (n - k) / 2; ++i) g[i] = dd_z(q[i]);
    precise_twiddles(tw, m);
    precise_fft(g, tw, m);
    for (int i = 0; i < m; ++i) {
        g[i] = dd_times(g[i], g[i]);
        g[i].im = dd_neg(g[i].im);
    }
    precise_fft(g, tw, m);
    free(tw);
    for (int i = 0; i <= n - k && i < m; ++i) {
        g[i] = dd_cscale(g[i], 1. / m);
        g[i].im = dd_neg(g[i].im);
    }
    /* Recover the leading alias on a cyclic square of length n. */
    if (n - k == m) {
        g[m] = dd_times(dd_z(q[n / 2]), dd_z(q[n / 2]));
        g[0] = dd_minus(g[0], g[m]);
    }
    double peak = 0.;
    for (int i = 0; i <= n; ++i) {
        DDC value = dd_z(a[i]);
        int first = i > n - k ? i - (n - k) : 0;
        for (int j = first; j <= k && j <= i; ++j)
            value = dd_minus(value, dd_times(dd_z(factor[j]), g[i - j]));
        e[i] = dd_hi(value);
        peak = fmax(peak, fc_abs(e[i]));
        double t = .5 * i * (i - 1.);
        h[i] = (cpx){a[i].re * t, a[i].im * t};
    }
    free(g);
    *extend = peak > 3.e-12;
    return peak < 1.e-6;
}

static int near_split(int n, const cpx *a, int k, const cpx *factor, const cpx *q, cpx *z) {
    int d = n / 2, ok = 0;
    double *flat = calloc((size_t)2 * n + 1, sizeof(*flat));
    cpx *data = malloc((size_t)(5 * n + 2) * sizeof(*data));
    int *ids = malloc((size_t)d * sizeof(*ids));
    if (!data || !flat || !ids) goto done;
    cpx *e = data, *h = e + n + 1, *v = h + n + 1, *dv = v + d, *p = dv + d, *dp = p + d;
    cpx *p4 = dp + d, *dp4 = p4 + d;
    int extend;
    if (!near_residual(n, a, k, factor, q, e, h, &extend)) goto done;
    /* pair_values takes floor(n/2) arguments. For several far
     * points, pad its scratch targets with copies and discard them. */
    for (int i = (n - k) / 2; i < d; ++i) z[i] = z[0];
    for (int i = 0; i < d; ++i) ids[i] = i;
    if (!pair_values(n, e, z, ids, flat, v, dv, flat + n + 1) ||
        !pair_values(n, h, z, ids, flat, p, dp, flat + n + 1))
        goto done;
    if (extend) {
        for (int i = 0; i <= n; ++i) h[i] = near_scale(h[i], ((i - 2.) * (i - 3.)) / 12.);
        if (!pair_values(n, h, z, ids, flat, p4, dp4, flat + n + 1)) goto done;
    }
    d = (n - k) / 2;
    for (int i = 0; i < d; ++i) {
        cpx value = v[i], first = dv[i], second = p[i], third_derivative = dp[i];
        if (!(fc_abs(second) > 0.)) goto done;
        cpx higher[6];
        if (extend) {
            higher[0] = value;
            higher[1] = first;
            higher[2] = second;
            higher[3] = near_scale(fc_sub(third_derivative, fc_add(second, second)), 1. / 3.);
            higher[4] = p4[i];
            higher[5] = near_scale(fc_sub(dp4[i], near_scale(p4[i], 4.)), .2);
        }
        /* For |c|>1 work in p(X)/X^n to avoid a large artificial
         * third derivative from the leading monomial. The corrections
         * are the coefficients of (1+t)^(-n) through order three. */
        double s = fc_abs2(z[i]) > 1. ? n : 0.;
        if (s) {
            if (extend) {
                for (int j = 5; j >= 4; --j) {
                    double weight = 1.;
                    for (int j1 = 1; j1 <= j; ++j1) {
                        weight *= (1. - s - j1) / j1;
                        higher[j] = fc_add(higher[j], near_scale(higher[j - j1], weight));
                    }
                }
            }
            cpx c3 = fc_sub(third_derivative, fc_add(second, second));
            double f = .5 * s * (s + 1.), g = s * (s + 1.) * (s + 2.) / 6.;
            c3.re += 3. * (f * first.re - g * value.re - s * second.re);
            c3.im += 3. * (f * first.im - g * value.im - s * second.im);
            second.re += f * value.re - s * first.re;
            second.im += f * value.im - s * first.im;
            first.re -= s * value.re;
            first.im -= s * value.im;
            third_derivative = fc_add(c3, fc_add(second, second));
        }
        cpx u = fc_div(value, second), t2 = {-u.re, -u.im};
        double x = sqrt(.5 * (fc_abs(t2) + fabs(t2.re)));
        if (!(x < .002)) goto done;
        double y = x ? .5 * t2.im / x : 0.;
        cpx t = t2.re >= 0 ? (cpx){x, y} : (cpx){fabs(y), copysign(x, t2.im)};
        cpx third = fc_mul(fc_sub(third_derivative, fc_add(second, second)), t2);
        cpx change = fc_div(fc_add(first, (cpx){third.re / 3., third.im / 3.}), second);
        if (!(fc_abs2(change) < 1.e-10)) goto done;
        cpx center = {-.5 * change.re, -.5 * change.im};
        cpx left = fc_sub(center, t), right = fc_add(center, t);
        if (extend && x > 1.e-11) {
            higher[1] = first;
            higher[2] = second;
            higher[3] = near_scale(fc_sub(third_derivative, fc_add(second, second)), 1. / 3.);
            left = near_polish(higher, left);
            right = near_polish(higher, right);
        }
        z[i + d] = fc_add(z[i], fc_mul(z[i], right));
        z[i] = fc_add(z[i], fc_mul(z[i], left));
    }
    ok = 1;
done:
    free(flat);
    free(data);
    free(ids);
    return ok;
}

int polyroots_near_pairs(int n, const cpx *input, cpx *z) {
    if (!input || !z || n < 127 || n > (1 << 20)) return 0;
    double l = fc_abs2(input[0]), r = fc_abs2(input[n]);
    if (!(l > 0. && r > 0. && isfinite(l + r))) return 0;
    int odd = n & 1, reverse = odd && l < r;
    if (odd && (reverse ? l >= 0x1p-16 * fc_abs2(input[1]) : r >= 0x1p-16 * fc_abs2(input[n - 1])))
        return 0;
    int d = n / 2, ok = 0, real = 1;
    double peak = 0., norm = 0.;
    for (int i = 0; i <= n; ++i) {
        if (!(fc_abs2(input[i]) <= 0x1p240)) return 0;
        peak = fmax(peak, fmax(fabs(input[i].re), fabs(input[i].im)));
        norm += fc_abs2(input[i]);
        if (input[i].im) real = 0;
    }
    if (!(peak >= 0x1p-120)) return 0;
    if (!odd && fmax(l, r) * n * n > 64. * norm) return 0;
    cpx *a = malloc((size_t)(2 * n + d + 2) * sizeof(*a));
    if (!a) return 0;
    cpx *b = a + n + 1, *q = b + n;
    double f = ldexp(1., -2 * (ilogb(peak) / 2));
    if (real && input[reverse ? n : 0].re < 0.) f = -f;
    for (int i = 0; i <= n; ++i) {
        cpx v = input[reverse ? n - i : i];
        a[i] = (cpx){f * v.re, f * v.im};
    }
    cpx factor[NEAR_FAR_MAX + 1] = {{1., 0.}};
    int k = odd ? near_quotient(n, a, b, factor) : 0;
    d = (n - k) / 2;
    if ((odd && !k) || !polyroots_near_projection(n - k, odd ? b : a, q, real)) goto done;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    if (d >= 320) {
        if (!sweep_propose(d, q, z, 0)) goto done;
    } else
#endif
    {
        if (solve_pass_extended(d, q, z, NULL, 0, 0, 1, 1, NULL)) goto done;
    }
    if (!near_split(n, a, k, factor, q, z) || !near_outliers(k, factor, z + n - k)) goto done;
    if (k > 1) near_far_polish(n, a, k, z + n - k);
    for (int i = 0; i < n; ++i) {
        if (reverse) z[i] = fc_div((cpx){1., 0.}, z[i]);
        if (!(fc_abs2(z[i]) > 0. && isfinite(fc_abs2(z[i])))) goto done;
    }
    ok = 1;
done:
    free(a);
    return ok;
}

#endif
