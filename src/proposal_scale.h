#ifndef POLYROOTS_PROPOSAL_SCALE_H
#define POLYROOTS_PROPOSAL_SCALE_H
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif
typedef struct {
    double re, im, step;
} Tilt;

static inline PropComplex tilt_coeff(Tilt c) {
    return (PropComplex){{prop_fill(c.re), prop_fill(0)}, {prop_fill(c.im), prop_fill(0)}};
}
static inline PropComplex tilt_step(Tilt c, ProposalVec x, ProposalVec y) {
    ProposalVec u = prop_fill(c.step);
    return (PropComplex){{x * u, prop_fill(0)}, {y * u, prop_fill(0)}};
}

/* p_k is the suffix from k with z^k stripped off. We carry
 * v_k = 2^e_k p_k and d_k = 2^e_(k+1) p'_k, where e_j approximates
 * j log2(R) - log2(max|a_j|R^j) on this annulus. The recurrence
 * v_k = 2^e_k a_k + w_k v_(k+1), d_k = v_(k+1) + w_(k+1) d_(k+1)
 * uses w_k = z 2^(e_k-e_(k+1)). All lanes share the same scale.
 * The quotient cancels the common power. This proposes values only. */
static int tilt_batch(int start, int len, double s0, double gmax, const cpx *a, int first,
                      const int *links, const int *active, const cpx *z, cpx *pv, cpx *dp) {
    if (len < 8 || !(fabs(s0) < 88.)) return 0;
    for (int j = first; j >= 0; j = links[j]) {
        cpx w = z[active ? active[j] : j];
        if (!(len * fabs(log(fc_abs(w)) - s0) < 104.)) return 0;
    }
    Tilt *grid = malloc((size_t)len * sizeof(*grid));
    if (!grid) return 0;
    int prev = 0;
    for (int k = len - 1; k >= 0; --k) {
        double scale = ((start + k) * s0 - gmax) * 1.4426950408889634;
        if (!(fabs(scale) < 0x1p28)) {
            free(grid);
            return 0;
        }
        int e = (int)nearbyint(scale);
        grid[k] =
            (Tilt){ldexp(a[k].re, e), ldexp(a[k].im, e), k == len - 1 ? 1. : ldexp(1., e - prev)};
        if (!(fabs(grid[k].re) <= 0x1p40 && fabs(grid[k].im) <= 0x1p40)) {
            free(grid);
            return 0;
        }
        prev = e;
    }
    while (first >= 0) {
        int ids[PROPOSAL_WIDTH], count = 0;
        double xr[PROPOSAL_WIDTH] = {0}, xi[PROPOSAL_WIDTH] = {0};
        for (; first >= 0 && count < PROPOSAL_WIDTH; first = links[first]) {
            int i = active ? active[first] : first;
            ids[count] = i;
            xr[count] = z[i].re;
            xi[count] = z[i].im;
            ++count;
        }
        ProposalVec x = prop_load(xr), y = prop_load(xi);
        PropComplex v = tilt_coeff(grid[len - 1]), d = {0}, prev_step = {0};
        for (int k = len - 2; k >= 0; --k) {
            PropComplex step = tilt_step(grid[k], x, y);
            d = prop_step(d, prev_step, v);
            v = prop_step(v, step, tilt_coeff(grid[k]));
            prev_step = step;
        }
        PropComplex g = prop_step(d, prev_step, (PropComplex){0});
        PropComplex w = prop_step(
            v,
            (PropComplex){{prop_fill((double)start), prop_fill(0)}, {prop_fill(0), prop_fill(0)}},
            g);
        ProposalVec ar = v.x.h + v.x.l, ai = v.y.h + v.y.l, br = w.x.h + w.x.l, bi = w.y.h + w.y.l;
        for (int k = 0; k < count; ++k) {
            pv[ids[k]] = (cpx){ar[k], ai[k]};
            dp[ids[k]] = (cpx){br[k], bi[k]};
        }
    }
    free(grid);
    return 1;
}
#if defined(__clang__)
#pragma clang fp contract(on)
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif
#endif
#endif
