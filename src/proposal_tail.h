#ifndef POLYROOTS_PROPOSAL_TAIL_H
#define POLYROOTS_PROPOSAL_TAIL_H

/* A few difficult points should not force perturbing the entire input.
 * Spend a fixed number of full, compensated evaluations first. This
 * kernel only changes proposals. Global checks are still compulsory.
 * The fixed point count and fixed sweep cap keep the cost linear. */
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
#define POLYROOTS_TAIL_COUNT 24
static int proposal_tail(int n, const cpx *a, cpx *z, int count, int *active, cpx *low) {
    double *x = calloc((size_t)2 * (n + PROPOSAL_WIDTH), sizeof(*x));
    if (!x) return 0;
    double *y = x + n + PROPOSAL_WIDTH;
    cpx *reverse = NULL;
    cpx next[POLYROOTS_TAIL_COUNT];
    int ok = 0;
    for (int j = 0; j < n; ++j) {
        x[j] = z[j].re;
        y[j] = z[j].im;
    }
    for (int t = 0; t < 32; ++t) {
        int left = 0;
        for (int k = 0; k < count; ++k) {
            int i = active[k];
            cpx w = {x[i], y[i]}, p, d;
            cpx remainder = {0., 0.};
            double r = fc_abs(w);
            if (!(r > 0. && isfinite(r))) goto done;
            if (r > 1. && n * log(r) > 80.) {
                if (!reverse) {
                    reverse = malloc(((size_t)n + 1) * sizeof(*reverse));
                    if (!reverse) goto done;
                    for (int j = 0; j <= n; ++j) reverse[j] = a[n - j];
                }
                cpx u = fc_div((cpx){1., 0.}, w);
                proposal_compensated(n + 1, 0, reverse, u, &p, &d);
                if (low) remainder = dd_hi(dd_minus(dd_times(dd_z(w), dd_z(u)), dd_z((cpx){1, 0})));
                d = fc_sub((cpx){n * p.re, n * p.im}, d);
            } else {
                proposal_compensated(n + 1, 0, a, w, &p, &d);
            }
            double dp = fc_abs(d), pv = fc_abs(p);
            if (!(dp > 0 && isfinite(dp) && isfinite(pv))) goto done;
            if (pv <= (t < 10 ? 4. * DBL_EPSILON : 1.e-14) * dp) {
                if (low) {
                    /* If u=fl(1/w), the step starts at 1/u instead of w.
                     * Undo the first-order difference before saving it. */
                    cpx corr = fc_mul(w, fc_add(fc_div(p, d), remainder));
                    low[i] = (cpx){-corr.re, -corr.im};
                }
                continue;
            }
            cpx interaction = fc_mul(w, proposal_near(n, x, y, w));
            cpx step = fc_div(p, fc_sub(d, fc_mul(p, interaction)));
            double size = fc_abs(step);
            if (!(size <= 1.)) goto done;
            if ((t == 3 || t == 10 || t == 19) && size > 1.e-13)
                step = fc_mul((cpx){1., 0.0625}, step);
            active[left] = i;
            next[left++] = fc_sub(w, fc_mul(w, step));
        }
        if (!left) {
            for (int i = 0; i < n; ++i) z[i] = (cpx){x[i], y[i]};
            ok = 1;
            break;
        }
        count = left;
        for (int j = 0; j < left; ++j) {
            x[active[j]] = next[j].re;
            y[active[j]] = next[j].im;
        }
    }
done:
    free(reverse);
    free(x);
    return ok;
}
#endif
#endif
