#ifndef POLYROOTS_SELECT_REGULAR_H
#define POLYROOTS_SELECT_REGULAR_H

/* Regular powers with known support size. Count nonzero complex
 * entries, not nonzero real components. The finite input scan can
 * perform this reduction while materializing a real input. */
static int select_support(int n, const double *real, cpx *buf, const cpx *a) {
    int bad = 0, count = 0;
    if (real) {
        for (int j = 0; j <= n; j++) {
            double x = real[j];
            bad |= !isfinite(x);
            count += x != 0.;
            buf[j] = (cpx){x, 0.};
        }
    } else {
        for (int j = 0; j <= n; j++) {
            cpx x = a[j];
            bad |= !isfinite(x.re) | !isfinite(x.im);
            count += (x.re != 0.) | (x.im != 0.);
        }
    }
    return bad ? -1 : count;
}

#ifdef POLYROOTS_HAVE_RINGS
/* Let d+1 be the known support size. Verify all d+1 required
 * nonzeros explicitly. This proves every gap without dividing an
 * index by m inside an n-term loop. Same row and displacement bounds
 * as ring_shape in the frozen comparison source src/ring_power.h. */
static int select_repeated(int n, int d, const cpx *a, cpx *z, double tol, SelectReport *report) {
    if (d < 3 || n / d < 16 || n % d || n > ARC_MAX) return 0;
    int m = n / d;
    for (int j = 0; j <= d; j++)
        if (!arc_peak(a[j * m])) return 0;
    Ring shape = {.m = m, .d = d, .exact = 1};
    cpx before, lead;
    Coeff power;
    if (!ring_scale_pair(a[n - m], a[n], &before, &lead, &shape.exact) ||
        !ring_center(before, lead, d, m, &shape.s, &power))
        return 0;
    double total = 0.;
    for (int j = 0; j < d; j++) {
        cpx x, y;
        if (!ring_scale_pair(a[j * m], a[(j + 1) * m], &x, &y, &shape.exact)) return 0;
        Coeff p = orbit_product(ring_value(x), ring_value((cpx){d - j, 0.}));
        Coeff q = orbit_product(orbit_product(ring_value(y), power), ring_value((cpx){j + 1, 0.}));
        Coeff e = {orbit_add(p.re, q.re), orbit_add(p.im, q.im)};
        double defect = size1(e) + 0x1p-68 * (sample_peak(p) + sample_peak(q)) + 0x1p-800;
        total += defect / sample_peak(q);
        if (!(total <= 0x1p-12)) return 0;
        if (shape.exact && !ring_equal(x, lead, (double)d * (d - j), y, before, j + 1))
            shape.exact = 0;
    }
    shape.change = (1. + 0x1p-10) * total;
    Coeff *w = ring_vertices(&shape);
    if (!w) return 0;
    double target;
    int ok = ring_compare(&shape, w, NULL, z, tol, &report->bounds, &target, 0);
    free(w);
    if (ok && target <= 1.e-10) report->relative = target;
    return ok;
}
#endif
#endif
