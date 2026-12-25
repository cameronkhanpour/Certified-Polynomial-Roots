/* Shared native front end for the Julia and Python interfaces.
 * The routines included here supply the unchanged whole-list checks
 * and the two-polygon certificate. Compile without a separate checked.c. */
#include <fenv.h>
#include "select_native.h"
#include "dual_ring.c"

int polyroots_curved_propose(int n, const cpx *a, cpx *z);
int polyroots_near_pairs(int n, const cpx *a, cpx *z);
int polyroots_sweep_propose(int n, const cpx *a, cpx *z);
int polyroots_unit_grid(int n, const double *a, double *out, int *code);
int polyroots_graded(int n, const cpx *a, cpx *z, double tol, PolyRootsBounds *b, double *location);
int polyroots_micro(int n, const cpx *a, cpx *z, double tol, PolyRootsBounds *bounds);

#include "select_lattice.h"
#include "select_scale.h"
#include "select_radial.h"
#include "select_half.h"
#include "select_lift.h"
#include "select_edges.h"
#include "select_regular.h"

static int select_empty_bands(const cpx *a, int n);

static int select_nearest(void) {
    volatile double normal = DBL_MIN;
    volatile double sub = normal * .5;
    return fegetround() == FE_TONEAREST && sub * 2. == normal;
}

int polyroots_check_lift(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *bounds) {
#ifdef POLYROOTS_HAVE_RINGS
    if (sl_lift(n, a, z, NULL, tol, bounds, NULL)) return 0;
#else
    (void)n;
    (void)a;
    (void)z;
    (void)tol;
    (void)bounds;
#endif
    return POLYROOTS_NOT_VERIFIED;
}

int polyroots_check_lattice(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *bounds) {
    if (!a || !z || !bounds || n < 1 || n > (1 << 20) || !(tol > 0. && tol < 1.))
        return POLYROOTS_BAD_INPUT;
#ifdef POLYROOTS_HAVE_ARC
    if (select_nearest() && lat_check(n, a, z, tol, bounds) == ARC_ACCEPT) return 0;
#endif
    return POLYROOTS_NOT_VERIFIED;
}

int polyroots_check_half(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *bounds) {
#ifdef POLYROOTS_HAVE_ARC
    if (half_check(n, a, z, NULL, tol, bounds)) return 0;
#else
    (void)n;
    (void)a;
    (void)z;
    (void)tol;
    (void)bounds;
#endif
    return POLYROOTS_NOT_VERIFIED;
}

int polyroots_check_radial(int n, const cpx *a, const cpx *z, const int *shifts, double tol,
                      PolyRootsBounds *bounds) {
#ifdef POLYROOTS_HAVE_ARC
    if (radial_check(n, a, z, shifts, tol, bounds)) return 0;
#else
    (void)n;
    (void)a;
    (void)z;
    (void)shifts;
    (void)tol;
    (void)bounds;
#endif
    return POLYROOTS_NOT_VERIFIED;
}

static int select_wide(int n, const cpx *a) {
#ifdef POLYROOTS_HAVE_ARC
    if (n >= 64 && n <= 32768) {
        double low = fmin(arc_peak(a[0]), arc_peak(a[n]));
        if (low > 0.) {
            double threshold = low * 0x1p40;
            if (isfinite(threshold))
                for (int k = 0; k <= n; ++k)
                    if (arc_peak(a[k]) > threshold) return 1;
        }
    }
#else
    (void)n;
    (void)a;
#endif
    return 0;
}

int polyroots_check_scale(int n, const cpx *a, const cpx *z, double tol, PolyRootsBounds *bounds) {
#ifdef POLYROOTS_HAVE_ARC
    if (z && scale_check(n, a, z, NULL, tol, bounds)) return 0;
#else
    (void)n;
    (void)a;
    (void)z;
    (void)tol;
    (void)bounds;
#endif
    return POLYROOTS_NOT_VERIFIED;
}

int polyroots_check_select(int n, const cpx *a, const cpx *z, const int *shifts, double tol,
                      PolyRootsBounds *bounds) {
    if (!a || !z || !bounds || n < 1 || n > (1 << 20)) return POLYROOTS_BAD_INPUT;
    if (!select_nearest()) return POLYROOTS_NOT_VERIFIED;
    if (!shifts && n >= 16 && !(a[1].re || a[1].im || a[n - 1].re || a[n - 1].im) &&
        !polyroots_check_lift(n, a, z, tol, bounds))
        return 0;
    if (!shifts && !polyroots_check_scale(n, a, z, tol, bounds)) return 0;
    if (select_wide(n, a)) return polyroots_check_radial(n, a, z, shifts, tol, bounds);
    if (!shifts && n > 128 && !select_empty_bands(a, n)) {
        if (n >= 384 && !a[0].im && !a[n].im && !polyroots_check_half(n, a, z, tol, bounds)) return 0;
        if (copies(n, z) == 1) return polyroots_check_lattice(n, a, z, tol, bounds);
    }
    return POLYROOTS_NOT_VERIFIED;
}

static int select_checked(int n, const cpx *a, cpx *z, double tol, int real, PolyRootsBounds *b) {
#ifdef POLYROOTS_HAVE_ARC
    if (real && n >= 384 && copies(n, z) == 1) {
        cpx *candidate = malloc((size_t)n * sizeof(*candidate));
        if (candidate) {
            int ok = half_check(n, a, z, candidate, tol, b);
            if (ok) memcpy(z, candidate, (size_t)n * sizeof(*z));
            free(candidate);
            if (ok) return 1;
        }
        if (n >= 1024 && !check_sorted_grid(n, a, z, tol, b, 0, z)) return 1;
    } else if (n > 128 && copies(n, z) == 1 && !polyroots_check_lattice(n, a, z, tol, b)) {
        return 1;
    }
#else
    (void)real;
#endif
    return !polyroots_check_candidate_accelerated(n, a, z, tol, b);
}

/* Search for an exact quotient of rounded coefficients only to propose
 * points. Restore every removed factor before applying the original-input
 * check. In particular a location proof for the quotient never transfers. */
static int select_grid(int n, const double *real, const cpx *a, cpx *z, double tol, PolyRootsBounds *b) {
    int route = 0, code;
    double *rounded = malloc((size_t)(n + 1) * sizeof(*rounded));
    if (!rounded) return 0;
    int k = polyroots_unit_grid(n, real, rounded, &code);
    if (k < 1 || k >= n) goto finish;
    int d = n - k;
    if (abs(code) == 1) {
        for (int j = 0; j < k; ++j) z[j] = (cpx){code, 0.};
    } else {
        if (k & 1) goto finish;
        for (int j = 0; j < k; j += 2) {
            z[j] = code == 2 ? (cpx){1., 0.} : (cpx){0., 1.};
            z[j + 1] = (cpx){-z[j].re, -z[j].im};
        }
    }
    if (d >= 385) {
        cpx *q = malloc((size_t)(d + 1) * sizeof(*q));
        if (!q) goto finish;
        for (int i = 0; i <= d; ++i) q[i] = (cpx){rounded[i], 0.};
        int proposed = polyroots_sweep_propose(d, q, z + k);
        free(q);
        if (proposed && select_checked(n, a, z, tol, 1, b)) {
            route = SELECT_GRID_SWEEP;
            goto finish;
        }
    }
    PolyRootsBounds ignored;
    if (!polyroots_solve_real_accelerated(d, rounded, z + k, tol, &ignored, NULL) &&
        select_checked(n, a, z, tol, 1, b))
        route = SELECT_GRID;
finish:
    free(rounded);
    return route;
}

static int select_empty_bands(const cpx *a, int n) {
    const int indices[] = {n / 4, n / 3, 2 * n / 3, 3 * n / 4};
    for (int j = 0; j < 4; ++j) {
        cpx u = a[indices[j]], v = a[indices[j] + 1];
        if (u.re || u.im || v.re || v.im) return 0;
    }
    return 1;
}

/* A common reversible dyadic multiplier changes neither global
 * relative error nor any root. The small engines can use their usual
 * precision on a vector of uniformly tiny or uniformly huge entries. */
static int select_recenter(int n, const cpx *a, cpx *z, double tol, PolyRootsBounds *b) {
    double high = 0.;
    for (int k = 0; k <= n; ++k) high = fmax(high, fmax(fabs(a[k].re), fabs(a[k].im)));
    int shift;
    frexp(high, &shift);
    cpx q[385];
    for (int k = 0; k <= n; ++k) {
        double x = ldexp(a[k].re, -shift), y = ldexp(a[k].im, -shift);
        if (ldexp(x, shift) != a[k].re || ldexp(y, shift) != a[k].im) return 0;
        q[k] = (cpx){x, y};
    }
    if (!polyroots_micro(n, q, z, tol, b)) return SELECT_MICRO;
    return !polyroots_solve_complex_accelerated(n, q, z, tol, b, NULL) ? SELECT_CENTERED : 0;
}

static int select_proposal(int n, const double *real, const cpx *a, cpx *z, double tol,
                           SelectReport *r) {
    PolyRootsBounds *b = &r->bounds;
    /* Defer to endpoint recovery before spending a sweep on a
     * root whose expected exponent is outside the normal range. */
    double x = fmax(fabs(a[0].re), fabs(a[0].im));
    double y = fmax(fabs(a[n].re), fabs(a[n].im));
    if (x > 0. && (x < 0x1p-1016 * fmax(fabs(a[1].re), fabs(a[1].im)) ||
                   y < 0x1p-1016 * fmax(fabs(a[n - 1].re), fabs(a[n - 1].im))))
        return 0;
    int inner = n >= 4 && !(a[1].re || a[1].im || a[n - 1].re || a[n - 1].im);
    int holes = inner || (n >= 16 && select_empty_bands(a, n));
    if (inner && !polyroots_dual(n, a, z, tol, b, &r->relative)) return SELECT_DUAL;
    if (holes) {
#ifdef POLYROOTS_HAVE_MATCHED
        PolyRootsReport report;
        if (matched_orbit(n, a, NULL, z, tol, b, &report)) return SELECT_ORBIT;
#endif
#ifdef POLYROOTS_HAVE_RINGS
        double target;
        if (matched_ring(n, a, NULL, z, tol, b, &target)) {
            if (target <= 1.e-10) r->relative = target;
            return SELECT_RING;
        }
        if (inner && sl_lift(n, a, NULL, z, tol, b, &r->relative)) return SELECT_LIFT;
#endif
    }
#ifdef POLYROOTS_HAVE_RINGS
    /* Dense powers can be recognized too. A cheap screen in
     * ring_shape rejects ordinary rows before any exact products. */
    if (!holes && n >= 4 && n <= 128 && real) {
        double target;
        if (matched_ring(n, a, NULL, z, tol, b, &target)) {
            if (target <= 1.e-10) r->relative = target;
            return SELECT_RING;
        }
    }
#endif
    if (n >= 24 && n <= 384 && !polyroots_graded(n, a, z, tol, b, &r->relative))
        return SELECT_GRADED;
    int wide = select_wide(n, a);
#ifdef POLYROOTS_HAVE_RINGS
    if ((holes || wide) && se_propose(n, a, z, real != NULL) &&
        (radial_check(n, a, z, NULL, tol, b) || select_checked(n, a, z, tol, real != NULL, b)))
        return SELECT_EDGES;
#endif
    if (holes && n >= 129 && !wide) return 0;
    if ((n & 1) && n >= 127 && polyroots_near_pairs(n, a, z) &&
        select_checked(n, a, z, tol, real != NULL, b))
        return SELECT_NEAR_PAIRS;
#ifdef POLYROOTS_HAVE_ARC
    if (n >= 64 && n <= 128 && x && y && fabs(log2(x)-log2(y)) >= 12. &&
        fabs(log2(x)-log2(y)) <= 50. && !polyroots_micro(n, a, z, tol, b)) {
        if (b->first_bits == -13) r->relative = 1.e-10;
        return SELECT_MICRO;
    }
    if (n >= 64 && scale_check(n, a, NULL, z, tol, b)) return SELECT_SCALE;
    if (n >= 224 && n <= 12288 && fegetround() == FE_TONEAREST) {
        volatile double tiny = DBL_MIN;
        volatile double sub = tiny * .5;
        if (sub * 2 == tiny && polyroots_curved_propose(n, a, z)) {
            int k = 0;
            while (k < n && isfinite(z[k].re) && isfinite(z[k].im) && arc_peak(z[k])) ++k;
            if (k == n && (radial_check(n, a, z, NULL, tol, b) ||
                           wide_product(n, a, z, tol, b) == ARC_ACCEPT))
                return SELECT_CURVED;
        }
    }
#endif
    if (real && n >= 129 && n <= 32768 && tol > fmax(3.e-14, 1.5e-17 * n)) {
        int route = select_grid(n, real, a, z, tol, b);
        if (route) return route;
    }
    if (n <= 384) {
        int route = (y < 0x1p-740 || y > 0x1p740) ? select_recenter(n, a, z, tol, b) : 0;
        if (!route && !polyroots_micro(n, a, z, tol, b)) route = SELECT_MICRO;
        if (route) {
            if (b->first_bits == -13) r->relative = 1.e-10;
            return route;
        }
    }
#ifdef POLYROOTS_HAVE_ARC
    if (wide && n >= 224) {
        PolyRootsReport report;
        if (!polyroots_dispatch(n, real, real ? NULL : a, z, &report, POLYROOTS_PROPOSE) &&
            (radial_check(n, a, z, NULL, tol, b) || select_checked(n, a, z, tol, real != NULL, b)))
            return SELECT_RADIAL;
        return 0;
    }
#endif
    if (n <= 384 && !(n & 1) && polyroots_near_pairs(n, a, z) &&
        select_checked(n, a, z, tol, real != NULL, b))
        return SELECT_NEAR_PAIRS;
    if (n > 384 && tol > fmax(3.e-14, 1.5e-17 * n)) {
        int route = polyroots_sweep_propose(n, a, z);
        if (route && select_checked(n, a, z, tol, real != NULL, b))
            return route == 2 ? SELECT_NEAR_PAIRS : SELECT_SWEEP;
    }
    return 0;
}

int polyroots_try_select(int n, const double *real, const cpx *a, cpx *z, double tol, int include_core,
                    SelectReport *report) {
    if (n < 1 || n > (1 << 20) || !z || (!!real == !!a) || !report || !(tol > 0. && tol < 1.))
        return POLYROOTS_BAD_INPUT;
    *report = (SelectReport){.relative = -1.};
    if (!select_nearest()) return POLYROOTS_UNRESOLVED;
    cpx *buf = NULL;
    if (real) {
        buf = malloc((size_t)(n + 1) * sizeof(*buf));
        if (!buf) return -1;
        a = buf;
    }
    int status = POLYROOTS_BAD_INPUT;
    int count = select_support(n, real, buf, a);
    if (count < 1 || (!a[n].re && !a[n].im)) goto done;
    status = POLYROOTS_UNRESOLVED;
    int offset = 0;
    while (offset < n && !(a[offset].re || a[offset].im)) ++offset;
#ifdef POLYROOTS_HAVE_RINGS
    if (select_repeated(n - offset, count - 1, a + offset, z + offset, tol, report))
        report->route = SELECT_RING;
#endif
    if (!report->route && offset < n)
        report->route = select_proposal(n - offset, real ? real + offset : NULL, a + offset,
                                        z + offset, tol, report);
    if (report->route) {
        for (int i = 0; i < offset; ++i) z[i] = (cpx){0., 0.};
        status = 0;
    } else if (include_core) {
        report->relative = -1.;
        status = real ? polyroots_solve_real_accelerated(n, real, z, tol, &report->bounds, NULL)
                      : polyroots_solve_complex_accelerated(n, a, z, tol, &report->bounds, NULL);
    }
    if (!status) {
        PolyRootsBounds b = report->bounds;
        if (!(b.normwise >= 0. && b.normwise <= tol && b.envelope >= 0. && b.envelope <= tol))
            status = POLYROOTS_NOT_VERIFIED;
        if (report->relative < 0. && b.first_bits == -5) report->relative = 1.e-10;
    }
done:
    free(buf);
    return status;
}
