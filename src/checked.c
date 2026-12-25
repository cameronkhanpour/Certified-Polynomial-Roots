/* Public checked entry points in the optional libpolyroots_check build. */
#include "product_internal.h"
#include "lift.h"
#include "power.h"
#include "short_check.h"
#include "orbit_check.h"

#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    cpx z;
    double phase;
} Point;

/* Stable, bounded-work rearrangement. A poor order can increase an
 * enclosure width, but cannot invalidate a computed upper bound. */
static void by_phase(Point *v, Point *work, int n) {
    if (n < 2) return;
    int m = n / 2;
    by_phase(v, work, m);
    by_phase(v + m, work, n - m);
    for (int i = 0, j = m, k = 0; k < n; ++k)
        work[k] = (j == n || (i < m && v[i].phase <= v[j].phase)) ? v[i++] : v[j++];
    for (int k = 0; k < n; ++k) v[k] = work[k];
}

/* Make nearly uniform phase order cheap while preserving the stable
 * order of the comparison sort even when many phases coincide. Each
 * finite phase maps monotonically to one bin. The fallback gives the
 * same bound on work for an entirely clustered input. */
static Point *phase_order(Point *v, int n) {
    Point *work = v + n;
    if (n < 32) {
        by_phase(v, work, n);
        return v;
    }
    int sorted = 1;
    for (int j = 1; j < n; ++j) {
        if (v[j - 1].phase > v[j].phase) {
            sorted = 0;
            break;
        }
    }
    if (sorted) return v;
    int bins = 8;
    while (bins * 6 < n) bins *= 2;
    int *counts = calloc((size_t)bins + 1, sizeof(*counts));
    if (!counts) {
        by_phase(v, work, n);
        return v;
    }
    double mul = 0.25 * bins;
    for (int i = 0; i < n; ++i) {
        int k = (int)((v[i].phase + 2.) * mul);
        ++counts[k < 0 ? 0 : k >= bins ? bins - 1 : k];
    }
    int end = 0;
    for (int k = 0; k < bins; ++k) {
        int c = counts[k];
        counts[k] = end;
        end += c;
    }
    for (int i = 0; i < n; ++i) {
        int k = (int)((v[i].phase + 2.) * mul);
        work[counts[k < 0 ? 0 : k >= bins ? bins - 1 : k]++] = v[i];
    }
    int start = 0;
    for (int k = 0; k < bins; ++k) {
        end = counts[k];
        if (end - start > 18)
            by_phase(work + start, v, end - start);
        else {
            for (int i = start + 1; i < end; ++i) {
                Point item = work[i];
                int j = i;
                while (j > start && item.phase < work[j - 1].phase) {
                    work[j] = work[j - 1];
                    --j;
                }
                work[j] = item;
            }
        }
        start = end;
    }
    free(counts);
    return work;
}

#include "arc_check.h"
#ifndef POLYROOTS_ORDER_ONLY
#include "matched_orbit.h"
#include "ring_power.h"

/* The numerical solver sometimes returns whole copies of a shorter
 * list. Check the copies exactly before sorting just one of them.
 * This also keeps identical roots together on phase ties. */
static int copies(int n, const cpx *z) {
#ifndef POLYROOTS_NO_PRODUCT_REUSE
    if (n >= 48) {
        for (int m = 2; m <= 3; ++m) {
            if (n % m) continue;
            int d = n / m, j = d;
            for (; j < n; ++j)
                if (z[j].re != z[j - d].re || z[j].im != z[j - d].im) break;
            if (j == n) return m;
        }
    }
#else
    (void)n;
    (void)z;
#endif
    return 1;
}

static int exponent(cpx z) {
    int e;
    frexp(fmax(fabs(z.re), fabs(z.im)), &e);
    return e;
}

/* Heuristic for products with 1-norms growing like sqrt(subtree size).
 * Acceptance is independent of this heuristic. */
static int budget(const cpx *a, int n, int start, double tolerance) {
    int t = 0, e, lo = exponent(a[start]), hi = exponent(a[n]);
    int peak = hi;
    frexp(tolerance, &e);
    for (int k = n - start - 1; k > 0; k >>= 1) ++t;
    for (int k = start; k < n; ++k) {
        if (a[k].re == 0 && a[k].im == 0) continue;
        int h = exponent(a[k]);
        if (h > peak) peak = h;
    }
    int spread = peak - (lo < hi ? lo : hi);
    int p = 1 - e + (t * t + 3) / 4 + t + 12;
#ifdef POLYROOTS_COMPACT_CHECK
    /* Fixed-grid control used by the range experiment. */
    if (spread > 8) p += spread - 8;
#else
    /* Extra margin for many levels and large endpoint ratios. */
    if (spread > 5) p += spread - 5;
    if (t > 12) p += t - 12;
    if (spread >= 32) p += t + 8;
    if (spread >= 192) p += 16;
#endif
    p = 32 * ((p + 31) / 32);
    if (p < 96) p = 96;
    if (peak - hi + t >= 28 && p < 160) p = 160;
#ifdef POLYROOTS_COMPACT_CHECK
    return p > 256 ? 256 : p;
#else
    return p > POLYROOTS_PACKED_MAX_BITS ? POLYROOTS_PACKED_MAX_BITS : p;
#endif
}

static void reset(PolyRootsBounds *b) {
    if (b) *b = (PolyRootsBounds){INFINITY, INFINITY, 0, 0};
}

int polyroots_check_scaled_accelerated(int n, const cpx *a, const cpx *roots, const int *exponents,
                            double tolerance, PolyRootsBounds *bounds) {
    PolyRootsBounds tmp;
    if (!bounds) bounds = &tmp;
    reset(bounds);
    if (n < 1 || n > INT_MAX / 256 || !a || !roots || !exponents ||
        !(0 < tolerance && tolerance < 1) || (!a[0].re && !a[0].im) || (!a[n].re && !a[n].im))
        return POLYROOTS_BAD_INPUT;
#ifdef POLYROOTS_HAVE_ARC
    if (n > 32768 || fegetround() != FE_TONEAREST) return POLYROOTS_NOT_VERIFIED;
    volatile double tiny = DBL_MIN;
    volatile double sub = tiny * 0.5;
    if (sub * 2 != tiny) return POLYROOTS_NOT_VERIFIED;
    for (int j = 0; j <= n; ++j) {
        if (!isfinite(a[j].re) || !isfinite(a[j].im) ||
            (j < n && (!isfinite(roots[j].re) || !isfinite(roots[j].im))))
            return POLYROOTS_BAD_INPUT;
        if (j < n && !arc_peak(roots[j])) return POLYROOTS_NOT_VERIFIED;
    }
    if (wide_product_scaled(n, a, roots, exponents, tolerance, bounds) == ARC_ACCEPT) return 0;
#endif
    return POLYROOTS_NOT_VERIFIED;
}

int polyroots_check_samples_accelerated(int n, const cpx *a, const cpx *z, double tolerance, PolyRootsBounds *out) {
    PolyRootsBounds scratch;
    if (!out) out = &scratch;
    reset(out);
    if (n < 1 || n > INT_MAX / 256 || !a || !z || !(0 < tolerance && tolerance < 1) ||
        (!a[0].re && !a[0].im) || (!a[n].re && !a[n].im))
        return POLYROOTS_BAD_INPUT;
    for (int j = 0; j <= n; ++j) {
        if (!isfinite(a[j].re) || !isfinite(a[j].im) ||
            (j < n && (!isfinite(z[j].re) || !isfinite(z[j].im))))
            return POLYROOTS_BAD_INPUT;
    }
#ifdef POLYROOTS_HAVE_ARC
    if (sample_try(n, a, z, tolerance, 0, out) == ARC_ACCEPT) return 0;
#endif
    return POLYROOTS_NOT_VERIFIED;
}

int polyroots_solve_ring_accelerated(int n, const cpx *a, cpx *roots, double tolerance, PolyRootsBounds *bounds,
                          double *relative) {
    reset(bounds);
    if (relative) *relative = INFINITY;
    if (n < 2 || n > INT_MAX / 256 || !a || !roots || !(0 < tolerance && tolerance < 1) ||
        (!a[0].re && !a[0].im) || (!a[n].re && !a[n].im))
        return POLYROOTS_BAD_INPUT;
    for (int j = 0; j <= n; ++j)
        if (!isfinite(a[j].re) || !isfinite(a[j].im)) return POLYROOTS_BAD_INPUT;
#ifdef POLYROOTS_HAVE_RINGS
    if (matched_ring(n, a, NULL, roots, tolerance, bounds, relative)) return 0;
#endif
    return POLYROOTS_NOT_VERIFIED;
}

#endif

/* Continuous angle order on each open half plane. Even a rounded tie
 * only changes the product tree. The proof allows any permutation. */
static double cheap_phase(cpx z) {
    double sum = fabs(z.re) + fabs(z.im);
    if (!sum || !isfinite(sum)) return atan2(z.im, z.re);
    double y = z.im / sum;
    return z.re < 0 ? copysign(2., z.im) - y : y;
}

#ifndef POLYROOTS_ORDER_ONLY

#ifdef POLYROOTS_HAVE_ARC
/* Optional proposal for a real polynomial. Never used to check
 * somebody else's points. */
static int mirror_real(const cpx *a, int n) {
    for (int j = 0; j <= n; ++j)
        if (a[j].im) return 0;
    return 1;
}

static void mirror_project(cpx *z, cpx *low, int n) {
    int c = mirror_shift(z, n);
    for (int i = 0; i < n; ++i) {
        if (mirror_axis(z[i])) {
            z[i].im = copysign(0., z[i].im);
            if (low) low[i].im = 0.;
            continue;
        }
        int j = c - i;
        if (j <= i || j >= n || mirror_axis(z[j])) continue;
        if (mirror_equal(z[i], z[j]) && (!low || mirror_equal(low[i], low[j]))) continue;
        double a = fabs(z[i].re - z[j].re), b = fabs(z[i].im + z[j].im);
        if (!(a + b <= 0x1p-40 * arc_peak(z[i]))) continue;
        Pair u = two_sum(.5 * z[i].re, .5 * z[j].re);
        Pair v = two_sum(.5 * z[i].im, -.5 * z[j].im);
        if (low) {
            u = two_sum(u.h, u.l + .5 * (low[i].re + low[j].re));
            v = two_sum(v.h, v.l + .5 * (low[i].im - low[j].im));
            low[i] = (cpx){u.l, v.l};
            low[j] = (cpx){u.l, -v.l};
        }
        z[i] = (cpx){u.h, v.h};
        z[j] = (cpx){u.h, -v.h};
    }
}

#endif

/* With projected==NULL this checks the supplied list as given,
 * using only the selected Fourier test. The solver may separately
 * request a symmetric proposal and the automatic arc test. */

static int check_sorted_grid(int n, const cpx *a, const cpx *z, double tolerance, PolyRootsBounds *out,
                             int midpoint, cpx *projected) {
    PolyRootsBounds scratch;
    if (!out) out = &scratch;
    reset(out);
    if (n < 1 || n > INT_MAX / 256 || !a || !z || !(0 < tolerance && tolerance < 1) ||
        (!a[0].re && !a[0].im) || (!a[n].re && !a[n].im))
        return POLYROOTS_BAD_INPUT;
    for (int j = 0; j <= n; ++j) {
        if (!isfinite(a[j].re) || !isfinite(a[j].im) ||
            (j < n && (!isfinite(z[j].re) || !isfinite(z[j].im))))
            return POLYROOTS_BAD_INPUT;
    }
#ifdef POLYROOTS_HAVE_ARC
    if (n > ARC_TREE_MAX || (midpoint && n < 256)) return POLYROOTS_NOT_VERIFIED;
    Point *v = malloc(2 * (size_t)n * sizeof(*v));
    cpx *sorted = malloc((size_t)n * sizeof(*sorted));
    if (!v || !sorted) {
        free(v);
        free(sorted);
        return -1;
    }
    for (int j = 0; j < n; ++j) v[j] = (Point){z[j], cheap_phase(z[j])};
    Point *u = phase_order(v, n);
    for (int j = 0; j < n; ++j) sorted[j] = u[j].z;
    free(v);
    if (projected) mirror_project(sorted, NULL, n);
    int mode = projected ? ARC_AUTO : midpoint ? ARC_BAND_ONLY : ARC_FOURIER_ONLY;
    int decision = arc_check(n, a, sorted, 1, tolerance, out, mode);
    if (projected && decision == ARC_ACCEPT) memcpy(projected, sorted, (size_t)n * sizeof(*sorted));
    free(sorted);
    if (decision == ARC_ACCEPT) return 0;
#else
    (void)midpoint;
    (void)projected;
#endif
    return POLYROOTS_NOT_VERIFIED;
}

int polyroots_check_band_accelerated(int n, const cpx *a, const cpx *z, double tolerance, PolyRootsBounds *out) {
    return check_sorted_grid(n, a, z, tolerance, out, 1, NULL);
}

int polyroots_check_arcs_accelerated(int n, const cpx *a, const cpx *z, double tolerance, PolyRootsBounds *out) {
    return check_sorted_grid(n, a, z, tolerance, out, 0, NULL);
}

static int check_with_adjacent(int n, const cpx *a, const cpx *roots, double tolerance,
                               PolyRootsBounds *bounds, int accelerated, double *adjacent) {
    if (adjacent) *adjacent = INFINITY;
    PolyRootsBounds tmp;
    if (!bounds) bounds = &tmp;
    reset(bounds);
    if (!(0 < tolerance && tolerance < 1) || n < 0 || n > INT_MAX / 256 || !a || (n && !roots))
        return POLYROOTS_BAD_INPUT;
    int start = 0;
    for (int k = 0; k <= n; ++k) {
        if (!isfinite(a[k].re) || !isfinite(a[k].im)) return POLYROOTS_BAD_INPUT;
        if (a[k].re == 0 && a[k].im == 0) {
            if (k == n) return POLYROOTS_BAD_INPUT;
            if (k == start) ++start;
        }
        if (k < n && (!isfinite(roots[k].re) || !isfinite(roots[k].im))) return POLYROOTS_BAD_INPUT;
    }
#ifdef POLYROOTS_HAVE_MATCHED
    if (accelerated && !start && matched_orbit(n, a, roots, NULL, tolerance, bounds, NULL)) return 0;
#endif
#ifdef POLYROOTS_HAVE_RINGS
    if (accelerated && !start && matched_ring(n, a, roots, NULL, tolerance, bounds, NULL)) return 0;
#endif
#ifdef POLYROOTS_HAVE_ORBIT
    if (!start && orbit_check(n, a, roots, tolerance, bounds)) return 0;
#endif
    int m = copies(n, roots), length = n / m;
    Point *v = n ? malloc(2 * (size_t)length * sizeof(*v)) : NULL;
    cpx *sorted = n ? malloc((size_t)n * sizeof(*sorted)) : NULL;
    if (n && (!v || !sorted)) {
        free(v);
        free(sorted);
        return -1;
    }
    for (int i = 0; i < length; ++i)
        v[i] = (Point){roots[i], accelerated ? cheap_phase(roots[i]) : atan2(roots[i].im, roots[i].re)};
    Point *items = v;
    if (n) {
        if (accelerated)
            items = phase_order(v, length);
        else
            by_phase(v, v + length, length);
    }
    for (int i = 0; i < length; ++i)
        for (int j = 0; j < m; ++j) sorted[m * i + j] = items[i].z;
    free(v);
#ifdef POLYROOTS_HAVE_ARC
    if (accelerated) {
        int decision = ARC_UNDECIDED;
        if (!start) {
            decision = arc_check(n, a, sorted, m, tolerance, bounds, ARC_AUTO);
#ifndef POLYROOTS_NO_ARC_EXTENSIONS
            if (decision == ARC_UNDECIDED && n >= 2048)
                decision = sample_try(n, a, sorted, tolerance, 1, bounds);
#endif
        } else if (start < n) {
            int count = 0;
            for (int i = 0; i < n; ++i)
                if (sorted[i].re || sorted[i].im) sorted[count++] = sorted[i];
            for (int i = count; i < n; ++i) sorted[i] = (cpx){0, 0};
            if (count == n - start)
                decision = arc_check(count, a + start, sorted, m, tolerance, bounds, ARC_AUTO);
        }
        if (decision != ARC_UNDECIDED) {
            free(sorted);
            return decision == ARC_ACCEPT ? 0 : POLYROOTS_NOT_VERIFIED;
        }
    }
#else
    (void)accelerated;
#endif
#ifdef POLYROOTS_HAVE_SHORT
    if (short_check(n, a, sorted, tolerance, bounds)) {
        free(sorted);
        return 0;
    }
#endif
    int bits = budget(a, n, start, tolerance);
    bounds->first_bits = bits;
    int status = POLYROOTS_NOT_VERIFIED;
    for (int i = 0; i < 2; ++i) {
        double nb, eb;
        bounds->last_bits = bits;
        int mode = i ? POLYROOTS_SHARP : POLYROOTS_TAPERED;
#ifdef POLYROOTS_COARSE_BOUND
        if (i) mode = POLYROOTS_UNIFORM;
#endif
        double ab;
        int rc = adjacent ? polyroots_product_adjacent(n, a, sorted, bits, mode, &nb, &eb, &ab)
                          : polyroots_product_core(n, a, sorted, bits, mode, &nb, &eb);
        if (rc < 0) {
            status = rc;
            break;
        }
        if (!rc && fmax(nb, eb) < fmax(bounds->normwise, bounds->envelope)) {
            bounds->normwise = nb;
            bounds->envelope = eb;
            if (nb <= tolerance && eb <= tolerance) {
                if (adjacent) *adjacent = ab;
                status = 0;
                break;
            }
        }
#ifdef POLYROOTS_COMPACT_CHECK
        int limit = 256;
#else
        int limit = POLYROOTS_PACKED_MAX_BITS;
#endif
        if (bits == limit) break;
        bits = bits > limit - 64 ? limit : bits + 64;
    }
    free(sorted);
    return status;
}

static int check_candidate(int n, const cpx *a, const cpx *roots, double tolerance,
                           PolyRootsBounds *bounds, int accelerated) {
    return check_with_adjacent(n, a, roots, tolerance, bounds, accelerated, NULL);
}

int polyroots_check_candidate(int n, const cpx *a, const cpx *roots, double tolerance,
                         PolyRootsBounds *bounds) {
    return check_candidate(n, a, roots, tolerance, bounds, 0);
}

int polyroots_check_candidate_accelerated(int n, const cpx *a, const cpx *roots, double tolerance,
                               PolyRootsBounds *bounds) {
    return check_candidate(n, a, roots, tolerance, bounds, 1);
}

#include "arc_match.h"

/* Both limbs are part of the returned answer. Their componentwise sum
 * is interpreted exactly. Phase ordering is helpful but never assumed. */
int polyroots_check_split_accelerated(int n, const cpx *a, const cpx *hi, const cpx *lo, double tolerance,
                           PolyRootsBounds *bounds) {
    PolyRootsBounds tmp;
    if (!bounds) bounds = &tmp;
    reset(bounds);
    if (n < 1 || n > INT_MAX / 256 || !hi || !lo || !a || !(0 < tolerance && tolerance < 1) ||
        (!a[0].re && !a[0].im) || (!a[n].re && !a[n].im))
        return POLYROOTS_BAD_INPUT;
#ifdef POLYROOTS_HAVE_ARC
    int small = n <= ARC_TREE_MAX && fegetround() == FE_TONEAREST;
    volatile double tiny = DBL_MIN;
    volatile double sub = tiny * 0.5;
    if (sub * 2 != tiny) small = 0;
    for (int i = 0; i < n; ++i) {
        if (!(fabs(hi[i].re) <= 0x1p95 && fabs(hi[i].im) <= 0x1p95 && fabs(lo[i].re) <= 0x1p95 &&
              fabs(lo[i].im) <= 0x1p95) ||
            (hi[i].re == -lo[i].re && hi[i].im == -lo[i].im))
            small = 0;
    }
    for (int i = 0; i <= n; ++i)
        if (!in_range(a[i].re) || !in_range(a[i].im)) small = 0;
    if (small && arc_peak(a[0]) >= 0x1p-96 && arc_peak(a[n]) >= 0x1p-96) {
        int decision = arc_standard(n, a, hi, lo, 1, tolerance, bounds, ARC_AUTO);
        if (decision != ARC_UNDECIDED) return decision == ARC_ACCEPT ? 0 : POLYROOTS_NOT_VERIFIED;
    }
#endif
    /* Reject nonfinite inputs before using their exponents. */
    for (int i = 0; i <= n; ++i)
        if (!isfinite(a[i].re) || !isfinite(a[i].im)) return POLYROOTS_BAD_INPUT;
    int bits = budget(a, n, 0, tolerance);
    bounds->first_bits = bounds->last_bits = bits;
    int rc = polyroots_bound_split(n, a, hi, lo, bits, &bounds->normwise, &bounds->envelope);
    if (rc < 0) return rc;
    if (!rc && bounds->normwise <= tolerance && bounds->envelope <= tolerance) return 0;
    return POLYROOTS_NOT_VERIFIED;
}

/* The last subtraction can lose most of the significant bits of a
 * small update. Preserve the omitted component, sort the two arrays
 * with a single permutation, and check their exact pointwise sums. */
int polyroots_solve_split_accelerated(int n, const cpx *a, cpx *hi, cpx *lo, double tolerance,
                           PolyRootsBounds *bounds) {
    if (bounds) reset(bounds);
    if (n < 1 || n > INT_MAX / 256 || !hi || !lo || !a || !(0 < tolerance && tolerance < 1) ||
        (!a[0].re && !a[0].im) || (!a[n].re && !a[n].im))
        return POLYROOTS_BAD_INPUT;
    for (int i = 0; i <= n; ++i)
        if (!isfinite(a[i].re) || !isfinite(a[i].im)) return POLYROOTS_BAD_INPUT;
    if (n > (1 << 22) || fast_ea_accelerated_extra(n, a, hi, lo)) return POLYROOTS_UNRESOLVED;
    Point *v = malloc(2 * (size_t)n * sizeof(*v));
    if (!v) return -1;
    for (int i = 0; i < n; ++i) {
        if (!(isfinite(hi[i].re) && isfinite(hi[i].im) && isfinite(lo[i].re) &&
              isfinite(lo[i].im))) {
            free(v);
            return POLYROOTS_UNRESOLVED;
        }
        v[i] = (Point){{i, 0.}, cheap_phase(hi[i])};
    }
    Point *order = phase_order(v, n);
    Point *work = order == v ? v + n : v;
    for (int i = 0; i < n; ++i) work[i].z = hi[(int)order[i].z.re];
    for (int i = 0; i < n; ++i) hi[i] = work[i].z;
    for (int i = 0; i < n; ++i) work[i].z = lo[(int)order[i].z.re];
    for (int i = 0; i < n; ++i) lo[i] = work[i].z;
    free(v);
#if defined(POLYROOTS_HAVE_ARC) && !defined(POLYROOTS_NO_PROJECT)
    if (n >= 2048 && mirror_real(a, n)) mirror_project(hi, lo, n);
#endif
    return polyroots_check_split_accelerated(n, a, hi, lo, tolerance, bounds);
}

#ifndef POLYROOTS_NO_REFINEMENT
/* Preserve the cancellations of exact deflations and repeated lists.
 * A lift can carry statistics from several children. In this case the
 * top-level list is the only available refinement target. */
static int refine_list(int n, const cpx *a, cpx *z, const PolyRootsReport *report) {
    while (n > 0 && !a->re && !a->im) {
        ++a;
        ++z;
        --n;
    }
    if (n <= 1) return -1;
    int perturbed = report->retries != 0;
    if (report->lifted_roots || (!report->power_drop && !report->deflated_roots))
        return fast_ea_refine(n, a, z, perturbed);

    double *real = malloc((size_t)(n + 1) * sizeof(*real));
    if (!real) return -1;
    for (int k = 0; k <= n; ++k) {
        if (a[k].im) {
            free(real);
            real = NULL;
            break;
        }
        real[k] = a[k].re;
    }
    int rc = -1;
    if (report->power_drop) {
        int m;
        cpx *q = polyroots_power_factor(n, real, real ? NULL : a, &m);
        if (q) {
            int d = n / m;
            if (n - d == report->power_drop && !fast_ea_refine(d, q, z, perturbed)) {
                for (int j = 1; j < m; ++j) memcpy(z + j * d, z, (size_t)d * sizeof(*z));
                rc = 0;
            }
            free(q);
        }
    } else if (real) {
        int removed = 0;
        double *q = polyroots_deflate_exact(n, real, z, &removed);
        if (q && removed == report->deflated_roots) {
            int d = n - removed;
            cpx *c = malloc((size_t)(d + 1) * sizeof(*c));
            if (c) {
                for (int k = 0; k <= d; ++k) c[k] = (cpx){q[k], 0};
                rc = fast_ea_refine(d, c, z + removed, perturbed);
                free(c);
            }
        }
        free(q);
    }
    free(real);
    return rc;
}
#endif

static int finish(int n, const cpx *a, cpx *roots, double tolerance, PolyRootsBounds *bounds,
                  const PolyRootsReport *report, int accelerated, double *adjacent) {
    int rc = check_with_adjacent(n, a, roots, tolerance, bounds, accelerated, adjacent);
#ifndef POLYROOTS_NO_REFINEMENT
    if (rc != POLYROOTS_NOT_VERIFIED || n <= 1) return rc;
    /* Retain the original diagnostics unless both global tests pass.
     * No solver status alone can authorize the replacement. */
    cpx *trial = malloc((size_t)n * sizeof(*trial));
    if (!trial) return rc;
    memcpy(trial, roots, (size_t)n * sizeof(*trial));
    PolyRootsBounds b;
    if (!refine_list(n, a, trial, report) &&
        !check_with_adjacent(n, a, trial, tolerance, &b, accelerated, adjacent)) {
        memcpy(roots, trial, (size_t)n * sizeof(*trial));
        if (bounds) *bounds = b;
        rc = 0;
    }
    free(trial);
#else
    (void)report;
#endif
    return rc;
}

/* Only a global certificate can accept the fast candidate. If this path
 * declines, try Bounded from scratch with its original parameters. */
static int try_proposal(int n, const double *real, const cpx *a, cpx *roots, double tolerance,
                        PolyRootsBounds *bounds, PolyRootsReport *report, double *adjacent) {
#ifdef POLYROOTS_HAVE_MATCHED
    if (matched_orbit(n, a, NULL, roots, tolerance, bounds, report)) return 1;
#endif
#ifdef POLYROOTS_HAVE_RINGS
    if (matched_ring(n, a, NULL, roots, tolerance, bounds, NULL)) {
        *report = (PolyRootsReport){0};
        return 1;
    }
#endif
    if (polyroots_try_forward(n, a, roots, tolerance, bounds)) {
        *report = (PolyRootsReport){0};
        return 1;
    }
    if (n < 56 || tolerance < 0x1p-48) return 0;
#ifdef POLYROOTS_HAVE_ARC
    if (n >= 128 && n <= 32768 && fegetround() == FE_TONEAREST) {
        volatile double tiny = DBL_MIN;
        volatile double sub = tiny * 0.5;
        if (sub * 2 == tiny && !fast_ea_coherent(n, a, roots, tolerance)) {
            int k = 0;
            while (k < n && isfinite(roots[k].re) && isfinite(roots[k].im) && arc_peak(roots[k]))
                ++k;
            PolyRootsBounds trial;
            if (k == n && wide_product(n, a, roots, tolerance, &trial) == ARC_ACCEPT) {
                if (bounds) *bounds = trial;
                *report = (PolyRootsReport){0};
                return 1;
            }
        }
    }
#endif
    if (polyroots_dispatch(n, real, real ? NULL : a, roots, report, POLYROOTS_PROPOSE)) return 0;
#if defined(POLYROOTS_HAVE_ARC) && !defined(POLYROOTS_NO_PROJECT)
    if (n >= 2048 && n <= ARC_TREE_MAX && (real || mirror_real(a, n)) && copies(n, roots) == 1 &&
        !check_sorted_grid(n, a, roots, tolerance, bounds, 0, roots))
        return 1;
#endif
    if (!finish(n, a, roots, tolerance, bounds, report, 1, adjacent)) return 1;
    reset(bounds);
    return 0;
}

static int solve_complex(int n, const cpx *a, cpx *roots, double tolerance, PolyRootsBounds *bounds,
                         PolyRootsReport *report, int accelerated, double *adjacent) {
    if (adjacent) *adjacent = INFINITY;
    reset(bounds);
    if (!(0 < tolerance && tolerance < 1)) return POLYROOTS_BAD_INPUT;
    PolyRootsReport tmp;
    if (!report) report = &tmp;
    if (accelerated && try_proposal(n, NULL, a, roots, tolerance, bounds, report, adjacent)) return 0;
    int rc = polyroots_solve_complex_bounded(n, a, roots, report);
    return rc ? rc : finish(n, a, roots, tolerance, bounds, report, accelerated, adjacent);
}

static int solve_real(int n, const double *a, cpx *roots, double tolerance, PolyRootsBounds *bounds,
                      PolyRootsReport *report, int accelerated, double *adjacent) {
    if (adjacent) *adjacent = INFINITY;
    reset(bounds);
    if (!(0 < tolerance && tolerance < 1)) return POLYROOTS_BAD_INPUT;
    PolyRootsReport tmp;
    if (!report) report = &tmp;
    if (n < 0 || n > INT_MAX / 256 || !a || (n && !roots)) return POLYROOTS_BAD_INPUT;
    cpx *c = malloc((size_t)(n + 1) * sizeof(*c));
    if (!c) return -1;
    for (int k = 0; k <= n; ++k) c[k] = (cpx){a[k], 0};
    if (accelerated && try_proposal(n, a, c, roots, tolerance, bounds, report, adjacent)) {
        free(c);
        return 0;
    }
    int rc = polyroots_solve_real_bounded(n, a, roots, report);
    if (!rc) rc = finish(n, c, roots, tolerance, bounds, report, accelerated, adjacent);
    free(c);
    return rc;
}

int polyroots_solve_complex_checked(int n, const cpx *a, cpx *roots, double tolerance,
                               PolyRootsBounds *bounds, PolyRootsReport *report) {
    return solve_complex(n, a, roots, tolerance, bounds, report, 0, NULL);
}

int polyroots_solve_real_checked(int n, const double *a, cpx *roots, double tolerance,
                            PolyRootsBounds *bounds, PolyRootsReport *report) {
    return solve_real(n, a, roots, tolerance, bounds, report, 0, NULL);
}

int polyroots_solve_complex_accelerated(int n, const cpx *a, cpx *roots, double tolerance, PolyRootsBounds *bounds,
                             PolyRootsReport *report) {
    return solve_complex(n, a, roots, tolerance, bounds, report, 1, NULL);
}

int polyroots_solve_real_accelerated(int n, const double *a, cpx *roots, double tolerance, PolyRootsBounds *bounds,
                          PolyRootsReport *report) {
    return solve_real(n, a, roots, tolerance, bounds, report, 1, NULL);
}

int polyroots_solve_complex_adjacent(int n, const cpx *a, cpx *roots, double tolerance,
                                PolyRootsBounds *bounds, PolyRootsReport *report, double *adjacent) {
    return solve_complex(n, a, roots, tolerance, bounds, report, 1, adjacent);
}

int polyroots_solve_real_adjacent(int n, const double *a, cpx *roots, double tolerance,
                             PolyRootsBounds *bounds, PolyRootsReport *report, double *adjacent) {
    return solve_real(n, a, roots, tolerance, bounds, report, 1, adjacent);
}
#endif
