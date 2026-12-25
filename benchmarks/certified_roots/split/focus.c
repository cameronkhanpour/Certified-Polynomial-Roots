/* Local certificates using weighted, shifted Fourier samples.
 * Like Enclose, success is conditional on the
 * separate distinctness and energy checks. No accuracy assumption on the
 * supplied coordinates is made by the acceptance proof. */
#include "enclose_kernels.h"
#include "focus.h"
#ifndef CERTIFIED_ROOTS_COMPACT
enum { EXTRA_BYTES = 0 };
#define fast_weights grow_weights
#define short_table twiddles
#endif

#if defined(CERTIFIED_ROOTS_COMPACT) && defined(_OPENMP) && defined(__GCC_HAVE_SYNC_COMPARE_AND_SWAP_8)
#define TEAM_CELLS
#endif
#ifdef CERTIFIED_ROOTS_BAND
#include "band.h"
#elif defined(CERTIFIED_ROOTS_SPECTRAL)
#include "spectral.h"
#else
#include "edge_residual.h"
#endif

enum { MAX_LEVELS = 14, DIRECT = 512, PARCEL = 4096 };
#if defined(CERTIFIED_ROOTS_ARC_MINI)
/* Use the original unpaired center and side checks from m=1024.
 * Short rows are zero-extended for the two 512-coefficient disks. */
#if defined(CERTIFIED_ROOTS_PAIRED) || defined(CERTIFIED_ROOTS_SPECTRAL) || defined(CERTIFIED_ROOTS_BAND)
#error CERTIFIED_ROOTS_ARC_MINI requires the ordinary unpaired verifier
#endif
enum { FOCUS_MIN_DEGREE = 1 };
#elif defined(CERTIFIED_ROOTS_GRID_SMALL)
/* Use the unpaired formula with the original minimum transform length.
 * This target also covers a low-degree factor of a larger polynomial. */
#if defined(CERTIFIED_ROOTS_PAIRED) || defined(CERTIFIED_ROOTS_BAND) || defined(CERTIFIED_ROOTS_SPECTRAL)
#error CERTIFIED_ROOTS_GRID_SMALL requires the original unpaired grid
#endif
enum { FOCUS_MIN_DEGREE = DIRECT };
#else
enum { FOCUS_MIN_DEGREE = 4096 };
#endif

typedef struct {
    int count[2], begin[2];
} Sector;

typedef struct {
    const Z *coeff;
#ifdef CERTIFIED_ROOTS_BAND
    const Band *band;
#elif defined(CERTIFIED_ROOTS_SPECTRAL)
    const Spectral *spectral;
#endif
    const Tables *tab;
    B *grid;
#ifdef CERTIFIED_ROOTS_ARC_DYAD
    B *pairs;
#endif
    C *w;
    D *weights;
    Anchors *anchors;
    const Guess *ordered;
    double *data;
    C *out;
    double *errors;
    int n, workers, real;
    uint64_t *stats;
#ifdef CERTIFIED_ROOTS_RETAINED
    double *charge;
#endif
} Workspace;

#ifdef CERTIFIED_ROOTS_ARC_LOCAL
#include "arc_check.h"
#endif
#ifdef CERTIFIED_ROOTS_PAIRED
#include "focus_pair.h"
#define PAIR_EXTRA (2 * SIDE_REACH * sizeof(C))
#define PAIR_WEIGHTS 1
#else
#define PAIR_EXTRA 0
#define PAIR_WEIGHTS 0
#endif

/* The two outputs cover the small inner disk and its reciprocal. */
static int direct(const Workspace *q, Guess trial, double A) {
    int step = trial.reverse ? -1 : 1;
    const Z *p = q->coeff + (trial.reverse ? q->n : 0);
    Z x = trial.x;
    if (!(x.x * x.x + x.y * x.y < .649 && mass(x) > 0x1p-22))
        return -1;
#ifdef CERTIFIED_ROOTS_ARC_MINI
    int last = q->n < DIRECT ? q->n : DIRECT - 1;
#else
    int last = DIRECT - 1;
#endif
    C v = with(p[step * last]), d = with((Z){0., 0.});
    for (int j = last - 1; j >= 0; --j) {
        d = add(mul(d, with(x)), v);
        v = add(mul(v, with(x)), with(p[step * j]));
    }
    Z b = mainpart(d), y = mainpart(v);
    double B = mass(b);
    if (!(B > 0x1p-90 && B < 0x1p90 && mass(y) < 0x1p70))
        return -2;
    Z s = zdiv(y, b);
    double D1 = mass(s);
    double K = 64. * A, F = 0x1p-74 * A;
    double R = (4. / B) * (F * (1. + 16384. * D1) + 0x1p-46 * mass(y) + 4. * K * D1 * D1);
    if (!(D1 < 0x1p-17 && R > 0. && R < 0x1p-17 && 16. * K * R < B && 65536. * F < B))
        return -3;
    C z = add(with(x), with((Z){-s.x, -s.y}));
    double scale1 = mass(mainpart(z));
    if (!(scale1 > 0x1p-22))
        return -4;
    double e = (2. / scale1) * R + 0x1p-82;
    if (trial.reverse)
        z = inverse_c(z);
    if (!(e < 0x1p-44 && mass(mainpart(z)) > 0x1p-22 && mass(mainpart(z)) < 0x1p22))
        return -5;
    int i = trial.at;
    q->out[i] = z;
    q->errors[i] = e;
    if (trial.pair) {
        q->out[i + 1] = (C){z.x, neg(z.y)};
        q->errors[i + 1] = e;
    }
    return 0;
}

/* Hints only. Compute the same starting parameter on every thread,
 * independent of platform math-library internals. */
static inline double log_radius(double d) {
    double z = d;
    int exp2 = 0;
    if (z < .9375 || z > 1.0625) {
        z = frexp(z, &exp2);
        if (z < 0x1.6a09e667f3bcdp-1) {
            z *= 2.;
            --exp2;
        }
    }
    double x = (z - 1.) / (z + 1.), x2 = x * x;
    double p = 1. / 9.;
    if (exp2 || fabs(x) > .033) {
        p = 1. / 23.;
        for (int j = 21; j >= 9; j -= 2)
            p = fma(p, x2, 1. / j);
    }
    p = fma(p, x2, 1. / 7.);
    p = fma(p, x2, 1. / 5.);
    p = fma(p, x2, 1. / 3.);
    p = fma(p, x2, 1.);
    return fma(x, p, 0x1.62e42fefa39efp-2 * exp2);
}

static inline double phase_of(double x, double y) {
    static const double node[] = {0.,
                                  0x1.fd5ba9aac2f6ep-4,
                                  0x1.f5b75f92c80ddp-3,
                                  0x1.6f61941e4def0p-2,
                                  0x1.dac670561bb4fp-2,
                                  0x1.1e00babdefeb4p-1,
                                  0x1.4978fa3269ee1p-1,
                                  0x1.700a7c5784634p-1,
                                  0x1.921fb54442d18p-1};
    double a = fabs(x), b = fabs(y);
    double t = (a < b ? a : b) / (a < b ? b : a);
    int i = (int)(8. * t + .5);
    double u = i * .125;
    double v = (t - u) / fma(t, u, 1.), s = -v * v;
    double p = 1. / 13.;
    p = fma(p, s, 1. / 11.);
    p = fma(p, s, 1. / 9.);
    p = fma(p, s, 1. / 7.);
    p = fma(p, s, 1. / 5.);
    p = fma(p, s, 1. / 3.);
    double phase = fma(v, fma(p, s, 1.), node[i]);
    if (a < b)
        phase = 0x1.921fb54442d18p+0 - phase;
    if (x < 0.)
        phase = 0x1.921fb54442d18p+1 - phase;
    return copysign(phase, y);
}

static int choose(Guess *g, Z z, int full, int final) {
    double d = z.x * z.x + z.y * z.y;
    if (!(d >= 0x1p-40 && d <= 0x1p40))
        return -1;
    double rho = log_radius(d);
    int r = 0, m = full;
    if (fabs(rho) * m >= 48.) {
        r = 1;
        while (r < final && m * fabs(rho) >= 224.) {
            ++r;
            m /= 2;
        }
    }
    g->reverse = r && rho > 0.;
    if (r == final) {
        g->x = g->reverse ? zdiv((Z){1., 0.}, z) : z;
        g->j = 0;
        return r;
    }
    const double turn = 0x1.921fb54442d18p+2;
    double angle = phase_of(z.x, g->reverse ? -z.y : z.y);
    double t = angle * (m / turn), j = nearbyint(t);
    if (!(j >= -m && j <= m))
        return -1;
    g->j = ((int)j) & (m - 1);
    g->x = (Z){t - j, (r ? m * fabs(rho) - 168. : -m * rho) / turn};
    return r;
}

#ifndef CERTIFIED_ROOTS_SPECTRAL
/* Gaussian side grids are supported on the first half of a period. */
static inline double fill_side(B *grid, const Z *coeff, const D *weights, int n, int last, int i,
                               int reverse, int both) {
    D xs[LANES], ys[LANES];
    double mass_sum = 0.;
    for (int b = 0; b < LANES; ++b) {
        int j = i + b;
        if (j <= last) {
            D w = weights[j];
            Z a = coeff[reverse ? n - j : j];
            if (both)
                a.y = coeff[n - j].x;
            xs[b] = by(w, a.x);
            ys[b] = by(w, a.y);
            mass_sum += mass(a) * w.h;
        } else {
            xs[b] = ys[b] = line(0.);
        }
    }
    grid[i / LANES] = (B){gather(xs), gather(ys)};
    return mass_sum;
}

#endif

#if defined(CERTIFIED_ROOTS_ARC_MINI) || defined(CERTIFIED_ROOTS_ARC_QUICK)
#define CERTIFIED_ROOTS_ARC_CACHE
#include "arc_cache.h"
#endif

static int run_grid(const Workspace *q, int m, int side, Sector tasks) {
    int stride = m + 2 * SIDE_REACH;
    double *start = q->data + SIDE_REACH;
    Samples sm = {start, start + stride, start + 2 * stride, start + 3 * stride};
    D delta, ratio, scratch[SIDE_REACH + 1];
    int reach = side ? STANDARD_REACH : CENTER;
    const D *filter = scratch;
    const Anchors *anchors = q->anchors;
    const D *weights = q->weights;
    const C *w = q->w;
#ifdef CERTIFIED_ROOTS_ARC_CACHE
    const ArcPlan *plan = arc_constants(q, m, side);
    if (plan) {
        filter = plan->filter;
        anchors = &plan->anchors;
        weights = plan->weights;
        w = plan->w;
    } else
#endif
    {
#ifdef CERTIFIED_ROOTS_ARC_MINI
        short_table(q->w, m, q->tab);
#endif
        D slope = by(focus_pi, 4. / m);
        delta = times(slope, slope);
        if (side)
            delta = by(delta, 2.);
        ratio = exponential((C){by(delta, 2.), line(0.)}, 0, q->tab).x;
#ifdef CERTIFIED_ROOTS_ARC_QUICK
        /* The initial retained pass only builds samples. The first
         * consumers prepare their own tables in check_retained. */
        if (!q->charge)
#endif
        {
            for (int i = 0; i <= reach; ++i)
                scratch[i] =
                    exponential((C){line(-(double)i * i / (side ? 32. : 16.)), line(0.)}, 10, q->tab).x;
            focus_tables(q->anchors, m, side, q->tab);
        }
    }
    int n = q->n;
    int last = side && n > m / 2 ? m / 2 : n;
    int width = (side ? last : (n + 1) / 2) + 1;
    int blocks = m < PARCEL ? 1 : m / PARCEL;
    double parts[(1 << 21) / PARCEL];
    B *grid = q->grid;
#ifdef CERTIFIED_ROOTS_COMPACT
#if !defined(CERTIFIED_ROOTS_ARC_LOCAL) || (defined(CERTIFIED_ROOTS_ARC_CENTER_ONLY) && LANES == 8)
    int period = m / LANES;
#endif
#if LANES == 8 && defined(CERTIFIED_ROOTS_FOCUS_SIDES)
#ifdef CERTIFIED_ROOTS_ARC_CENTER_ONLY
    if (side)
#endif
    {
#ifdef CERTIFIED_ROOTS_ARC_CACHE
        if (plan)
            memcpy(grid + period, plan->phases, sizeof(plan->phases));
        else
#endif
            phase_grid(grid + period, w, m);
    }
#endif
#else
    int period = m;
#endif
    int bad = 0;
#ifndef CERTIFIED_ROOTS_SPECTRAL
    const Z *sources = q->coeff;
#endif
#ifdef CERTIFIED_ROOTS_BAND
    int active = q->band->m == m;
    if (active && !q->band->correction)
        sources = q->band->edge;
#endif
    int both = side && q->real && tasks.count[0] && tasks.count[1];
    for (int rev = 0; rev <= (side && !both); ++rev) {
        int count = tasks.count[rev] + (both ? tasks.count[1] : 0);
#ifdef CERTIFIED_ROOTS_RETAINED
        if (!count && !(q->charge && !side))
#else
        if (!count)
#endif
            continue;
        const Guess *items = q->ordered + tasks.begin[rev];
        double A = 1., weighted = 1.;
        int stop = n < m ? n : m;
        for (int j = 0; j <= stop; ++j)
            A += mass(q->coeff[rev ? n - j : j]) + (both ? mass(q->coeff[n - j]) : 0.);
#if defined(CERTIFIED_ROOTS_BAND) || defined(CERTIFIED_ROOTS_SPECTRAL)
        A += 2.;
#endif
        A *= 1.000001;
        q->stats[6] += (uint64_t)count * (2 * reach + 1);
        q->stats[7] += m;
        q->stats[8] += (uint64_t)(m / 2) * __builtin_ctz(m);
        q->stats[9] += last + 1;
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
#endif
#ifdef CERTIFIED_ROOTS_ARC_CACHE
            if (!plan)
#endif
            if (!rev || !tasks.count[0]) {
#ifdef _OPENMP
#pragma omp for
#endif
                for (int i = 0; i < width; i += PARCEL)
                    fast_weights(q->weights, i, width - i < PARCEL ? width : i + PARCEL, delta, ratio,
                                 side ? -168. / m : 0., q->tab);
            }
#ifdef _OPENMP
#pragma omp for
#endif
            for (int b = 0; b < blocks; ++b) {
                double s = 0.;
                int high = m < PARCEL ? m : (b + 1) * PARCEL;
#ifdef CERTIFIED_ROOTS_SPECTRAL
                for (int i = b * PARCEL; i < high; i += LANES)
                    s += spectral_fill(grid, q->spectral, weights, n, m, last, i, side, rev, both);
#else
                if (side) {
                    for (int i = b * PARCEL; i < high; i += LANES)
                        s += fill_side(grid, sources, weights, n, last, i, rev, both);
                } else {
                    for (int i = b * PARCEL; i < high; i += LANES)
                        s += fill_frequency(grid, sources, weights, n, m, i);
                }
#endif
                parts[b] = s;
            }
#ifdef _OPENMP
#pragma omp single
#endif
            {
                for (int j = 0; j < blocks; ++j)
                    weighted += parts[j];
#ifdef CERTIFIED_ROOTS_BAND
                weighted += side ? 512. : 0x1p20;
                if (active && side && q->band->correction)
                    weighted += 0x1p49 * sqrt(.25 * m) * q->band->peak;
#endif
                weighted *= 1.000001;
            }
#ifdef CERTIFIED_ROOTS_ARC_LOCAL
            int rc = ac_finish_grid(q, m, sm, side ? 0 : n / 2, weighted, !side, w);
            if (rc)
                return rc;
#else
            transform_grid(grid, m / LANES, w, period);
#ifdef _OPENMP
#pragma omp for
#endif
            for (int i = 0; i < m / LANES; i += LANES)
                finish_samples(grid, w, m, sm, i);
#endif
#ifdef CERTIFIED_ROOTS_BAND
            if (active && q->band->correction && !side) {
#ifdef _OPENMP
#pragma omp for
#endif
                for (int i = 0; i < m / 4; i += LANES)
                    band_adjust(q->band, sm, i);
            } else if (active && !q->band->correction) {
#ifdef _OPENMP
#pragma omp for
#endif
                for (int i = 0; i < m / 4; i += LANES)
                    band_insert(q->band, n, side, rev, both, q->w, sm, i);
            }
#endif
#ifdef _OPENMP
#pragma omp for
#endif
            for (int i = 0; i < count; i += LANES) {
                int rc = focus_group(items + i, count - i < LANES ? count - i : LANES, sm, w, m,
                                     anchors, filter, A, weighted, side, last < n, both, q->out,
                                     q->errors);
                if (rc < bad)
                    bad = rc;
            }
        }
#ifdef CERTIFIED_ROOTS_RETAINED
        if (q->charge && !side) {
            q->charge[0] = A;
            q->charge[1] = weighted;
        }
#endif
        if (bad < 0)
            return bad;
    }
    return 0;
}

/* For each disk insert every cell which can contain its matched root.
 * Two equal keys (or excessive probe length) defer to the projection
 * test. Different keys with the same hash are compared in full. */
#ifdef TEAM_CELLS
enum { MAX_PROBE = 256 };
#else
enum { MAX_PROBE = 64 };
#endif
static inline int place(uint64_t *tags, unsigned mask, int x, int y, int shared) {
    uint64_t xy = ((uint64_t)(uint32_t)x << 32) | (uint32_t)y;
    uint64_t tag = xy ^ UINT64_C(0x8000000080000000);
    uint64_t h = (tag ^ (tag >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    h = (h ^ (h >> 27)) * UINT64_C(0x94d049bb133111eb);
    unsigned slot = (unsigned)(h ^ (h >> 31)) & mask;
    for (int i = 0; i < MAX_PROBE; ++i) {
        uint64_t old;
#ifdef TEAM_CELLS
        if (shared) {
            old = 0;
            if (__atomic_compare_exchange_n(tags + slot, &old, tag, 0, __ATOMIC_RELAXED,
                                            __ATOMIC_RELAXED))
                return 1;
        } else
#else
        (void)shared;
#endif
        {
            old = tags[slot];
            if (!old) {
                tags[slot] = tag;
                return 1;
            }
        }
        if (old == tag)
            return 0;
        slot = (slot + 1) & mask;
    }
    return 0;
}

static inline int insert_cells(uint64_t *tags, unsigned mask, Z p, double scale, int shared) {
    double x = p.x * scale, y = p.y * scale;
    /* Every true high-limb displacement is below 2^(-13) in grid
       coordinates. Include rounding of the endpoints. */
    int a = (int)(x - 0x1p-12), b = (int)(y - 0x1p-12);
    int u = (int)(x + 0x1p-12), v = (int)(y + 0x1p-12);
    return place(tags, mask, a, b, shared) && (u == a || place(tags, mask, u, b, shared)) &&
           (v == b || place(tags, mask, a, v, shared)) &&
           (u == a || v == b || place(tags, mask, u, v, shared));
}

#ifdef TEAM_CELLS
static int parallel_cells(const C *out, int n, int full, uint64_t *tags, double scale,
                          int workers) {
    int ok = 1;
#pragma omp parallel num_threads(workers) reduction(& : ok)
    {
        if (!supported())
            ok = 0;
#pragma omp for
        for (int i = 0; i < full; ++i)
            tags[i] = 0;
#pragma omp for
        for (int i = 0; i < n; ++i)
            if (!insert_cells(tags, full - 1, mainpart(out[i]), scale, 1))
                ok = 0;
        /* With a hole in every aligned half block, no probe order
           could require MAX_PROBE cells. Replay serially otherwise. */
#pragma omp for
        for (int i = 0; i < full; i += MAX_PROBE / 2) {
            int j = 0;
            while (j < MAX_PROBE / 2 && tags[i + j])
                ++j;
            if (j == MAX_PROBE / 2)
                ok = 0;
        }
    }
    return ok;
}
#endif

static int cells(const C *out, int n, int full, uint64_t *tags, int workers) {
    double peak = 0.;
    for (int i = 0; i < n; ++i) {
        double a = mass(mainpart(out[i]));
        peak = peak > a ? peak : a;
    }
    if (!(peak > 0x1p-22 && peak < 0x1p22))
        return 0;
    int e;
    frexp(peak, &e);
    double scale = ldexp(1., 30 - e);
#ifdef TEAM_CELLS
    if (workers > 1 && n >= 16384 && parallel_cells(out, n, full, tags, scale, workers))
        return 1;
#else
    (void)workers;
#endif
    memset(tags, 0, (size_t)full * sizeof(uint64_t));
    for (int i = 0; i < n; ++i)
        if (!insert_cells(tags, full - 1, mainpart(out[i]), scale, 0))
            return 0;
    return 1;
}

static int reserve_grid(Workspace *q, int full, void **raw) {
    const int n = q->n;
    uint64_t *stats = q->stats;
#ifdef CERTIFIED_ROOTS_COMPACT
    size_t phases = full / LANES + LANES;
#else
    size_t phases = full;
#endif
    stats[2] = ((size_t)full * 2 + 2 * SIDE_REACH) * sizeof(C) + 63 + EXTRA_BYTES + PAIR_EXTRA;
    stats[3] = phases * sizeof(C) + (n + 1 + PAIR_WEIGHTS) * sizeof(D) +
               sizeof(Anchors);
    size_t base = (size_t)full * sizeof(C) + EXTRA_BYTES + PAIR_EXTRA;
    size_t bytes = base + 63;
#ifdef CERTIFIED_ROOTS_ARC_DYAD
    size_t pair_bytes = (full/(2*LANES)+2)*sizeof(B);
    bytes += pair_bytes;
    stats[2] += pair_bytes;
#endif
    *raw = malloc(bytes);
    if (*raw) {
        q->grid = (B *)(((uintptr_t)*raw + 63) & ~(uintptr_t)63);
#ifdef CERTIFIED_ROOTS_ARC_DYAD
        q->pairs = (B *)((unsigned char *)q->grid + base);
#endif
    }
    q->w = malloc(phases * sizeof(C));
    q->data = malloc((size_t)(full + 2 * SIDE_REACH) * sizeof(C));
    q->weights = malloc((size_t)(n + 1 + PAIR_WEIGHTS) * sizeof(D));
    q->anchors = malloc(sizeof(Anchors));
    if (!*raw || !q->w || !q->data || !q->weights || !q->anchors)
        return -102;
    return 0;
}

#ifdef CERTIFIED_ROOTS_RETAINED
#include "arc_retained.h"
#endif

#ifdef CERTIFIED_ROOTS_RETAINED
#ifdef CERTIFIED_ROOTS_ARC_DYAD
API int certified_roots_retained_dyad(const Z *coeff, Z *roots, int n, int real, int workers, C *out,
#else
API int certified_roots_retained_focus(const Z *coeff, Z *roots, int n, int real, int workers, C *out,
#endif
                             double *errors, uint64_t *stats, ArcReader propose) {
    if (!propose || workers != 1)
        return -100;
#elif defined(CERTIFIED_ROOTS_BAND)
API int certified_roots_band_focus(const Z *coeff, const Z *roots, int n, int real, int workers, C *out,
                         double *errors, uint64_t *stats, const Z *edge, const double *forward,
                         const double *reverse, const C *taps, const double *correction,
                         double peak) {
    if (!edge || !forward || !reverse || !taps || !band_team(workers))
        return -100;
#elif defined(CERTIFIED_ROOTS_SPECTRAL)
API int certified_roots_spectral_focus(const Z *coeff, const Z *roots, int n, int real, int workers, C *out,
                             double *errors, uint64_t *stats, const C *values, double charge,
                             int left, int right) {
    if (!values || !spectral_team(workers) || left < 320 || right > n - 320 || left > right ||
        !(charge > 0 && charge < 0x1p20))
        return -100;
    Spectral spectral = {values, charge, left, right};
#else
API int certified_roots_focus(const Z *coeff, const Z *roots, int n, int real, int workers, C *out,
                    double *errors, uint64_t *stats) {
#endif
    if (!coeff || !roots || !out || !errors || !stats || n < FOCUS_MIN_DEGREE ||
        n > (1 << 20) || real < 0 ||
        real > 1 || workers < 1 || workers > 64 || !supported())
        return -100;
    memset(stats, 0, sizeof(uint64_t) * 10);
    for (int i = 0; i <= n; ++i)
        if (!(fabs(coeff[i].x) <= 1. && fabs(coeff[i].y) <= 1. && (!real || coeff[i].y == 0.)))
            return -101;
    Tables tab;
    for (int i = 1; i <= SIDE; ++i)
        tab.inv[i] = inverse(line((double)i));
#ifdef CERTIFIED_ROOTS_ARC_MINI
    int full = 1024;
#else
    int full = 8192;
#endif
    while (full < 2 * n)
        full *= 2;
#ifdef CERTIFIED_ROOTS_BAND
    if (100 * (n / 2) < 23 * full)
        return -101;
    if (correction && !(peak > 0. && peak < 0x1p-35))
        return -101;
    Band band = {full, edge, forward, reverse, taps, correction, peak};
#endif
    int terminal = __builtin_ctz(full) - 8;
    if (terminal >= MAX_LEVELS)
        return -100;
    Sector sectors[MAX_LEVELS] = {0};
    Workspace q = {.n = n,
                   .real = real,
                   .coeff = coeff,
                   .workers = workers,
                   .tab = &tab,
                   .out = out,
                   .errors = errors,
                   .stats = stats};
#ifdef CERTIFIED_ROOTS_BAND
    q.band = &band;
#elif defined(CERTIFIED_ROOTS_SPECTRAL)
    q.spectral = &spectral;
#endif
    int status = 0;
    Guess *temp = malloc((size_t)n * sizeof(Guess));
    unsigned char *ids = malloc(n);
    Guess *list = NULL;
    void *raw = NULL;
    if (!temp || !ids) {
        status = -102;
        goto done;
    }
#ifdef CERTIFIED_ROOTS_RETAINED
    status = reserve_grid(&q, full, &raw);
    if (status)
        goto done;
    double charge[2] = {0., 0.};
    int polar = 0;
    status = retain_middle(&q, full, charge, roots, propose, &polar);
    if (status)
        goto done;
    for (int i = 0; i < n; ++i)
        if (!isfinite(roots[i].x) || !isfinite(roots[i].y)) {
            status = -103;
            goto done;
        }
#endif
    int count = 0;
    for (int i = 0; i < n;) {
        Guess *g = temp + count;
        Z z = roots[i];
        g->at = i;
        g->pair = real && i + 1 < n && z.x == roots[i + 1].x && z.y == -roots[i + 1].y;
        ++count;
        i += 1 + g->pair;
    }
#ifdef _OPENMP
#pragma omp parallel for num_threads(workers) reduction(min : status)
#endif
    for (int j = 0; j < count; ++j) {
#ifdef CERTIFIED_ROOTS_RETAINED
        int h = polar ? choose_polar(temp + j, roots[temp[j].at], full, terminal)
                      : choose(temp + j, roots[temp[j].at], full, terminal);
#else
        int h = choose(temp + j, roots[temp[j].at], full, terminal);
#endif
#ifdef CERTIFIED_ROOTS_PAIRED
        if (h == 1) {
            double tilt = pair_den(n, full) * focus_pi.h * focus_pi.h * ((double)n / full);
            temp[j].x.y += (168. - tilt) / (2. * focus_pi.h);
        }
#endif
        if (h < 0)
            status = -103;
        ids[j] = (unsigned char)h;
    }
    if (status < 0)
        goto done;
    for (int j = 0; j < count; ++j)
        sectors[ids[j]].count[temp[j].reverse]++;
    stats[0] = count;
    stats[1] = sectors[0].count[0];
    stats[4] = 1;
    int offset = 0;
    for (int r = 0; r <= terminal; ++r) {
        for (int t = 0; t < 2; ++t) {
            sectors[r].begin[t] = offset;
            offset += sectors[r].count[t];
            sectors[r].count[t] = 0;
        }
    }
    list = malloc((size_t)count * sizeof(Guess));
    if (!list) {
        status = -102;
        goto done;
    }
    for (int i = 0; i < count; ++i) {
        Sector *s = sectors + ids[i];
        int rev = temp[i].reverse;
        list[s->begin[rev] + s->count[rev]++] = temp[i];
    }
    free(ids);
    ids = NULL;
    free(temp);
    temp = NULL;
    q.ordered = list;
#ifndef CERTIFIED_ROOTS_RETAINED
    status = reserve_grid(&q, full, &raw);
    if (status)
        goto done;
#endif
    stats[3] += (size_t)count * sizeof(Guess);
#ifdef CERTIFIED_ROOTS_RETAINED
    status = check_retained(&q, full, charge, sectors);
    if (status)
        goto done;
    int prev = full, first_level = 1 + real;
#else
    int prev = 0, first_level = 0;
#endif
    for (int h = first_level; h <= terminal; ++h) {
        Sector tasks = sectors[h];
        if (!(tasks.count[0] + tasks.count[1]))
            continue;
        stats[5]++;
        if (h < terminal) {
            int m = h ? full >> (h - 1) : full;
            if (m != prev) {
#ifndef CERTIFIED_ROOTS_ARC_MINI
                short_table(q.w, m, &tab);
#endif
                prev = m;
            }
#ifdef CERTIFIED_ROOTS_PAIRED
            if (h == 0 && real && (sectors[1].count[0] || sectors[1].count[1])) {
                status = run_pair(&q, m, tasks, sectors[1], 1);
                if (status == 0) {
                    ++stats[5];
                    ++h;
                }
            } else if (h == 1)
                status = run_pair(&q, m, sectors[0], tasks, 0);
            else
#endif
                status = run_grid(&q, m, h != 0, tasks);
        } else {
            int nterms = tasks.count[0] + tasks.count[1];
            stats[6] += (uint64_t)nterms * DIRECT;
            double A = 1.;
            for (int j = 0; j < DIRECT && j <= n; ++j)
                A += mass(coeff[j]) + mass(coeff[n - j]);
#if defined(CERTIFIED_ROOTS_BAND) || defined(CERTIFIED_ROOTS_SPECTRAL)
            A += 2.;
#endif
            A *= 1.000001;
            for (int j = 0; j < nterms; ++j) {
                status = direct(&q, list[tasks.begin[0] + j], A);
                if (status < 0)
                    break;
            }
        }
        if (status < 0) {
            if (status > -100)
                status -= 10 * h;
            goto done;
        }
    }
    status = cells(out, n, full, (uint64_t *)q.data, workers);
done:
    free(temp);
    free(ids);
    free(list);
    free(raw);
    free(q.w);
    free(q.data);
    free(q.weights);
    free(q.anchors);
    return status;
}

#ifdef CERTIFIED_ROOTS_ARC_LOCAL
/* Arithmetic test entry. Copy out all four limbs. No angular proposal
 * runs and no test data can be used by the accepting solver. */
API int certified_roots_arc_probe(const Z *coeff, int m, int center, C *out, uint64_t *stat) {
    if (!coeff || !out || !stat || m < 1024 || m > (1 << 21) || (m & (m - 1)) || center < 0 ||
        center >= m || !supported())
        return -100;
    for (int j = 0; j <= m / 2; ++j)
        if (!(fabs(coeff[j].x) <= 0x1p20 && fabs(coeff[j].y) <= 0x1p20))
            return -101;
    Tables tab;
    for (int j = 1; j <= SIDE; ++j)
        tab.inv[j] = inverse(line((double)j));
    memset(stat, 0, 10 * sizeof(uint64_t));
    Workspace q = {.n = m / 2, .workers = 1, .tab = &tab, .stats = stat};
    void *raw = NULL;
    int rc = reserve_grid(&q, m, &raw);
    if (!rc) {
        short_table(q.w, m, q.tab);
        for (int i = 0; i < m; i += LANES) {
            C z[LANES];
            for (int j = 0; j < LANES; ++j)
                z[j] = with(i + j <= q.n ? coeff[i + j] : (Z){0., 0.});
            q.grid[i / LANES] = assemble(z);
        }
        Samples s = retained_samples(q.data, m);
        double weight = 1.;
        for (int i = 0; i <= q.n; ++i)
            weight += mass(coeff[i]);
        rc = ac_transform(&q, m, s, center, weight * 1.000001);
        if (!rc)
            for (int j = 0; j < m; ++j)
                out[j] = (C){{s.rh[j], s.rl[j]}, {s.ih[j], s.il[j]}};
    }
    free(raw);
    free(q.w);
    free(q.data);
    free(q.weights);
    free(q.anchors);
    return rc;
}
#endif

#ifdef CERTIFIED_ROOTS_ARC_DYAD
#include "arc_reflect.h"
#endif
