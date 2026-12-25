/* Independent disk checks for occupied tropical bands.
 *
 * The proposal supplies angular and radial coordinates, grouped by
 * a dyadic center in log2 radius. The verifier recomputes all weights,
 * frequency limits and discarded-tail tests from the original input.
 * Only a guarded parameter and its final correction enter the proof. */
#define CERTIFIED_ROOTS_RADIAL
#define CERTIFIED_ROOTS_COMPACT
#define CERTIFIED_ROOTS_SHORT_SWEEP
#include "enclose_kernels.h"
#include "focus.h"

enum {
    DIGITS = 11,
    SLICE = 1 << DIGITS,
    ONE = SLICE * SLICE,
    MAX_N = 1 << 20,
    MAX_LOG = 2200,
    MIN_GRID = 1024,
    LOW_GRID = 128,
    LIMIT = 512,
    ZERO_HEIGHT = -100000
};
typedef struct {
    D coarse[SLICE], fine[SLICE], filter[CENTER + 1];
    Tables tab;
} Constants;
typedef struct {
    int m, begin, end, pivot, scale, first, count;
    int64_t center;
} Job;

static int64_t floor_unit(int64_t t) {
    /* Division towards minus infinity with no signed shift assumption. */
    return (t - (int64_t)((uint64_t)t & (ONE - 1))) / ONE;
}

static void init(Constants *q) {
    const D log2_hi_lo = {0x1.62e42fefa39efp-1, 0x1.abc9e3b39803fp-56};
    for (int i = 1; i <= SIDE; ++i)
        q->tab.inv[i] = inverse(line((double)i));
    q->coarse[0] = q->fine[0] = line(1.);
    for (int j = 1; j < SLICE; j *= 2) {
        D a = exponential((C){by(log2_hi_lo, (double)j / SLICE), line(0.)}, 4, &q->tab).x;
        D b = exponential((C){by(log2_hi_lo, (double)j / ONE), line(0.)}, 4, &q->tab).x;
        for (int k = 0; k < j; ++k) {
            q->coarse[k + j] = times(q->coarse[k], a);
            q->fine[k + j] = times(q->fine[k], b);
        }
    }
    for (int j = 0; j <= CENTER; ++j)
        q->filter[j] = exponential((C){line(-(double)j * j / 16.), line(0.)}, 10, &q->tab).x;
}

static inline D fraction(const Constants *q, int64_t x) {
    unsigned u = (unsigned)((uint64_t)x & (ONE - 1));
    return times(q->coarse[u >> DIGITS], q->fine[u & (SLICE - 1)]);
}

/* Select a frequency interval independently of the one in the hint.
 * Charge all terms outside the interval on a full complex neighborhood.
 * The integer numerator of a log displacement uses the same denominator
 * for both the center and the mass test. */
static int schedule(Job *p, const int *h, int n, const Z *rho, int64_t t, int first, int count) {
    if (t < -(int64_t)MAX_LOG * ONE || t > (int64_t)MAX_LOG * ONE)
        return -11;
    int pivot = 0;
    int64_t upper = (int64_t)h[0] * ONE;
    for (int j = 1; j <= n; ++j) {
        if (h[j] == ZERO_HEIGHT)
            continue;
        int64_t e = (int64_t)h[j] * ONE + j * t;
        if (e > upper) {
            pivot = j;
            upper = e;
        }
    }
    int scale = h[pivot] + 2;
    double reach = 0.;
    for (int j = first; j < first + count; ++j) {
        if (!(fabs(rho[j].x) < .05 && fabs(rho[j].y) <= 1.))
            return -12;
        if (fabs(rho[j].x) > reach)
            reach = fabs(rho[j].x);
    }
    for (int m = MIN_GRID; m <= 2 * MAX_N; m *= 2) {
        double y = m * reach / (2. * focus_pi.h);
        if (y > 7.65)
            return -13;
        int imax = (int)nearbyint(256. * y);
        if (imax > 1960)
            return -13;
        /* D = 10*(imax+2)/(256*m). A is a rounded-up multiple
           of 2^-22. The extra width costs at most 1/2 in m*D. */
        int64_t A = ((int64_t)10 * (imax + 2) * (ONE / 256) + m - 1) / m;
        int lo = pivot, hi = pivot;
        int64_t cutoff = (int64_t)(scale - 144) * ONE;
        for (int j = 0; j <= n; ++j) {
            if (h[j] == ZERO_HEIGHT)
                continue;
            int d = j - pivot;
            if ((int64_t)h[j] * ONE + d * t + abs(d) * A >= cutoff) {
                if (j < lo)
                    lo = j;
                if (j > hi)
                    hi = j;
            }
        }
        if (4 * (hi - lo) <= m) {
            *p = (Job){m, lo, hi, pivot, scale, first, count, t};
            return 0;
        }
        while (m < 2 * (hi - lo))
            m *= 2;
    }
    return -14;
}

typedef struct {
    B *grid;
    C *w;
    D *weights;
    Anchors *anchors;
    Samples sm;
    Guess *list;
    double *data;
    void *raw;
    int m;
} Space;

static int allocate(Space *v, int m, int n) {
    v->raw = malloc((size_t)m * sizeof(C) + 63 + EXTRA_BYTES);
    v->w = malloc((size_t)(m / LANES + LANES) * sizeof(C));
    v->weights = malloc((size_t)(m / 4 + 1) * sizeof(D));
    v->data = malloc((size_t)(m + 2 * SIDE_REACH) * sizeof(C));
    v->anchors = malloc(sizeof(Anchors));
    v->list = malloc((size_t)n * sizeof(Guess));
    if (!v->raw || !v->w || !v->weights || !v->data || !v->anchors || !v->list)
        return -102;
    v->grid = (B *)(((uintptr_t)v->raw + 63) & ~(uintptr_t)63);
    return 0;
}

static void prepare(Space *v, const Constants *q, int m) {
    if (v->m == m)
        return;
    v->m = m;
    int step = m + 2 * SIDE_REACH;
    double *d = v->data + SIDE_REACH;
    v->sm = (Samples){d, d + step, d + 2 * step, d + 3 * step};
    short_table(v->w, m, &q->tab);
#if LANES == 8
    /* The nearest whole lane needs a larger argument reduction
       when the grid has only 128 or 256 sites. */
    if (m < 512)
        for (int i = 1; i < LANES; i++)
            v->w[m / LANES + i] = exponential((C){line(0.), by(focus_pi, 2. * i / m)}, 2, &q->tab);
#endif
    focus_tables(v->anchors, m, 0, &q->tab);
    D slope = by(focus_pi, 4. / m), delta = times(slope, slope);
    D ratio = exponential((C){by(delta, 2.), line(0.)}, 0, &q->tab).x;
    if (m < 256) {
        for (int j = 0; j <= m / 4; ++j)
            v->weights[j] = exponential((C){by(delta, j * j), line(0.)}, 8, &q->tab).x;
    } else
        fast_weights(v->weights, 0, m / 4 + 1, delta, ratio, 0., &q->tab);
#if LANES == 8
    phase_grid(v->grid + m / LANES, v->w, m);
#endif
}

/* Apply the exact binary part of each weight before the bounded
 * fractional part. Every nonzero scaled component is at most 1/2.
 * The phase origin is the midpoint of the retained frequency range. */
static void retain(Space *v, const Constants *q, const Job *p, const Z *a, double *A, double *W,
                   int middle) {
    int m = p->m, center = p->pivot;
    if (center > p->begin + m / 4)
        center = p->begin + m / 4;
    if (center < p->end - m / 4)
        center = p->end - m / 4;
    if (middle)
        center = (p->begin + p->end + 1) / 2;
    double s = 1., w = 1.;
    memset(v->grid, 0, (size_t)m * sizeof(C));
    int l = p->begin - center;
    l -= (int)((unsigned)l & (LANES - 1));
    for (int j = l; j <= p->end - center; j += LANES) {
        D x[LANES], y[LANES];
        for (int z = 0; z < LANES; ++z) {
            int k = j + z + center;
            if (k < p->begin || k > p->end || (!a[k].x && !a[k].y)) {
                x[z] = y[z] = line(0.);
                continue;
            }
            int64_t e = (k - p->pivot) * p->center;
            int64_t power = floor_unit(e) - p->scale;
            /* A large negative shift rounds every input to zero even
               before the fractional power. Clip before converting. */
            int shift = power < -2200 ? -2200 : power > 2200 ? 2200 : (int)power;
            D part = fraction(q, e);
            Z c = {ldexp(a[k].x, shift), ldexp(a[k].y, shift)};
            D weight = v->weights[abs(j + z)];
            D f = times(part, weight);
            x[z] = by(f, c.x);
            y[z] = by(f, c.y);
            double b = mass(c) * part.h;
            s += b;
            w += b * weight.h;
        }
        v->grid[((unsigned)j & (m - 1)) / LANES] = (B){gather(x), gather(y)};
    }
    transform_grid(v->grid, m / LANES, v->w, m / LANES);
    for (int j = 0; j < m / LANES; j += LANES)
        finish_samples(v->grid, v->w, m, v->sm, j);
    /* Pay separately for fractional powers and for the omitted tail. */
    *A = 4. * s;
    *W = 4. * w;
}

/* Untrusted proposals for smooth spectra. The shared Gaussian samples
 * are often accurate enough for a few steps even when the derivative
 * is far too small for the conditioning bounds in focus_group. Only an
 * independent product enclosure on the original input can accept these. */
static int predict(const Guess *list, int count, const Space *v, const Constants *q, C *out,
                   int *exponents, int64_t center, int passes) {
    const int m = v->m, last = 2 * CENTER;
    double xs[LANES], ys[LANES];
    int at[LANES];
    for (int i = 0; i < LANES; ++i) {
        const Guess *r = list + (i < count ? i : 0);
        double mag = exp(.125 * r->x.x), theta = .125 * r->x.y;
        xs[i] = mag * cos(theta);
        ys[i] = mag * sin(theta);
        at[i] = r->j;
    }
    B b[2 * CENTER + 1];
    for (int h = -CENTER; h <= CENTER; ++h) {
        B a = nearby_sample(v->sm, at, h);
        P f = pack(q->filter[abs(h)]);
        b[h + CENTER] = (B){pmul(a.x, f), pmul(a.y, f)};
    }
    W x = {loadv(xs), loadv(ys)};
    for (int pass = 0; pass < passes; ++pass) {
        B g = b[last], d = {pzero(), pzero()};
        for (int j = last - 1; j >= 0; --j) {
            d = hh(d, x, g);
            g = hh(g, x, b[j]);
        }
        W a = top(renorm(g)), c = top(renorm(d));
        V inv = SPLAT(1.) / (c.x * c.x + c.y * c.y);
        x.x -= (a.x * c.x + a.y * c.y) * inv;
        x.y -= (a.y * c.x - a.x * c.y) * inv;
    }
    memcpy(xs, &x.x, sizeof(V));
    memcpy(ys, &x.y, sizeof(V));
    double alpha = 2. * focus_pi.h / m;
    D factor = fraction(q, center);
    int exp2_int = (int)floor_unit(center);
    for (int b0 = 0; b0 < count; ++b0) {
        int j = list[b0].at;
        double r = xs[b0], s = ys[b0];
        if (!(r > .4 && r < 2. && fabs(s) < 2.))
            return -21;
        double theta = 4. * alpha * log(r * r + s * s);
        double rise = -8. * alpha * atan2(s, r);
        C local = exponential((C){line(rise), line(theta)}, 1, &q->tab);
        out[j] = scale(mul(phase_at(v->w, at[b0], m), local), factor);
        exponents[j] = exp2_int;
        if (list[b0].pair) {
            out[j + 1] = (C){out[j].x, neg(out[j].y)};
            exponents[j + 1] = exp2_int;
        }
    }
    return 0;
}

static int correct(Space *v, const Constants *q, const Job *p, const Z *rho, int real, C *out,
                   int *exponents, double *errors, uint64_t *stats, double A, double weighted,
                   int passes) {
    int m = p->m;
    int length = 0, last = p->first + p->count;
    for (int i = p->first; i < last; ++i) {
        if (!(fabs(rho[i].x) < .05 && fabs(rho[i].y) <= 1.))
            return -12;
        double t = m * rho[i].y, j = nearbyint(t);
        int pair = real && i + 1 < last && rho[i + 1].x == rho[i].x && rho[i + 1].y == -rho[i].y;
        v->list[length++] =
            (Guess){{t - j, -m * rho[i].x / (2. * focus_pi.h)}, ((int)j) & (m - 1), 0, i, pair};
        i += pair;
    }
    for (int b = 0; b < length; b += LANES) {
        int cnt = length - b < LANES ? length - b : LANES;
        int r = errors ? focus_group(v->list + b, cnt, v->sm, v->w, m, v->anchors, q->filter, A,
                                     weighted, 0, 0, 0, out, errors)
                       : predict(v->list + b, cnt, v, q, out, exponents, p->center, passes);
        if (r)
            return r;
    }
    stats[0] += m;
    stats[1] += p->end + 1 - p->begin;
    stats[2] += length;
    if (!errors)
        return 0;
    D scale_factor = fraction(q, p->center);
    int exponent = (int)floor_unit(p->center);
    for (int j = p->first; j < last; ++j) {
        exponents[j] = exponent;
        out[j] = scale(out[j], scale_factor);
        errors[j] += 0x1p-80;
        double size = fmax(fabs(out[j].x.h), fabs(out[j].y.h));
        if (!(isfinite(out[j].x.h) && isfinite(out[j].y.h) && isfinite(out[j].x.l) &&
              isfinite(out[j].y.l) && size > .625 && size < 2.15 && errors[j] > 0 &&
              errors[j] < 0x1p-44))
            return -15;
    }
    return 0;
}

/* Two interlaced partitions into four consecutive binary exponents.
   Any possible duplicate shares a group in at least one partition. */
static int insert_tag(uint64_t *tags, unsigned mask, uint64_t code) {
    uint64_t x = code * UINT64_C(0x9E3779B97F4A7C15);
    unsigned j = (unsigned)((x ^ (x >> 32)) & mask);
    for (int i = 0; i < 48; ++i) {
        if (!tags[j]) {
            tags[j] = code;
            return 1;
        }
        if (tags[j] == code)
            return 0;
        j = (j + 1) & mask;
    }
    return 0;
}

static int labels(const C *out, const int *exponents, int n) {
    unsigned size = 16;
    while (size < 4u * (unsigned)n)
        size *= 2;
    uint64_t *tags = malloc((size_t)size * sizeof(uint64_t));
    if (!tags)
        return -102;
    for (int offset = 0; offset <= 2; offset += 2) {
        memset(tags, 0, (size_t)size * sizeof(uint64_t));
        for (int i = 0; i < n; ++i) {
            int e = exponents[i] + 2304 + offset;
            double sc = (double)(1 << ((e & 3) + 20));
            double x = 0x1p25 + sc * out[i].x.h, y = 0x1p25 + sc * out[i].y.h;
            unsigned l = (unsigned)(x - 0x1p-14), h = (unsigned)(x + 0x1p-14);
            unsigned b = (unsigned)(y - 0x1p-14), t = (unsigned)(y + 0x1p-14);
            uint64_t label = (uint64_t)(e / 4) << 52;
            for (unsigned j = l; j <= h; ++j)
                for (unsigned k = b; k <= t; ++k)
                    if (!insert_tag(tags, size - 1, label | ((uint64_t)j << 26) | k)) {
                        free(tags);
                        return -16;
                    }
        }
    }
    free(tags);
    return 0;
}

/* rho[i] stores natural log radius relative to the row center,
   then angle in turns. centers[b]/2^22 is in log2 units.
   Each job owns exactly the next counts[b] guesses. */
API int certified_roots_arc_radial(const Z *a, int n, int real, const Z *rho, const int64_t *centers,
                         const int *counts, int jobs, C *out, int *exponents, double *errors,
                         uint64_t *stats) {
    if (!a || !rho || !centers || !counts || !out || !exponents || !errors || !stats || n < 1 ||
        n > MAX_N || real < 0 || real > 1 || jobs < 1 || jobs > n || jobs > LIMIT || !supported())
        return -100;
    memset(stats, 0, 4 * sizeof(uint64_t));
    int *h = malloc(((size_t)n + 1) * sizeof(int));
    Constants *q = malloc(sizeof(Constants));
    Job *seq = malloc((size_t)jobs * sizeof(Job));
    Space v = {0};
    int rc = -102;
    if (!h || !q || !seq)
        goto done;
    rc = -101;
    for (int j = 0; j <= n; ++j) {
        if (!isfinite(a[j].x) || !isfinite(a[j].y) || (real && a[j].y != 0.))
            goto done;
        double peak = fmax(fabs(a[j].x), fabs(a[j].y));
        int e = 0;
        frexp(peak, &e);
        h[j] = peak ? e - 1 : ZERO_HEIGHT;
    }
    if (h[0] == ZERO_HEIGHT || h[n] == ZERO_HEIGHT)
        goto done;
    int first = 0, largest = 0;
    uint64_t total = 0;
    for (int k = 0; k < jobs; ++k) {
        if (counts[k] < 1 || counts[k] > n - first) {
            rc = -17;
            goto done;
        }
        rc = schedule(seq + k, h, n, rho, centers[k], first, counts[k]);
        if (rc)
            goto done;
        if (seq[k].m > largest)
            largest = seq[k].m;
        total += seq[k].m;
        first += counts[k];
    }
    if (first != n || total > 512u * (uint64_t)n + 8192) {
        rc = -18;
        goto done;
    }
    stats[3] = largest;
    rc = allocate(&v, largest, n);
    if (rc)
        goto done;
    init(q);
    /* Reuse the phase, Gaussian, and correction tables at each length. */
    for (int m = MIN_GRID; m <= largest; m *= 2)
        for (int k = 0; k < jobs; ++k)
            if (seq[k].m == m) {
                prepare(&v, q, m);
                double A, W;
                retain(&v, q, seq + k, a, &A, &W, 0);
                rc = correct(&v, q, seq + k, rho, real, out, exponents, errors, stats, A, W, 0);
                if (rc)
                    goto done;
            }
    rc = labels(out, exponents, n);
done:
    free(v.raw);
    free(v.w);
    free(v.weights);
    free(v.data);
    free(v.anchors);
    free(v.list);
    free(h);
    free(q);
    free(seq);
    return rc;
}

/* Hint planning only. Coefficient powers, binary exponents, and log
 * centers are all exact integers here. The fast dominance screen and
 * choice of support have no role in either certificate. */
typedef struct {
    int n, length, budget, pad, cut, min_arcs, capacity, used;
    int *at, *height;
    double *log_size;
    int64_t *dst;
    uint64_t work;
} Planner;

static int dominant(const Planner *p, int64_t num, int den) {
    int lo = 0, hi = p->length - 1;
    while (lo < hi) {
        int u = (lo + hi) / 2, i = p->at[u], j = p->at[u + 1];
        int64_t gain = (int64_t)(p->height[j] - p->height[i]) * den + (j - i) * num;
        if (gain >= 0)
            lo = u + 1;
        else
            hi = u;
    }
    return p->at[lo];
}

static int visit(Planner *p, int64_t j, int den) {
    if (dominant(p, j - 4 * den, den) == dominant(p, j + 1 + 4 * den, den))
        return 0;
    int lo = dominant(p, j - 3, den), hi = dominant(p, j + 4, den);
    if (hi - lo > p->budget * den) {
        if (den >= ONE / 2)
            return -1;
        int rc = visit(p, 2 * j, 2 * den);
        return rc ? rc : visit(p, 2 * j + 1, 2 * den);
    }
    int k = dominant(p, 2 * j + 1, 2 * den);
    int a = lo - p->pad * den, b = hi + p->pad * den;
    if (a < 0)
        a = 0;
    if (b > p->n)
        b = p->n;
    int first = k, last = k;
    double sum = 0., t = (j + .5) / den;
    for (int i = a; i <= b; ++i) {
        if (k == i || p->height[i] == ZERO_HEIGHT)
            continue;
        int pos = i - k;
        double high = p->log_size[i] - p->log_size[k] + pos * t + abs(pos) * (.5 / den);
        if (high < -p->cut)
            continue;
        if (i < first)
            first = i;
        if (i > last)
            last = i;
        if (sum < 1. && high >= -36.)
            sum += high >= 0. ? 1. : exp2(high);
    }
    if (first == last || sum < .9999)
        return 0;
    int m = p->min_arcs;
    while (4 * m < last - first)
        m *= 2;
    int steps = 1;
    while (m > 8 * steps * den)
        steps *= 2;
    int parts = steps * den;
    if (parts > ONE / 2 || steps > p->capacity - p->used)
        return -1;
    p->work += (uint64_t)m * steps;
    if (p->work > 128u * (uint64_t)p->n + 4096)
        return -1;
    for (int l = 0; l < steps; ++l) {
        int64_t c = (2 * (j * steps + l) + 1) * (ONE / (2 * parts));
        int pivot = dominant(p, c, ONE);
        int64_t *r = p->dst + 6 * p->used++;
        if (pivot < first || pivot > last)
            return -2;
        r[0] = first;
        r[1] = last + 1;
        r[2] = pivot;
        r[3] = c;
        r[4] = parts;
        r[5] = m;
    }
    return 0;
}

API int certified_roots_arc_bands(const Z *a, int n, int soft, int budget, int pad, int cut, int64_t *rows,
                        int capacity) {
    if (!a || !rows || n < 1 || n > MAX_N || soft < 0 || soft > 1 || capacity < 1 || capacity > 65536 ||
        budget < 4 || budget > 256 || pad < 2 || pad > 256 || cut < 16 || cut > 512)
        return -100;
    Planner p = {.n = n,
                 .capacity = capacity,
                 .dst = rows,
                 .budget = budget,
                 .pad = pad,
                 .cut = cut,
                 .min_arcs = soft ? LOW_GRID / 8 : 4};
    p.at = malloc((size_t)(n + 1) * sizeof(int));
    p.height = malloc((size_t)(n + 1) * sizeof(int));
    p.log_size = malloc((size_t)(n + 1) * sizeof(double));
    int rc = -102;
    if (!p.at || !p.height || !p.log_size)
        goto finish;
    int top = -1075, low = 1024;
    for (int j = 0; j <= n; ++j) {
        double x = fabs(a[j].x), y = fabs(a[j].y);
        if (!isfinite(x) || !isfinite(y)) {
            rc = -101;
            goto finish;
        }
        if (x < y) {
            double t = x;
            x = y;
            y = t;
        }
        if (!x) {
            p.height[j] = ZERO_HEIGHT;
            if (!j || j == n) {
                rc = -101;
                goto finish;
            }
            continue;
        }
        int e;
        double f = frexp(x, &e);
        int h = e - 1;
        if (h < low)
            low = h;
        if (h > top)
            top = h;
        p.height[j] = h;
        double r = y / x;
        p.log_size[j] = log2(f) + e + (y ? .5 * log2(1. + r * r) : 0.);
        while (p.length >= 2) {
            int i = p.at[p.length - 2], k = p.at[p.length - 1];
            if ((int64_t)(p.height[k] - p.height[i]) * (j - k) > (int64_t)(h - p.height[k]) * (k - i))
                break;
            --p.length;
        }
        p.at[p.length++] = j;
    }
    int bound = 8 * (top - low + 8);
    for (int j = -bound; j < bound; ++j) {
        rc = visit(&p, j, 8);
        if (rc)
            goto finish;
    }
    rc = p.used;
finish:
    free(p.at);
    free(p.height);
    free(p.log_size);
    return rc;
}

typedef int (*PolarRead)(const Z *, const double *, int, int, int, int, int, int, int, double, double,
                         double, int, Z *, int, uint64_t *, const Z *, int);

static int job_from_row(Job *p, const int64_t *r, const int *h, int n, int soft) {
    if (r[0] < 0 || r[0] >= r[1] || r[1] > n + 1 || r[2] < r[0] || r[2] >= r[1] ||
        r[3] < -(int64_t)MAX_LOG * ONE || r[3] > (int64_t)MAX_LOG * ONE || r[4] < 8 || r[4] > ONE ||
        r[5] < LOW_GRID / 8 || r[5] > MAX_N / 4 || (r[5] & (r[5] - 1)) || r[1] - r[0] - 1 > 4 * r[5] ||
        r[5] > 8 * r[4])
        return -22;
    int lo = (int)r[0], hi = (int)r[1] - 1, k = (int)r[2];
    if (h[k] == ZERO_HEIGHT)
        return -22;
    int scale = h[k] + 2;
    int m = 8 * (int)r[5];
    *p = (Job){m, lo, hi, k, scale, 0, 0, r[3]};
    if (soft)
        return 0;
    for (int j = lo; j <= hi; ++j)
        if (h[j] != ZERO_HEIGHT) {
            int64_t e = (int64_t)(h[j] - scale) * ONE + (j - k) * r[3];
            if (e > -(int64_t)2 * ONE)
                return -23;
        }
    return 0;
}

/* The support lines of a prefix hull attain max_j h_j+j*x
 * in a unimodal order. Insert each index once and binary search at
 * the required slope. Reversing the index order handles suffixes.
 * This pass checks omitted terms independently of band selection. */
static int outer_tails(const Job *seq, int jobs, const int *h, int n) {
    int *storage = malloc(((size_t)2 * (n + 1) + jobs) * sizeof(int));
    if (!storage)
        return -102;
    int *head = storage, *hull = head + n + 1, *next = hull + n + 1;
    int rc = 0;
    for (int rev = 0; rev <= 1; ++rev) {
        for (int i = 0; i <= n; ++i)
            head[i] = -1;
        int limit = -1;
        for (int j = 0; j < jobs; ++j) {
            int k = rev ? n - seq[j].end : seq[j].begin;
            if (!k)
                continue;
            if (k > limit)
                limit = k;
            next[j] = head[k];
            head[k] = j;
        }
        int size = 0;
        for (int u = 1; u <= limit; ++u) {
            int k = rev ? n + 1 - u : u - 1;
            if (h[k] != ZERO_HEIGHT) {
                while (size >= 2) {
                    int i = hull[size - 2], j = hull[size - 1];
                    if ((int64_t)(h[j] - h[i]) * abs(k - j) > (int64_t)(h[k] - h[j]) * abs(j - i))
                        break;
                    --size;
                }
                hull[size++] = k;
            }
            if (!size)
                continue;
            for (int t = head[u]; t != -1; t = next[t]) {
                const Job *p = seq + t;
                int64_t d = (int64_t)ONE * 40 / p->m;
                int64_t x = p->center + (rev ? d : -d);
                int lo = 0, hi = size - 1;
                while (lo < hi) {
                    int m = (lo + hi) / 2, i = hull[m], j = hull[m + 1];
                    int64_t gain = (int64_t)(h[j] - h[i]) * ONE + (j - i) * x;
                    if (gain >= 0)
                        lo = m + 1;
                    else
                        hi = m;
                }
                int i = hull[lo], origin = (p->begin + p->end + 1) / 2;
                int64_t e = (int64_t)(h[i] - p->scale) * ONE + (i - p->pivot) * p->center;
                if (e + abs(i - origin) * d > -(int64_t)122 * ONE) {
                    rc = -24;
                    goto finish;
                }
            }
        }
    }
finish:
    free(storage);
    return rc;
}

/* A proposal sees a separate copy of the high components. Reuse the
 * same private two-limb grid for the correction. Errors == NULL selects
 * the proposal-only call and can never produce a disk certificate. */
static int together(const Z *a, int n, int real, const int64_t *rows, const double *const *weights,
                    int jobs, PolarRead run, C *out, int *exponents, double *errors, uint64_t *stats,
                    int gaussian) {
    int soft = errors == NULL;
    if ((gaussian && !soft) || !a || !rows || !weights || !out || !exponents || !stats || !run ||
        n < 1 || n > MAX_N || real < 0 || real > 1 || jobs < 1 || jobs > 2048 || !supported())
        return -100;
    memset(stats, 0, 20 * sizeof(uint64_t));
    Constants *q = malloc(sizeof(Constants));
    Job *seq = malloc((size_t)jobs * sizeof(Job));
    Space v = {0};
    int *h = malloc(((size_t)n + 1) * sizeof(int));
    Z *copy = NULL, *rho = malloc((size_t)(n + 2) * sizeof(Z));
    int rc = -102;
    if (!h || !q || !seq || !rho)
        goto done;
    rc = -101;
    for (int j = 0; j <= n; ++j) {
        if (!isfinite(a[j].x) || !isfinite(a[j].y) || (real && a[j].y != 0.))
            goto done;
        double peak = fmax(fabs(a[j].x), fabs(a[j].y));
        int e = 0;
        frexp(peak, &e);
        h[j] = peak ? e - 1 : ZERO_HEIGHT;
    }
    if (h[0] == ZERO_HEIGHT || h[n] == ZERO_HEIGHT)
        goto done;
    int largest = 0;
    uint64_t total = 0;
    for (int j = 0; j < jobs; ++j) {
        rc = job_from_row(seq + j, rows + 6 * j, h, n, soft);
        if (rc)
            goto done;
        if (seq[j].m > largest)
            largest = seq[j].m;
        total += seq[j].m;
    }
    if (total > 512u * (uint64_t)n + 131072) {
        rc = -18;
        goto done;
    }
    if (!soft) {
        rc = outer_tails(seq, jobs, h, n);
        if (rc)
            goto done;
    }
    stats[3] = largest;
    copy = malloc((size_t)largest * sizeof(Z));
    if (!copy) {
        rc = -102;
        goto done;
    }
    rc = allocate(&v, largest, n);
    if (rc)
        goto done;
    init(q);
    int used = 0;
    for (int m = LOW_GRID; m <= largest; m *= 2) {
        for (int k = 0; k < jobs; ++k)
            if (seq[k].m == m) {
                Job *p = seq + k;
                prepare(&v, q, m);
                double A, W;
                retain(&v, q, p, a, &A, &W, 1);
                int length = real ? m / 2 + 1 : m;
                for (int i = 0; i < length; ++i)
                    copy[i] = (Z){v.sm.rh[i], v.sm.ih[i]};
                double r = 0x1.62e42fefa39efp-2 / rows[6 * k + 4];
                double R = hypot(r, 8. * focus_pi.h / m);
                int count = run(copy, weights[k], gaussian ? 32 : 23, m, m / 8, real, 0, 0, 0, r, 0., R,
                                30, rho + used, n + 2 - used, stats + 8, NULL, 0);
                if (count < 0 || count > n - used || !supported()) {
                    rc = count == -1 ? -102 : -25;
                    goto done;
                }
                stats[4] += count;
                stats[5] += m;
                if (!count)
                    continue;
                if (!soft) {
                    for (int i = used; i < used + count; ++i) {
                        /* m times |log radius| below 24 places the whole
                         * parameter disk within 40/m in log2 units. */
                        if (!(m * fabs(rho[i].x) < 24.)) {
                            rc = -26;
                            goto done;
                        }
                    }
                }
                p->first = used;
                p->count = count;
                rc =
                    correct(&v, q, p, rho, real, out, exponents, errors, stats, A, W, gaussian ? 5 : 3);
                if (rc)
                    goto done;
                used += count;
            }
    }
    rc = used != n ? -27 : soft ? 0 : labels(out, exponents, n);
done:
    free(v.raw);
    free(v.w);
    free(v.weights);
    free(v.data);
    free(v.anchors);
    free(v.list);
    free(copy);
    free(rho);
    free(h);
    free(q);
    free(seq);
    return rc;
}

API int certified_roots_radial_shared(const Z *a, int n, int real, const int64_t *rows,
                            const double *const *weights, int jobs, PolarRead run, C *out,
                            int *exponents, double *errors, uint64_t *stats) {
    if (!errors)
        return -100;
    return together(a, n, real, rows, weights, jobs, run, out, exponents, errors, stats, 0);
}

API int certified_roots_radial_hints(const Z *a, int n, int real, const int64_t *rows,
                           const double *const *weights, int jobs, PolarRead run, C *out,
                           int *exponents, uint64_t *stats) {
    return together(a, n, real, rows, weights, jobs, run, out, exponents, NULL, stats, 0);
}

/* Untrusted Taylor expansions of the entire Gaussian cardinal function.
 * The table has 32 orders and offsets 0..32 for each parity. These hints
 * have no disk status. Check every output against the original product. */
API int certified_roots_radial_series(const Z *a, int n, int real, const int64_t *rows,
                            const double *const *weights, int jobs, PolarRead scan, C *out,
                            int *exponents, uint64_t *stats) {
    return together(a, n, real, rows, weights, jobs, scan, out, exponents, NULL, stats, 1);
}

/* Upper bound errors by the prefix mean of coefficient size. A new
 * record can start a fresh interval. Both partitions are valid, as
 * are their reversals. */
static double prefix_bounds(const Z *p, const double *err, int n, int reverse) {
    double peak = 0., sum = 0., max_err = 0., cost = 0.;
    double block_sum = 0., block_err = 0., local = 0.;
    int length = 0;
    for (int j = 0; j <= n; ++j) {
        int i = reverse ? n - j : j;
        double x = fmax(fabs(p[i].x), fabs(p[i].y));
        if (x >= peak) {
            peak = x;
            length = 0;
            block_err = block_sum = 0.;
        }
        sum += x;
        max_err = fmax(max_err, err[i]);
        block_sum += x;
        block_err = fmax(block_err, err[i]);
        ++length;
        cost = fmax(cost, (j + 1) * max_err / sum);
        local = fmax(local, length * block_err / block_sum);
    }
    return fmin(cost, local) * (1. + 0x1p-28);
}

#define CERTIFIED_ROOTS_EDGE_ORDER
#include "edge_residual.h"

/* Untrusted continuation of one of p possible sheets. The data are
 * principal roots in consecutive angular order. Only a later integer
 * power identity against the original coefficients can authorize use. */
API int certified_roots_sheet(Z *y, int m, const Z *phases, int p, int order) {
    if (!y || !phases || m < 64 || m > (1 << 23) || p < 2 || p > 16 || order < 1 || order > 20)
        return -1;
    double weights[21][21] = {{0}};
    for (int d = 1; d <= order; ++d) {
        int n = 1;
        for (int h = 1; h <= d; ++h) {
            n = n * (d + 1 - h) / h;
            weights[d][h] = (h & 1) ? (double)n : -(double)n;
        }
    }
    int changes = 0;
    for (int j = 1; j < m; ++j) {
        int d = j < order ? j : order;
        Z pred = {0., 0.};
        for (int h = 1; h <= d; ++h) {
            pred.x += weights[d][h] * y[j - h].x;
            pred.y += weights[d][h] * y[j - h].y;
        }
        /* Maximize the real part of the inner product. */
        Z a = y[j];
        double re = pred.x * a.x + pred.y * a.y, im = pred.y * a.x - pred.x * a.y;
        double best = re;
        int index = 0;
        for (int k = 1; k < p; ++k) {
            double score = re * phases[k].x + im * phases[k].y;
            if (score > best) {
                index = k;
                best = score;
            }
        }
        if (index) {
            Z z = phases[index];
            y[j] = (Z){z.x * a.x - z.y * a.y, z.x * a.y + z.y * a.x};
            ++changes;
        }
    }
    return changes;
}
