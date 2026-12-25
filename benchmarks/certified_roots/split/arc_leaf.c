/* A small localized power-sum transform for candidate generation.
 * All low products wrap in uint64_t. Two-coordinate power sums modulo
 * 257 recover the missing high parts. The independent product guarantee
 * continues to come solely from the verifier against the initial input. */
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

enum { B = 16, MOD = 257, NM = 6 };
static const uint64_t budget = UINT64_C(13021231110853801140);
static const int32_t circle[B] = {
    1073741824, 992008094, 759250125, 410903207,
    0, -410903207, -759250125, -992008094,
    -1073741824, -992008094, -759250125, -410903207,
    0, 410903207, 759250125, 992008094
};

typedef struct { double x, y; } Point;
typedef struct { int64_t x, y; } Signed;
typedef struct { uint64_t x, y; } Low;
typedef struct {
    Low fft[B][B];
    int64_t power[NM][B];
    Signed forward[B][NM];
} Code;

static int64_t sym(int64_t x) {
    int64_t v = x % MOD;
    return v > MOD / 2 ? v - MOD : v < -MOD / 2 ? v + MOD : v;
}

static int64_t centered(uint64_t x) {
    if (x <= INT64_MAX)
        return (int64_t)x;
    return -1 - (int64_t)~x;
}

static void plan(Code *p) {
    memset(p, 0, sizeof(*p));
    for (int k = 0; k < B; k++) {
        int a = k % 4, b = k / 4;
        int h[NM] = {1, a, b, a * a, b * b, a * b};
        for (int t = 0; t < NM; t++)
            p->power[t][k] = h[t];
        for (int j = 0; j < B; j++) {
            int64_t x = circle[k * j % B];
            int64_t y = circle[(4 + B - (k * j % B)) % B];
            p->fft[j][k] = (Low){(uint64_t)x, (uint64_t)y};
            for (int t = 0; t < NM; t++) {
                p->forward[j][t].x += h[t] * x;
                p->forward[j][t].y += h[t] * y;
            }
        }
    }
    for (int j = 0; j < B; j++)
        for (int t = 0; t < NM; t++) {
            p->forward[j][t].x = sym(p->forward[j][t].x);
            p->forward[j][t].y = sym(p->forward[j][t].y);
        }
}

static int indexOf(int a, int b) {
    return (unsigned)a < 4u && (unsigned)b < 4u ? a + 4 * b : -1;
}

/* Six moments in order 1, a, b, a^2, b^2, ab. Each coordinate of the
 * lifted quotient is 0 or +/-1. In the two-hit case equal signs give
 * the two elementary symmetric functions of each fibre. Opposite signs
 * reveal the difference and the mixed moment resolves a cancelled fibre. */
static int decode(const int *h, int *q) {
    if (h[0] == 1 || h[0] == -1) {
        int k = indexOf(h[0] * h[1], h[0] * h[2]);
        if (k < 0)
            return -1;
        q[k] = h[0];
        return 1;
    }
    int i, j, s = 1, t = -1;
    if (!h[0]) {
        int da = h[1], db = h[2], a, b;
        if (!da && !db)
            return (h[3] || h[4] || h[5]) ? -1 : 0;
        a = da ? (h[3] / da + da) / 2 : h[5] / db;
        b = db ? (h[4] / db + db) / 2 : h[5] / da;
        i = indexOf(a, b);
        j = indexOf(a - da, b - db);
    } else if (h[0] == 2 || h[0] == -2) {
        s = t = h[0] / 2;
        int da = 2 * s * h[3] - h[1] * h[1];
        int db = 2 * s * h[4] - h[2] * h[2];
        if (da < 0 || db < 0 || da > 9 || db > 9)
            return -1;
        int a = (s * h[1] + (int)sqrt(da)) / 2;
        int b = (s * h[2] + (int)sqrt(db)) / 2;
        int u = s * h[1] - a, v = s * h[2] - b;
        if (a * b + u * v != s * h[5]) {
            int tmp = b;
            b = v;
            v = tmp;
        }
        i = indexOf(a, b);
        j = indexOf(u, v);
    } else
        return -1;
    if (i < 0 || j < 0 || i == j)
        return -1;
    q[i] = s;
    q[j] = t;
    return 2;
}

/* Exposed for exhaustive independent tests of the finite decoding map. */
API int certified_roots_arc_decode(const int *h, int *q) {
    if (!h || !q)
        return -1;
    for (int d = 0; d < NM; d++)
        if (h[d] < -18 || h[d] > 18)
            return -1;
    memset(q, 0, B * sizeof(*q));
    return decode(h, q);
}

static int encode(const Point *a, int len, Signed *x, int *shift, uint64_t *energy) {
    double peak = 0., scale2 = 0.;
    memset(x, 0, B * sizeof(*x));
    for (int j = 0; j < len; j++) {
        if (!(fabs(a[j].x) <= 1. && fabs(a[j].y) <= 1.))
            return -1;
        double u = fabs(a[j].x), v = fabs(a[j].y);
        peak = peak < u ? u : peak;
        peak = peak < v ? v : peak;
        scale2 += u*u + v*v;
    }
    if (!peak)
        return 0;
    int exponent;
    frexp(peak, &exponent);
    int high = 32 - exponent;
    int start = high;
    if (high <= 500) {
        /* Skip only scales comfortably outside the integer energy ball.
         * The estimate never licenses an output. The loop below always
         * tests the individual integer bounds and exact sum of squares. */
        double trial = scalbn(scale2, 2*high);
        while (start > high-4 && trial > 1.0001*(double)budget) {
            --start;
            trial *= .25;
        }
    }
    for (int b = start; b >= high - 4; b--) {
        uint64_t room = budget;
        int j = 0;
        double scale = scalbn(1., b <= 1023 ? b : 0);
        for (; j < len; j++) {
            int64_t u = (int64_t)nearbyint(b <= 1023 ? scale * a[j].x : scalbn(a[j].x, b));
            int64_t v = (int64_t)nearbyint(b <= 1023 ? scale * a[j].y : scalbn(a[j].y, b));
            if (u > UINT32_MAX || u < -(int64_t)UINT32_MAX ||
                v > UINT32_MAX || v < -(int64_t)UINT32_MAX)
                break;
            uint64_t f = (uint64_t)u * (uint64_t)u;
            uint64_t g = (uint64_t)v * (uint64_t)v;
            if (f > room || g > room - f)
                break;
            room -= f + g;
            x[j] = (Signed){u, v};
        }
        if (j == len) {
            *energy = budget - room;
            *shift = b;
            return 1;
        }
    }
    return -1;
}

/* Quarter turns commute with rounding the sine table. For j=r+4a,
 * k=t+4b the exact integer multiplier is circle[rt] rotated by
 * i^(a*t+r*b). The two 4-point transforms use only modular sums. */
static inline Low plus_low(Low a, Low b) { return (Low){a.x + b.x, a.y + b.y}; }
static inline Low minus_low(Low a, Low b) { return (Low){a.x - b.x, a.y - b.y}; }

static inline void quarter(Low *out, Low a, Low b, Low c, Low d) {
    Low ac = plus_low(a, c), bd = plus_low(b, d);
    Low v = minus_low(a, c), u = minus_low(b, d);
    Low w = {0 - u.y, u.x};
    out[0] = plus_low(ac, bd);
    out[1] = plus_low(v, w);
    out[2] = minus_low(ac, bd);
    out[3] = minus_low(v, w);
}

static inline Low signed_low(Signed a) { return (Low){(uint64_t)a.x, (uint64_t)a.y}; }

static inline Low twist(Low a, int k) {
    uint64_t x = (uint64_t)circle[k % B], y = (uint64_t)circle[(20 - k) % B];
    return (Low){a.x*x - a.y*y, a.y*x + a.x*y};
}

static void short_circle(const Signed *x, Low *out) {
    Low u[B];
    for (int j = 0; j < 4; j++)
        quarter(u + j*4, signed_low(x[j]), signed_low(x[j+4]),
                signed_low(x[j+8]), signed_low(x[j+12]));
    for (int k = 0; k < 4; k++) {
        Low v[4];
        quarter(v, twist(u[k], 0), twist(u[k+4], k),
                twist(u[k+8], 2*k), twist(u[k+12], 3*k));
        for (int j = 0; j < 4; j++)
            out[k+j*4] = v[j];
    }
}

/* In units 2^80, replacing one observed coordinate v by any other
 * representative costs at least 2^48-2^25 ceil(|v|/2^40). Truncate the
 * energy downward to test all sites together. The upper bound follows
 * from ||C|| <= 4*2^30+16 for the integer phase matrix C. */
static int unwrapped(const Low *y, uint64_t input_energy) {
    uint64_t total = 0, peak = 0;
    for (int j = 0; j < B; j++) {
        uint64_t a = (y[j].x >> 63 ? 0 - y[j].x : y[j].x) >> 40;
        uint64_t b = (y[j].y >> 63 ? 0 - y[j].y : y[j].y) >> 40;
        total += a*a + b*b;
        if (a > peak)
            peak = a;
        if (b > peak)
            peak = b;
    }
    uint64_t upper = (input_energy >> 16) + (input_energy >> 40) + 2;
    return total + (UINT64_C(1) << 48) > upper + ((peak + 1) << 25);
}

static int transform(const Code *p, const Signed *x, int shift, int real, Point *out,
                     uint64_t energy, int *measured) {
    Low y[B] = {0};
    if (measured) {
        short_circle(x, y);
        if (shift <= 990 && unwrapped(y, energy)) {
            double factor = scalbn(1., -shift-32);
            for (int k = 0; k < B; k++) {
                out[k].x = factor * (double)centered(y[k].x);
                out[k].y = factor * (double)centered(y[k].y);
            }
            return 0;
        }
        (*measured)++;
    }
    Signed expected[NM] = {0};
    for (int j = 0; j < B; j++) {
        uint64_t a = (uint64_t)x[j].x, b = (uint64_t)x[j].y;
        const Low *u = p->fft[j];
        const Signed *v = p->forward[j];
        if (!measured && real) {
            for (int k = 0; k < B; k++) {
                y[k].x += a * u[k].x;
                y[k].y += a * u[k].y;
            }
        } else if (!measured) {
            for (int k = 0; k < B; k++) {
                y[k].x += a * u[k].x - b * u[k].y;
                y[k].y += a * u[k].y + b * u[k].x;
            }
        }
        for (int t = 0; t < NM; t++) {
            expected[t].x += x[j].x * v[t].x - x[j].y * v[t].y;
            expected[t].y += x[j].y * v[t].x + x[j].x * v[t].y;
        }
    }

    /* 2^64 = 1 modulo 257. Each true mixed moment of the quotient
     * is in [-18,18], so its centered residue is the desired integer. */
    Signed z[B], r[B];
    for (int k = 0; k < B; k++) {
        z[k] = (Signed){centered(y[k].x), centered(y[k].y)};
        r[k] = (Signed){sym(z[k].x), sym(z[k].y)};
    }
    int hx[NM], hy[NM], rx[B] = {0}, ry[B] = {0};
    for (int t = 0; t < NM; t++) {
        Signed d = expected[t];
        for (int k = 0; k < B; k++) {
            d.x -= p->power[t][k] * r[k].x;
            d.y -= p->power[t][k] * r[k].y;
        }
        hx[t] = (int)sym(d.x);
        hy[t] = (int)sym(d.y);
        if (hx[t] < -18 || hx[t] > 18 || hy[t] < -18 || hy[t] > 18)
            return -1;
    }
    int mx = decode(hx, rx), my = decode(hy, ry);
    if (mx < 0 || my < 0 || mx + my > 2)
        return -1;
    /* Unitary positive grid. The binary point is at shift+30+log2(4).
     * Keep powers in range even for an entirely subnormal block. */
    int power = -shift - 32;
    if (power >= -1022) {
        double factor = scalbn(1., power);
        for (int k = 0; k < B; k++) {
            out[k].x = factor * ((double)z[k].x + 0x1p64 * rx[k]);
            out[k].y = factor * ((double)z[k].y + 0x1p64 * ry[k]);
        }
    } else {
        for (int k = 0; k < B; k++) {
            out[k].x = scalbn((double)z[k].x + 0x1p64 * rx[k], power);
            out[k].y = scalbn((double)z[k].y + 0x1p64 * ry[k], power);
        }
    }
    return mx + my;
}

static int all_leaves(const Point *a, int count, int real, Point *out, int *log, int *measured) {
    if (!a || count < 1 || count > (1 << 20) + 1 || (real != 0 && real != 1) ||
        !out || !log)
        return -1;
    Code p;
    plan(&p);
    for (int j = 0; j < count; j += B) {
        Signed x[B];
        int shift = 0, len = count - j < B ? count - j : B;
        uint64_t energy = 0;
        int nonzero = encode(a + j, len, x, &shift, &energy);
        if (nonzero < 0)
            return -2;
        if (real)
            for (int k = 0; k < B; k++)
                if (x[k].y)
                    return -2;
        int hits = 0;
        if (nonzero) {
            hits = transform(&p, x, shift, real, out + j, energy, measured);
            if (hits < 0)
                return -3;
        } else
            memset(out + j, 0, B * sizeof(*out));
        *log++ = shift;
        *log++ = hits;
    }
    return 0;
}

API int certified_roots_arc_leaves(const Point *a, int count, int real, Point *out, int *log) {
    return all_leaves(a, count, real, out, log, NULL);
}

API int certified_roots_arc_quick(const Point *a, int count, int real, Point *out, int *log, int *measured) {
    if (!measured)
        return -1;
    *measured = 0;
    return all_leaves(a, count, real, out, log, measured);
}

#include "arc_wide.h"

/* Split frequency k + r*p into a slow phase t=k/r and a short circle.
 * The shifted Dirichlet kernel is a real circulant up to diagonal phases.
 * No long inverse, no coefficients, and no query-dependent allocations.
 * Each block transform supplied by the caller is unitary, the outer
 * transform over blocks is unnormalised and has positive sign. */
static Point rotate(Point a, Point b) {
    return (Point){a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x};
}

static Point phase(double a) { return (Point){cos(a), sin(a)}; }

#include "arc_fft.h"

static inline void circulate(const Point *v, const Point *w, const double *f,
                             int count, double *restrict x, double *restrict y) {
    for (int l = 0; l < B; l++) {
        Point c = rotate(v[l], w[l]);
        for (int j = 0; j < count; j++) {
            x[j] += f[B + j - l] * c.x;
            y[j] += f[B + j - l] * c.y;
        }
    }
}

API int certified_roots_arc_merge(const Point *u, int r, int real, int rev, int delta, int half_rows,
                        Point *output) {
    if (!u || !output || r < 1 || r > (1 << 19) || real < 0 || real > 1 ||
        rev < 0 || rev > 1 || delta < -B * r || delta > B * r ||
        half_rows < 0 || half_rows > real)
        return -1;
    const double pi = 0x1.921fb54442d18p+1;
    int length = B * r;
    const int offset = rev ? -delta : delta;
    Point w[B], post[B];
    double cs[B+1], sn[B+1];
    for (int j = 0; j < B; j++) {
        w[j] = phase(pi * j / B);
        post[j] = phase(-pi * j / B + (2. * pi / B) * (offset % B) * j);
        cs[j] = w[j].x;
        sn[j] = w[j].y;
    }
    cs[B] = -1.;
    sn[B] = 0.;
    int cnt = real ? B / 2 : B;
    int dir = rev && !real ? -1 : 1;
    Point z = {1., 0.}, whole = {1., 0.};
    double step = pi / length;
    Point dz = phase(step), dw = phase((B - 1 + 2 * offset) * step);
    for (int k = 0; k < r; k++) {
        int hi = 2 * k > r;
        if (!(k & 63) || 2 * k == r || k == r/2 + 1) {
            int64_t shift = (int64_t)offset * k % length;
            whole = phase(step * ((B - 1) * k + 2 * shift));
        } else
            whole = rotate(whole, dw);
        /* Use the nearest endpoint for the phase to avoid cancellation
         * in the removable singularity at t=0 or t=1. */
        if (!hi)
            z = !(k & 63) ? phase(step * k) : rotate(z, dz);
        else if (k == r/2 + 1 || !(k & 63))
            z = phase(step * (k - r));
        else
            z = rotate(z, dz);
        Point v = rotate(z, z);
        v = rotate(v, v);
        v = rotate(v, v);
        double coeff = .25 * fabs(2. * v.x * v.y);
        double f[2 * B], x[B] = {0}, y[B] = {0};
        if (k) {
            for (int q = 0; q < B; q++) {
                double u0 = coeff / (cs[q + hi] * z.y + sn[q + hi] * z.x);
                f[q] = -u0;
                f[q + B] = u0;
            }
        } else {
            memset(f, 0, sizeof(f));
            f[B] = 4.;
        }
        Point local[B];
        if (half_rows)
            unpack_real(u, k, r, local);
        const Point *row = half_rows ? local : u + B*k;
        if (real && k)
            circulate(row, w, f, B / 2, x, y);
        else
            circulate(row, w, f, B, x, y);
        for (int j = 0; j < cnt + (real && !k); j++) {
            Point result = rotate(rotate((Point){x[j], y[j]}, post[j]), whole);
            if (real && rev)
                result.y = -result.y;
            int i = k + j * r;
            output[dir < 0 && i ? length - i : i] = result;
        }
    }
    return 0;
}

/* Unwrap one algebraic square root using consecutive arc samples. The
 * finite-difference prediction only chooses signs. A separate integer
 * check on the full square must pass before this fit may be used. */
API int certified_roots_arc_continue(Point *w, int length, int order) {
    if (!w || length < 64 || length > (1 << 23) || order < 2 || order > 24)
        return -1;
    double weight[25][25] = {{0}};
    for (int d = 1; d <= order; d++) {
        int binom = 1;
        for (int i = 0; i < d; i++) {
            weight[d][i] = (d - i) & 1 ? binom : -binom;
            binom = (binom * (d - i)) / (i + 1);
        }
    }
    int flips = 0;
    for (int i = 1; i < length; i++) {
        int d = i < order ? i : order;
        double x = 0., y = 0.;
        for (int k = 0; k < d; k++) {
            x += weight[d][k] * w[i - d + k].x;
            y += weight[d][k] * w[i - d + k].y;
        }
        if (x*w[i].x + y*w[i].y < 0.) {
            w[i].x = -w[i].x;
            w[i].y = -w[i].y;
            ++flips;
        }
    }
    return flips;
}

/* Equally spaced Gaussian interpolation, with the complex derivative of
 * the phase supplied by the radial offset. One pair of ratios at a point
 * generates all 49 weights. The transpose is algebraic (no conjugation).
 * 'data' contains rows x size angular grids. 'local' holds rows x count.
 * The Python caller has already assigned this set of points to the band. */
API int certified_roots_arc_stencil(Point *data, Point *local, const Point *target,
                          int size, int count, int rows, int center, int transpose) {
    if (!data || !local || !target || size < 128 || size > (1 << 22) ||
        (size & (size - 1)) || count < 1 || count > (1 << 20) ||
        rows < 1 || rows > 16 || center < 0 || center > 176 ||
        transpose < 0 || transpose > 1)
        return -1;
    const double pi = 0x1.921fb54442d18p+1, rate = pi*pi/112.;
    double base[25];
    for (int j = 1; j <= 24; j++)
        base[j] = exp(-rate*j*j);
    Point axis[4] = {{1.,0.}, {0.,1.}, {-1.,0.}, {0.,-1.}};
    for (int k = 0; k < count; k++) {
        Point w = target[k];
        double mass = w.x*w.x + w.y*w.y;
        if (!(mass >= .249 && mass <= 1.001))
            return -1;
        double pos = atan2(w.y, w.x) * ((.5/pi)*size);
        int idx = (int)nearbyint(pos);
        double x = pos - idx, y = (-.5*size*log(mass) - center)*(.5/pi);
        if (!(fabs(y) < 5.11))
            return -1;
        double height = sqrt(pi/112.) * exp(-.5*pi*y - rate*(x*x-y*y));
        Point c = phase(x*(.5*pi-2*rate*y));
        Point mid = rotate(axis[idx & 3], (Point){c.x*height, c.y*height});
        Point p = phase(2*rate*y);
        double level = exp(2*rate*x);
        Point plus = {p.x*level, p.y*level}, minus = {p.x/level, -p.y/level};
        Point a = mid, b = mid, weights[49];
        weights[24] = mid;
        for (int j = 1; j <= 24; j++) {
            a = rotate(a, plus);
            b = rotate(b, minus);
            weights[24+j] = (Point){base[j]*a.x, base[j]*a.y};
            weights[24-j] = (Point){base[j]*b.x, base[j]*b.y};
        }
        for (int h = 0; h < rows; h++) {
            Point *grid = data + (size_t)h*size;
            Point *v = local + (size_t)h*count + k;
            if (!transpose) {
                Point sum = {0., 0.};
                for (int j = 0; j < 49; j++) {
                    int u = (idx-24+j) & (size-1);
                    sum = pair_sum(sum, rotate(grid[u], weights[j]));
                }
                *v = sum;
            } else {
                for (int j = 0; j < 49; j++) {
                    int u = (idx-24+j) & (size-1);
                    grid[u] = pair_sum(grid[u], rotate(*v, weights[j]));
                }
            }
        }
    }
    return 0;
}

#include "arc_batch.h"
