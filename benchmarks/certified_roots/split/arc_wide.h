/* Full-precision version of the 16-site retained-grid transform.
 *
 * Products and sums are reduced modulo 2^128. Use exactly the same six
 * power sums and syndrome decoder as the short version (2^128 = 1 mod
 * 257). A measured pass needs only tiny, pre-reduced coefficients.
 * Include from arc_leaf.c after the common sign and decoder routines.
 */
#ifndef CERTIFIED_ROOTS_ARC_WIDE_H
#define CERTIFIED_ROOTS_ARC_WIDE_H
#ifdef __SIZEOF_INT128__

typedef unsigned __int128 WideWord;
typedef __int128 WideProduct;
typedef struct { WideWord x, y; } WideLow;

/* floor((3*2^128-1)/68). Under this budget, a sum of up to four
 * input components fits int64_t, by Cauchy-Schwarz. */
static const WideWord wide_budget =
    ((WideWord)UINT64_C(813826944428362571) << 64) + UINT64_C(5425512962855750475);

/* Exact round-to-nearest coefficients at scale 2^64. */
#define WC0 ((WideProduct)1 << 64)
#define WC1 ((WideProduct)UINT64_C(17042569291174129989))
#define WC2 ((WideProduct)UINT64_C(13043817825332782212))
#define WC3 ((WideProduct)UINT64_C(7059263338087549767))
static const WideProduct wide_cos[B] = {
     WC0,  WC1,  WC2,  WC3, 0, -WC3, -WC2, -WC1,
    -WC0, -WC1, -WC2, -WC3, 0,  WC3,  WC2,  WC1
};
#undef WC0
#undef WC1
#undef WC2
#undef WC3

static void wide_plan(Code *p) {
    int64_t c[B];
    for (int j = 0; j < B; ++j)
        c[j] = (int64_t)(wide_cos[j] % MOD);
    for (int k = 0; k < B; ++k) {
        int a = k%4, b = k/4;
        int h[NM] = {1, a, b, a*a, b*b, a*b};
        for (int t = 0; t < NM; ++t)
            p->power[t][k] = h[t];
    }
    for (int j = 0; j < B; ++j) {
        for (int t = 0; t < NM; ++t) {
            int64_t x = 0, y = 0;
            for (int k = 0; k < B; ++k) {
                x += c[j*k % B]*p->power[t][k];
                y += c[(20-j*k % B) % B]*p->power[t][k];
            }
            p->forward[j][t] = (Signed){sym(x), sym(y)};
        }
    }
}

static int wide_encode(const Point *a, int len, int real, Signed *x,
                       int *shift, WideWord *energy) {
    double peak = 0., norm = 0.;
    memset(x, 0, B*sizeof(*x));
    for (int j = 0; j < len; ++j) {
        double u = fabs(a[j].x), v = fabs(a[j].y);
        if (!(u <= 1. && v <= 1.) || (real && v != 0.))
            return -1;
        if (peak < u) peak = u;
        if (peak < v) peak = v;
        norm += u*u + v*v;
    }
    if (!peak)
        return 0;
    int e;
    frexp(peak, &e);
    int hi = 62-e, start = hi;
    if (hi <= 500) {
        double trial = scalbn(norm, 2*hi);
        while (start > hi-4 && trial > 1.0001*(double)wide_budget) {
            trial *= .25;
            --start;
        }
    }
    for (int b = start; b >= hi-4; --b) {
        WideWord room = wide_budget;
        double scale = scalbn(1., b <= 1023 ? b : 0);
        int j = 0;
        for (; j < len; ++j) {
            /* The largest possible absolute component is 2^62. */
            int64_t u = (int64_t)nearbyint(b <= 1023 ? scale*a[j].x : scalbn(a[j].x, b));
            int64_t v = real ? 0 :
                (int64_t)nearbyint(b <= 1023 ? scale*a[j].y : scalbn(a[j].y, b));
            WideWord cost = (WideWord)((WideProduct)u*u + (WideProduct)v*v);
            if (cost > room)
                break;
            room -= cost;
            x[j] = (Signed){u, v};
        }
        if (j == len) {
            *shift = b;
            *energy = wide_budget-room;
            return 1;
        }
    }
    return -1;
}

static inline void wide_first(Signed *out, Signed a, Signed b, Signed c, Signed d) {
    Signed ac = {a.x+c.x, a.y+c.y}, v = {a.x-c.x, a.y-c.y};
    Signed bd = {b.x+d.x, b.y+d.y}, u = {b.x-d.x, b.y-d.y};
    out[0] = (Signed){ac.x+bd.x, ac.y+bd.y};
    out[1] = (Signed){v.x-u.y, v.y+u.x};
    out[2] = (Signed){ac.x-bd.x, ac.y-bd.y};
    out[3] = (Signed){v.x+u.y, v.y-u.x};
}

static inline WideLow wide_turn(Signed a, int k) {
    if (!k)
        return (WideLow){(WideWord)a.x << 64, (WideWord)a.y << 64};
    WideProduct x = wide_cos[k], y = wide_cos[(20-k) % B];
    /* Each product is signed and fits. The sums must wrap. */
    return (WideLow){(WideWord)(a.x*x) - (WideWord)(a.y*y),
                     (WideWord)(a.y*x) + (WideWord)(a.x*y)};
}

static inline void wide_last(WideLow *out, WideLow a, WideLow b, WideLow c, WideLow d) {
    WideLow ac = {a.x+c.x, a.y+c.y}, v = {a.x-c.x, a.y-c.y};
    WideLow bd = {b.x+d.x, b.y+d.y}, u = {b.x-d.x, b.y-d.y};
    out[0] = (WideLow){ac.x+bd.x, ac.y+bd.y};
    out[1] = (WideLow){v.x-u.y, v.y+u.x};
    out[2] = (WideLow){ac.x-bd.x, ac.y-bd.y};
    out[3] = (WideLow){v.x+u.y, v.y-u.x};
}

static void wide_circle(const Signed *x, WideLow *y) {
    Signed u[B];
    for (int j = 0; j < 4; j++)
        wide_first(u + j*4, x[j], x[j+4], x[j+8], x[j+12]);
    for (int k = 0; k < 4; k++) {
        WideLow v[4];
        wide_last(v, wide_turn(u[k], 0), wide_turn(u[k+4], k),
                  wide_turn(u[k+8], 2*k), wide_turn(u[k+12], 3*k));
        for (int j = 0; j < 4; j++)
            y[k+j*4] = v[j];
    }
}

static inline uint64_t wide_lower(WideWord a) {
    /* Complement negative words. The true magnitude in these units
     * lies between the result and the result plus one, inclusively. */
    uint64_t hi = (uint64_t)(a >> 64);
    return (hi ^ (0-(hi >> 63))) >> 40;
}

static int wide_clear(const WideLow *y, WideWord energy) {
    uint64_t total = 0, peak = 0;
    for (int j = 0; j < B; ++j) {
        uint64_t a = wide_lower(y[j].x), b = wide_lower(y[j].y);
        total += a*a+b*b;
        if (peak < a) peak = a;
        if (peak < b) peak = b;
    }
    /* ||C|| <= 4*2^64+16. Report squared energy in units of 2^208. */
    uint64_t upper = (uint64_t)(energy >> 76)+2;
    return total+(UINT64_C(1) << 48) > upper+((peak+1) << 25);
}

static inline int64_t wide_sym(WideWord a) {
    /* Account for the sign through the high half, 2^64 = 1 mod 257. */
    return sym((int64_t)((uint64_t)a % MOD)+sym(centered((uint64_t)(a >> 64))));
}

static int wide_lift(const Code *p, const Signed *x, const WideLow *y, int *rx, int *ry) {
    int hx[NM], hy[NM];
    Signed u[B], v[B];
    for (int j = 0; j < B; ++j) {
        u[j] = (Signed){sym(x[j].x), sym(x[j].y)};
        v[j] = (Signed){wide_sym(y[j].x), wide_sym(y[j].y)};
    }
    for (int t = 0; t < NM; ++t) {
        int64_t r = 0, s = 0;
        for (int j = 0; j < B; ++j) {
            Signed w = p->forward[j][t];
            r += u[j].x*w.x - u[j].y*w.y - p->power[t][j]*v[j].x;
            s += u[j].y*w.x + u[j].x*w.y - p->power[t][j]*v[j].y;
        }
        hx[t] = (int)sym(r);
        hy[t] = (int)sym(s);
        if (hx[t] < -18 || hx[t] > 18 || hy[t] < -18 || hy[t] > 18)
            return -1;
    }
    int a = decode(hx, rx), b = decode(hy, ry);
    return a < 0 || b < 0 || a+b > 2 ? -1 : a+b;
}

static inline double wide_float(WideWord a) {
    /* Center the lower limb before rounding, so a residue near zero
     * never subtracts two large floating-point quantities. */
    uint64_t lo = (uint64_t)a;
    double top = (double)centered((uint64_t)(a >> 64)) + (double)(lo >> 63);
    return 0x1p64*top + (double)centered(lo);
}

API int certified_roots_arc_wide(const Point *a, int count, int real, Point *out, int *log, int *measured) {
    if (!a || !out || !log || !measured || count < 1 || count > (1 << 20)+1 ||
        (real != 0 && real != 1))
        return -1;
    *measured = 0;
    Code p;
    for (int j = 0; j < count; j += B) {
        Signed x[B];
        WideLow y[B];
        int shift = 0, hits = 0, len = count-j < B ? count-j : B;
        WideWord energy = 0;
        int active = wide_encode(a+j, len, real, x, &shift, &energy);
        if (active < 0)
            return -2;
        if (!active) {
            memset(out+j, 0, B*sizeof(*out));
        } else {
            wide_circle(x, y);
            int rx[B] = {0}, ry[B] = {0};
            if (!wide_clear(y, energy)) {
                if (!*measured)
                    wide_plan(&p);
                (*measured)++;
                hits = wide_lift(&p, x, y, rx, ry);
                if (hits < 0)
                    return -3;
            }
            int power = -shift-66;
            double factor = scalbn(1., power >= -1022 ? power : 0);
            for (int k = 0; k < B; ++k) {
                double u = wide_float(y[k].x) + 0x1p128*rx[k];
                double v = wide_float(y[k].y) + 0x1p128*ry[k];
                out[j+k].x = power >= -1022 ? factor*u : scalbn(u, power);
                out[j+k].y = power >= -1022 ? factor*v : scalbn(v, power);
            }
        }
        *log++ = shift;
        *log++ = hits;
    }
    return 0;
}
#endif
#endif
