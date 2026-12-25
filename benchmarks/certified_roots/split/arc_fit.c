/* An exact integer product at a radix wider than the complete residual.
 * Each input has its own binary exponent. There is no rounding in packing,
 * convolution or subtraction. Floating point is used only for the last
 * two outward ratios and the untrusted correction returned to the proposer.
 */
#include <float.h>
#include <fenv.h>
#include <gmp.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

typedef struct { double x, y; } Point;
typedef struct { mpz_t x, y; } Exact;
typedef struct {
    int shift, bits, complex_row;
} Format;

static void init(Exact *a) {
    mpz_inits(a->x, a->y, NULL);
}
static void clear(Exact *a) {
    mpz_clears(a->x, a->y, NULL);
}

/* 53-bit significands become exact integers on the common grid.
 * Leave much wider rows to the arbitrary-range reference. */
static int analyze(const Point *a, int m, Format *f) {
    int lo = 2048, hi = -2048, both = 0;
    for (int i = 0; i < m; i++) {
        for (int k = 0; k < 2; k++) {
            double x = k ? a[i].y : a[i].x;
            if (!isfinite(x))
                return 0;
            if (!x)
                continue;
            if (k)
                both = 1;
            int e;
            frexp(x, &e);
            if (e < lo)
                lo = e;
            if (e > hi)
                hi = e;
        }
    }
    if (lo < -256 || hi > 256 || hi < lo || hi - lo > 72 ||
        (!a[0].x && !a[0].y) || (!a[m-1].x && !a[m-1].y))
        return 0;
    *f = (Format){53 - lo, 53 + hi - lo, both};
    return 1;
}

static void pack(const Point *a, int m, Format f, int width, uint64_t *buf,
                 Exact *out, Exact *leader) {
    size_t slots = (size_t)width * m;
    mpz_t minus;
    mpz_init(minus);
    for (int part = 0; part <= f.complex_row; part++) {
        memset(buf, 0, 2 * slots * sizeof(*buf));
        for (int i = 0; i < m; i++) {
            double x = part ? a[i].y : a[i].x;
            if (!x)
                continue;
            int e;
            uint64_t s = (uint64_t)(0x1p53 * frexp(fabs(x), &e));
            int shift = e + f.shift - 53;
            uint64_t *p = buf + (x < 0 ? slots : 0) + (size_t)width*i + shift / 64;
            p[0] = s << (shift % 64);
            if (shift % 64)
                p[1] = s >> (64 - shift % 64);
        }
        mpz_ptr z = part ? out->y : out->x;
        mpz_import(z, slots, -1, sizeof(uint64_t), 0, 0, buf);
        mpz_import(minus, slots, -1, sizeof(uint64_t), 0, 0, buf + slots);
        mpz_sub(z, z, minus);
        double x = part ? a[m-1].y : a[m-1].x;
        mpz_set_d(part ? leader->y : leader->x, ldexp(x, f.shift));
    }
    mpz_clear(minus);
}

/* Three real products. Inputs may alias one another, never the output. */
static void multiply(Exact *out, const Exact *a, const Exact *b) {
    if (!mpz_sgn(a->y) || !mpz_sgn(b->y)) {
        mpz_mul(out->x, a->x, b->x);
        if (!mpz_sgn(a->y))
            mpz_mul(out->y, a->x, b->y);
        else
            mpz_mul(out->y, a->y, b->x);
        return;
    }
    mpz_t h, t;
    mpz_inits(h, t, NULL);
    mpz_add(h, a->x, a->y);
    mpz_add(t, b->x, b->y);
    mpz_mul(out->y, h, t);
    mpz_mul(out->x, a->x, b->x);
    mpz_mul(h, a->y, b->y);
    mpz_sub(out->y, out->y, out->x);
    mpz_sub(out->y, out->y, h);
    mpz_sub(out->x, out->x, h);
    mpz_clears(h, t, NULL);
}

/* Adding half a radix per digit gives a nonnegative integer whose
 * ordinary digits are all the translated residual coefficients. */
static int digits(mpz_t p, int m, int width, uint64_t *buf, double *out, int imag) {
    if (!mpz_sgn(p)) {
        for (int j = 0; j < m; j++)
            out[2*j + imag] = 0.;
        return 1;
    }
    mpz_t bias, digit, mid;
    mpz_inits(bias, digit, mid, NULL);
    size_t slots = (size_t)m * width;
    memset(buf, 0, slots * sizeof(*buf));
    for (int j = 1; j <= m; j++)
        buf[(size_t)j * width - 1] = UINT64_C(1) << 63;
    mpz_import(bias, slots, -1, sizeof(*buf), 0, 0, buf);
    mpz_add(p, p, bias);
    int ok = mpz_sgn(p) > 0 && mpz_sizeinbase(p, 2) <= 64*slots;
    if (ok) {
        memset(buf, 0, slots * sizeof(*buf));
        mpz_export(buf, NULL, -1, sizeof(*buf), 0, 0, p);
        mpz_setbit(mid, 64*width - 1);
        for (int j = 0; j < m; j++) {
            mpz_import(digit, width, -1, sizeof(*buf), 0, 0, buf + (size_t)j*width);
            mpz_sub(digit, digit, mid);
            out[2*j + imag] = mpz_get_d(digit);
        }
    }
    mpz_clears(bias, digit, mid, NULL);
    return ok;
}

static double height(Point p) { return fmax(fabs(p.x), fabs(p.y)); }

API int certified_roots_arc_fit(const Point *p, const Point *q, const Point *h, int n, int d,
                      double *bounds, double *error) {
    Format fa, fv, fw;
    if (!p || !q || !h || !bounds || !error || n < 2 || n > (1<<20) || d < 1 || d >= n ||
        (q == h && d != n - d) || FLT_RADIX != 2 || DBL_MANT_DIG != 53 ||
        fegetround() != FE_TONEAREST)
        return -1;
    if (!analyze(p, n + 1, &fa) || !analyze(q, d + 1, &fv) || !analyze(h, n - d + 1, &fw))
        return -1;
    /* A triple product has component height below 4*2^(a+v+w).
     * There are at most n+1 such products, including the subtraction. */
    int width = (fa.bits + fv.bits + fw.bits + 25 + 63) / 64;
    if (width < 3 || width > 7)
        return -1;
    uint64_t *buf = malloc((size_t)2*(n+1)*width*sizeof(*buf));
    double *prefix = malloc((size_t)(n+1)*sizeof(*prefix));
    if (!buf || !prefix) {
        free(buf);
        free(prefix);
        return -2;
    }
    enum { A, V, W, AN, VD, WE, VW, DEN, NUM, SUB, COUNT };
    Exact x[COUNT];
    for (int i = 0; i < COUNT; i++)
        init(x+i);
    pack(p, n+1, fa, width, buf, x+A, x+AN);
    pack(q, d+1, fv, width, buf, x+V, x+VD);
    if (q != h)
        pack(h, n-d+1, fw, width, buf, x+W, x+WE);
    multiply(x+VW, x+V, q == h ? x+V : x+W);
    multiply(x+DEN, x+VD, q == h ? x+VD : x+WE);
    multiply(x+NUM, x+AN, x+VW);
    multiply(x+SUB, x+DEN, x+A);
    mpz_sub(x[NUM].x, x[NUM].x, x[SUB].x);
    mpz_sub(x[NUM].y, x[NUM].y, x[SUB].y);
    int ok = digits(x[NUM].x, n+1, width, buf, error, 0) &&
             digits(x[NUM].y, n+1, width, buf, error, 1);
    free(buf);
    double divisor = height((Point){mpz_get_d(x[DEN].x), mpz_get_d(x[DEN].y)});
    double a = mpz_get_d(x[AN].x), b = mpz_get_d(x[AN].y);
    for (int i = 0; i < COUNT; i++)
        clear(x+i);
    if (!ok || !(divisor >= 1.)) {
        free(prefix);
        return -1;
    }
    double peak = 0., max_error = 0., total = 0.;
    for (int j = 0; j <= n; j++)
        prefix[j] = peak = fmax(peak, ldexp(height(p[j]), fa.shift));
    peak = 0.;
    double inverse = ldexp(1. / (a*a+b*b), -fv.shift-fw.shift);
    for (int j = n; j >= 0; j--) {
        peak = fmax(peak, ldexp(height(p[j]), fa.shift));
        double real = error[2*j], imag = error[2*j+1];
        double mass = fabs(real) + fabs(imag);
        max_error = fmax(max_error, mass / fmin(prefix[j], peak));
        total += mass;
        /* -numerator / A_n, converted back to the units of q*h.
         * Proposals alone use this array. */
        error[2*j] = -inverse * (real*a + imag*b);
        error[2*j+1] = inverse * (real*b - imag*a);
    }
    free(prefix);
    /* Integer conversions truncate by less than 2^-52 relatively.
     * All nonzero terms are normal. At most 2^20+1 positive additions. */
    double base = ldexp(fmin(height(p[0]), height(p[n])), fa.shift);
    bounds[0] = (max_error / divisor) * (1. + 0x1p-40);
    bounds[1] = ((total / base) / divisor) * (1. + 0x1p-28);
    return 0;
}
