#ifndef POLYROOTS_FORWARD_WORD_H
#define POLYROOTS_FORWARD_WORD_H

#if defined(__SIZEOF_INT128__) && !defined(POLYROOTS_NO_FORWARD_WORD)
typedef __int128 MatchInt;
typedef unsigned __int128 MatchUInt;

typedef struct {
    uint64_t num;
    int shift, negative;
} MatchDyadic;

static MatchDyadic match_dyadic(double x) {
    int exp;
    double v = frexp(fabs(x), &exp);
    return (MatchDyadic){(uint64_t)ldexp(v, 53), 53 - exp, x < 0.};
}

/* Exact floor of an integer times a signed binary64 number of
 * magnitude less than two. Keep the lower part unsigned. */
static inline MatchInt match_multiply(MatchInt a, MatchDyadic b) {
    if (b.negative) a = -a;
    MatchUInt lo = (MatchUInt)(uint64_t)a * b.num;
    MatchInt hi = (a >> 64) * (MatchInt)b.num + (MatchInt)(lo >> 64);
    if (b.shift >= 64) return hi >> (b.shift >= 191 ? 127 : b.shift - 64);
    return (MatchInt)(((MatchUInt)hi << (64 - b.shift)) | ((uint64_t)lo >> b.shift));
}

static inline MatchInt match_input(double a, int scale) {
    if (!a) return 0;
    MatchDyadic v = match_dyadic(a);
    int shift = scale - v.shift;
    MatchInt value = shift >= 0     ? (MatchInt)v.num << shift
                     : shift <= -53 ? 0
                                    : (MatchInt)(v.num >> -shift);
    return v.negative ? -value : value;
}

static inline MatchInt match_abs(MatchInt x) {
    return x < 0 ? -x : x;
}

/* Test the scaled Taylor polynomial of f(w+2^-h X). The radius is
 * included in the recurrence, so even high derivatives fit in the
 * same 128-bit register. A failure falls through to the GMP proof. */
static inline __attribute__((always_inline)) int match_scaled(int n, const cpx *a, cpx w, int scale,
                                                              int h, int t, int degree) {
    enum { P = 105 };
    MatchInt x[9] = {0}, y[9] = {0};
    MatchDyadic u = match_dyadic(w.re), v = match_dyadic(w.im);
    for (int k = n; k >= 0; --k) {
        for (int j = degree; j >= 0; --j) {
            MatchInt rx = match_multiply(x[j], u) - match_multiply(y[j], v);
            MatchInt ry = match_multiply(x[j], v) + match_multiply(y[j], u);
            if (j) {
                rx += x[j - 1] >> h;
                ry += y[j - 1] >> h;
            } else {
                rx += match_input(a[k].re, P - scale);
                ry += match_input(a[k].im, P - scale);
            }
            x[j] = rx;
            y[j] = ry;
        }
    }
    int tail = P + 2 + t + (degree + 1) * (t - h);
    MatchInt rhs = 80 * (n + 1) + ((MatchInt)1 << (tail > 0 ? tail : 0));
    for (int j = 0; j <= degree; ++j)
        if (j != 1) rhs += match_abs(x[j]) + match_abs(y[j]);
    return match_abs(x[1]) > rhs || match_abs(y[1]) > rhs;
}

static int forward_word(int n, const cpx *a, cpx w, int scale, int h, int t) {
    if (!(h >= 28 && h <= 127 && w.re * w.re + w.im * w.im <= 1. + 0x1p-44)) return 0;
    if (h - t >= 17) return match_scaled(n, a, w, scale, h, t, 5);
    return match_scaled(n, a, w, scale, h, t, 8);
}
#define POLYROOTS_FORWARD_WORD
#endif
#endif
