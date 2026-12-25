/* This file is included only by arc_tensor.c.
 *
 * Exact completion of a single rejected frequency. Each input component
 * has the form sign * mantissa * 2^shift in units of 2^(-places).
 * A 6264-place Gaussian entry uses 98 limbs in signed magnitude. The
 * common scaling of a finite binary64 input has at most 2098 bits,
 * including subnormal components. A component of the sum then needs
 * fewer than 6272+2098+6+1 = 8377 bits. The inner shift is 6264-82.
 */
enum { COLUMN = 98, SUM = 132, COORD = 35, PRODUCT = COORD + 5 };
typedef struct {
    Word m;
    int shift, negative;
} Binary;

static inline Binary unpack(double x, int places) {
    Word b;
    memcpy(&b, &x, sizeof b);
    int e = (int)((b >> 52) & 2047u);
    Word m = (b & MASK) | ((Word)(e != 0) << 52);
    int shift = places + (e ? e - 1075 : -1074);
    if (!m)
        return (Binary){0, 0, 0};
    if (shift < 0) {
        /* Nonnegative places is the largest minimal denominator. */
        if (shift < -52)
            return (Binary){0, -1, 0};
        m >>= -shift;
        shift = 0;
    }
    return (Binary){m, shift, (int)(b >> 63)};
}

static inline int add_column(Word sums[2][SUM], const Word *a, Binary x, int minus) {
    if (!x.m)
        return x.shift >= 0;
    int j = x.shift >> 6;
    if (j < 0 || j > 31)
        return 0;
    int s = x.shift & 63;
    Word *out = sums[minus ^ x.negative ^ (int)(a[COLUMN - 1] >> 63)];
    Word tail = 0, carry = 0;
    for (int i = 0; i < COLUMN; ++i, ++j) {
        Word u = a[i];
        if (i == COLUMN - 1)
            u &= UINT64_MAX >> 1;
        Word digit = (u << s) | tail;
        tail = s ? u >> (64 - s) : 0;
        Pair y = multiply(digit, x.m, carry, out[j]);
        out[j] = y.lo;
        carry = y.hi;
    }
    Pair y = multiply(tail, x.m, carry, out[j]);
    out[j++] = y.lo;
    for (carry = y.hi; carry && j < SUM; ++j) {
        out[j] += carry;
        carry = out[j] < carry;
    }
    return !carry;
}

/* Subtraction first and then arithmetic floor, also for negative ties. */
static inline void difference(Word sums[2][SUM], Word out[COORD]) {
    Word *a = sums[0], *b = sums[1], carry = 0;
    for (int i = 0; i < SUM; ++i) {
        Word x = a[i] - b[i];
        Word t = x - carry;
        carry = (a[i] < b[i]) | (x < carry);
        a[i] = t;
    }
    for (int i = 0; i < COORD; ++i)
        out[i] = (a[i + 96] >> 38) | (a[i + 97] << 26);
}

static inline void scalar_product(const Word a[COORD], const Word *g, int sign, Word out[PRODUCT]) {
    memset(out, 0, PRODUCT * sizeof(Word));
    for (int i = 0; i < COORD; ++i) {
        Word carry = 0;
        for (int j = 0; j < 5; ++j) {
            Pair t = multiply(a[i], g[j], out[i + j], carry);
            out[i + j] = t.lo;
            carry = t.hi;
        }
        out[i + 5] = carry;
    }
    if (sign)
        negate(out, PRODUCT);
}

/* The order here matters. Convert the integer to binary64 before
 * applying its scale so the result agrees on the subnormal boundary. */
static inline double signed_round(Word a[PRODUCT], const Word b[PRODUCT], int places) {
    Word carry = 0, z[COORD];
    for (int i = 0; i < PRODUCT; ++i) {
        Word x = a[i] + b[i];
        Word y = x + carry;
        carry = (x < a[i]) | (y < x);
        a[i] = y;
    }
    carry = (a[4] >> 13) & 1;
    for (int i = 0; i < COORD; ++i) {
        Word x = (a[i + 4] >> 14) | (a[i + 5] << 50);
        z[i] = x + carry;
        carry = z[i] < x;
    }
    int sign = (int)(z[COORD - 1] >> 63);
    if (sign)
        negate(z, COORD);
    int i = COORD - 1;
    while (i > 0 && !z[i])
        --i;
    Word leading = z[i];
    int shift = 0;
    if (i) {
        int k = high_zeros(leading);
        leading = (leading << k) | (k ? z[i - 1] >> (64 - k) : 0);
        Word sticky = z[i - 1] << k;
        for (int j = 0; j < i - 1; ++j)
            sticky |= z[j];
        leading |= sticky != 0;
        shift = 64 * i - k;
    }
    double y = scalbn((double)leading, shift);
    /* For places > 940 a nonzero integer can enter the subnormal
     * range. Send the converted integer back for the same last scaling
     * operation as the original reference on the caller's platform. */
    return places > 940 ? (sign ? -y : y) : scalbn(sign ? -y : y, -82 - places);
}

static int complete_site(const Point *a, int real, int places, const Word *raw, const Word *gamma,
                         Point *out) {
    Word sa[2][SUM] = {{0}}, sb[2][SUM] = {{0}};
    if (places < 0 || places > 1074)
        return 0;
    for (int j = 0; j < BLOCK; ++j) {
        const Word *u = raw + 2 * COLUMN * j, *v = u + COLUMN;
        Binary x = unpack(a[j].x, places);
        if (!add_column(sa, u, x, 0) || !add_column(sb, v, x, 0))
            return 0;
        if (!real) {
            Binary y = unpack(a[j].y, places);
            if (!add_column(sa, v, y, 1) || !add_column(sb, u, y, 0))
                return 0;
        }
    }
    Word u[COORD], v[COORD], t[PRODUCT], z[PRODUCT];
    difference(sa, u);
    difference(sb, v);
    int su = (int)(u[COORD - 1] >> 63), sv = (int)(v[COORD - 1] >> 63);
    if (su)
        negate(u, COORD);
    if (sv)
        negate(v, COORD);
    scalar_product(u, gamma, su, t);
    scalar_product(v, gamma + 5, sv, z);
    out->x = signed_round(t, z, places);
    scalar_product(v, gamma, sv, t);
    scalar_product(u, gamma + 5, !su, z);
    out->y = signed_round(t, z, places);
    return 1;
}
