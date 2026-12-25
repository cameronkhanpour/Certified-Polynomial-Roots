/* Optional, fixed-budget global backward check.
 * Every product is an exact Kronecker substitution in Z[i], followed by
 * componentwise floor on a node's dyadic grid and a rigorous error update. */
#include "product_internal.h"

#include <float.h>
#include <fenv.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>

#include <gmp.h>

#if FLT_RADIX != 2 || DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024
#error "polyroots_bound_product needs IEEE binary64 doubles"
#endif

/* The comparison build keeps the old compact layouts through p=256. */
#ifdef POLYROOTS_COMPACT_CHECK
#define SHARED_LIMIT 256
#else
#define SHARED_LIMIT 128
#endif

typedef struct {
    int e;            /* A approximates 2^(p-e) times the monic product */
    mpz_t re, im;     /* signed packed polynomials with base 2^width */
    mpz_t sum;        /* sum of absolute real and imaginary components */
    mpz_t err;        /* uniform coefficient error in that same norm */
} Node;

typedef struct {
    int p;
    mp_bitcnt_t width;
    mp_size_t words;
    int rescale;      /* 0 = common grid, 1 = extended, 2 = tapered */
} Layout;

static void node_init(Node *a) {
    a->e = 0;
    mpz_inits(a->re, a->im, a->sum, a->err, NULL);
}

static void node_clear(Node *a) {
    mpz_clears(a->re, a->im, a->sum, a->err, NULL);
}

static void add_abs(mpz_t total, const mpz_t z) {
    if (mpz_sgn(z) < 0) mpz_sub(total, total, z);
    else mpz_add(total, total, z);
}

/* x is finite. Compute trunc(x * 2^p) without forming that double.
 * Return an absolute error bound in integer units (0 or 1). */
static unsigned scaled(mpz_t z, double x, int p) {
    if (x == 0) {
        mpz_set_ui(z, 0);
        return 0;
    }
    int e;
    double m = frexp(x, &e);
    mpz_set_d(z, ldexp(m, 53));
    e += p - 53;
    if (e >= 0) {
        mpz_mul_2exp(z, z, (mp_bitcnt_t)e);
        return 0;
    }
    unsigned lost = !mpz_divisible_2exp_p(z, (mp_bitcnt_t)-e);
    mpz_tdiv_q_2exp(z, z, (mp_bitcnt_t)-e);
    return lost;
}

static int too_big(const mpz_t a, const Layout *s) {
    return mpz_sizeinbase(a, 2) > (size_t)(s->width/2-1);
}

static int leaf(Node *f, cpx z, const cpx *lo, const Layout *s) {
    /* In the extended layout allow separate integer exponents.
     * A leaf still represents the monic term exactly. */
    if (s->rescale) {
        int e;
        frexp(fmax(fabs(z.re), fabs(z.im)), &e);
        if (s->rescale == 2) {
            if (e > 4) f->e = 2*((e-4+1)/2);
        } else if (e > 22) f->e = e-22;
        if (f->e > s->p) return 1;
    }
    int p = s->p - f->e;
    unsigned lost = scaled(f->re, -z.re, p);
    lost += scaled(f->im, -z.im, p);
    if (lo) {
        /* The represented root is the exact sum of both limbs. Truncate
         * each component separately and charge every lost fraction. */
        lost += scaled(f->err, -lo->re, p);
        mpz_add(f->re, f->re, f->err);
        lost += scaled(f->err, -lo->im, p);
        mpz_add(f->im, f->im, f->err);
    }
    mpz_set_ui(f->err, lost);
    mpz_setbit(f->sum, p);
    add_abs(f->sum, f->re);
    add_abs(f->sum, f->im);
    if (too_big(f->sum, s)) return 1;
    mpz_t lead;
    mpz_init_set_ui(lead, 0);
    mpz_setbit(lead, s->width + p);
    mpz_add(f->re, f->re, lead);
    mpz_clear(lead);
    return 0;
}

/* Each input sum is below 2^(width/2-1). Every exact product coefficient
 * is below 2^(width-2) in modulus. Adding the digit 2^(width-1) at every
 * position makes all digits positive with no carries between them. */
static void digit_bias(mpz_t bias, int n, mp_bitcnt_t width) {
    mpz_set_ui(bias, 0);
    for (int i = n; i >= 0; --i)
        mpz_setbit(bias, (mp_bitcnt_t)(i+1)*width-1);
}

static void truncate_part(mpz_t value, mpz_t sum, int n, const mpz_t bias,
                          const Layout *src, const Layout *dst, int drop) {
    mpz_t digit, offset, view;
    mpz_inits(digit, offset, NULL);
    mpz_setbit(offset, src->width-drop-1);
    mpz_add(value, value, bias);
    /* Flooring the biased digit first gives the correct signed floor
     * because the bias is divisible by the grid unit. The destination
     * stride can only decrease. Reading low-to-high is overlap safe. */
    mp_size_t length = (mp_size_t)(n+1)*src->words;
    mp_ptr data = mpz_limbs_modify(value, length);
    mp_size_t shift = drop/GMP_NUMB_BITS, keep = src->words - shift;
    unsigned extra = drop % GMP_NUMB_BITS;
    for (int i = 0; i <= n; ++i) {
        mp_srcptr x = data+(mp_size_t)i*src->words+shift;
        mp_ptr y = data+(mp_size_t)i*dst->words;
        if (extra) {
            for (mp_size_t j = 0; j < keep-1; ++j)
                y[j] = (x[j] >> extra) | (x[j+1] << (GMP_NUMB_BITS-extra));
            y[keep-1] = x[keep-1] >> extra;
        } else {
            for (mp_size_t j = 0; j < keep; ++j) y[j] = x[j];
        }
        for (mp_size_t j = keep; j < dst->words; ++j) y[j] = 0;
        mpz_sub(digit, mpz_roinit_n(view, y, keep), offset);
        add_abs(sum, digit);
    }
    mpz_limbs_finish(value, (mp_size_t)n*dst->words+keep);
    if (src->width == dst->width) {
        mpz_tdiv_q_2exp(offset, bias, drop);
    } else {
        /* Same digit offset, repeated with the new stride. */
        digit_bias(offset, n, dst->width);
        mpz_tdiv_q_2exp(offset, offset, dst->width-(src->width-drop));
    }
    mpz_sub(value, value, offset);
    mpz_clears(digit, offset, NULL);
}

static int combine(Node *c, const Node *a, const Node *b, int n,
                   const Layout *src, const Layout *dst) {
    /* The invariant has scale 2^(p-e). A narrower output removes an
     * additional src->p - dst->p bits from each product digit. */
    int drop = 2*src->p - dst->p;
    if (src->rescale == 2) {
        /* Leave six bits for growth of the integer weight. Round up
         * to even shifts so the high limb has at least two usable bits.
         * Reclaim scale lost in the children when cancellation permits. */
        int d = (int)(mpz_sizeinbase(a->sum, 2) + mpz_sizeinbase(b->sum, 2)) - 2*src->p - 6;
        d = 2*((d > 0 ? d+1 : d)/2);
        if (d < 8-dst->p) d = 8-dst->p;
        int e = a->e + b->e + d;
        c->e = e > 0 ? e : 0;
        if (c->e > dst->p) return 1;
        drop += c->e - a->e - b->e;
    } else if (src->rescale) {
        int d = (int)(mpz_sizeinbase(a->sum, 2) + mpz_sizeinbase(b->sum, 2)) - 2*src->p - 24;
        d = d > 0 ? 8*((d+7)/8) : 0;
        c->e = a->e + b->e + d;
        if (c->e > dst->p) return 1;
        drop += d;
    }
    mpz_t x, y;
    mpz_inits(x, y, NULL);
    /* Each coefficient of a product of the two errors involves at
     * most floor(n/2)+1 pairs, even at a cube's unequal final join.
     * All error arithmetic is integral. */
    mpz_mul(c->err, a->err, b->err);
    mpz_mul_ui(c->err, c->err, (unsigned long)n/2+1);
    mpz_addmul(c->err, a->sum, b->err);
    mpz_addmul(c->err, b->sum, a->err);
    mpz_cdiv_q_2exp(c->err, c->err, drop);
    mpz_add_ui(c->err, c->err, 2);
    if (too_big(c->err, dst)) {
        mpz_clears(x, y, NULL);
        return 1;
    }
    mpz_add(x, a->re, a->im);
    if (a == b) {
        mpz_sub(y, a->re, a->im);
        mpz_mul(c->re, x, y);
        mpz_mul(c->im, a->re, a->im);
        mpz_mul_2exp(c->im, c->im, 1);
    } else {
        mpz_add(y, b->re, b->im);
        mpz_mul(c->im, x, y);
        mpz_mul(c->re, a->re, b->re);
        mpz_mul(y, a->im, b->im);
        mpz_sub(c->im, c->im, c->re);
        mpz_sub(c->im, c->im, y);
        mpz_sub(c->re, c->re, y);
    }
    digit_bias(x, n, src->width);
    truncate_part(c->re, c->sum, n, x, src, dst, drop);
    truncate_part(c->im, c->sum, n, x, src, dst, drop);
    mpz_clears(x, y, NULL);
    return too_big(c->sum, dst);
}

static int product(Node *f, const cpx *z, const cpx *lo, int n, size_t step, const Layout *s) {
    if (n == 1) return leaf(f, *z, lo, s);
    Node a, b;
    node_init(&a);
    node_init(&b);
    int wide = product(&a, z, lo, (n+1)/2, 2*step, s-1) ||
               product(&b, z+step, lo ? lo+step : NULL, n/2, 2*step, s-1) ||
               combine(f, &a, &b, n, s-1, s);
    node_clear(&a);
    node_clear(&b);
    return wide;
}

/* Choose the same packed stride for both children, including when
 * the subtree sizes differ by one. Each level may give up some of the
 * leaf precision. Every resulting floor enters the error recurrence. */
static Layout *levels(Layout *v, Layout base, int n, int taper) {
#if defined(POLYROOTS_NO_TAPER) || defined(POLYROOTS_COMPACT_CHECK)
    taper = 0;
#endif
    if (taper && base.p <= 256) {
        /* Same width 2*bits+64, now written as 2*p+16. */
        base.p += 24;
        base.rescale = 2;
    }
    v[0] = base;
    int h = 0;
    for (int j = n-1; j; j >>= 1) {
        ++h;
        v[h] = base;
        if (base.rescale == 2) {
            int p = base.p - 32*((h*h+4*h+16)/128);
            if (p < 88) p = 88;
            v[h].p = p;
            v[h].width = 2*p+16;
            v[h].words = (mp_size_t)(v[h].width/GMP_NUMB_BITS);
        }
    }
    return v+h;
}

/* Accept repeated subproducts only after checking every copy in the
 * actual list, independently of the solver or the phase ordering. */
static int full_product(Node *f, const cpx *z, const cpx *lo, int n, Layout *layout, int taper) {
    Layout v[sizeof(int)*CHAR_BIT+1];
#ifndef POLYROOTS_NO_PRODUCT_REUSE
    for (int m = 2; !lo && m <= 3 && n >= 48; ++m) {
        if (n % m) continue;
        int j = 0;
        for (; j < n; j += m) {
            if (z[j].re != z[j+1].re || z[j].im != z[j+1].im) break;
            if (m == 3 && (z[j].re != z[j+2].re || z[j].im != z[j+2].im)) break;
        }
        if (j != n) continue;
        const Layout *s = levels(v, *layout, n/m, taper);
        *layout = *s;
        Node a, square;
        node_init(&a);
        node_init(&square);
        int wide = product(&a, z, NULL, n/m, m, s) ||
                   combine(m == 2 ? f : &square, &a, &a, 2*(n/m), s, s) ||
                   (m == 3 && combine(f, &square, &a, n, s, s));
        node_clear(&a);
        node_clear(&square);
        return wide;
    }
#endif
    Layout *s = levels(v, *layout, n, taper);
    if (s > v) *s = s[-1];  /* No gain in narrowing only at the root. */
    *layout = *s;
    return product(f, z, lo, n, 1, s);
}

typedef struct { int i, h; } Vertex;

/* For the second automatic product only. If h is the exponent of the
 * larger component, return a lower bound on 32*log2(|x+iy|). Take a
 * lower fixed-point approximation to 2^(-2h)*(x^2+y^2), then extract
 * four fractional bits of its logarithm by squaring. Every rounding
 * is downward. Both squares fit since a,b < 2^31. */
static int fine_height(double x, double y, int h) {
    uint64_t a = (uint64_t)ldexp(x, 30-h);
    uint64_t b = (uint64_t)ldexp(y, 30-h);
    uint64_t t = (a*a + b*b) >> 30;
    int k = 2*h;
    while (t >= (UINT64_C(2) << 30)) { t >>= 1; ++k; }
    for (int j = 0; j < 4; ++j) {
        t = (t*t) >> 30;
        k *= 2;
        if (t >= (UINT64_C(2) << 30)) { t >>= 1; ++k; }
    }
    return k;
}

static int floor_height(int h) {
    return h >= 0 ? h/32 : -((31-h)/32);
}

/* U[j] = ceil(2^(24-j/32)). The integer inequalities
 * (U[j]-1)^32 < 2^(768-j) <= U[j]^32 are checked in test_packed.py. */
static const unsigned long reciprocal[32] = {
    16777216, 16417715, 16065918, 15721658,
    15384775, 15055111, 14732511, 14416824,
    14107901, 13805598, 13509773, 13220286,
    12937003, 12659789, 12388516, 12123056,
    11863284, 11609078, 11360319, 11116891,
    10878679, 10645572, 10417459, 10194234,
    9975793, 9762032, 9552852, 9348154,
    9147842, 8951823, 8760004, 8572295
};

/* Integer lower hull heights. Interpolation between nonzero coefficients
 * gives a lower bound on the exact log-concave majorant. */
static int build_hull(const cpx *a, int n, Vertex *v, int *top, int *scale, int fine) {
    int count = 0, low = 2000;
    *top = INT_MIN;
    for (int i = 0; i <= n; ++i) {
        double x = fabs(a[i].re), y = fabs(a[i].im);
        if (x == 0. && y == 0.) continue;
        int e, h;
        if (x != 0.) {
            frexp(x, &e);
            if (e < low) low = e;
        }
        if (y != 0.) {
            frexp(y, &e);
            if (e < low) low = e;
        }
        frexp(fmax(x, y), &h);
        --h;
        if (fine) h = fine_height(x, y, h);
        if (h > *top) *top = h;
        while (count >= 2) {
            Vertex u = v[count-2], w = v[count-1];
            if ((int64_t)(w.h-u.h)*(i-w.i) > (int64_t)(h-w.h)*(w.i-u.i)) break;
            --count;
        }
        v[count++] = (Vertex){i, h};
    }
    *scale = 53-low;
    return count;
}

static int height(Vertex l, Vertex r, int j) {
    int64_t d = (int64_t)(j-l.i)*(r.h-l.h);
    int len = r.i-l.i;
    if (d < 0) d -= len-1;
    return l.h + (int)(d/len);
}

int polyroots_hull_floors(int n, const cpx *a, int *exponents) {
    if (n < 1 || n >= INT_MAX || !a || !exponents ||
        (!a[0].re && !a[0].im) || (!a[n].re && !a[n].im)) return 0;
    Vertex *hull = malloc(((size_t)n+1)*sizeof(*hull));
    if (!hull) return 0;
    int top, scale, edge = 1;
    build_hull(a,n,hull,&top,&scale,0);
    for (int j = 0; j <= n; ++j) {
        if (j > hull[edge].i) ++edge;
        exponents[j] = height(hull[edge-1],hull[edge],j);
    }
    free(hull);
    return 1;
}

/* Convert a nonnegative rational or its square root to an upper bound.
 * The scaled, rounded-up integer has at most 51 bits and mpz_get_d is
 * then exact. Normal binary power-of-two scaling needs no rounding. */
static double upper(const mpz_t a, const mpz_t b, int root, int subnormal) {
    if (mpz_sgn(a) == 0) return 0.;
    int d = (int)mpz_sizeinbase(a, 2) - (int)mpz_sizeinbase(b, 2);
    int shift = 48 - (root ? d/2 : d);
    /* Clamp BEFORE integer ceiling. This makes every nonzero result
     * exactly representable down to the smallest subnormal. Leave the
     * original normal-only policy unchanged for the binary64 checker. */
    if (subnormal && shift > 1074) shift = 1074;
    int k = root ? 2*shift : shift;
    mpz_t q, v;
    mpz_inits(q, v, NULL);
    if (k >= 0) {
        mpz_mul_2exp(v, a, (mp_bitcnt_t)k);
        mpz_cdiv_q(q, v, b);
    } else {
        mpz_mul_2exp(v, b, (mp_bitcnt_t)(-k));
        mpz_cdiv_q(q, a, v);
    }
    if (root) {
        mpz_sqrtrem(q, v, q);
        if (mpz_sgn(v)) mpz_add_ui(q, q, 1);
    }
    double x = ldexp(mpz_get_d(q), -shift);
    mpz_clears(q, v, NULL);
    if (!isfinite(x)) return INFINITY;
    if (subnormal && x > 0.) return x;
    return x <= DBL_MIN ? DBL_MIN : x;
}

/* On either side of radius one, the mean of the identity and a one-place
 * shift towards smaller weights is a contraction for every top-k sum.
 * Keep the maximum e_i/(x_i + min(x_{i-1}, x_{i+1})), with zero padding.
 * Here x_i is a lower bound on |a_i| and e_i an upper on the error, in
 * the SAME integer units. The final factor two pays for the averaging.
 * Delay each comparison by one step. The exact leading error is zero. */
typedef struct {
    mpz_t left, center, error, num, den, sum, lhs, rhs;
} Adjacent;

static void adjacent_start(Adjacent *w) {
    mpz_inits(w->left, w->center, w->error, w->num, w->den, w->sum, w->lhs, w->rhs, NULL);
    mpz_set_ui(w->den, 1);
}

static void adjacent_push(Adjacent *w, const mpz_t re, const mpz_t im, const mpz_t error) {
    if (!mpz_sgn(w->den)) return;  /* A positive error had no support. */
    mpz_abs(w->rhs, mpz_cmpabs(re, im) >= 0 ? re : im);
    if (mpz_sgn(w->error)) {
        mpz_add(w->sum, w->center, mpz_cmp(w->left, w->rhs) < 0 ? w->left : w->rhs);
        mpz_mul(w->lhs, w->error, w->den);
        mpz_mul(w->left, w->num, w->sum);
        if (mpz_cmp(w->lhs, w->left) > 0) {
            mpz_set(w->num, w->error);
            mpz_set(w->den, w->sum);
        }
    }
    mpz_swap(w->left, w->center);
    mpz_swap(w->center, w->rhs);
    mpz_set(w->error, error);
}

static double adjacent_finish(Adjacent *w) {
    mpz_mul_2exp(w->num, w->num, 1);
    double bound = mpz_sgn(w->den) ? upper(w->num, w->den, 0, 1) : INFINITY;
    mpz_clears(w->left, w->center, w->error, w->num, w->den, w->sum, w->lhs, w->rhs, NULL);
    return bound;
}

static int compare(Node *f, const cpx *a, int n, const Layout *s, Vertex *hull,
                   double *nb, double *eb, int fine, int subnormal, double *adjacent) {
    int top, scale;
    if (build_hull(a, n, hull, &top, &scale, fine) < 2) return -4;
    if (fine) top = floor_height(top);
    mpz_t ar, ai, cr, ci, lr, li, dr, di, bias, half, allowance, num, den, worst, view;
    mpz_inits(ar, ai, cr, ci, lr, li, dr, di, bias, half, allowance, num, den, worst, NULL);
    scaled(lr, a[n].re, scale+f->e);
    scaled(li, a[n].im, scale+f->e);
    add_abs(allowance, lr);
    add_abs(allowance, li);
    mpz_mul(allowance, allowance, f->err);
    digit_bias(bias, n, s->width);
    mpz_setbit(half, s->width-1);
    mpz_add(f->re, f->re, bias);
    mpz_add(f->im, f->im, bias);
    mp_srcptr x = mpz_limbs_read(f->re), y = mpz_limbs_read(f->im);
    int edge = 1;
    Adjacent w;
    if (adjacent) adjacent_start(&w);
    for (int j = 0; j <= n; ++j) {
        mp_size_t k = (mp_size_t)j*s->words;
        mpz_sub(cr, mpz_roinit_n(view, x+k, s->words), half);
        mpz_sub(ci, mpz_roinit_n(view, y+k, s->words), half);
        /* D = (2^(scale+e) * leading) * packed_j - 2^(scale+p) * a_j. */
        scaled(ar, a[j].re, scale+s->p);
        scaled(ai, a[j].im, scale+s->p);
        mpz_addmul(den, ar, ar);
        mpz_addmul(den, ai, ai);
        mpz_mul(dr, lr, cr);
        mpz_submul(dr, li, ci);
        mpz_sub(dr, dr, ar);
        mpz_mul(di, li, cr);
        mpz_addmul(di, lr, ci);
        mpz_sub(di, di, ai);
        if (fine) {
            mpz_mul(dr, dr, dr);
            mpz_addmul(dr, di, di);
            mpz_sqrtrem(dr, cr, dr);
            if (mpz_sgn(cr)) mpz_add_ui(dr, dr, 1);
        } else {
            mpz_abs(dr, dr);
            add_abs(dr, di);
        }
        mpz_add(dr, dr, allowance);
        if (adjacent) adjacent_push(&w, ar, ai, dr);
        mpz_addmul(num, dr, dr);
        if (j > hull[edge].i) ++edge;
        int h = height(hull[edge-1], hull[edge], j);
        if (fine) {
            int whole = floor_height(h);
            mpz_mul_ui(dr, dr, reciprocal[h - 32*whole]);
            h = whole;
        }
        mpz_mul_2exp(dr, dr, (mp_bitcnt_t)(top-h));
        if (mpz_cmp(dr, worst) > 0) mpz_set(worst, dr);
    }
    *nb = upper(num, den, 1, subnormal);
    if (adjacent) *adjacent = adjacent_finish(&w);
    mpz_set_ui(den, 0);
    mpz_setbit(den, (mp_bitcnt_t)(scale+s->p+top+(fine ? 24 : 0)));
    *eb = upper(worst, den, 0, subnormal);
    mpz_clears(ar, ai, cr, ci, lr, li, dr, di, bias, half, allowance, num, den, worst, NULL);
    return 0;
}

static int product_core(int n, const cpx *a, const cpx *roots, const cpx *lo,
                        int bits, int mode, double *normwise, double *envelope, double *adjacent) {
    if (adjacent) *adjacent = INFINITY;
    if (n < 0 || !a || (!roots && n) || !normwise || !envelope || normwise == envelope ||
        bits < 64 || bits > POLYROOTS_PACKED_MAX_BITS || bits % 32) return -4;
    *normwise = *envelope = INFINITY;
    volatile double tiny = 0x1p-1022;
    volatile double sub = tiny*0.5;
    if (fegetround() != FE_TONEAREST || sub*2 != tiny) return 1;
    int guard = (bits <= 128 || bits > SHARED_LIMIT) ? 64 : (bits < 224 ? 128 : 256);
    Layout s = {bits, 2*(mp_bitcnt_t)bits+guard, 0, 0};
    if (GMP_NAIL_BITS || (GMP_NUMB_BITS != 64 && GMP_NUMB_BITS != 32) ||
        ((uint64_t)n+1)*s.width > ULONG_MAX || n >= INT_MAX ||
        ((uint64_t)n+1)*sizeof(cpx) > SIZE_MAX) return 1;
    s.words = (mp_size_t)(s.width/GMP_NUMB_BITS);
    s.rescale = bits > SHARED_LIMIT;
    if (((uint64_t)n+2)*s.words >= INT_MAX ||
        ((uint64_t)n+2)*s.words > SIZE_MAX/sizeof(mp_limb_t)) return 1;
    int offset = 0, count = 0;
    for (int k = 0; k <= n; ++k) {
        if (!isfinite(a[k].re) || !isfinite(a[k].im)) return -4;
        if (k == offset && a[k].re == 0. && a[k].im == 0.) ++offset;
    }
    if (a[n].re == 0. && a[n].im == 0.) return -4;
    if (lo && offset) return 1;  /* remove exact origin factors first */
    for (int k = 0; k < n; ++k) {
        if (!isfinite(roots[k].re) || !isfinite(roots[k].im)) return -4;
        if (lo) {
            if (!isfinite(lo[k].re) || !isfinite(lo[k].im)) return -4;
            if (roots[k].re == -lo[k].re && roots[k].im == -lo[k].im) return 1;
            ++count;
        } else count += roots[k].re != 0. || roots[k].im != 0.;
    }
    if (count != n-offset) return 1;
    if (!count) {
        *normwise = *envelope = 0.;
        if (adjacent) *adjacent = 0.;
        return 0;
    }
    cpx *z = offset ? malloc((size_t)count*sizeof(*z)) : NULL;
    Vertex *h = malloc(((size_t)count+1)*sizeof(*h));
    if ((offset && !z) || !h) {
        free(z);
        free(h);
        return -1;
    }
    if (offset) {
        for (int i = 0, j = 0; i < n; ++i)
            if (roots[i].re != 0. || roots[i].im != 0.) z[j++] = roots[i];
    }
    Node f;
    node_init(&f);
    int rc = full_product(&f, z ? z : roots, lo, count, &s, mode == POLYROOTS_TAPERED);
    if (!rc) rc = compare(&f, a+offset, count, &s, h, normwise, envelope, mode == POLYROOTS_SHARP, 0, adjacent);
    node_clear(&f);
    free(h);
    free(z);
    return rc;
}

int polyroots_product_core(int n, const cpx *a, const cpx *roots, int bits,
                      int mode, double *normwise, double *envelope) {
    return product_core(n, a, roots, NULL, bits, mode, normwise, envelope, NULL);
}

int polyroots_product_adjacent(int n, const cpx *a, const cpx *roots, int bits,
                          int mode, double *normwise, double *envelope, double *adjacent) {
    if (adjacent == normwise || adjacent == envelope) return -4;
    return product_core(n, a, roots, NULL, bits, mode, normwise, envelope, adjacent);
}

int polyroots_bound_split(int n, const cpx *a, const cpx *hi, const cpx *lo, int bits,
                     double *normwise, double *envelope) {
    if (!lo) return -4;
    return product_core(n, a, hi, lo, bits, POLYROOTS_TAPERED, normwise, envelope, NULL);
}

int polyroots_bound_product(int n, const cpx *a, const cpx *roots, int bits,
                       double *normwise, double *envelope) {
    return polyroots_product_core(n, a, roots, bits, POLYROOTS_UNIFORM, normwise, envelope);
}

#include "packed_points.h"
