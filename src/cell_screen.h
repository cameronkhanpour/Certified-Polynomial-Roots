#ifndef POLYROOTS_CELL_SCREEN_H
#define POLYROOTS_CELL_SCREEN_H

/* One-sided 64-bit test before paying for a complete translated
 * polynomial. In W=2X the child half disk substitutes
 * W=(sx+i*sy)/4+Y/2. Its component norm as a polynomial in Y is 1.
 * A square is covered by |Y|<3/4. */
typedef struct { int64_t re, im; } CellWord;
enum { SCREEN_CONTINUE, SCREEN_DROP, SCREEN_LINEAR };

static inline int64_t screen_norm(CellWord x) {
    return llabs(x.re)+llabs(x.im);
}

static inline int64_t screen_peak(CellWord x) {
    int64_t a = llabs(x.re), b = llabs(x.im);
    return a>b ? a : b;
}

/* Truncate to a common unit. The caller bounds the result by 2^48.
 * Read the magnitude independently of sizeof(long) on Win64. */
static inline int64_t screen_word(const mpz_t x, int shift, CellWork *s) {
    mpz_tdiv_q_2exp(s->tmp,x,shift);
    int64_t m = (int64_t)mpz_getlimbn(s->tmp,0);
#if GMP_NUMB_BITS < 49
    m += (int64_t)mpz_getlimbn(s->tmp,1) << GMP_NUMB_BITS;
#endif
    return mpz_sgn(x)<0 ? -m : m;
}

typedef struct WordModel {
    int shift, degree;
    int64_t error, variation;
    CellWord v[];
} WordModel;

static WordModel *screen_buffer(int degree) {
    return malloc(sizeof(WordModel)+(size_t)(degree+1)*sizeof(CellWord));
}

/* The large-chart probe pays one credit per cell and d per global
 * expansion. A Newton attempt pays for every allowed Horner pass.
 * Local vectors have a fixed length cap independent of d. */
static inline int screen_charge(CellWork *s, uint64_t cost) {
    if (s->screen!=3) return 1;
    if (cost>s->credit) {
        s->credit=0;
        return 0;
    }
    s->credit-=cost;
    return 1;
}

#include "cell_wide.h"

/* Represent U(Y/2) in a common integer scale. The model predicts
 * values of the exact chart polynomial on |Y| <= 1. */
static void screen_model(CellLevel *here, int level, CellWork *s) {
    const Gaussian *u = here->v;
    int d = here->degree;
    WordModel *m = here->model;
    int height = (int)mpz_sizeinbase(s->count ? s->xi : s->grid_hi,2);
    for (int j = 0; j <= d; ++j) {
        int a = (int)mpz_sizeinbase(u[j].x,2)-j;
        int b = (int)mpz_sizeinbase(u[j].y,2)-j;
        if (a>height) height = a;
        if (b>height) height = b;
    }
    int width = s->d<=256 ? 40 : 38;
    int shift = height > width ? height-width : 0;
    m->shift = shift;
    mpz_set_ui(s->err,(unsigned long)(level+1)*(2*s->d+4));
    m->error = 2*(d+1)+1+screen_word(s->err,shift,s);
    m->degree = 0;
    for (int j = 0; j <= d; ++j) {
        m->v[j] = (CellWord){screen_word(u[j].x,shift+j,s),screen_word(u[j].y,shift+j,s)};
        if (m->v[j].re || m->v[j].im) m->degree = j;
    }
}

static int screen_resolved(const WordModel *m) {
    /* A well-resolved constant by itself tells us nothing about a
     * threatened critical value. Rebuild when variation disappears. */
    return m->variation > 8*m->error;
}

/* Set aside a short copy of P, stripping the initial radius of four.
 * Bound its total mass, not just its largest term. */
static void screen_source(const Gaussian *v, CellWork *s) {
    WordModel *m = s->source;
    mpz_set_ui(s->a,0);
    for (int j = 0; j <= s->d; ++j) {
        mpz_abs(s->b,v[j].x);
        mpz_abs(s->c,v[j].y);
        mpz_add(s->b,s->b,s->c);
        mpz_cdiv_q_2exp(s->b,s->b,2*j);
        mpz_add(s->a,s->a,s->b);
    }
    mpz_srcptr band = s->count ? s->xi : s->grid_hi;
    if (mpz_cmp(band,s->a)>0) mpz_set(s->a,band);
    int height = (int)mpz_sizeinbase(s->a,2);
    screen_wide_source(v,height,s);
    m->shift = height>44 ? height-44 : 0;
    m->degree = 0;
    for (int j = 0; j <= s->d; ++j) {
        int q = m->shift+2*j;
        m->v[j] = (CellWord){screen_word(v[j].x,q,s),screen_word(v[j].y,q,s)};
        if (m->v[j].re || m->v[j].im) m->degree = j;
    }
}

/* Start a half disk directly from the unshifted model where
 * |c|+w <= 1+4/d and |c|+2w <= 1+12/d. Keep just 65 terms.
 * On the unit disk all errors amplify by <64. The discarded tail
 * costs <2^(44+18-65) units by the bound on the disk of radius 2. */
static int screen_direct(CellLevel *here, int level, CellWork *s) {
    if (level>12) return 0;
    int64_t x = mpz_get_si(here->center.x), y = mpz_get_si(here->center.y);
    int64_t t = INT64_C(1)<<level, d = s->d;
    int64_t r1 = (d+4)*t-2*d, r2 = (d+12)*t-4*d;
    int64_t n2 = (x*x+y*y)*d*d;
    if (r1<0 || r2<0 || n2>r1*r1 || n2>r2*r2) return 0;
    if (!screen_charge(s,s->d)) return 0;
    const WordModel *a = s->source;
    WordModel *b = here->model;
    b->shift = a->shift;
    enum { KEEP = 64 };
    b->error = 128*(d+1)*(KEEP+2)+1;
    CellWord *v = b->v;
    int top = 0;
    v[0] = a->v[a->degree];
    for (int j = a->degree-1; j >= 0; --j) {
        if (top < KEEP) v[++top] = (CellWord){0,0};
        for (int k = top; k>0; --k) {
            int64_t u = v[k].re, z = v[k].im;
            v[k].re = (x*u-y*z+2*v[k-1].re)>>level;
            v[k].im = (x*z+y*u+2*v[k-1].im)>>level;
        }
        int64_t u = v[0].re, z = v[0].im;
        v[0].re = ((x*u-y*z)>>level)+a->v[j].re;
        v[0].im = ((x*z+y*u)>>level)+a->v[j].im;
    }
    while (top && !v[top].re && !v[top].im) --top;
    b->degree = top;
    return 1;
}

static void screen_move(const WordModel *a, WordModel *b, int sx, int sy) {
    int d = a->degree, shift = a->shift;
    b->shift = shift;
    b->error = a->error+(d+1)*(d+2);
    CellWord *v = b->v;
    int top = -1;
    for (int j = d; j >= 0; --j) {
        CellWord z = a->v[j];
        if (top < 0 && !z.re && !z.im) continue;
        if (top>=0) v[top+1] = (CellWord){v[top].re/2,v[top].im/2};
        for (int k = top; k >= 0; --k) {
            int64_t a = v[k].re, b = v[k].im;
            int64_t x = k ? 2*v[k-1].re : 0;
            int64_t y = k ? 2*v[k-1].im : 0;
            v[k] = (CellWord){(sx*a-sy*b+x)/4,(sy*a+sx*b+y)/4};
        }
        if (top < 0) v[0] = z;
        else { v[0].re += z.re; v[0].im += z.im; }
        ++top;
    }
    if (top<0) {
        b->variation = 0;
        b->degree = 0;
        v[0] = (CellWord){0,0};
        return;
    }
    while (top>0 && !v[top].re && !v[top].im) --top;
    b->degree = top;
}

static int screen_test(WordModel *b, int level, CellWork *s) {
    int top = b->degree, shift = b->shift;
    int64_t err = b->error;
    const CellWord *v = b->v;
    int64_t tail = 0, higher = 0, derivative = 0;
    for (int k = top; k>0; --k) {
        int64_t mag = screen_norm(v[k]);
        tail = (3*(mag+tail)+3)/4;
        if (k>1) {
            higher += mag;
            derivative = (3*(k*mag+derivative)+3)/4;
        }
    }
    b->variation = tail;
    if (s->count) {
        err += 1+screen_word(s->xi,shift,s);
        if (screen_peak(v[0]) > tail+err) return SCREEN_DROP;
        if (top && level>=3 && s->polish &&
                screen_peak(v[1]) > screen_norm(v[0])+higher+err)
            return SCREEN_LINEAR;
    } else {
        int64_t top_grid = screen_word(s->grid_hi,shift,s);
        int64_t hi = 1+top_grid, lo = top_grid/2;
        int64_t slack = 1+screen_word(s->step,shift+3,s);
        if (llabs(v[0].im)>tail+err+slack || v[0].re+lo>tail+err+slack ||
                -v[0].re>tail+err+hi+slack) return SCREEN_DROP;
        /* max_j j*(3/4)^(j-1) = 27/16. This includes the derivative
         * of every term dropped from an earlier Taylor vector. */
        if (top && screen_peak(v[1]) > derivative+2*err+slack) return SCREEN_DROP;
    }
    return SCREEN_CONTINUE;
}

static int screen_cell(const CellLevel *parent, CellLevel *here, int level, CellWork *s) {
    const WordModel *a = parent->model;
    WordModel *b = here->model;
    if (a->degree<0) {
        if (!screen_direct(here,level,s) &&
                !(s->screen==3 && level>12 && screen_wide(here,level,s))) {
            b->degree = -1;
            return SCREEN_CONTINUE;
        }
    } else screen_move(a,b,here->sx,here->sy);
    int test = screen_test(b,level,s);
    if (test==SCREEN_CONTINUE && !screen_resolved(b) &&
            screen_wide(here,level,s)) return screen_test(b,level,s);
    return test;
}
#endif
