#ifndef POLYROOTS_CELL_WIDE_H
#define POLYROOTS_CELL_WIDE_H

/* Optional higher precision rebasing before reconstructing a full
 * chain of Taylor translations. Only necessary when the 64-bit
 * expansion loses too much variation. */
#if defined(__SIZEOF_INT128__) && !defined(POLYROOTS_NO_WIDE_CELLS)
typedef __int128 CellInt;
typedef struct { CellInt re, im; } CellLong;

typedef struct WideModel {
    CellInt band;
    int shift, degree;
    CellLong v[];
} WideModel;

static CellInt wide_word(const mpz_t x, int shift, CellWork *s) {
    mpz_tdiv_q_2exp(s->tmp,x,shift);
    CellInt n = 0;
    for (int j = (int)mpz_size(s->tmp)-1; j >= 0; --j)
        n = (n<<GMP_NUMB_BITS)+mpz_getlimbn(s->tmp,j);
    return mpz_sgn(x)<0 ? -n : n;
}

static void screen_wide_source(const Gaussian *v, int height, CellWork *s) {
    WideModel *m = malloc(sizeof(*m)+(size_t)(s->d+1)*sizeof(CellLong));
    if (!m) return;
    m->shift = height>112 ? height-112 : 0;
    m->degree = 0;
    m->band = wide_word(s->count ? s->xi : s->grid_hi,m->shift,s);
    for (int j = 0; j <= s->d; ++j) {
        int q = m->shift+2*j;
        m->v[j] = (CellLong){wide_word(v[j].x,q,s),wide_word(v[j].y,q,s)};
        if (m->v[j].re || m->v[j].im) m->degree = j;
    }
    s->wide = m;
}

/* The center has up to 48 bits. Splitting each operand at bit
 * 48 gives the exact floor without ever forming a 166-bit product. */
static inline CellLong wide_update(CellLong u, CellLong w,
                                   int64_t x, int64_t y, int level) {
    const int64_t mask = (INT64_C(1)<<48)-1;
    CellInt a = u.re>>48, b = u.im>>48;
    CellInt c = u.re&mask, e = u.im&mask;
    int64_t unit = INT64_C(1)<<(48-level);
    return (CellLong){(a*x-b*y)*unit+((c*x-e*y+2*w.re)>>level),
                      (a*y+b*x)*unit+((c*y+e*x+2*w.im)>>level)};
}

static CellInt wide_abs(CellInt x) { return x<0 ? -x : x; }

static int screen_wide(CellLevel *here, int level, CellWork *s) {
    if (!s->wide || level>48) return 0;
    int64_t x = screen_word(here->center.x,0,s);
    int64_t y = screen_word(here->center.y,0,s);
    CellInt t = (CellInt)1<<level, d = s->d;
    CellInt r1 = (d+4)*t-2*d, r2 = (d+12)*t-4*d;
    CellInt n2 = ((CellInt)x*x+(CellInt)y*y)*d*d;
    if (r1<0 || r2<0 || n2>r1*r1 || n2>r2*r2) return 0;
    if (!screen_charge(s,s->d)) return 0;
    /* A radius of 2 always works. Use the largest 2^r with
     * 2^r w d <= 8 if larger, so |c|+2^r w <= 1+12/d. */
    int r = 1;
    while ((d<<(r+1))<=4*t) ++r;
    int keep = 130/r, top = 0;
    const WideModel *a = s->wide;
    CellLong v[131];
    v[0] = a->v[a->degree];
    for (int j = a->degree-1; j >= 0; --j) {
        if (top<keep) v[++top] = (CellLong){0,0};
        for (int k = top; k>0; --k)
            v[k] = wide_update(v[k],v[k-1],x,y,level);
        v[0] = wide_update(v[0],(CellLong){0,0},x,y,level);
        v[0].re += a->v[j].re;
        v[0].im += a->v[j].im;
    }
    CellInt size = 0;
    for (int j = 0; j <= top; ++j) size += wide_abs(v[j].re)+wide_abs(v[j].im);
    if (a->band>size) size = a->band;
    int cut = 0;
    while (size >= ((CellInt)1<<49)) { ++cut; size >>= 1; }
    WordModel *b = here->model;
    b->shift = a->shift+cut;
    b->error = 2*(top+1)+1+(int64_t)((128*(d+1)*(keep+2)+1)>>cut);
    for (int j = 0; j <= top; ++j)
        b->v[j] = (CellWord){(int64_t)(v[j].re>>cut),(int64_t)(v[j].im>>cut)};
    while (top && !b->v[top].re && !b->v[top].im) --top;
    b->degree = top;
    return 1;
}

/* A fast initial point in normalized half-disk coordinates. These
 * steps affect proposals only. No acceptance relies on their accuracy.
 * Each iteration begins with |y| <= 1, so integer residuals and slopes
 * are bounded by the model mass and d times that mass, plus floors. */
static inline CellWord guess_product(CellWord a, CellWord b) {
    return (CellWord){((CellInt)a.re*b.re-(CellInt)a.im*b.im)>>40,
                      ((CellInt)a.re*b.im+(CellInt)a.im*b.re)>>40};
}

static void guess_component(mpz_t out, int64_t x, int bits) {
    uint64_t v = llabs(x);
    mpz_import(out,1,-1,sizeof(v),0,0,&v);
    if (x<0) mpz_neg(out,out);
    mpz_mul_2exp(out,out,bits-40);
}

/* Four ten-bit digits avoid a runtime dependency on a platform
 * specific signed 128-bit division helper. */
static int64_t guess_fraction(int64_t x, int64_t den) {
    int64_t a = llabs(x), q = 0;
    for (int j = 0; j < 4; ++j) {
        a *= 1024;
        q = 1024*q+a/den;
        a %= den;
    }
    return x<0 ? -q : q;
}

static void screen_guess(const WordModel *m, Gaussian *z, int bits, DiskWork *w) {
    if (bits<40) return;
    CellWord y = {0,0};
    const int64_t unit = INT64_C(1)<<40;
    for (int j = 0; j < 6; ++j) {
        CellWord f = m->v[m->degree], g = {0,0};
        for (int k = m->degree-1; k >= 0; --k) {
            g = guess_product(g,y);
            g.re += f.re; g.im += f.im;
            f = guess_product(f,y);
            f.re += m->v[k].re; f.im += m->v[k].im;
        }
        CellInt a = (CellInt)f.re*g.re+(CellInt)f.im*g.im;
        CellInt b = (CellInt)f.im*g.re-(CellInt)f.re*g.im;
        CellInt den = (CellInt)g.re*g.re+(CellInt)g.im*g.im;
        if (!den || wide_abs(a)>2*den || wide_abs(b)>2*den) break;
        while (den >= ((CellInt)1<<58)) { den >>= 8; a >>= 8; b >>= 8; }
        while (den >= ((CellInt)1<<51)) { den >>= 1; a >>= 1; b >>= 1; }
        int64_t u = guess_fraction((int64_t)a,(int64_t)den);
        int64_t v = guess_fraction((int64_t)b,(int64_t)den);
        CellWord h = {y.re-u,y.im-v};
        if ((CellInt)h.re*h.re+(CellInt)h.im*h.im>(CellInt)unit*unit) break;
        y = h;
        if (llabs(u)+llabs(v)<=16) break;
    }
    guess_component(w->x,y.re,bits);
    guess_component(w->y,y.im,bits);
    mpz_add(z->x,z->x,w->x);
    mpz_add(z->y,z->y,w->y);
}

#else
static void screen_guess(const WordModel *m, Gaussian *z, int bits, DiskWork *w) {
    (void)m; (void)z; (void)bits; (void)w;
}
static void screen_wide_source(const Gaussian *v, int height, CellWork *s) {
    (void)v; (void)height; (void)s;
}
static int screen_wide(CellLevel *here, int level, CellWork *s) {
    (void)here; (void)level; (void)s;
    return 0;
}
#endif
#endif
