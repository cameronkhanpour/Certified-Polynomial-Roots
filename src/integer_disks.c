/* Exact-integer disk proposals for the full-chart branch of the solver.
 * Implements the same recurrence as benchmarks/dyadic_disks.py. Only the
 * Horner error inequality and subsequent disjointness can accept a list.
 * No floating-point arithmetic, change of precision or isolation library.
 */
#include "product_internal.h"
#include <gmp.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>

typedef struct { mpz_t x, y; } Gaussian;

typedef struct {
    Gaussian value, slope, sum, diff, step;
    mpz_t x, y, den, unit, square;
    int bits;
} DiskWork;

static void init_pair(Gaussian *v) {
    mpz_inits(v->x,v->y,NULL);
}

static void clear_pair(Gaussian *v) {
    mpz_clears(v->x,v->y,NULL);
}

static void set_pair(Gaussian *v, const Gaussian *a) {
    mpz_set(v->x,a->x);
    mpz_set(v->y,a->y);
}

static void reset_pair(Gaussian *v) {
    mpz_set_ui(v->x,0);
    mpz_set_ui(v->y,0);
}

/* Each component uses stride-1 little-endian magnitude bytes followed
 * by one sign byte. Decoding is independent of the GMP limb width. */
static void unpack(mpz_t v, const unsigned char *src, int stride) {
    mpz_import(v,stride-1,-1,1,0,0,src);
    if (src[stride-1]) mpz_neg(v,v);
}

static void pack(unsigned char *dst, const mpz_t v, int stride) {
    memset(dst,0,stride);
    mpz_export(dst,NULL,-1,1,0,0,v);
    dst[stride-1] = mpz_sgn(v) < 0;
}

static void norm2(mpz_t out, const Gaussian *z) {
    mpz_mul(out,z->x,z->x);
    mpz_addmul(out,z->y,z->y);
}

static void peak(mpz_t out, const Gaussian *z) {
    mpz_abs(out,mpz_cmpabs(z->x,z->y) > 0 ? z->x : z->y);
}

static void subtract(Gaussian *r, const Gaussian *a, const Gaussian *b) {
    mpz_sub(r->x,a->x,b->x);
    mpz_sub(r->y,a->y,b->y);
}

/* Floor a*b/2^bits componentwise. Operation permits aliased operands. */
static void times(Gaussian *r, const Gaussian *a, const Gaussian *b, DiskWork *w) {
    mpz_mul(w->x,a->x,b->x);
    mpz_submul(w->x,a->y,b->y);
    mpz_mul(w->y,a->x,b->y);
    mpz_addmul(w->y,a->y,b->x);
    mpz_fdiv_q_2exp(r->x,w->x,w->bits);
    mpz_fdiv_q_2exp(r->y,w->y,w->bits);
}

/* Floor 2^bits*a/b. A zero denominator always declines the attempt. */
static int quotient(Gaussian *r, const Gaussian *a, const Gaussian *b, DiskWork *w) {
    norm2(w->den,b);
    if (!mpz_sgn(w->den)) return 0;
    mpz_mul(w->x,a->x,b->x);
    mpz_addmul(w->x,a->y,b->y);
    mpz_mul(w->y,a->y,b->x);
    mpz_submul(w->y,a->x,b->y);
    mpz_mul_2exp(w->x,w->x,w->bits);
    mpz_mul_2exp(w->y,w->y,w->bits);
    mpz_fdiv_q(r->x,w->x,w->den);
    mpz_fdiv_q(r->y,w->y,w->den);
    return 1;
}

/* Exact certificate in integer units on the unit disk. Each product
 * floor loses < 2 units. After n contractions the losses are at most
 * 2n in value and 2n^2 in derivative. */
static void value_and_slope(const Gaussian *c, int n, int inverse, const Gaussian *z,
                            DiskWork *w) {
    Gaussian *v = &w->value, *d = &w->slope;
    set_pair(v,c+(inverse ? 0 : n));
    reset_pair(d);
    for (int j = 1; j <= n; ++j) {
        const Gaussian *t = c+(inverse ? j : n-j);
        times(d,d,z,w);
        mpz_add(d->x,d->x,v->x);
        mpz_add(d->y,d->y,v->y);
        times(v,v,z,w);
        mpz_add(v->x,v->x,t->x);
        mpz_add(v->y,v->y,t->y);
    }
}

#include "newton_ifma.h"

static int horner(const Gaussian *c, int n, int inverse, const Gaussian *z,
                  int target, DiskWork *w, const Gaussian *jet) {
    Gaussian *v = &w->value, *d = &w->slope;
    norm2(w->den,z);
    if (!mpz_sgn(w->den) || mpz_cmp(w->den,w->square)>0) return -1;
    if (jet) {
        set_pair(v,jet);
        set_pair(d,jet+1);
    } else value_and_slope(c,n,inverse,z,w);
    mpz_abs(w->x,v->x);
    mpz_abs(w->y,v->y);
    mpz_add(w->x,w->x,w->y);
    mpz_add_ui(w->x,w->x,2*n);
    mpz_mul_ui(w->x,w->x,n);
    mpz_mul_2exp(w->x,w->x,target+w->bits);
    peak(w->y,d);
    mpz_sub_ui(w->y,w->y,2UL*n*n);
    peak(w->den,z);
    mpz_mul(w->y,w->y,w->den);
    return mpz_cmp(w->x,w->y) < 0;
}

static void toward_zero(mpz_t x) {
    if (mpz_sgn(x)>0) mpz_sub_ui(x,x,1);
    else if (mpz_sgn(x)<0) mpz_add_ui(x,x,1);
}

static int step(int i, const Gaussian *points, const unsigned char *flags, int interactions,
                Gaussian *out, unsigned char *rev, DiskWork *w) {
    Gaussian *s = &w->sum, *d = &w->diff, *r = &w->step;
    const Gaussian *z = points+i;
    reset_pair(s);
    for (int j = 0; j < interactions; ++j) {
        if (j == i) continue;
        if (flags[j] == flags[i]) {
            subtract(d,z,points+j);
            norm2(w->den,d);
            if (!mpz_sgn(w->den)) return 0;
            mpz_mul_2exp(w->x,d->x,2*w->bits);
            mpz_mul_2exp(w->y,d->y,2*w->bits);
            mpz_fdiv_q(w->x,w->x,w->den);
            mpz_fdiv_q(w->y,w->y,w->den);
            mpz_add(s->x,s->x,w->x);
            mpz_sub(s->y,s->y,w->y);
        } else {
            /* The neighbor represents 1/w in this orientation. */
            times(d,z,points+j,w);
            mpz_sub(d->x,d->x,w->unit);
            if (!quotient(r,points+j,d,w)) return 0;
            mpz_add(s->x,s->x,r->x);
            mpz_add(s->y,s->y,r->y);
        }
    }
    times(d,&w->value,s,w);
    subtract(d,&w->slope,d);
    if (!quotient(r,&w->value,d,w)) return 0;
    subtract(out,z,r);
    norm2(w->den,out);
    if (mpz_cmp(w->den,w->square)>0) {
        *rev ^= 1;
        mpz_set(r->x,w->unit);
        mpz_set_ui(r->y,0);
        if (!quotient(out,r,out,w)) return 0;
        norm2(w->den,out);
        if (mpz_cmp(w->den,w->square)>0) {
            toward_zero(out->x);
            toward_zero(out->y);
        }
    }
    return 1;
}

/* Certify a NEW point without repeating Horner there. For |z|<=1 and
 * |t-z|<=1/n, Taylor's remainder after the linear term is bounded by
 * curvature*|t-z|^2 with curvature = 2 n^2 sum ||c_k||_1. Compare on
 * |t-center|=2^-target peak(center) with slope*(t-center). All sizes
 * here are integers. Coordinates and distances use the 2^-bits grid.
 * The value and slope from horner approximate the integer polynomial
 * without any additional scale factor. */
static int after_update(const Gaussian *z, const Gaussian *center, int n,
                        int target, const mpz_t curvature, DiskWork *w, int accuracy) {
    Gaussian *h = &w->step, *delta = &w->diff, *residual = &w->sum;
    norm2(w->den,center);
    if (mpz_cmp(w->den,w->square)>0) return 0;
    if (accuracy) mpz_set(h->y,w->unit); /* absolute disk in a chart */
    else peak(h->y,center);
    if (!mpz_sgn(h->y)) return 0;
    mpz_cdiv_q_2exp(h->x,h->y,target);
    subtract(delta,center,z);
    mpz_abs(w->x,delta->x);
    mpz_abs(w->y,delta->y);
    mpz_add(h->x,h->x,w->x);
    mpz_add(h->x,h->x,w->y);
    mpz_mul_ui(w->x,h->x,n);
    if (mpz_cmp(w->x,w->unit)>0) return 0;

    /* Bound |v + d*(center-z)|. Each product component is floored
     * once. Add the Horner error in value and the slope uncertainty
     * applied over the entire disk, then the Taylor remainder. */
    times(residual,&w->slope,delta,w);
    mpz_add(w->x,residual->x,w->value.x);
    mpz_add(w->y,residual->y,w->value.y);
    mpz_abs(w->x,w->x);
    mpz_abs(w->y,w->y);
    mpz_add(w->x,w->x,w->y);
    mpz_add_ui(w->x,w->x,2*n+2);
    if (accuracy) {
        /* Uniform model error on the entire test disk, in grid units. */
        mpz_set_ui(w->y,1);
        mpz_mul_2exp(w->y,w->y,w->bits-accuracy);
        mpz_add(w->x,w->x,w->y);
    }
    mpz_mul_ui(w->y,h->x,2UL*n);
    mpz_mul_ui(w->y,w->y,n);
    mpz_cdiv_q_2exp(w->y,w->y,w->bits);
    mpz_add(w->x,w->x,w->y);
    mpz_mul(w->y,h->x,h->x);
    mpz_mul(w->y,w->y,curvature);
    mpz_cdiv_q_2exp(w->y,w->y,2*w->bits);
    mpz_add(w->x,w->x,w->y);
    mpz_mul_2exp(w->x,w->x,w->bits+target);
    peak(w->y,&w->slope);
    mpz_mul(w->y,w->y,h->y);
    return mpz_cmp(w->x,w->y)<0;
}

static int iterate(int n, int bits, int target, int stride, int limit,
                   const unsigned char *coeff, unsigned char *points,
                   unsigned char *orientation, int *sweeps, int count, int ea) {
    if (n < 1 || n > 8192 || bits < 1 || bits > 8192 ||
        stride < 2 || stride > 2048 || 8*(stride-1) <= bits ||
        target < 3 || target > bits || limit < 1 || limit > 128 ||
        count < 1 || count > n || (ea && count != n) ||
        !coeff || !points || !orientation || !sweeps) return -4;
    Gaussian *all = malloc((size_t)(3*n+1)*sizeof(*all));
    unsigned char *flags = calloc((size_t)3*n,1);
    if (!all || !flags) { free(all); free(flags); return -1; }
    Gaussian *c = all, *z = all+n+1, *next = z+n;
    unsigned char *inv = flags, *rev = inv+n, *ready = rev+n;
    DiskWork w;
    w.bits = bits;
    mpz_t curvature;
    mpz_inits(w.x,w.y,w.den,w.unit,w.square,curvature,NULL);
    mpz_setbit(w.unit,bits);
    mpz_setbit(w.square,2*bits);
    init_pair(&w.value);
    init_pair(&w.slope);
    init_pair(&w.sum);
    init_pair(&w.diff);
    init_pair(&w.step);
    for (int i = 0; i <= 3*n; ++i) init_pair(all+i);
    for (int k = 0; k <= n; ++k) {
        unpack(c[k].x,coeff+2*k*stride,stride);
        unpack(c[k].y,coeff+(2*k+1)*stride,stride);
        if (!ea) {
            mpz_abs(w.x,c[k].x);
            mpz_abs(w.y,c[k].y);
            mpz_add(curvature,curvature,w.x);
            mpz_add(curvature,curvature,w.y);
        }
        if (k >= count) continue;
        unpack(z[k].x,points+2*k*stride,stride);
        unpack(z[k].y,points+(2*k+1)*stride,stride);
        inv[k] = orientation[k] != 0;
    }
    mpz_mul_ui(curvature,curvature,2UL*n*n);
#ifdef POLYROOTS_NEWTON_IFMA
    NExact *packed = newton_coeffs(c,n,&w);
    unsigned char *done = packed ? malloc((size_t)count) : NULL;
    Gaussian *jets = done ? malloc((size_t)count*2*sizeof(*jets)) : NULL;
    if (jets) for (int k=0; k<2*count; ++k) init_pair(jets+k);
#endif
    int rc = 1;
    *sweeps = 0;
    for (int k = 1; k <= limit; ++k) {
        int complete = 1, changed = 0;
        *sweeps = k;
#ifdef POLYROOTS_NEWTON_IFMA
        if (jets) newton_batch(packed,n,z,count,inv,ready,jets,done,&w);
#endif
        for (int i = 0; i < count; ++i) {
            rev[i] = inv[i];
            if (!ready[i]) {
                const Gaussian *jet = NULL;
#ifdef POLYROOTS_NEWTON_IFMA
                if (jets && done[i]) jet = jets+2*i;
#endif
                int valid = horner(c,n,inv[i],z+i,target,&w,jet);
                if (valid < 0) goto cleanup;
                ready[i] = valid;
            }
            if (ready[i]) {
                set_pair(next+i,z+i);
            } else {
                if (!step(i,z,inv,ea ? n : 0,next+i,rev+i,&w)) goto cleanup;
                if (!ea && inv[i]==rev[i] &&
                    after_update(z+i,next+i,n,target,curvature,&w,0)) {
                    ready[i] = 1;
                    continue;
                }
                complete = 0;
                changed |= (inv[i]!=rev[i] || mpz_cmp(z[i].x,next[i].x) ||
                            mpz_cmp(z[i].y,next[i].y));
            }
        }
        if (complete) {
            /* All accepted points have |z|<=1, so each component fits the
             * caller's fixed stride. Disjointness is checked in Python. */
            for (int i = 0; i < count; ++i) {
                pack(points+2*i*stride,next[i].x,stride);
                pack(points+(2*i+1)*stride,next[i].y,stride);
                orientation[i] = rev[i];
            }
            rc = 0;
            break;
        }
        if (!changed) break;
        Gaussian *swap = z; z = next; next = swap;
        unsigned char *tmp = inv; inv = rev; rev = tmp;
    }
cleanup:
#ifdef POLYROOTS_NEWTON_IFMA
    if (jets) for (int k=0; k<2*count; ++k) clear_pair(jets+k);
    free(jets);
    free(done);
    free(packed);
#endif
    for (int i = 0; i <= 3*n; ++i) clear_pair(all+i);
    clear_pair(&w.value);
    clear_pair(&w.slope);
    clear_pair(&w.sum);
    clear_pair(&w.diff);
    clear_pair(&w.step);
    mpz_clears(w.x,w.y,w.den,w.unit,w.square,curvature,NULL);
    free(all);
    free(flags);
    return rc;
}

/* Let the driver pick a direct-vs-angular crossover without assuming
 * instruction-set support from a Python or operating-system feature list. */
int polyroots_integer_has_ifma(void) {
#ifdef POLYROOTS_NEWTON_IFMA
    return 1;
#else
    return 0;
#endif
}

int polyroots_integer_disks(int n, int bits, int target, int stride, int limit,
                       const unsigned char *coeff, unsigned char *points,
                       unsigned char *orientation, int *sweeps) {
    return iterate(n,bits,target,stride,limit,coeff,points,orientation,sweeps,n,1);
}

int polyroots_integer_newton(int n, int bits, int target, int stride, int limit,
                        const unsigned char *coeff, unsigned char *points,
                        unsigned char *orientation, int *sweeps, int count) {
    /* No interactions required when starting from good proposals.
     * Failure to converge or duplicate centers is harmless. */
    return iterate(n,bits,target,stride,limit,coeff,points,orientation,sweeps,count,0);
}

#include "integer_modes.h"
#include "integer_rings.h"
#include "integer_audit.h"
#include "integer_cells.h"
