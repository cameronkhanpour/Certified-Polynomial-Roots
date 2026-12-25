#ifndef POLYROOTS_INTEGER_CELLS_H
#define POLYROOTS_INTEGER_CELLS_H

/* Exact acceleration of short-vector subdivision. The reference
 * implementation and parameter selection live in dyadic_restart.py.
 * All bounds and decisions are integer comparisons. The polynomial
 * has already been dilated to radius 4 and placed on the final grid.
 * Private to integer_disks.c, like integer_modes.h.
 */
#define CELL_MAX 1024
#define CELL_DEFER 128
#define CELL_SCOUT_MAX 32768
#define CELL_LOCAL_MAX 130

typedef struct {
    Gaussian *v;
    Gaussian center;                 /* lattice coordinates, denominator 2^level */
    int degree, next, sx, sy, deferred, exact;
    struct WordModel *model;
} CellLevel;

typedef struct {
    int grid_bits;
    int rough_bits[2];
    Gaussian *rough[2];
    mpz_t chart_noise, curvature;
    struct WordModel *source;
    struct WideModel *wide;
    int *deferred;
    int d, p, stop, target, shift_bound, count, ring, polish, stride, screen;
    Gaussian *derivative, *g[2];
    DiskWork w;
    mpz_t err, tmp, norm, mass, radius, limit, xi, low;
    mpz_t a, b, c, e;
    mpz_t grid_lo, grid_hi, step, threshold;
    unsigned char *output;
    PolyRootsCellVisit visit;
    uint64_t *stats;
    uint64_t credit;
} CellWork;

enum { CELL_VISITS, CELL_DEEPEST, CELL_PELLET, CELL_GRAEFFE, CELL_NEAR, CELL_SAVED, CELL_HALF, CELL_LAZY, CELL_STATS };

#include "cell_screen.h"

static int cell_log(unsigned x) {
    int k = 0;
    for (; x; x >>= 1) ++k;
    return k;
}

static void cell_scale(mpz_t y, const mpz_t x, int s) {
    if (s >= 0) mpz_mul_2exp(y,x,s);
    else mpz_fdiv_q_2exp(y,x,-s);
}

static void cell_norm(mpz_t out, const Gaussian *z, mpz_t tmp) {
    mpz_abs(out,z->x);
    mpz_abs(tmp,z->y);
    mpz_add(out,out,tmp);
}

static void cell_mass(mpz_t out, const Gaussian *v, int d, CellWork *s) {
    mpz_set_ui(out,0);
    for (int j = 0; j <= d; ++j) {
        cell_norm(s->norm,v+j,s->tmp);
        mpz_add(out,out,s->norm);
    }
}

static void cell_half(mpz_t out, const Gaussian *v, int d, CellWork *s) {
    mpz_set_ui(out,d);
    for (int j = 1; j <= d; ++j) {
        cell_norm(s->norm,v+j,s->tmp);
        mpz_fdiv_q_2exp(s->norm,s->norm,j);
        mpz_add(out,out,s->norm);
    }
}

/* Exact Pascal translation of sum u_j 2^(a(d-j)) Y^j by x+i*y.
 * Substitute Y=2^(a-1)X afterwards and floor once. Here a is 3 for
 * the short cells and 8 for the multiscale cells. */
static void cell_translate_grid(Gaussian *v, const Gaussian *u, int d, int keep,
                                int x, int y, int shift, CellWork *s) {
    for (int j = 0; j <= d; ++j) {
        mpz_mul_2exp(v[j].x,u[j].x,shift*(d-j));
        mpz_mul_2exp(v[j].y,u[j].y,shift*(d-j));
    }
    for (int k = 0; k <= keep; ++k) {
        for (int j = d; j > k; --j) {
            const Gaussian *z = v+j;
            Gaussian *a = v+j-1;
            mpz_add(s->a,z->x,z->y);
            mpz_sub(s->b,z->x,z->y);
            if (x == y) {
                if (x > 0) {
                    mpz_add(a->x,a->x,s->b);
                    mpz_add(a->y,a->y,s->a);
                } else {
                    mpz_sub(a->x,a->x,s->b);
                    mpz_sub(a->y,a->y,s->a);
                }
            } else {
                if (x > 0) {
                    mpz_add(a->x,a->x,s->a);
                    mpz_sub(a->y,a->y,s->b);
                } else {
                    mpz_sub(a->x,a->x,s->a);
                    mpz_add(a->y,a->y,s->b);
                }
            }
        }
    }
    for (int j = 0; j <= keep; ++j) {
        mpz_fdiv_q_2exp(v[j].x,v[j].x,shift*(d-j)+j);
        mpz_fdiv_q_2exp(v[j].y,v[j].y,shift*(d-j)+j);
    }
}

/* Even powers of f(t) f(-t), pairing the two off-diagonal
 * contributions before flooring each new coefficient. */
static void cell_muladd(Gaussian *r, const Gaussian *x, const Gaussian *y, int negative) {
    if (!negative) {
        mpz_addmul(r->x,x->x,y->x);
        mpz_submul(r->x,x->y,y->y);
        mpz_addmul(r->y,x->x,y->y);
        mpz_addmul(r->y,x->y,y->x);
    } else {
        mpz_submul(r->x,x->x,y->x);
        mpz_addmul(r->x,x->y,y->y);
        mpz_submul(r->y,x->x,y->y);
        mpz_submul(r->y,x->y,y->x);
    }
}

static void cell_square(Gaussian *w, const Gaussian *g, int d, int bits) {
    for (int j = 0; j <= d; ++j) {
        Gaussian *t = w+j;
        reset_pair(t);
        for (int k = 2*j>d ? 2*j-d : 0; k < j; ++k)
            cell_muladd(t,g+k,g+(2*j-k),k&1);
        mpz_mul_2exp(t->x,t->x,1);
        mpz_mul_2exp(t->y,t->y,1);
        cell_muladd(t,g+j,g+j,j&1);
        mpz_fdiv_q_2exp(t->x,t->x,bits);
        mpz_fdiv_q_2exp(t->y,t->y,bits);
    }
}

/* Same normalization, error bounds and guards as excludes().
 * Only 'err' and the polynomial are live on entry. */
static int cell_empty(const Gaussian *v, int d, int derivative, CellWork *s) {
    if (*s->deferred > 0) {
        --*s->deferred;
        return 0;
    }
    ++s->stats[CELL_GRAEFFE];
    peak(s->a,v);
    if (!mpz_sgn(s->a)) goto near;
    int log = cell_log(s->d), bits = (s->d+7)/8+16*log+64;
    int rounds = cell_log(log+4), shift = bits+1-(int)mpz_sizeinbase(s->a,2);
    mpz_set_ui(s->c,0);
    mpz_setbit(s->c,bits-4);
    if (derivative) mpz_mul_ui(s->e,s->err,s->d);
    else mpz_set(s->e,s->err);
    cell_scale(s->e,s->e,shift);
    mpz_add_ui(s->e,s->e,2*d+3);
    if (mpz_cmp(s->e,s->c)>0) goto near;
    for (int j = 0; j <= d; ++j) {
        cell_scale(s->g[0][j].x,v[j].x,shift);
        cell_scale(s->g[0][j].y,v[j].y,shift);
    }
    for (int r = 0; r <= rounds; ++r) {
        Gaussian *g = s->g[r&1];
        cell_mass(s->mass,g,d,s);
        cell_norm(s->a,g,s->tmp);
        mpz_sub(s->a,s->mass,s->a);
        mpz_add(s->a,s->a,s->e);
        peak(s->b,g);
        if (mpz_cmp(s->b,s->a)>0) return 1;
        if (r==rounds || (int)mpz_sizeinbase(s->mass,2)>bits+s->d+4*(log+6)+8) break;
        mpz_mul_2exp(s->a,s->mass,1);
        mpz_add(s->a,s->a,s->e);
        mpz_mul(s->a,s->a,s->e);
        mpz_fdiv_q_2exp(s->e,s->a,bits);
        mpz_add_ui(s->e,s->e,2*d+3);
        if (mpz_cmp(s->e,s->c)>0) break;
        cell_square(s->g[1-(r&1)],g,d,bits);
    }
near:
    ++s->stats[CELL_NEAR];
    return 0;
}

/* A selector sees the computed real constant when a grid interval
 * must be blocked. For counting, visit() receives coordinates on
 * the precision-p lattice, before mapping to the original plane. */
enum { CELL_DONE, CELL_SPLIT, CELL_COMPLETE };

static int cell_select(const CellLevel *here, int level, CellWork *s) {
    const Gaussian *v = here->v;
    int d = here->degree;
    cell_half(s->radius,v,d,s);
    mpz_add(s->radius,s->radius,s->err);
    mpz_fdiv_q_2exp(s->a,s->step,3);
    mpz_add(s->a,s->a,s->radius);
    if (mpz_cmpabs(v->y,s->a)>0) return CELL_DONE;
    mpz_add(s->b,v->x,s->grid_lo);
    if (mpz_cmp(s->b,s->a)>0) return CELL_DONE;
    mpz_add(s->b,v->x,s->grid_hi);
    mpz_neg(s->a,s->a);
    if (mpz_cmp(s->b,s->a)<0) return CELL_DONE;
    mpz_mul_2exp(s->a,s->radius,2);
    if (mpz_cmp(s->a,s->step)<=0) {
        if (!write_pair(s->output,v,s->stride) || s->visit(level,s->output)!=1) return -1;
        return CELL_DONE;
    }
    if (!d) return -1;
    Gaussian *der = s->derivative;
    for (int j = 1; j <= d; ++j) {
        mpz_mul_ui(der[j-1].x,v[j].x,j);
        mpz_mul_ui(der[j-1].y,v[j].y,j);
    }
    cell_half(s->a,der,d-1,s);
    mpz_addmul_ui(s->a,s->err,s->d);
    mpz_add(s->a,s->a,s->threshold);
    peak(s->b,der);
    if (mpz_cmp(s->b,s->a)>0) {
        ++s->stats[CELL_PELLET];
        return CELL_DONE;
    }
    /* The disk five levels up has radius 32R and contains the
     * current disk with wide clearance. Test that derivative on
     * its original scale, reusing the current (larger) error bound.
     * cell_materialize() made the entire active path exact. */
    if (level < 5) return CELL_SPLIT;
    const CellLevel *outer = here-5;
    for (int j = 1; j <= outer->degree; ++j) {
        mpz_mul_ui(der[j-1].x,outer->v[j].x,j);
        mpz_mul_ui(der[j-1].y,outer->v[j].y,j);
    }
    return cell_empty(der,outer->degree-1,1,s) ? CELL_DONE : CELL_SPLIT;
}

static int cell_outside(const Gaussian *center, int level, CellWork *s) {
    mpz_abs(s->a,center->x);
    mpz_abs(s->b,center->y);
    if (mpz_sgn(s->a)) mpz_sub_ui(s->a,s->a,1);
    if (mpz_sgn(s->b)) mpz_sub_ui(s->b,s->b,1);
    mpz_mul(s->a,s->a,s->a);
    mpz_addmul(s->a,s->b,s->b);
    if (s->ring) {
        /* In the nearest angular sector, |Im v| <= pi/8 < 2/5
         * and -27/50 <= Re v <= 1/2. Test the closest square edge. */
        mpz_set_ui(s->b,1);
        mpz_mul_2exp(s->b,s->b,level);
        mpz_mul_ui(s->c,s->b,2);
        mpz_abs(s->tmp,center->y);
        if (mpz_sgn(s->tmp)) mpz_sub_ui(s->tmp,s->tmp,1);
        mpz_mul_ui(s->tmp,s->tmp,5);
        if (mpz_cmp(s->tmp,s->c)>0) return 1;
        int neg = mpz_sgn(center->x)<0;
        mpz_abs(s->tmp,center->x);
        if (mpz_sgn(s->tmp)) mpz_sub_ui(s->tmp,s->tmp,1);
        mpz_mul_ui(s->tmp,s->tmp,neg ? 50 : 2);
        if (neg) mpz_mul_ui(s->b,s->b,27);
        if (mpz_cmp(s->tmp,s->b)>0) return 1;
        mpz_mul_ui(s->a,s->a,400);
    }
    mpz_set_ui(s->b,s->ring ? 169 : 1);
    mpz_mul_2exp(s->b,s->b,2*level);
    return mpz_cmp(s->a,s->b)>0;
}

static int cell_inside(const Gaussian *center, int level, int half, CellWork *s) {
    mpz_set_ui(s->a,0);
    mpz_setbit(s->a,s->p+2-level-half);
    if (mpz_cmp(s->limit,s->a)<0) return 0;
    mpz_sub(s->a,s->limit,s->a);
    mpz_mul(s->a,s->a,s->a);
    norm2(s->b,center);
    mpz_mul_2exp(s->b,s->b,2*(s->p-level));
    return mpz_cmp(s->b,s->a)<=0;
}

/* work.sum is the proposed correction in normalized coordinates.
 * After convergence, certify a second disk inside the first disk.
 * Here mass is the coefficient norm and e includes the model error. */
static int cell_polish(const Gaussian *v, int d, int level, int half, CellWork *s) {
    DiskWork *w = &s->w;
    Gaussian *x = &w->sum;
    reset_pair(x);
    int shift = s->target+2-level, rounds = 4+cell_log(s->target);
    if (shift < 4) return 0;
    mpz_fdiv_q_2exp(s->c,w->unit,shift+6);
    for (int j = 0; j < rounds; ++j) {
        value_and_slope(v,d,0,x,w);
        if (!quotient(&w->step,&w->value,&w->slope,w)) return 0;
        cell_norm(s->a,&w->step,s->tmp);
        if (mpz_cmp(s->a,s->c)<=0) {
            if (half) {
                /* The smaller certificate covers |X| <= 1/2. The
                 * refined disk, not just its center, must fit. */
                mpz_fdiv_q_2exp(s->a,w->unit,1);
                mpz_fdiv_q_2exp(s->b,w->unit,shift);
                mpz_sub(s->a,s->a,s->b);
                mpz_mul(s->a,s->a,s->a);
                norm2(s->b,x);
                if (mpz_cmp(s->b,s->a)>0) return 0;
            }
            /* The reference reevaluates at x. Its unchanged value
             * and slope are still available here. */
            mpz_add_ui(s->b,s->e,8UL*(s->d+1)*(s->d+1));
            mpz_add(s->a,s->mass,s->e);
            mpz_mul_ui(s->a,s->a,(unsigned long)s->d*s->d);
            mpz_fdiv_q_2exp(s->a,s->a,2*shift);
            mpz_add_ui(s->a,s->a,1);
            mpz_add(s->a,s->a,s->b);
            cell_norm(s->norm,&w->value,s->tmp);
            mpz_add(s->a,s->a,s->norm);
            peak(s->c,&w->slope);
            mpz_submul_ui(s->c,s->b,s->d);
            mpz_fdiv_q_2exp(s->c,s->c,shift);
            return mpz_cmp(s->a,s->c)<0;
        }
        subtract(x,x,&w->step);
        cell_norm(s->a,x,s->tmp);
        mpz_mul_2exp(s->a,s->a,3);
        mpz_mul_ui(s->b,w->unit,7);
        if (mpz_cmp(s->a,s->b)>0) return 0;
    }
    return 0;
}

static int cell_count(const Gaussian *v, int d, const Gaussian *center,
                      int level, int half, CellWork *s) {
    cell_mass(s->mass,v,d,s);
    mpz_add(s->a,s->mass,s->err);
    if (mpz_cmp(s->a,s->low)<0) return CELL_DONE;
    cell_half(s->a,v,d,s);
    mpz_add(s->a,s->a,s->err);
    peak(s->b,v);
    if (mpz_cmp(s->b,s->a)>0) {
        ++s->stats[CELL_PELLET];
        return CELL_DONE;
    }
    int terminal = level==s->target+2;
    if (d && (terminal || (s->polish && level>=3))) {
        mpz_add(s->e,s->err,s->xi);
        cell_norm(s->a,v+1,s->tmp);
        mpz_sub(s->a,s->mass,s->a);
        mpz_add(s->a,s->a,s->e);
        peak(s->b,v+1);
        int full = mpz_cmp(s->b,s->a)>0 && cell_inside(center,level,0,s);
        int small = !full && half && !terminal && cell_inside(center,level,1,s);
        if ((full || small) && (terminal || cell_polish(v,d,level,small,s))) {
            if (small) ++s->stats[CELL_HALF];
            Gaussian *val = &s->w.diff;
            mpz_mul_2exp(val->x,center->x,s->p-level);
            mpz_mul_2exp(val->y,center->y,s->p-level);
            if (!terminal) {
                mpz_fdiv_q_2exp(s->a,s->w.sum.x,level-2);
                mpz_fdiv_q_2exp(s->b,s->w.sum.y,level-2);
                mpz_add(val->x,val->x,s->a);
                mpz_add(val->y,val->y,s->b);
            }
            if (!write_pair(s->output,val,s->stride)) return -1;
            int ok = s->visit(level,s->output);
            if (ok<0) return -1;
            if (ok) return ok==2 ? CELL_COMPLETE : CELL_DONE;
        }
    }
    return terminal || cell_empty(v,d,0,s) ? CELL_DONE : CELL_SPLIT;
}

static Gaussian *cell_rows(int len) {
    Gaussian *v = malloc((size_t)len*sizeof(Gaussian));
    if (v)
        for (int i = 0; i < len; ++i) init_pair(v+i);
    return v;
}

static void cell_release(Gaussian *v, int len) {
    if (!v) return;
    for (int i = 0; i < len; ++i) clear_pair(v+i);
    free(v);
}

static void cell_child(mpz_t out, const mpz_t center, int shift) {
    mpz_mul_2exp(out,center,1);
    if (shift>0) mpz_add_ui(out,out,1);
    else mpz_sub_ui(out,out,1);
}

static int cell_update_inside(DiskWork *w, CellWork *s) {
    subtract(&w->step,&w->sum,&w->diff);
    norm2(s->b,&w->step);
    return mpz_cmp(s->b,w->square)<=0;
}

/* A counted half disk already contains exactly one root. Try Newton
 * before reconstructing any shifts. Evaluate early corrections on
 * shorter grids. Only the linear dominance test with the exact model
 * on the original W grid can return success. */
static int cell_chart_newton(const WordModel *seed, const Gaussian *center,
                              int level, CellWork *s) {
    DiskWork *w = &s->w;
    int p = w->bits, shift = s->target, d = s->d;
    Gaussian *x = &w->sum, *c = &w->diff;
    mpz_mul_2exp(c->x,center->x,p-level);
    mpz_mul_2exp(c->y,center->y,p-level);
    set_pair(x,c);
    mpz_set_ui(w->square,0);
    mpz_setbit(w->square,p+1-level);
    mpz_set_ui(s->c,0);
    mpz_setbit(s->c,p-shift);
    mpz_sub(w->square,w->square,s->c);
    mpz_mul(w->square,w->square,w->square);
    screen_guess(seed,x,p+1-level,w);
    if (!cell_update_inside(w,s)) set_pair(x,c);

    int band = 0;
    for (int r = 4+cell_log(shift); r; --r) {
        if (band<2 && r>5 && s->rough[band]) {
            int bits = s->rough_bits[band], drop = p-bits;
            mpz_fdiv_q_2exp(w->step.x,x->x,drop);
            mpz_fdiv_q_2exp(w->step.y,x->y,drop);
            w->bits = bits;
            value_and_slope(s->rough[band],d,0,&w->step,w);
            int ok = quotient(&w->step,&w->value,&w->slope,w);
            w->bits = p;
            if (!ok) { ++band; continue; }
            cell_norm(s->a,&w->step,s->tmp);
            if ((int)mpz_sizeinbase(s->a,2) <= (3*bits)/5) ++band;
            mpz_mul_2exp(w->step.x,w->step.x,drop);
            mpz_mul_2exp(w->step.y,w->step.y,drop);
            subtract(x,x,&w->step);
            if (!cell_update_inside(w,s)) {
                set_pair(x,c);
                band = 2;
            }
            continue;
        }
        value_and_slope(s->derivative,d,0,x,w);
        if (!quotient(&w->step,&w->value,&w->slope,w)) return 0;
        subtract(x,x,&w->step);
        cell_norm(s->a,&w->step,s->tmp);
        if ((int)mpz_sizeinbase(s->a,2) <= p-shift/2) {
            /* Compare on the new disk with the previous linearization.
             * U = |step|_1 + h covers the distance from the old point. */
            mpz_add(s->a,s->a,s->c);
            times(&w->step,&w->slope,&w->step,w);
            subtract(&w->step,&w->value,&w->step);
            cell_norm(s->b,&w->step,s->tmp);
            mpz_add(s->b,s->b,s->chart_noise);
            mpz_mul(s->a,s->a,s->a);
            mpz_mul(s->a,s->a,s->curvature);
            mpz_fdiv_q_2exp(s->a,s->a,2*p);
            mpz_add(s->a,s->a,s->b);
            peak(s->b,&w->slope);
            mpz_fdiv_q_2exp(s->b,s->b,shift);
            if (mpz_cmp(s->a,s->b)<0 && cell_update_inside(w,s)) {
                mpz_mul_2exp(x->x,x->x,s->p-p);
                mpz_mul_2exp(x->y,x->y,s->p-p);
                if (!write_pair(s->output,x,s->stride)) return -1;
                return s->visit(level,s->output);
            }
        }
        if (!cell_update_inside(w,s)) return 0;
    }
    return 0;
}

/* The unshifted model is exact on the chart grid. In counting,
 * the selector's derivative workspace is otherwise unused. */
static int cell_prepare_chart(const Gaussian *v, CellWork *s) {
    int extra = s->p-s->grid_bits;
    for (int j = 0; j <= s->d; ++j) {
        int k = extra+2*j;
        if (!mpz_divisible_2exp_p(v[j].x,k) || !mpz_divisible_2exp_p(v[j].y,k)) return 0;
        mpz_fdiv_q_2exp(s->derivative[j].x,v[j].x,k);
        mpz_fdiv_q_2exp(s->derivative[j].y,v[j].y,k);
    }
    cell_mass(s->mass,s->derivative,s->d,s);
    mpz_mul_ui(s->curvature,s->mass,(unsigned long)s->d*s->d);
    mpz_fdiv_q_2exp(s->chart_noise,s->xi,extra);
    /* Keep the square and its factor 8 separate also on LLP64. */
    mpz_add_ui(s->chart_noise,s->chart_noise,3);
    mpz_set_ui(s->a,(unsigned long)(s->d+1)*(s->d+1));
    mpz_addmul_ui(s->chart_noise,s->a,8);
    s->rough_bits[0] = 112;
    s->rough_bits[1] = s->target/2+40;
    for (int q = 0; q < 2; ++q) {
        int drop = s->grid_bits-s->rough_bits[q];
        if (drop<0) break;
        s->rough[q] = cell_rows(s->d+1);
        if (!s->rough[q]) break;
        for (int j = 0; j <= s->d; ++j) {
            mpz_fdiv_q_2exp(s->rough[q][j].x,s->derivative[j].x,drop);
            mpz_fdiv_q_2exp(s->rough[q][j].y,s->derivative[j].y,drop);
        }
    }
    return 1;
}

/* Reconstruct missing translations exactly and at most once per
 * visited node. Ancestors remain on the stack through both children. */
static void cell_materialize(CellLevel *here, CellWork *s) {
    CellLevel *v = here;
    while (!v->exact) --v;
    while (v < here) {
        CellLevel *c = v+1;
        cell_translate_grid(c->v,v->v,v->degree,c->degree,c->sx,c->sy,3,s);
        c->exact = 1;
        ++v;
    }
}

/* Iterative depth first. One reusable polynomial per occupied level.
 * Child order agrees with popping the Python stack. No allocation per
 * cell after the first visit to a level. */
static int cell_traverse(CellWork *s, const unsigned char *input) {
    int scout=s->screen==3;
    int width=scout ? CELL_LOCAL_MAX : CELL_MAX;
    CellLevel *levels = calloc((size_t)s->stop+1,sizeof(*levels));
    if (!levels) return -1;
    int result = 0, level = 0, allocated = 0;
    CellLevel *root = levels;
    root->degree = s->d;
    root->next = -1;
    root->deferred = s->screen ? CELL_DEFER*s->d : 0;
    root->exact = 1;
    root->v = cell_rows(s->d+1);
    if (!root->v) { free(levels); return -1; }
    init_pair(&root->center);
    for (int j = 0; j <= s->d; ++j)
        read_pair(root->v+j,input+2*j*s->stride,s->stride);
    if (s->screen) {
        root->model = screen_buffer(width);
        if (!root->model) { result=-1; goto done; }
        if (s->d>=24) {
            s->source = screen_buffer(s->d);
            if (!s->source) { result=-1; goto done; }
            screen_source(root->v,s);
            root->model->degree = -1;
        } else screen_model(root,0,s);
        if (!s->count || !s->polish || s->grid_bits > s->p ||
                s->grid_bits < s->target+6 || !cell_prepare_chart(root->v,s)) s->grid_bits = 0;
    }
    while (level >= 0) {
        CellLevel *here = levels+level;
        if (here->next < 0) {
            if (!screen_charge(s,1)) { result=1; break; }
            ++s->stats[CELL_VISITS];
            if (s->stats[CELL_DEEPEST] < (uint64_t)level)
                s->stats[CELL_DEEPEST] = level;
            if (s->stats[CELL_VISITS] > 1+((uint64_t)s->d<<25)*s->stop) {
                result = -2;
                break;
            }
            if (cell_outside(&here->center,level,s)) { --level; continue; }
            int test = SCREEN_CONTINUE;
            if (level) {
                if (s->screen) {
                    test = screen_cell(here-1,here,level,s);
                    if (test==SCREEN_DROP) {
                        ++s->stats[CELL_SAVED];
                        --level;
                        continue;
                    }
                    if (test==SCREEN_LINEAR && s->grid_bits && level<=s->target &&
                            cell_inside(&here->center,level,1,s)) {
                        if (!screen_charge(s,(uint64_t)s->d*(5+cell_log(s->target)))) {
                            result=1;
                            break;
                        }
                        s->w.bits = s->grid_bits;
                        int ok = cell_chart_newton(here->model,&here->center,level,s);
                        s->w.bits = s->p;
                        if (ok<0) { result=-2; break; }
                        if (ok) {
                            ++s->stats[CELL_HALF];
                            if (ok==2) break;
                            --level;
                            continue;
                        }
                    }
                    if (here->deferred>0 && level<s->stop &&
                            (here->model->degree<0 || screen_resolved(here->model))) {
                        --here->deferred;
                        ++s->stats[CELL_LAZY];
                        here->next = 0;
                        continue;
                    }
                }
                if (scout) {
                    /* No coarse exclusion or count. The caller starts
                     * the exact multiscale traversal on this chart. */
                    result=1;
                    break;
                }
                if (s->screen==2) {
                    /* This optional pass needs n disjoint witnesses.
                     * An undecided cell can never add a witness. */
                    --level;
                    continue;
                }
                cell_materialize(here,s);
                if (s->screen) screen_model(here,level,s);
            }
            if (scout || s->screen==2) {
                /* The root is kept as a model. All deeper levels
                 * have already been processed by the short tests. */
                here->next = 0;
                continue;
            }
            mpz_set_ui(s->err,(unsigned long)(level+1)*(2*s->d+4));
            s->deferred = &here->deferred;
            int action = s->count ? cell_count(here->v,here->degree,&here->center,level,
                                               test==SCREEN_LINEAR,s)
                                  : cell_select(here,level,s);
            if (action == CELL_COMPLETE) break;
            if (action == CELL_DONE) { --level; continue; }
            if (action != CELL_SPLIT || level >= s->stop) { result = -2; break; }
            here->next = 0;
        }
        if (here->next == 4) { --level; continue; }
        int h = here->next++;
        int sx = (h&2) ? -1 : 1, sy = (h&1) ? -1 : 1;
        CellLevel *child = levels+(++level);
        if (level > allocated) {
            if (!scout) {
                child->v = cell_rows(here->degree+1);
                if (!child->v) { result = -1; break; }
            }
            init_pair(&child->center);
            int k = level <= 2 ? s->d : s->shift_bound/(level-2);
            child->degree = k<s->d ? k : s->d;
            child->deferred = s->screen ? CELL_DEFER*s->d : 0;
            if (s->screen) child->model = screen_buffer(width);
            allocated = level;
            if (s->screen && !child->model) { result=-1; break; }
        }
        child->exact = 0;
        child->next = -1;
        cell_child(child->center.x,here->center.x,sx);
        cell_child(child->center.y,here->center.y,sy);
        child->sx = sx;
        child->sy = sy;
    }
done:
    free(s->source);
    free(s->wide);
    for (int i = 0; i <= allocated; ++i) {
        free(levels[i].model);
        cell_release(levels[i].v,1+(i ? levels[i-1].degree : s->d));
        clear_pair(&levels[i].center);
    }
    free(levels);
    return result;
}

#include "integer_depth.h"

static int cell_driver(const int *args, const unsigned char *initial,
                       PolyRootsCellVisit visit, uint64_t *stats, int length) {
    if (!args || !initial || !visit || !stats) return -4;
    int d = args[0], p = args[1], depth = args[2], m = args[3], c = args[4];
    int ring = args[5], polish = args[6], stride = args[7], t = args[8];
    int accuracy = args[9], slope = args[10], step = args[11], grid = args[12];
    int scout=length && args[13]==3;
    if (d<1 || d>(scout ? CELL_SCOUT_MAX : CELL_MAX) || (scout && d<24) || p<32 || p>65536 || depth<1 || depth>p ||
        m<2 || m>p-10 || c<1 || c>p || stride<2 || stride>16384 ||
        t<1 || t>p-2 || accuracy<1 || accuracy>p || slope<1 || slope>p-m-4 ||
        grid<1 || grid>p || step<0 || step>p || (step && step<grid) ||
        args[13]<0 || (args[13]>2 && !scout) || (args[13]==2 && (step || !polish))) return -4;
    if (length && (length<1 || length>65536 || depth>m+2 || (step && step>accuracy) ||
            (!scout && (args[13]>1 || accuracy>p-6*d-48)))) return -4;
    CellWork s = {.d=d,.p=p,.stop=step ? depth : m+(length && !scout ? 7 : 2),.target=m,
                  .shift_bound=p+c+2*d+4,.count=!step,.ring=ring,.polish=polish,
                  .stride=stride,.visit=visit,.stats=stats,.screen=args[13]};
    if (scout) s.credit=(uint64_t)2048*d*length;
    memset(stats,0,(length ? DEPTH_STATS : CELL_STATS)*sizeof(*stats));
    s.output = malloc((size_t)2*stride);
    Gaussian *scratch = cell_rows(3*(d+1));
    if (!s.output || !scratch) {
        free(s.output);
        cell_release(scratch,3*(d+1));
        return -1;
    }
    s.derivative = scratch;
    s.g[0] = scratch+d+1;
    s.g[1] = scratch+2*(d+1);
    DiskWork *w = &s.w;
    s.grid_bits = accuracy+t+18;
    w->bits = p;
    mpz_inits(w->x,w->y,w->den,w->unit,w->square,s.err,s.tmp,s.norm,s.mass,s.radius,
              s.limit,s.xi,s.low,s.a,s.b,s.c,s.e,s.grid_lo,s.grid_hi,s.step,s.threshold,
              s.chart_noise,s.curvature,NULL);
    mpz_setbit(w->unit,p);
    mpz_setbit(s.limit,p);
    if (!ring) mpz_setbit(s.limit,p-t-1);
    else {
        mpz_mul_2exp(s.limit,s.limit,1);
        mpz_fdiv_q_ui(s.limit,s.limit,3);
    }
    mpz_setbit(s.xi,p-accuracy);
    mpz_setbit(s.low,p-m-slope-4);
    if (step) {
        mpz_setbit(s.step,p-step);
        mpz_setbit(s.grid_hi,p-step+grid);
        mpz_setbit(s.grid_lo,p-step+grid-1);
        mpz_fdiv_q_2exp(s.threshold,s.step,(d+15)/16+(length ? 0 : 4));
    }
    init_pair(&w->value);
    init_pair(&w->slope);
    init_pair(&w->sum);
    init_pair(&w->diff);
    init_pair(&w->step);
    int result = length && !scout ? depth_traverse(&s,initial,length) : cell_traverse(&s,initial);
    clear_pair(&w->value);
    clear_pair(&w->slope);
    clear_pair(&w->sum);
    clear_pair(&w->diff);
    clear_pair(&w->step);
    mpz_clears(w->x,w->y,w->den,w->unit,w->square,s.err,s.tmp,s.norm,s.mass,s.radius,
               s.limit,s.xi,s.low,s.a,s.b,s.c,s.e,s.grid_lo,s.grid_hi,s.step,s.threshold,
               s.chart_noise,s.curvature,NULL);
    for (int q = 0; q < 2; ++q) cell_release(s.rough[q],d+1);
    cell_release(scratch,3*(d+1));
    free(s.output);
    return result;
}
int polyroots_integer_cells_v3(const int *args, const unsigned char *initial,
                          PolyRootsCellVisit visit, uint64_t *stats) {
    return cell_driver(args,initial,visit,stats,0);
}

int polyroots_integer_depth_v1(const int *args, const unsigned char *initial,
                          PolyRootsCellVisit visit, uint64_t *stats) {
    if (!args || args[14]<1) return -4;
    return cell_driver(args,initial,visit,stats,args[14]);
}
#endif
