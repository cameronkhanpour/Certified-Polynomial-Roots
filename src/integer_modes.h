#ifndef POLYROOTS_INTEGER_MODES_H
#define POLYROOTS_INTEGER_MODES_H

/* Optional accelerators for the seeded solver. See dyadic_modes.py
 * for parameter selection, model errors, and the
 * global disjointness test. Every complex product floors each component
 * onto the 2^-bits grid. An unsuccessful attempt has no outputs.
 *
 * This header is private to integer_disks.c. Its standalone C interface
 * accepts PRECOMPUTED bounds and twiddles, not an untrusted certificate.
 */

static void read_pair(Gaussian *g, const unsigned char *p, int stride) {
    unpack(g->x,p,stride);
    unpack(g->y,p+stride,stride);
}

static int write_pair(unsigned char *p, const Gaussian *g, int stride) {
    if (mpz_sizeinbase(g->x,2) > (size_t)8*(stride-1) ||
        mpz_sizeinbase(g->y,2) > (size_t)8*(stride-1)) return 0;
    pack(p,g->x,stride);
    pack(p+stride,g->y,stride);
    return 1;
}

/* Unnormalized positive-sign DFT. Outputs are in bit-reversed order.
 * The exact quarter turns avoid multiplications on short butterflies. */
static void mode_fft(Gaussian *a, const Gaussian *table, int m, DiskWork *w) {
    Gaussian *d = &w->diff;
    for (int h = m/2; h; h /= 2) {
        int step = m/(2*h);
        for (int i = 0; i < m; i += 2*h) {
            for (int j = 0; j < h; ++j) {
                Gaussian *x = a+i+j, *y = x+h;
                subtract(d,x,y);
                mpz_add(x->x,x->x,y->x);
                mpz_add(x->y,x->y,y->y);
                if (!j) set_pair(y,d);
                else if (2*j == h) {
                    mpz_neg(y->x,d->y);
                    mpz_set(y->y,d->x);
                } else times(y,d,table+j*step,w);
            }
        }
    }
}

static unsigned mode_address(unsigned j, int m) {
    unsigned i = 0;
    while (m > 1) {
        i = 2*i + (j & 1);
        j >>= 1;
        m >>= 1;
    }
    return i;
}

static inline void next_weight(mpz_t v, unsigned long num, unsigned long den,
                               unsigned long divisor) {
    mpz_mul_ui(v,v,num);
    if (den > ULONG_MAX/divisor) mpz_fdiv_q_ui(v,v,den);
    else divisor *= den;
    mpz_fdiv_q_ui(v,v,divisor);
}

/* Form c_k r^k. Then for each j fold c_k binom(k,j) r^(k-j) H^j
 * mod m before taking the DFT. H=4/m, r=radial/m. Keep only occupied
 * sectors. There is no assumption about rounding angles or seeds. */
static void build_modes(int n, int m, int radial, int degree, int occupied,
                        const int *address, Gaussian *models, Gaussian *coeff,
                        Gaussian *tmp, const Gaussian *table, DiskWork *w) {
    if (radial < m) {
        unsigned shift = 0;
        for (int v = m; v > 1; v /= 2) ++shift;
        mpz_set(w->x,w->unit);
        for (int k = 0; k <= n; ++k) {
            mpz_mul(coeff[k].x,coeff[k].x,w->x);
            mpz_mul(coeff[k].y,coeff[k].y,w->x);
            mpz_fdiv_q_2exp(coeff[k].x,coeff[k].x,w->bits);
            mpz_fdiv_q_2exp(coeff[k].y,coeff[k].y,w->bits);
            mpz_mul_ui(w->x,w->x,radial);
            mpz_fdiv_q_2exp(w->x,w->x,shift);
        }
    }
    for (int j = 0; j <= degree; ++j) {
        for (int i = 0; i < m; ++i) reset_pair(tmp+i);
        for (int k = j; k <= n; ++k) {
            Gaussian *a = coeff+k, *b = tmp+(k & (m-1));
            mpz_add(b->x,b->x,a->x);
            mpz_add(b->y,b->y,a->y);
            if (k > j && j < degree) {
                next_weight(a->x,4UL*(k-j),j+1,radial);
                next_weight(a->y,4UL*(k-j),j+1,radial);
            }
        }
        mode_fft(tmp,table,m,w);
        for (int i = 0; i < occupied; ++i)
            set_pair(models+(size_t)i*(degree+1)+j,tmp+address[i]);
    }
}


#define MODE_BLOCK 16
/* Share each coefficient-by-power product between value and derivative.
 * For g=(f-f(0))/X, a term of g of degree k also contributes (k+1)
 * times itself to f'. Horner in powers of X^MODE_BLOCK finishes both
 * sums.  */
static void block_jet(const Gaussian *a, int n, const Gaussian *z,
                      Gaussian *powers, DiskWork *w) {
    if (n < 48) {
        value_and_slope(a,n,0,z,w);
        return;
    }
    Gaussian *v = &w->value, *d = &w->slope;
    Gaussian *b = &w->sum, *c = &w->diff, *t = &w->step;
    set_pair(powers+1,z);
    for (int i = 2; i <= MODE_BLOCK; ++i)
        times(powers+i,powers+i-1,z,w);
    reset_pair(v);
    reset_pair(d);
    for (int i = (n-1)/MODE_BLOCK*MODE_BLOCK; i >= 0; i -= MODE_BLOCK) {
        set_pair(b,a+i+1);
        mpz_mul_ui(c->x,b->x,i+1);
        mpz_mul_ui(c->y,b->y,i+1);
        int end = n-i < MODE_BLOCK ? n-i : MODE_BLOCK;
        for (int j = 1; j < end; ++j) {
            int k = i+j+1;
            times(t,a+k,powers+j,w);
            mpz_add(b->x,b->x,t->x);
            mpz_add(b->y,b->y,t->y);
            mpz_addmul_ui(c->x,t->x,k);
            mpz_addmul_ui(c->y,t->y,k);
        }
        times(v,v,powers+MODE_BLOCK,w);
        times(d,d,powers+MODE_BLOCK,w);
        mpz_add(v->x,v->x,b->x);
        mpz_add(v->y,v->y,b->y);
        mpz_add(d->x,d->x,c->x);
        mpz_add(d->y,d->y,c->y);
    }
    times(v,v,z,w);
    mpz_add(v->x,v->x,a->x);
    mpz_add(v->y,v->y,a->y);
}

/* Local curvature for a central angular model. With |z| <= 31/32
 * a circle of radius 1/32 stays inside the model domain. Bound the
 * model there by the normalized input plus the uniform model error.
 * For H = 4/m, |1+H*z| <= 1 + H*Re(z) + H^2/2. Cauchy then gives
 * the quadratic remainder below for moves of length at most 1/64.
 * This avoids charging the sum of all model coefficients at an
 * interior point. Their norm can be large even at a simple root. */
static void mode_curvature(mpz_t out, int n, unsigned lg, const Gaussian *z,
                           const mpz_t curvature, DiskWork *w) {
    mpz_set(out,curvature);
    mpz_fdiv_q_2exp(w->x,w->unit,5);
    mpz_sub(w->y,w->unit,w->x);
    mpz_mul(w->y,w->y,w->y);
    if (mpz_cmp(w->den,w->y)>0) return;
    mpz_add(w->x,w->x,z->x);
    mpz_fdiv_q_2exp(w->y,w->unit,lg-1);
    mpz_add(w->x,w->x,w->y);
    unsigned long e = 0;
    if (mpz_sgn(w->x)>0) {
        mpz_mul_ui(w->x,w->x,6UL*n);
        mpz_cdiv_q_2exp(w->x,w->x,w->bits+lg);
        e = mpz_get_ui(w->x);
    }
    if (e+(unsigned)w->bits+13 >= mpz_sizeinbase(out,2)) return;
    mpz_mul_ui(w->x,w->unit,n+1);
    mpz_mul_2exp(w->x,w->x,e+13);
    if (mpz_cmp(w->x,out)<0) mpz_set(out,w->x);
}

/* Success proves the exact function has a zero within absolute distance
 * 2^-target of z, provided the supplied uniform error 2^-accuracy holds
 * on the specified disk. The complete comparison circle must lie inside
 * that disk. guard=0 means radius 1. Otherwise use radius 1-2^-guard. */
static int mode_disk(const Gaussian *model, int degree, int target, int accuracy,
                     int guard, int limit, const mpz_t curvature, Gaussian *z,
                     DiskWork *w, Gaussian *powers, Gaussian *next, int *steps,
                     unsigned central, int n, mpz_t local) {
    mpz_set(w->x,w->unit);
    if (guard) {
        mpz_fdiv_q_2exp(w->y,w->unit,guard);
        mpz_sub(w->x,w->unit,w->y);
    }
    mpz_fdiv_q_2exp(w->y,w->unit,target);
    mpz_sub(w->x,w->x,w->y);
    mpz_mul(w->square,w->x,w->x);
    for (int it = 0; it < limit; ++it) {
        norm2(w->den,z);
        if (mpz_cmp(w->den,w->square)>0) return 0;
        if (central) mode_curvature(local,n,central,z,curvature,w);
        block_jet(model,degree,z,powers,w);
        if (!quotient(&w->step,&w->value,&w->slope,w)) return 0;
        subtract(next,z,&w->step);
        /* after_update uses w->sum, w->diff and w->step for scratch. */
        if (it+1 > *steps) *steps = it+1;
        int ok = after_update(z,next,degree,target,central ? local : curvature,w,accuracy-1);
        int same = !mpz_cmp(z->x,next->x) && !mpz_cmp(z->y,next->y);
        set_pair(z,next);
        if (ok) return 1;
        if (same) break;
    }
    return 0;
}

/* sectors are nondecreasing. m=0 gives one untransformed polynomial.
 * With trace != NULL export the occupied models for arithmetic tests.
 * Otherwise return local point coordinates, still requiring conversion,
 * a degree count and a global disjointness test. */
int polyroots_integer_modes(const int *parameters, const unsigned char *input,
                       const unsigned char *roots_of_unity, const int *sectors,
                       unsigned char *points, int *steps, unsigned char *trace) {
    if (!parameters || !input || !sectors || (!points && !trace) || !steps)
        return -4;
    int n = parameters[0], bits = parameters[1], stride = parameters[2];
    int m = parameters[3], radial = parameters[4], degree = parameters[5];
    int target = parameters[6], accuracy = parameters[7], guard = parameters[8];
    int limit = parameters[9], count = parameters[10];
    if (n < 1 || n > (1<<20) || bits < 1 || bits > 16384 ||
        stride < 2 || stride > 4096 || 8*(stride-1) <= bits ||
        degree < 1 || degree > n || target < 3 || accuracy <= target+1 ||
        accuracy > bits || guard < 0 || guard > bits ||
        limit < 1 || limit > 128 || count < 1 || count > (1<<20) ||
        (m ? (m < 8 || m > (1<<20) || (m & (m-1)) || !roots_of_unity ||
              radial < m/2 || radial > m) : degree != n)) return -4;
    int occupied = 0;
    for (int i = 0; i < count; ++i) {
        if (sectors[i] < 0 || sectors[i] >= (m ? m : 1) ||
            (i && sectors[i] < sectors[i-1])) return -4;
        occupied += !i || sectors[i] != sectors[i-1];
    }
    /* Reserve storage before doing arithmetic. No variable-size stack arrays. */
    size_t used = (size_t)occupied*(degree+1);
    if (used > ((size_t)1<<24)) return 1;
    size_t length = (size_t)n+1+2*m+(m ? used : 0);
    int *address = malloc((size_t)occupied*sizeof(*address));
    Gaussian *all = malloc(length*sizeof(*all));
    if (!all || !address) { free(all); free(address); return -1; }
    for (size_t i = 0; i < length; ++i) init_pair(all+i);
    Gaussian *table = all+n+1, *tmp = table+m, *models = m ? tmp+m : all;
    Gaussian z, next, powers[MODE_BLOCK+1];
    for (int j = 0; j <= MODE_BLOCK; ++j) init_pair(powers+j);
    DiskWork w;
    w.bits = bits;
    mpz_t curvature, local;
    unsigned central = 0;
    if (m && m == radial && degree >= 64 && bits >= 24) {
        for (int a = m; a > 1; a /= 2) ++central;
    }
    mpz_inits(w.x,w.y,w.den,w.unit,w.square,curvature,local,NULL);
    mpz_setbit(w.unit,bits);
    init_pair(&w.value);
    init_pair(&w.slope);
    init_pair(&w.sum);
    init_pair(&w.diff);
    init_pair(&w.step);
    init_pair(&z);
    init_pair(&next);
    size_t slot = (size_t)2*stride;
    for (int i = 0; i <= n; ++i) read_pair(all+i,input+slot*i,stride);
    if (m) {
        for (int i = 0; i < m; ++i)
            read_pair(table+i,roots_of_unity+slot*i,stride);
        for (int i = 0, j = 0; i < count; ++i)
            if (!i || sectors[i] != sectors[i-1])
                address[j++] = (int)mode_address((unsigned)sectors[i],m);
        build_modes(n,m,radial,degree,occupied,address,models,all,tmp,table,&w);
    }
    int rc = 1;
    *steps = 0;
    if (trace) {
        for (size_t i = 0; i < used; ++i)
            if (!write_pair(trace+slot*i,models+i,stride)) goto cleanup;
    } else {
        int j = -1;
        const Gaussian *model = NULL;
        for (int i = 0; i < count; ++i) {
            if (!i || sectors[i] != sectors[i-1]) {
                model = models+(size_t)(++j)*(degree+1);
                mpz_set_ui(curvature,0);
                for (int k = 0; k <= degree; ++k) {
                    mpz_abs(w.x,model[k].x);
                    mpz_abs(w.y,model[k].y);
                    mpz_add(curvature,curvature,w.x);
                    mpz_add(curvature,curvature,w.y);
                }
                mpz_mul_ui(curvature,curvature,2UL*degree);
                mpz_mul_ui(curvature,curvature,degree);
            }
            read_pair(&z,points+slot*i,stride);
            if (!mode_disk(model,degree,target,accuracy,guard,limit,
                           curvature,&z,&w,powers,&next,steps,central,n,local) ||
                !write_pair(points+slot*i,&z,stride)) goto cleanup;
        }
    }
    rc = 0;
cleanup:
    for (int j = 0; j <= MODE_BLOCK; ++j) clear_pair(powers+j);
    clear_pair(&z);
    clear_pair(&next);
    clear_pair(&w.value);
    clear_pair(&w.slope);
    clear_pair(&w.sum);
    clear_pair(&w.diff);
    clear_pair(&w.step);
    mpz_clears(w.x,w.y,w.den,w.unit,w.square,curvature,local,NULL);
    for (size_t i = 0; i < length; ++i) clear_pair(all+i);
    free(address);
    free(all);
    return rc;
}

#endif
