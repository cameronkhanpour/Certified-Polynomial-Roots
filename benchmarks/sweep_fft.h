#ifndef POLYROOTS_SWEEP_FFT_H
#define POLYROOTS_SWEEP_FFT_H

/* The central grid needs all orders. Accumulate raw powers for each
 * residue class and scale by inverse factorials just once after folding.
 * This routine is only used for proposing roots. */
#if PROPOSAL_WIDTH == 8

typedef struct {
    double r[8], i[8];
} SweepColumn;

static inline void sweep_butterfly(SweepColumn *x, SweepColumn *y,
                                   ProposalVec c, ProposalVec d) {
    ProposalVec a = prop_load(x->r), b = prop_load(x->i);
    ProposalVec u = prop_load(y->r), v = prop_load(y->i);
    ProposalVec s = prop_fms(c,u,d*v), t = prop_fma(c,v,d*u);
    prop_store(x->r,a+s);
    prop_store(x->i,b+t);
    prop_store(y->r,a-s);
    prop_store(y->i,b-t);
}

static void sweep_fft(int n, SweepColumn *restrict g, const cpx *restrict w) {
#if defined(POLYROOTS_SWEEP)
    /* One team per transform. Each stage finishes before the next.
     * Tile the long butterflies to avoid division per array element. */
    #pragma omp parallel if(n >= 4096)
#endif
    for (int h = 1; h < n; h *= 2) {
        int step = n/(2*h);
#if defined(POLYROOTS_SWEEP)
        int tile = h < 64 ? h : 64;
        #pragma omp for schedule(static)
        for (int w0 = 0; w0 < n/2; w0 += tile) {
            int j = 2 * (w0 & -h), start = w0 & (h-1);
            for (int k = start; k < start + tile; ++k) {
#else
        for (int j = 0; j < n; j += h+h) {
            for (int k = 0; k < h; ++k) {
#endif
                cpx u = w[k*step];
                sweep_butterfly(g+j+k,g+j+k+h,prop_fill(u.re),prop_fill(u.im));
            }
        }
    }
}

static inline void sweep_interleave(cpx *z, ProposalVec x, ProposalVec y) {
    prop_store((double *)z,_mm512_permutex2var_pd(x,_mm512_setr_epi64(0,8,1,9,2,10,3,11),y));
    prop_store((double *)(z+4),_mm512_permutex2var_pd(x,_mm512_setr_epi64(4,12,5,13,6,14,7,15),y));
}

static inline void sweep_unpack(cpx *z, const SweepColumn *a, const SweepColumn *b) {
    ProposalVec h = prop_fill(.5);
    ProposalVec u = prop_load(a->r), v = prop_load(a->i);
    ProposalVec x = prop_load(b->r), y = prop_load(b->i);
    ProposalVec r0 = h*(u+x), r1 = h*(v+y), i0 = h*(v-y), i1 = h*(x-u);
    __m512i p = _mm512_setr_epi64(0,1,8,9,2,3,10,11);
    __m512i q = _mm512_setr_epi64(4,5,12,13,6,7,14,15);
    ProposalVec r = _mm512_unpacklo_pd(r0,i0), i = _mm512_unpacklo_pd(r1,i1);
    ProposalVec t = _mm512_unpackhi_pd(r0,i0), s = _mm512_unpackhi_pd(r1,i1);
    ProposalVec left = _mm512_permutex2var_pd(r,p,i);
    ProposalVec right = _mm512_permutex2var_pd(t,p,s);
    prop_store((double *)z,_mm512_permutex2var_pd(left,
               _mm512_setr_epi64(0,1,2,3,8,9,10,11),right));
    prop_store((double *)(z+4),_mm512_permutex2var_pd(left,
               _mm512_setr_epi64(4,5,6,7,12,13,14,15),right));
    left = _mm512_permutex2var_pd(r,q,i);
    right = _mm512_permutex2var_pd(t,q,s);
    prop_store((double *)(z+8),_mm512_permutex2var_pd(left,
               _mm512_setr_epi64(0,1,2,3,8,9,10,11),right));
    prop_store((double *)(z+12),_mm512_permutex2var_pd(left,
               _mm512_setr_epi64(4,5,6,7,12,13,14,15),right));
}

static inline ProposalVec sweep_powers(double x, double *x8) {
    double a = x*x, b = a*a;
    *x8 = b*b;
    return _mm512_setr_pd(1.,x,a,x*a,b,x*b,a*b,x*a*b);
}

static inline __attribute__((always_inline)) void
sweep_fold(CoverShell *s, SweepColumn *g, int real) {
    int h = s->N, len = s->kmax+1, width = grid_width(s);
    double f = 1.;
    for (int m = 0; m < width; m += real ? 16 : 8) {
        double a[8], b[8];
        for (int j = 0; j < 8; ++j) {
            int k = m+(real ? 2*j : j);
            a[j] = f;
            f /= k+1.;
            b[j] = real ? f : a[j];
            if (real) f /= k+2.;
        }
        ProposalVec u = prop_load(a), v = prop_load(b);
#if defined(POLYROOTS_SWEEP)
        #pragma omp parallel for schedule(static) if(h >= 4096)
#endif
        for (int j = 0; j < h; ++j) {
            ProposalVec r = prop_fill(0.), i = r;
            for (int k = j; k < len; k += h) {
                cpx c = s->b[k];
                double t = s->xk[k], x = real ? t*t : t;
                double p = s->xpow[k], w;
                ProposalVec seq = sweep_powers(x,&w);
                s->xpow[k] = p*w;
                r = prop_fma(seq,prop_fill(c.re*p),r);
                i = prop_fma(seq,prop_fill(real ? c.re*p*t : c.im*p),i);
            }
            SweepColumn *q = g + s->reverse[(j-s->kc)&(h-1)];
            prop_store(q->r,r*u);
            prop_store(q->i,i*v);
        }
        sweep_fft(h,g,s->twiddles);
        if (real) {
#if defined(POLYROOTS_SWEEP)
            #pragma omp parallel for schedule(static) if(h >= 4096)
#endif
            for (int j = 0; j <= h/2; ++j)
                sweep_unpack(s->grids+(size_t)j*width+m,g+j,g+((-j)&(h-1)));
        } else {
#if defined(POLYROOTS_SWEEP)
            #pragma omp parallel for schedule(static) if(h >= 4096)
#endif
            for (int j = 0; j < h; ++j)
                sweep_interleave(s->grids+(size_t)j*width+m,prop_load(g[j].r),prop_load(g[j].i));
        }
    }
}

#if defined(POLYROOTS_SWEEP)
static int sweep_grid(CoverShell *s, int device_ok) {
#else
static int sweep_grid(CoverShell *s) {
#endif
    if (s->tilted || !s->batch || s->M_built || s->kmin || (grid_width(s)&15)) return 0;
#if defined(POLYROOTS_SWEEP)
    if (!device_ok) {
        SweepColumn *g = malloc((size_t)s->N*sizeof(*g));
        if (!g) return 0;
        if (s->real) sweep_fold(s,g,1);
        else sweep_fold(s,g,0);
        free(g);
    }
#else
    SweepColumn *g = malloc((size_t)s->N*sizeof(*g));
    if (!g) return 0;
    if (s->real) sweep_fold(s,g,1);
    else sweep_fold(s,g,0);
    free(g);
#endif
    s->M_built = grid_width(s);
    free(s->b);       s->b = NULL;
    free(s->scratch); s->scratch = NULL;
    free(s->reverse); s->reverse = NULL;
    free(s->xk);      s->xk = NULL;
    free(s->xpow);    s->xpow = NULL;
    return 1;
}
#endif
#endif
