/* A separate, optional numerical proposal on moderate annuli.
 * No return code from this file authorizes output to a caller. The
 * product of the whole list must be checked against the original data. */
#include "fast_ea_fmm.c"
#include "power.h"

int polyroots_near_pairs(int n, const cpx *a, cpx *z);

#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD

#if defined(POLYROOTS_SWEEP)
#include "worker.h"
#endif
#include "sweep_fft.h"
#if PROPOSAL_WIDTH == 8
#include "sweep_lane.h"
#include "sweep_field.h"
#endif

/* Use one full central grid and leave the rest of the cover intact.
 * Empty shells are harmless. The binary search tests upper boundaries
 * and returns the first shell whose upper boundary contains the point. */
#if defined(POLYROOTS_SWEEP)
static int sweep_center(AnnularCover *cover, int n, const cpx *a, double norm, int real
#if PROPOSAL_WIDTH == 8
                        , LagFamily *family
#endif
) {
#else
static int sweep_center(AnnularCover *cover, int n, const cpx *a, double norm, int real) {
#endif
    int mid = cover_find_shell(cover, 0.);
    CoverShell *s = &cover->shells[mid];
    if (s->is_gap || s->kmin || s->kmax != n || s->s0 != 0.) return 0;
    double edge = (2. * CENTRAL_SPAN) / (n+1.);
    for (int i = 0; i < cover->num_shells; ++i) {
        CoverShell *t = &cover->shells[i];
        if (i < mid) {
            t->s_lo = fmin(-edge, t->s_lo);
            t->s_hi = fmin(-edge, t->s_hi);
        } else if (i > mid) {
            t->s_lo = fmax(edge, t->s_lo);
            t->s_hi = fmax(edge, t->s_hi);
        }
    }
    s->s_lo = -edge;
    s->s_hi = edge;
    s->extra = 2*(CENTRAL_SPAN-4);
    s->precise.extra = 3*(CENTRAL_SPAN-4);
    s->compact = 1;
    s->real = real;
    s->half_L = .5*(n+1.);
    s->kc = (n+1)/2;
    s->bnorm = norm;
    s->b = malloc((size_t)(n+1)*sizeof(*a));
    if (!s->b) return 0;
    memcpy(s->b, a, (size_t)(n+1)*sizeof(*a));
    s->b_ready = 1;
    if (!shell_materialize_fft(s,1)) return 0;
#if PROPOSAL_WIDTH == 8
#if defined(POLYROOTS_SWEEP)
    /* Overlap the device transform with the independent CPU endpoint
     * grids. There is no asynchronous device access to solver memory.
     * The second call performs the blocking copy into the host grid. */
    int device_ok = 0;
    if (certified_roots_grid && !s->tilted && s->batch && !s->M_built && !s->kmin &&
        s->N >= 1024 && grid_width(s) == 80 &&
        certified_roots_grid(n, s->N, s->real, s->kc, s->half_L, s->b, s->twiddles, NULL)) {
        family_setup(family, n, a, s);
        device_ok = certified_roots_grid(n, s->N, s->real, s->kc, s->half_L, NULL, NULL, s->grids);
        if (device_ok) certified_roots_device_grids++;
    }
    if (sweep_grid(s, device_ok)) return 1;
#else
    if (sweep_grid(s)) return 1;
#endif
#endif
    shell_ensure_modes(s, MAX_MODES+s->extra);
    return 1;
}

/* One block with both endpoints on the central cover. The dynamic
 * range guard permits squared moduli without a call to hypot. */
static int sweep_hull(int n, const cpx *a, double *logs, int *h, double *norm, int *real) {
    double scale = 0., norm2 = 0.;
    int length = 0, nz = 0;
    *real = 1;
    for (int j = 0; j <= n; ++j) {
        double v = fc_abs2(a[j]);
        if (!(v <= 0x1p240)) return 0;
        if (a[j].im) *real = 0;
        logs[j] = -1.e300;
        if (!v) continue;
        if (v < 0x1p-240) return 0;
        norm2 += v;
        if (v > scale) scale = v;
        ++nz;
        logs[j] = .5*log(v);
        while (length >= 2) {
            int l = h[length-2], m = h[length-1];
            if ((logs[m]-logs[l])*(j-m) > (logs[j]-logs[m])*(m-l)) break;
            --length;
        }
        h[length++] = j;
    }
    if (nz <= n/16 || fc_abs2(a[0]) < scale*0x1p-76 ||
        fc_abs2(a[n]) < scale*0x1p-76) return 0;
    *norm = sqrt(norm2);
    return length;
}

static void sweep_initial(cpx *z, int *mate, int length, const int *h, const double *logs,
                          const cpx *a) {
    for (int j = 0; j < length-1; ++j) {
        int l = h[j], m = h[j+1], size = m-l;
        double r = exp((logs[l]-logs[m])/size);
        if (mate) {
            paired_starts(z,mate,l,size,j,r,a[l].re,a[m].re);
            continue;
        }
        double t = .1234567+1.61803398875*j, step = TWO_PI/size;
        for (int k = 0; k < size; ++k) {
            double angle = t+k*step;
            z[l+k] = (cpx){r*cos(angle),r*sin(angle)};
        }
    }
}

/* Express the step directly as p*z / (z*p' - p*z*S).
 * Large steps are clipped and never indicate convergence. */
static inline int sweep_step(int n, cpx *z, cpx p, cpx d, cpx sum, double *prev, int finish) {
    cpx v = fc_mul(*z,p), t = fc_mul(v,sum), b = fc_sub(d,t);
    double q = fc_abs2(b);
    if (!(q > DBL_MIN && isfinite(q))) return -1;
    double inv = 1./q;
    cpx u = {(v.re*b.re+v.im*b.im)*inv, (v.im*b.re-v.re*b.im)*inv};
    double r2 = fc_abs2(*z), move = fc_abs2(u);
    if (!(move < INFINITY && r2 > DBL_MIN)) return -1;
    if (move > 4.*r2) {
        double ratio = 2.*sqrt(r2/move);
        u.re *= ratio;
        u.im *= ratio;
        move = 4.*r2;
    }
    *z = fc_sub(*z,u);
    int stop = 0;
    if (finish && q <= 4.*fc_abs2(d)) {
        /* A very small step can still be unreliable when repulsion
         * dominates the denominator. Require a small ratio as well. */
        stop = (move*(double)n*n <= 1.e-14*r2 && fc_abs2(t) <= 1.e-10*q)
               || move <= 0x1p-98*r2
               || (move <= 1.e-26*r2 && move >= .5625*(*prev)*(*prev));
    }
    *prev = sqrt(move);
    return stop;
}

static int sweep_propose(int n, const cpx *a, cpx *z, int reduce) {
    int ok = 0;
    FrozenCells cells = {0};
#if PROPOSAL_WIDTH == 8
    LagFamily family = {0};
    FrozenCells field = {0};
    const size_t index_count = (size_t)4*n;
#else
    const size_t index_count = (size_t)n+1;
#endif
    AnnularCover cover = {0};
    int *mate = NULL;
    double *mem = malloc((size_t)(4*n+1)*sizeof(*mem));
    cpx *values = malloc((size_t)3*n*sizeof(*values));
    int *ids = malloc(index_count*sizeof(*ids));
    unsigned char *live = malloc((size_t)n);
    if (!mem || !values || !ids || !live) goto done;
    double *logs = mem, *steps = mem+n+1, *eb = steps+n, *de = eb+n;
    cpx *d = values+n, *sums = d+n;
    double norm;
    int real;
    int length = sweep_hull(n,a,logs,ids,&norm,&real);
    if (length < 2) goto done;
    int power;
    cpx *q = reduce ? polyroots_power_factor(n,NULL,a,&power) : NULL;
    if (q) {
        int m = n/power;
        ok = m >= 320 ? sweep_propose(m,q,z,0) :
                        !solve_pass_extended(m,q,z,NULL,0,0,1,1,NULL);
        if (ok && (power!=2 || !fast_ea_split_pairs(n,NULL,a,q,z)))
            for (int i = m; i < n; i += m)
                memcpy(z+i,z,(size_t)m*sizeof(*z));
        free(q);
        goto done;
    }
    /* Keep the stricter power test first. This second projection
     * uses the actual input to split pairs, and at most one level
     * of reduction. Code 2 identifies the new proposal. */
    if (reduce && !(n&1) && polyroots_near_pairs(n,a,z)) {
        ok = 2;
        goto done;
    }
    if (real) mate = calloc((size_t)n,sizeof(*mate));
    sweep_initial(z,mate,length,ids,logs,a);
    if (!cover_build(&cover,n,logs,length,ids,0,1) ||
#if defined(POLYROOTS_SWEEP)
        !sweep_center(&cover,n,a,norm,real
#if PROPOSAL_WIDTH == 8
                      ,&family
#endif
        )) goto done;
#else
        !sweep_center(&cover,n,a,norm,real)) goto done;
#endif
    for (int i = 0; i < n; ++i) {
        live[i] = !mate || mate[i] != PAIR_COPY;
        steps[i] = 1.e120;
    }
    int tail = 1;
    for (int iter = 1; iter <= 48; ++iter) {
        int count = 0;
        for (int i = 0; i < n; ++i) if (live[i]) ids[count++] = i;
        if (!count) {
            ok = 1;
            break;
        }
        if (tail && iter >= 24 && count <= POLYROOTS_TAIL_COUNT) {
            if (proposal_tail(n,a,z,count,ids,NULL)) {
                ok = 1;
                break;
            }
            tail = 0;
            count = 0;
            for (int i = 0; i < n; ++i) if (live[i]) ids[count++] = i;
        }
        int modes = iter <= 2 ? 20 : iter == 3 ? 24 : MAX_MODES;
#if PROPOSAL_WIDTH == 8
        if (!stream_eval(n,a,logs,&cover,count,ids,z,modes,values,d,eb,de,ids+n,&family)) break;
#else
        if (!eval_active_cover(n,a,logs,&cover,count,ids,z,modes,values,d,eb,de)) break;
#endif
        if (iter >= 24 && count > n/8) break;
        int p = iter <= 2 ? 3 : iter == 3 ? 4 : 5;
        if (n >= 16384 && count <= n/32 && count > 128) p = 9;
        int saved = 0;
        if (n >= 4096 && (!mate || iter > PAIR_END) && count <= n/16 &&
            (cells.tree || count > 96))
            saved = frozen_sum(&cells,n,z,count,ids,live,sums);
#if PROPOSAL_WIDTH == 8
        if (!saved && count > 128) saved = sweep_field(n,z,p,live,sums,&field);
#endif
        if (!saved && !fmm_cauchy_sum(n,z,p,live,NULL,sums,NULL,1)) break;
#if defined(POLYROOTS_SWEEP)
        int failed = 0;
        #pragma omp parallel for if(count >= 8192) reduction(|:failed) schedule(static)
#endif
        for (int j = 0; j < count; ++j) {
            int i = ids[j];
            int result = sweep_step(n,z+i,values[i],d[i],sums[i],steps+i,modes==MAX_MODES);
#if defined(POLYROOTS_SWEEP)
            if (result < 0) failed = 1;
#else
            if (result < 0) goto done;
#endif
            if (result) live[i] = 0;
        }
#if defined(POLYROOTS_SWEEP)
        if (failed) goto done;
#endif
        if (mate && iter <= PAIR_END)
            paired_update(n,z,NULL,mate,iter,count,ids,live,steps);
    }
done:
#if PROPOSAL_WIDTH == 8
    family_end(&family);
    frozen_end(&field);
#endif
    frozen_end(&cells);
    cover_free(&cover);
    free(mem);
    free(mate);
    free(values);
    free(ids);
    free(live);
    return ok;
}
#endif

int polyroots_sweep_propose(int n, const cpx *a, cpx *z) {
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    if (a && z && n >= 320 && n <= (1<<20)) return sweep_propose(n,a,z,1);
#else
    (void)n;
    (void)a;
    (void)z;
#endif
    return 0;
}

#include "sweep_curved.h"
#include "sweep_pairs.h"
#if defined(POLYROOTS_SWEEP)
#include "entry.h"
#endif
