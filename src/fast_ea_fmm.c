#include "fast_ea_fmm.h"
#include "fft.h"
#include "precise.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <float.h>
#include <stdint.h>
#include <limits.h>

#define TWO_PI 6.28318530717958647692528676655900577

static inline cpx fc_add(cpx a, cpx b) { return (cpx){a.re + b.re, a.im + b.im}; }
static inline cpx fc_sub(cpx a, cpx b) { return (cpx){a.re - b.re, a.im - b.im}; }
static inline cpx fc_mul(cpx a, cpx b) {
    return (cpx){a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re};
}
static inline double fc_abs(cpx a) { return hypot(a.re, a.im); }
static inline double fc_abs2(cpx a) { return a.re * a.re + a.im * a.im; }
static inline cpx fc_div(cpx a, cpx b) {
    double ar = fabs(b.re), ai = fabs(b.im);
    if (ar >= ai) {
        double r = b.im / b.re;
        double d = b.re + b.im * r;
        return (cpx){(a.re + a.im * r) / d, (a.im - a.re * r) / d};
    } else {
        double r = b.re / b.im;
        double d = b.im + b.re * r;
        return (cpx){(a.re * r + a.im) / d, (a.im * r - a.re) / d};
    }
}

/* =========================================================================
 * 2. Annular cover with cached Fourier-Taylor grids and scaled Horner evaluation
 *    For the slice-width estimate under the stated sweep hypotheses, see
 *    CertifiedRoots.FastStage2.decoupled_area_packing_shell_bound in Lean.
 *    - Cover build via a monotone Newton-polygon sweep with work guards
 *    - Linear total slice length for fixed choices of B and tau
 *    - Each point uses binary search and either Horner or a Taylor series
 *    - O(n log n) total FFT setup across materialized shells
 * ========================================================================= */
#define MAX_MODES 36
#define CENTRAL_SPAN 26       /* maximum |Re(t)| on a widened central shell */
#define COVER_B_CUT 44.0
#define COVER_TAU_STEP 10.0
#define SHELL_FFT_MIN_L 64
#define SHELL_FFT_SWEEP_HITS 24
#define SHELL_FFT_CUM_HITS 40

typedef struct {
    double s_lo, s_hi;  /* disjoint log-radius interval [s_lo, s_hi] */
    double s0;          /* center log-radius (s_lo + s_hi)/2 */
    int kmin, kmax;     /* active coefficient slice [l_j, u_j] */
    int is_gap;         /* 1 if single-monomial gap ring (kmin == kmax) */
    PreciseSlice precise;
    int precise_first, precise_count;
    int real;           /* pack two real sequences per transform */
    int b_ready;        /* normalized array initialized */
    int materialized;   /* 1 once Fourier-Taylor grids are allocated */
    int cum_hits;       /* cumulative point evaluations in this shell */
    int kc;             /* midpoint index kmin + L/2 */
    double half_L;      /* L / 2 */
    int N;              /* FFT grid size (power of 2) */
    int tilted;         /* Laguerre coordinates on a tapered outer slice */
    int compact;        /* one less FFT stage on a wide ordinary proposal */
    double taper;       /* log upper bound for carrier-normalized inputs */
    int extra;          /* additional modes only for a full central window */
    int batch;           /* groups of four transforms per proposal block */
    int *reverse;        /* bit-reversed folded coefficient indices */
    int M_built;        /* number of Taylor modes already FFT'd (grows lazily) */
    double norm1;       /* ||b||_1 */
    double bnorm;       /* ||b||_2 on this shell */
    double gmax;        /* max_k (g[k] + k*s0) */
    /* Persistent precomputed arrays */
    cpx *b;             /* length L */
    double *bias;         /* correction for the rounded angular center */
    cpx *twiddles;      /* length N */
    double *xk;         /* length L */
    double *xpow;       /* length L (current power xk^M_built) */
    int stride;         /* retained columns per moment with padding */
    cpx *grids;
    cpx *scratch;       /* packed real FFT before removing conjugates */
} CoverShell;

static inline int grid_width(const CoverShell *sh) {
    return ((MAX_MODES + sh->extra + 7)/8)*8;
}

#include "proposal_simd.h"
#include "proposal_scale.h"
#include "precise_packet.h"
#include "proposal_grid.h"

typedef struct {
    CoverShell *shells;
    int num_shells;
    int cap_shells;
    int num_materialized;
    int retry, checking, proposal;
    int h0, h1;
    int *prev_nz;
    int *next_nz;
    double *g;
    int *sweep_hits;
    int *touched;
} AnnularCover;

typedef struct {
    double s_lo, s_hi;
    int kmin, kmax;
    int is_gap;
} RawShell;

static void shell_free(CoverShell *sh) {
    precise_free(&sh->precise);
    free(sh->bias); free(sh->reverse); free(sh->b); free(sh->twiddles); free(sh->xk);
    free(sh->xpow); free(sh->grids); free(sh->scratch);
    memset(sh, 0, sizeof(*sh));
}

static void cover_free(AnnularCover *cov) {
    for (int i = 0; i < cov->num_shells; i++) shell_free(&cov->shells[i]);
    free(cov->shells);
    free(cov->prev_nz);
    free(cov->next_nz);
    free(cov->g);
    free(cov->sweep_hits);
    free(cov->touched);
    memset(cov, 0, sizeof(*cov));
}

static int raw_push(RawShell **arr, int *len, int *cap,
                    double lo, double hi, int first, int last, int gap) {
    if (*len >= *cap) {
        int ncap = (*cap == 0) ? 64 : (*cap * 2);
        RawShell *more = realloc(*arr, (size_t)ncap * sizeof(RawShell));
        if (!more) return 0;
        *arr = more;
        *cap = ncap;
    }
    /* Avoid passing a 32-byte aggregate on the stack on Win64. */
    RawShell *item = *arr + (*len)++;
    item->s_lo = lo; item->s_hi = hi;
    item->kmin = first; item->kmax = last;
    item->is_gap = gap;
    return 1;
}

/* O(log n) active interval I_B(s) on discrete concave g[h0..h1] */
static void active_interval_logn(
    const double *g, int h0, int h1, double s, double B,
    int *l_out, int *u_out, int *kstar_out
) {
    /* Binary search peak k* in [h0, h1]: smallest k with g[k+1] - g[k] < -s */
    int lo = h0, hi = h1;
    while (lo < hi) {
        int mid = lo + ((hi - lo) >> 1);
        if (g[mid + 1] + (double)(mid + 1) * s >= g[mid] + (double)mid * s) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    int ks = lo;
    double M = g[ks] + (double)ks * s;
    double thresh = M - B - 1e-12;

    /* Binary search leftmost active index l in [h0, ks] */
    lo = h0; hi = ks;
    while (lo < hi) {
        int mid = lo + ((hi - lo) >> 1);
        if (g[mid] + (double)mid * s >= thresh) hi = mid;
        else lo = mid + 1;
    }
    int l = lo;

    /* Binary search rightmost active index u in [ks, h1] */
    lo = ks; hi = h1;
    while (lo < hi) {
        int mid = lo + ((hi - lo + 1) >> 1);
        if (g[mid] + (double)mid * s >= thresh) lo = mid;
        else hi = mid - 1;
    }
    int u = lo;

    *l_out = l;
    *u_out = u;
    if (kstar_out) *kstar_out = ks;
}

/* Forward monotone sweep from s_start to +inf in O(n) work. */
static int sweep_forward_raw(
    const double *g, int h0, int h1, double s_start, double B, double tau,
    RawShell **out_arr, int *out_len, int *out_cap
) {
    double s = s_start;
    int l_j, u_left, k_j;
    active_interval_logn(g, h0, h1, s, B, &l_j, &u_left, &k_j);

    size_t remaining = 1024u * (size_t)(h1 - h0 + 1);
    int max_shells_guard = 64 * (h1 - h0 + 1) + 256;
    for (int iter_guard = 0; iter_guard < max_shells_guard; iter_guard++) {
        if (l_j == u_left) {
            if (k_j >= h1) {
                return raw_push(out_arr, out_len, out_cap, s, 1e300, h1, h1, 1);
            }
            double s_next = g[k_j] - g[k_j + 1] - B;
            if (s_next <= s) s_next = s + 1e-12 * (1.0 + fabs(s));
            if (!raw_push(out_arr, out_len, out_cap, s, s_next, k_j, k_j, 1)) return 0;
            s = s_next;
            while (k_j < h1 && g[k_j + 1] + (double)(k_j + 1) * s >= g[k_j] + (double)k_j * s) {
                k_j++;
            }
            double M_cur = g[k_j] + (double)k_j * s;
            while (l_j < k_j && g[l_j] + (double)l_j * s < M_cur - B) {
                l_j++;
            }
            if (u_left < k_j) u_left = k_j;
            while (u_left < h1 && g[u_left + 1] + (double)(u_left + 1) * s >= M_cur - B - 1e-11) {
                u_left++;
            }
            if (u_left == l_j && k_j < h1) u_left = k_j + 1;
            continue;
        }

        /* Non-trivial shell: find minimal u >= u_left with u_B(s + tau / (u - l_j + 1)) <= u */
        int u = u_left;
        while (u < h1) {
            double su = s + tau / (double)(u - l_j + 1);
            if (su > g[u] - g[u + 1]) u++;
            else break;
        }
        double su = s + tau / (double)(u - l_j + 1);
        int k_cur = u;
        while (k_cur > k_j && g[k_cur - 1] + (double)(k_cur - 1) * su > g[k_cur] + (double)k_cur * su) {
            k_cur--;
        }
        while (u < h1) {
            su = s + tau / (double)(u - l_j + 1);
            while (k_cur > k_j && g[k_cur - 1] + (double)(k_cur - 1) * su > g[k_cur] + (double)k_cur * su) {
                k_cur--;
            }
            double M_su = g[k_cur] + (double)k_cur * su;
            if (g[u + 1] + (double)(u + 1) * su < M_su - B) break;
            u++;
        }

        double s_next = s + tau / (double)(u - l_j + 1);
        if (s_next <= s) s_next = s + 1e-12 * (1.0 + fabs(s));
        /* Even in floating point, do not permit a degenerate cover to
         * allocate superlinear storage or silently drop a tail. */
        if (u < l_j || (size_t)(u - l_j + 1) > remaining) return 0;
        remaining -= u - l_j + 1;
        if (!raw_push(out_arr, out_len, out_cap, s, s_next, l_j, u, 0)) return 0;

        /* Advance monotone pointers to s_next */
        s = s_next;
        k_j = k_cur;
        while (k_j < h1 && g[k_j + 1] + (double)(k_j + 1) * s >= g[k_j] + (double)k_j * s) k_j++;
        while (k_j > l_j && g[k_j - 1] + (double)(k_j - 1) * s > g[k_j] + (double)k_j * s) k_j--;
        double M_cur = g[k_j] + (double)k_j * s;
        while (l_j < k_j && g[l_j] + (double)l_j * s < M_cur - B) l_j++;
        u_left = u;
        while (u_left > k_j && g[u_left] + (double)u_left * s < M_cur - B) u_left--;
        while (u_left < h1 && g[u_left + 1] + (double)(u_left + 1) * s >= M_cur - B) u_left++;
    }
    return 0;
}

/* Build the two-sided annular cover of (-inf, +inf) in O(n) time. */
/* The ordinary and retry modes use 0 and 1. This optional proposal
 * uses the retry window and precise values throughout each sweep. */
enum { PRECISE_SWEEP = 2 };

static int cover_build(
    AnnularCover *cov, int n, const double *log_a, int nh, const int *hull,
    int retry, int proposal
) {
    memset(cov, 0, sizeof(*cov));
    cov->g       = (double *)malloc((size_t)(n + 1) * sizeof(double));
    cov->prev_nz = (int *)malloc((size_t)(n + 1) * sizeof(int));
    cov->next_nz = (int *)malloc((size_t)(n + 1) * sizeof(int));

    if (!cov->g || !cov->prev_nz || !cov->next_nz || nh < 2) return 0;
    for (int k = 0; k <= n; k++) cov->g[k] = -1e300;
    int last_nz = -1;
    for (int k = 0; k <= n; k++) {
        cov->prev_nz[k] = last_nz;
        if (log_a[k] > -1e200) last_nz = k;
    }
    int next_idx = -1;
    for (int k = n; k >= 0; k--) {
        cov->next_nz[k] = next_idx;
        if (log_a[k] > -1e200) next_idx = k;
    }

    int h0 = hull[0], h1 = hull[nh - 1];
    cov->h0 = h0;
    cov->h1 = h1;

    for (int e = 0; e < nh - 1; e++) {
        int a = hull[e], b = hull[e + 1];
        double sl = (log_a[b] - log_a[a]) / (double)(b - a);
        for (int k = a; k <= b; k++) {
            cov->g[k] = log_a[a] + sl * (double)(k - a);
        }
    }

    cov->retry = retry;
    cov->proposal = proposal;
    const double B = retry ? 88.0 : COVER_B_CUT;
    const double tau = retry == PRECISE_SWEEP ? 48.0 : proposal ? (retry ? 16.0 : 24.0) : COVER_TAU_STEP;

    /* Start with a shell centered on the unit circle if possible. */
    int l0, u0, ks0;
    active_interval_logn(cov->g, h0, h1, 0.0, B, &l0, &u0, &ks0);
    int has_center = 0, wide = 0;
    double s_minus = 0.0, s_plus = 0.0;
    if (u0 > l0) {
        for (int grow = 0; grow <= n; grow++) {
            double ds = tau / (double)(u0 - l0 + 1);
            int ll, dummy_u, dummy_l, uu;
            active_interval_logn(cov->g, h0, h1, -0.5 * ds, B, &ll, &dummy_u, NULL);
            active_interval_logn(cov->g, h0, h1,  0.5 * ds, B, &dummy_l, &uu, NULL);
            if (ll >= l0 && uu <= u0) break;
            if (ll < l0) l0 = ll;
            if (uu > u0) u0 = uu;
        }
        double half_ds = 0.5 * tau / (double)(u0 - l0 + 1);
        /* The complete window needs no tail estimate. A single
         * wider grid can replace several nearly identical FFTs.
         * Use this only for proposals checked by the global product. */
        wide = proposal && !retry && n >= 4096 && l0 == 0 && u0 == n;
        if (wide) half_ds = (2.*CENTRAL_SPAN)/(n+1.);
        s_minus = -half_ds;
        s_plus  =  half_ds;
        has_center = 1;
    }

    /* Right monotone sweep [s_plus, +inf) */
    RawShell *right = NULL;
    int n_right = 0, cap_right = 0;
    if (!sweep_forward_raw(cov->g, h0, h1, s_plus, B, tau, &right, &n_right, &cap_right)) {
        free(right);
        return 0;
    }

    /* Left monotone sweep (-inf, s_minus] via exact reflection g_rev[k] = g[n - k] */
    double *g_rev = (double *)malloc((size_t)(n + 1) * sizeof(double));
    if (!g_rev) { free(right); return 0; }
    for (int k = 0; k <= n; k++) g_rev[k] = cov->g[n - k];
    RawShell *left_rev = NULL;
    int n_left = 0, cap_left = 0;
    if (!sweep_forward_raw(g_rev, n - h1, n - h0, -s_minus, B, tau, &left_rev, &n_left, &cap_left)) {
        free(g_rev); free(left_rev); free(right);
        return 0;
    }
    free(g_rev);

    int total = n_left + has_center + n_right;
    cov->shells = (CoverShell *)calloc((size_t)total, sizeof(CoverShell));
    cov->sweep_hits = (int *)calloc((size_t)total, sizeof(int));
    cov->touched = (int *)malloc((size_t)total * sizeof(int));
    if (!cov->shells || !cov->sweep_hits || !cov->touched) {
        free(right); free(left_rev);
        return 0;
    }
    cov->num_shells = total;
    cov->cap_shells = total;

    int pos = 0;
    for (int i = n_left - 1; i >= 0; i--) {
        CoverShell *sh = &cov->shells[pos++];
        sh->s_lo   = -left_rev[i].s_hi;
        sh->s_hi   = -left_rev[i].s_lo;
        sh->kmin   = n - left_rev[i].kmax;
        sh->kmax   = n - left_rev[i].kmin;
        sh->is_gap = left_rev[i].is_gap;
        sh->s0     = sh->is_gap ? 0.0 : 0.5 * (sh->s_lo + sh->s_hi);
    }
    if (has_center) {
        CoverShell *sh = &cov->shells[pos++];
        sh->s_lo   = s_minus;
        sh->s_hi   = s_plus;
        sh->kmin   = l0;
        sh->kmax   = u0;
        sh->is_gap = 0;
        sh->s0     = 0.0;
        if (wide) {
            sh->extra = 2*(CENTRAL_SPAN-4);
            sh->precise.extra = (CENTRAL_SPAN-4)*3;
        }
    }
    for (int i = 0; i < n_right; i++) {
        CoverShell *sh = &cov->shells[pos++];
        sh->s_lo   = right[i].s_lo;
        sh->s_hi   = right[i].s_hi;
        sh->kmin   = right[i].kmin;
        sh->kmax   = right[i].kmax;
        sh->is_gap = right[i].is_gap;
        sh->s0     = sh->is_gap ? 0.0 : 0.5 * (sh->s_lo + sh->s_hi);
    }

    free(right);
    free(left_rev);
    return 1;
}

/* O(log(#shells)) <= O(log n) binary search for shell containing s */
static inline int cover_find_shell(const AnnularCover *cov, double s) {
    int lo = 0, hi = cov->num_shells - 1;
    while (lo < hi) {
        int mid = lo + ((hi - lo) >> 1);
        if (s <= cov->shells[mid].s_hi) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

/* Build normalized coefficients once per shell. */
static void shell_prepare_b(
    CoverShell *sh, const cpx *coeffs, const double *log_a, const double *g,
    int proposal
) {
    if (sh->b_ready) return;
    int L = sh->kmax - sh->kmin + 1;
    sh->kc = sh->kmin + (L >> 1);
    sh->half_L = 0.5 * (double)L;

    /* On an outer shell subtract the top index before multiplying by
     * the radius. Otherwise two exponents of order n can lose digits
     * in a difference of order one. Only the heuristic range test
     * needs the original unshifted peak. */
    int anchor = proposal && sh->s0 > 0. ? sh->kmax : 0;
    double gmax = -1e300;
    for (int k = sh->kmin; k <= sh->kmax; k++) {
        double v = g[k] + (double)(k-anchor) * sh->s0;
        if (v > gmax) gmax = v;
    }
    sh->gmax = gmax+anchor*sh->s0;
    int carrier = sh->s0>0. ? sh->kmax : sh->kmin;
    double carrier_shift = (carrier-anchor)*sh->s0-gmax;
    sh->taper = -1e300;

    sh->b = (cpx *)malloc((size_t)L * sizeof(cpx));
    if (!sh->b) return;
    const double LN2 = 0.69314718055994530941723212145818;
    double bnorm2 = 0.0;
    sh->real = 1;

    for (int j = 0; j < L; j++) {
        int k = sh->kmin + j;
        double la = log_a[k];
        if (la <= -1e200) {
            sh->b[j] = (cpx){0.0, 0.0};
            continue;
        }
        double lg = (double)(k-anchor) * sh->s0 - gmax;
        if (proposal && la + carrier_shift > sh->taper) sh->taper = la + carrier_shift;
        if (la + lg < -100.0) {
            sh->b[j] = (cpx){0.0, 0.0};
            continue;
        }
        /* A proposal needs only the 2-norm for the retry heuristic.
         * Form an ordinary multiplier when it fits comfortably. */
        if (proposal && fabs(lg) < 690.) {
            double t = exp(lg);
            cpx b = {coeffs[k].re*t, coeffs[k].im*t};
            sh->b[j] = b;
            if (b.im) sh->real = 0;
            bnorm2 += fc_abs2(b);
            continue;
        }
        /* Split out the exponent before scaling the mantissa. */
        double amax = fmax(fabs(coeffs[k].re), fabs(coeffs[k].im));
        int ec = 0;
        frexp(amax, &ec);
        double mr = ldexp(coeffs[k].re, -ec);
        double mi = ldexp(coeffs[k].im, -ec);
        if (!(lg >= -2000.0 && lg <= 2000.0)) return;
        int m2 = (int)floor(lg / LN2 + 0.5);
        double f = exp(lg - (double)m2 * LN2);
        int etot = ec + m2;
        cpx bj = {ldexp(mr * f, etot), ldexp(mi * f, etot)};
        if (bj.im != 0.0) sh->real = 0;
        sh->b[j] = bj;
        bnorm2 += fc_abs2(bj);
        sh->norm1 += fc_abs(bj);
    }
    sh->bnorm = sqrt(bnorm2);
    sh->b_ready = 1;
}

/* For x=2s0(kc-k)>=0 and t=delta/(2s0+delta), the multiplier
 * exp((k-kc) delta) is exp(-xt/(1-t)). Its coefficients are the
 * Laguerre polynomials of parameter -1. The e^(x/2) bound for a
 * coefficient cancels the radial taper.
 * Only a heuristic range test controls the use of this expansion. */
static int tapered_slice(const CoverShell *sh, int length) {
    double r = fabs(sh->s0), width = length * r;
    return width >= 30. && width < 108. && sh->taper <= 7. && r < .2;
}

/* At grid point w, expand the centered Laurent polynomial as
 *
 *   H(t) = sum_j b_j w^(j-kc) exp((j-kc)t/h),  h = L/2,
 *   t = h (log |z| - s0 + i arg(z/w)).
 *
 * Both H and H' use the same Taylor coefficients. The common scale
 * factor in p and z*p' cancels in the Newton correction. Each Taylor
 * moment is evaluated on its own grid. Frequencies congruent modulo N
 * can be added before the FFT. The standard grid uses L <= 33N/16.
 * The standard cover and the optional wider proposal have different
 * radial extents. Only the former is used for numerical estimates. */
static int shell_materialize_fft(CoverShell *sh, int batch) {
    int L = sh->kmax - sh->kmin + 1;
    int N = 8;
    while (N * 2 + N / 16 < L) N *= 2;
    if (batch && tapered_slice(sh, L)) {
        sh->kc = sh->s0 > 0. ? sh->kmax : sh->kmin;
        sh->tilted = 1;
        double target = TWO_PI / (2. * .56 * fabs(sh->s0));
        N = 32;
        while (N < target) N *= 2;
    } else if (batch && sh->compact && sh->extra && N >= 64) {
        N /= 2;
    }
    sh->N = N;
    /* The angular error of a rounded twiddle is magnified by the
     * frequency span. Retain its first-order phase correction. */
    if (batch) {
        DDC *grid = malloc((size_t)N*sizeof(*grid));
        sh->bias = malloc((size_t)N*sizeof(double));
        sh->twiddles = malloc((size_t)N*sizeof(*sh->twiddles));
        if (!grid || !sh->bias || !sh->twiddles) { free(grid); return 0; }
        precise_twiddles(grid,N);
        for (int k=0;k<N;++k) {
            cpx w = dd_hi(grid[k]);
            sh->twiddles[k] = w;
            sh->bias[k] = w.im*grid[k].re.lo - w.re*grid[k].im.lo;
        }
        free(grid);
    } else sh->twiddles = polyroots_twiddles(N);
    sh->xk = malloc((size_t)L * sizeof(double));
    sh->xpow = malloc((size_t)L * sizeof(double));
    sh->stride = (sh->real ? N/2 : N) + 4;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    if (batch && N >= 32) {
        if (!sh->twiddles || !sh->xk || !sh->xpow) return 0;
        return proposal_grid_start(sh,L);
    }
#else
    (void)batch;
#endif
    if (sh->real) sh->scratch = malloc((size_t)N * sizeof(*sh->scratch));
    sh->grids = malloc((size_t)(MAX_MODES+sh->extra) * sh->stride * sizeof(cpx));
    if (!sh->grids || !sh->twiddles || !sh->xk || !sh->xpow ||
        (sh->real && !sh->scratch)) return 0;
    for (int j = 0; j < L; j++) {
        sh->xk[j] = (sh->kmin + j - sh->kc) / sh->half_L;
        sh->xpow[j] = 1.0;
    }
    sh->materialized = 1;
    return 1;
}

/* For real coefficients the two successive moment arrays are real.
 * Transform them as the real/imaginary parts of a single complex array.
 * The (m+1) factor in the second moment is restored after unpacking. */
static void shell_ensure_modes(CoverShell *sh, int count) {
    int L = sh->kmax - sh->kmin + 1, N = sh->N;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    if (sh->batch) {
        if (sh->M_built < count) proposal_grid_grow(sh,count);
        return;
    }
#endif
    int m = sh->M_built;
    while (m < count) {
        cpx *out = sh->grids + (size_t)m * sh->stride;
        cpx *g = sh->real ? sh->scratch : out;
        memset(g, 0, (size_t)N * sizeof(*g));
        double inv = 1.0 / (m + 1);
        if (sh->real) { /* real rows are always built in pairs */
            double inv_next = 1.0 / (m + 2);
            for (int j = 0; j < L; j++) {
                int idx = (sh->kmin + j - sh->kc) & (N - 1);
                double v = sh->b[j].re * sh->xpow[j];
                g[idx].re += v;
                g[idx].im += v * sh->xk[j];
                sh->xpow[j] *= (sh->xk[j] * inv) * (sh->xk[j] * inv_next);
            }
            polyroots_fft(N, g, sh->twiddles);
            cpx *h = out + sh->stride;
            for (int q = 0; q <= N / 2; q++) {
                int j = (-q) & (N - 1);
                cpx u = g[q], v = g[j];
                cpx a = {0.5 * (u.re + v.re), 0.5 * (u.im - v.im)};
                cpx b = {0.5 * inv * (u.im + v.im), 0.5 * inv * (v.re - u.re)};
                out[q] = a;
                h[q] = b;
            }
            m += 2;
        } else {
            for (int j = 0; j < L; j++) {
                int idx = (sh->kmin + j - sh->kc) & (N - 1);
                g[idx].re += sh->b[j].re * sh->xpow[j];
                g[idx].im += sh->b[j].im * sh->xpow[j];
                sh->xpow[j] *= sh->xk[j] * inv;
            }
            polyroots_fft(N, g, sh->twiddles);
            m++;
        }
    }
    sh->M_built = m;
    if (m == MAX_MODES+sh->extra && sh->xk) {
        /* No future promotion can require these coefficient arrays. */
        free(sh->scratch); sh->scratch = NULL;
        free(sh->xk); sh->xk = NULL;
        free(sh->xpow); sh->xpow = NULL;
        free(sh->b); sh->b = NULL;
    }
}

/* Only an initial angular sector index. The angle for the local
 * Taylor polynomial itself is computed against its actual twiddle.
 * Approximate atan(sqrt(t))/sqrt(t) on the first half-octant using
 * degree six Chebyshev interpolation. */
static inline double proposal_phase(cpx z, double r) {
    double x = fabs(z.re), y = fabs(z.im);
    if (!(r > 0x1p-200 && r < 0x1p200)) return atan2(z.im,z.re);
    double u = x >= y ? y/(x+r) : x/(y+r), t = u*u;
    double phi = 2.*u*(0.9999999999783992 + t*(-0.33333332097617846 +
        t*(0.19999883857072315 + t*(-0.14281588785241553 +
        t*(0.11040489367853096 + t*(-0.08456193618332734 + t*0.04707349575122414))))));
    if (y > x) phi = TWO_PI*.25 - phi;
    if (z.re < 0) phi = TWO_PI*.5 - phi;
    return copysign(phi,z.im);
}

static inline double short_angle(double cross, double dot) {
    if (!(dot>0 && fabs(cross)<.02*dot)) return atan2(cross,dot);
    double u = cross/dot, t = u*u;
    return u*(1.+t*(-1./3+t*(1./5+t*(-1./7+t/9.))));
}

static inline double proposal_abs(cpx z) {
    double a = fc_abs2(z);
    return (a >= 0x1p-900 && a <= 0x1p900) ? sqrt(a) : fc_abs(z);
}

static inline double half_log(double x, int proposal) {
    if (!proposal || !(fabs(x)<.02)) return .5*log1p(x);
    double y = x/(2.+x), t = y*y;
    return y*(1.+t*(1./3+t*(1./5+t*(1./7+t/9.))));
}

#if defined(POLYROOTS_HAVE_PROPOSAL_SIMD)
#define GRID_PACK (PROPOSAL_WIDTH / 2)
static inline ProposalVec grid_pair(ProposalVec p) {
#if PROPOSAL_WIDTH == 8
    return _mm512_permute_pd(p, 0x55);
#else
    return _mm256_permute_pd(p, 0x5);
#endif
}
static inline ProposalVec grid_madd(ProposalVec a, ProposalVec x, ProposalVec y, ProposalVec b) {
    return prop_fma(y, grid_pair(a), prop_fma(x, a, b));
}

static inline void grid_eval(const cpx *g, int m, cpx t, cpx *v, cpx *d) {
    /* Evaluate the Taylor polynomial in 2 or 4 interleaved columns
     * Q_j(t^W). Recover the derivative without dividing by t. */
    cpx h = fc_mul(t, t), dw = {2. * t.re, 2. * t.im};
#if PROPOSAL_WIDTH == 8
    dw = fc_mul(h, (cpx){4. * t.re, 4. * t.im});
    h = fc_mul(h, h);
#endif
    ProposalVec x = prop_fill(h.re);
#if PROPOSAL_WIDTH == 8
    ProposalVec y = _mm512_setr_pd(-h.im, h.im, -h.im, h.im, -h.im, h.im, -h.im, h.im);
#else
    ProposalVec y = _mm256_setr_pd(-h.im, h.im, -h.im, h.im);
#endif
    ProposalVec p, dp = prop_fill(0.);
    memcpy(&p, g + m - GRID_PACK, sizeof(p));
    for (int k = m - 2 * GRID_PACK; k >= 0; k -= GRID_PACK) {
        ProposalVec a;
        memcpy(&a, g + k, sizeof(a));
        dp = grid_madd(dp, x, y, p);
        p = grid_madd(p, x, y, a);
    }
    /* Extract lanes directly. In GCC 13 on Win64 a whole-register
     * memcpy to a local cpx array can become an aligned AVX-512
     * stack store even though the ABI guarantees only 16 bytes. */
    int last = PROPOSAL_WIDTH - 2;
    cpx u = {p[last], p[last + 1]}, r = fc_mul((cpx){dp[last], dp[last + 1]}, dw);
    for (int k = last - 2; k >= 0; k -= 2) {
        cpx a = {p[k], p[k + 1]}, b = {dp[k], dp[k + 1]};
        r = fc_add(fc_add(fc_mul(t, r), u), fc_mul(dw, b));
        u = fc_add(fc_mul(t, u), a);
    }
    *v = u;
    *d = r;
}
#endif

static void shell_eval_point(const CoverShell *sh, int n, int M, cpx z, double s, double th,
                             int proposal, cpx *pv_out, cpx *zdpv_out, double *ebnd_out,
                             double *debnd_out) {
    int N = sh->N;
    int q = (int)floor(th * (N / TWO_PI) + 0.5) & (N - 1);
    cpx w = sh->twiddles[q];
    /* Avoid subtracting two large angles before multiplying by L. */
    double cross = z.im * w.re - z.re * w.im;
    double dot = z.re * w.re + z.im * w.im;
    double angle;
    if (sh->bias) {
        double t = z.re * w.im;
        cross = polyroots_product_difference(z.im, w.re, t) - polyroots_product_error(z.re, w.im, t);
        angle = short_angle(cross, dot) + sh->bias[q];
    } else
        angle = proposal ? short_angle(cross, dot) : atan2(cross, dot);
    cpx t = {sh->half_L * (s - sh->s0), sh->half_L * angle};
    cpx dt = {0, 0};
    if (sh->tilted) {
        t = fc_div((cpx){s - sh->s0, angle}, (cpx){s + sh->s0, angle});
        cpx v = {1. - t.re, -t.im};
        dt = fc_mul(v, v);
        dt.re *= .5 / sh->s0;
        dt.im *= .5 / sh->s0;
    }
    /* The common series includes more terms than necessary for most
     * points near its center. Only visit the needed prefix. */
    if (sh->extra && fabs(t.re) > 4.) {
        int more = (int)fmin(fabs(t.re) - 3., CENTRAL_SPAN) * 2;
        M += more < sh->extra ? more : sh->extra;
    }
    int reflected = sh->real && q > N / 2;
    if (reflected) {
        q = N - q;
        t.im = -t.im;
    }
    int step = sh->batch ? 1 : sh->stride;
    const cpx *g = sh->grids + (sh->batch ? (size_t)q * grid_width(sh) : (size_t)q);
    cpx p, dp;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    if (sh->batch) {
        int count = (M + GRID_PACK - 1) & -GRID_PACK;
        grid_eval(g, count, t, &p, &dp);
    } else
#endif
    {
        p = g[(size_t)(M - 1) * step];
        dp = (cpx){0., 0.};
        for (int m = M - 2; m >= 0; m--) {
            dp = fc_add(fc_mul(dp, t), p);
            p = fc_add(fc_mul(p, t), g[(size_t)m * step]);
        }
    }
    if (reflected) {
        p.im = -p.im;
        dp.im = -dp.im;
    }
    *pv_out = p;
    if (sh->tilted) {
        dp = fc_mul(dp, dt);
        *zdpv_out = (cpx){sh->kc * p.re + dp.re, sh->kc * p.im + dp.im};
    } else
        *zdpv_out = (cpx){sh->kc * p.re + sh->half_L * dp.re, sh->kc * p.im + sh->half_L * dp.im};

    /* Working error estimates, not directed-rounding enclosures.
     * For hot shells |t| < 4.1 in exact arithmetic. Bound the omitted exponential series
     * and its derivative by geometric majorants, using ||b||_1. */
    *ebnd_out = *debnd_out = 0;
    if (!proposal && M == MAX_MODES) {
        double r = fc_abs(t);
        double next = 1.0;
        for (int m = 1; m < M; m++) next *= r / m;
        double trunc_d = sh->norm1 * next / (1.0 - r / M);
        double trunc_p = trunc_d * r / M;
        double tail = (n + 1.0) * 7.8e-20 * exp(fabs(t.re)) * sh->bnorm;
        double fft = (1.5 * log2((double)N) + 5.0) * DBL_EPSILON * exp(fabs(t.re)) * sh->bnorm;
        *ebnd_out = fft + trunc_p + tail;
        *debnd_out = (sh->kmax + 1.0) * (fft + trunc_p) + sh->half_L * trunc_d + n * tail;
    }
}

/* Scaled Horner in the direction with multiplier of modulus <= 1. */
static void eval_slice_horner(
    const CoverShell *sh, int n, double s, double th,
    cpx *pv_out, cpx *zdpv_out, double *ebnd_out, double *debnd_out
) {
    const double eps = 2.220446049250313e-16;
    int L = sh->kmax - sh->kmin + 1;
    double ds = s - sh->s0;

    if (ds <= 0.0) {
        double r = exp(ds);
        cpx w = {r * cos(th), r * sin(th)};
        cpx p = sh->b[L - 1];
        cpx dp = {0.0, 0.0};
        double bp = sh->norm1;
        for (int j = L - 2; j >= 0; j--) {
            dp = fc_add(fc_mul(dp, w), p);
            p  = fc_add(fc_mul(p, w), sh->b[j]);
        }
        cpx wdp = fc_mul(w, dp);
        cpx zdp = {
            (double)sh->kmin * p.re + wdp.re,
            (double)sh->kmin * p.im + wdp.im
        };
        *pv_out = p;
        *zdpv_out = zdp;
        double tail = (double)(n + 1) * 7.8e-20 * bp;
        *ebnd_out = (double)(2 * L + 4) * eps * bp + tail;
        *debnd_out = (double)(2 * L + 6) * eps * ((double)sh->kmax + 1.0) * bp + (double)n * tail;
    } else {
        double r = exp(-ds);
        cpx v = {r * cos(th), -r * sin(th)};
        cpx q = sh->b[0];
        cpx dq = {0.0, 0.0};
        double bq = sh->norm1;
        for (int j = 1; j < L; j++) {
            dq = fc_add(fc_mul(dq, v), q);
            q  = fc_add(fc_mul(q, v), sh->b[j]);
        }
        cpx vdq = fc_mul(v, dq);
        cpx zdp = {
            (double)sh->kmax * q.re - vdq.re,
            (double)sh->kmax * q.im - vdq.im
        };
        *pv_out = q;
        *zdpv_out = zdp;
        double tail = (double)(n + 1) * 7.8e-20 * bq;
        *ebnd_out = (double)(2 * L + 4) * eps * bq + tail;
        *debnd_out = (double)(2 * L + 6) * eps * ((double)sh->kmax + 1.0) * bq + (double)n * tail;
    }
}

/* Keep the dominant term and its nearest nonzero neighbors in a gap. */
static void eval_gap_point(
    const AnnularCover *cov, const CoverShell *sh, int n,
    const cpx *coeffs, const double *log_a, double s, double th,
    cpx *pv_out, cpx *zdpv_out, double *ebnd_out, double *debnd_out
) {
    const double eps = 2.220446049250313e-16;
    int ks = sh->kmin;
    int idxs[3] = {cov->prev_nz[ks], ks, cov->next_nz[ks]};
    double ref_lg = log_a[ks] + (double)ks * s;
    cpx p = {0.0, 0.0}, zdp = {0.0, 0.0};
    double bp = 0.0, bdp = 0.0;
    for (int t = 0; t < 3; t++) {
        int k = idxs[t];
        if (k < 0 || log_a[k] <= -1e200) continue;
        double d_lg = (log_a[k] + (double)k * s) - ref_lg;
        if (d_lg < -700.0) continue;
        double mag = (k == ks) ? 1.0 : exp(d_lg);
        double aabs = fc_abs(coeffs[k]);
        cpx dir = (aabs > 0.0) ? (cpx){coeffs[k].re / aabs, coeffs[k].im / aabs} : (cpx){1.0, 0.0};
        double ang = (double)(k - ks) * th;
        cpx rot = {cos(ang), sin(ang)};
        cpx term = fc_mul(dir, rot);
        term.re *= mag; term.im *= mag;
        p.re += term.re; p.im += term.im;
        zdp.re += (double)k * term.re; zdp.im += (double)k * term.im;
        bp += mag;
        bdp += (double)k * mag;
    }

    *pv_out = p;
    *zdpv_out = zdp;
    double tail = (double)(n + 1) * 7.8e-20 * bp;
    *ebnd_out = 16.0 * eps * bp + tail;
    *debnd_out = 16.0 * eps * (bdp + bp) + (double)n * tail;
}

/*
 * Use the annular cover to evaluate p(z_i) and z_i*p'(z_i) at all active points.
 *  - O(log n) binary search assigns every point to its disjoint shell
 *  - Gap rings: O(1) three-term approximation
 *  - Tiny (L <= 64) or sparse (limited cumulative hits) shells: O(L_j) scaled slice-Horner
 *    (total sparse work across entire solve <= SHELL_FFT_CUM_HITS * sum_j L_j = O(n))
 *  - Hot shells (L > 64 and sufficient hits): persistent Fourier-Taylor
 *    (linear total slice length gives O(n log n) FFT setup at fixed cutoffs)
 */
static int eval_active_cover(
    int n, const cpx *coeffs, const double *log_a, AnnularCover *cov,
    int n_act, const int *active, const cpx *z, int M_modes,
    cpx *pval, cpx *zdpval, double *ebnd, double *debnd
) {
    int *pt_sh   = (int *)malloc((size_t)n_act * sizeof(int));
    double *pt_s = (double *)malloc((size_t)n_act * sizeof(double));
    double *pt_th = (double *)malloc((size_t)n_act * sizeof(double));
    int n_touched = 0;
    /* Keep the ordinary value-error contribution below a fixed
     * fraction of the large-n envelope budget. Escalate evaluation
     * precision where needed, without relaxing the acceptance test. */
    double check_tol = fmin(8e-14, 4e-5 / (n*sqrt((double)n)));
    if (!pt_sh || !pt_s || !pt_th) goto fail;

    for (int a = 0; a < n_act; a++) {
        int i = active[a];
        double r = cov->proposal ? proposal_abs(z[i]) : fc_abs(z[i]);
        if (!isfinite(r)) goto fail;
        double s;
        if (r > 0.8 && r < 1.25) {
            double x = fabs(z[i].re), y = fabs(z[i].im);
            if (x < y) { double tmp = x; x = y; y = tmp; }
            double yy = y * y;
            double h = polyroots_product_difference(x, x, 1.0 - yy)
                       + (yy - (1.0 + (yy - 1.0))) + polyroots_product_error(y, y, yy);
            s = half_log(h,cov->proposal);
        } else {
            s = (r > 0.0) ? log(r) : -745.0;
        }
        int sid = cover_find_shell(cov, s);
        double th = cov->proposal && cov->shells[sid].materialized ?
                       proposal_phase(z[i],r) : atan2(z[i].im,z[i].re);
        if (th < 0.0) th += TWO_PI;
        pt_s[a] = s;
        pt_th[a] = th;
        pt_sh[a] = sid;
        if (cov->sweep_hits[sid] == 0) {
            cov->touched[n_touched++] = sid;
        }
        cov->sweep_hits[sid]++;
    }

    /* Promote ONLY touched hot shells lazily and extend FFT modes incrementally */
    for (int t = 0; t < n_touched; t++) {
        int sid = cov->touched[t];
        int hits = cov->sweep_hits[sid];
        cov->sweep_hits[sid] = 0;
        CoverShell *sh = &cov->shells[sid];
        if (sh->is_gap) continue;
        sh->cum_hits += hits;
        sh->precise_first = -1;
        sh->precise_count = 0;
        int L = sh->kmax - sh->kmin + 1;
        if (!sh->b_ready) {
            shell_prepare_b(sh, coeffs, log_a, cov->g, cov->proposal);
            if (!sh->b_ready) goto fail;
        }
        if (cov->retry == PRECISE_SWEEP) continue;
        int batch = 0;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
        batch = cov->proposal && !cov->retry;
#endif
        int lag_cut = batch && tapered_slice(sh, L) ? 24 : 224;
        if (!sh->materialized && L > SHELL_FFT_MIN_L &&
            (hits >= (batch ? lag_cut : SHELL_FFT_SWEEP_HITS) ||
             sh->cum_hits >= (batch ? 2 * lag_cut : SHELL_FFT_CUM_HITS))) {
            if (!shell_materialize_fft(sh, batch)) {
                goto fail;
            }
            cov->num_materialized++;
        }
        if (sh->materialized) {
            shell_ensure_modes(sh, M_modes+sh->extra);
        }
    }

#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    if (cov->proposal && !cov->retry) {
        /* Each shell is visited once. Reuse the list field for the
         * subsequent derivative test. Exclude unbounded outer shells. */
        for (int a = 0; a < n_act; ++a) {
            CoverShell *sh = &cov->shells[pt_sh[a]];
            int len = sh->kmax-sh->kmin+1;
            if (!sh->is_gap && !sh->materialized && len >= 17 &&
                fabs(sh->s0) < 600. && len*fabs(pt_s[a]-sh->s0) < 32.) {
                pt_sh[a] = -2-sh->precise_first;
                sh->precise_first = a;
            }
        }
        for (int j = 0; j < n_touched; ++j) {
            CoverShell *sh = &cov->shells[cov->touched[j]];
            if (!sh->is_gap && sh->precise_first >= 0) {
                proposal_horner(sh,cov->touched[j],sh->precise_first,active,pt_sh,z,pval,zdpval);
                sh->precise_first = -1;
            }
        }
    }
#endif

    /* Evaluate the remaining active points in their chosen shells.
     * A small update made with a small derivative can freeze a point
     * long before it is accurate. Re-evaluate those points against the
     * input coefficients before the first permitted freeze. */
    int sensitive = cov->proposal && !cov->retry && M_modes == MAX_MODES;
    for (int a = 0; a < n_act; a++) {
        int i = active[a];
        int sid = pt_sh[a];
        if (sid < 0 && !sensitive) continue;
        CoverShell *sh = &cov->shells[sid < 0 ? -1-sid : sid];
        if (cov->retry == PRECISE_SWEEP && !sh->is_gap) {
            pt_sh[a] = sh->precise_first;
            sh->precise_first = a;
            ++sh->precise_count;
            continue;
        }
        if (sid < 0) {
            /* Correct the small change of evaluation point from the
             * rounded reciprocal radius and the two products. Only
             * the numerator affects the last update to first order. */
            if (sh->s0 && fabs(sh->s0) < .25 && fabs(pt_s[a]) < .5) {
                double g = exp(-sh->s0);
                double e = expm1(-sh->s0) - (g - 1.);
                cpx u = {z[i].re * g, z[i].im * g};
                cpx shift = {polyroots_product_error(z[i].re, g, u.re) + z[i].re * e,
                             polyroots_product_error(z[i].im, g, u.im) + z[i].im * e};
                cpx dp = {zdpval[i].re - sh->kmin * pval[i].re,
                          zdpval[i].im - sh->kmin * pval[i].im};
                pval[i] = fc_add(pval[i], fc_mul(dp, fc_div(shift, u)));
            }
        } else if (sh->is_gap) {
            eval_gap_point(cov, sh, n, coeffs, log_a, pt_s[a], pt_th[a],
                           &pval[i], &zdpval[i], &ebnd[i], &debnd[i]);
        } else if (sh->materialized) {
            int M_use = (M_modes <= sh->M_built) ? M_modes : sh->M_built;
            shell_eval_point(sh, n, M_use, z[i], pt_s[a], pt_th[a], cov->proposal,
                             &pval[i], &zdpval[i], &ebnd[i], &debnd[i]);
        } else {
            eval_slice_horner(sh, n, pt_s[a], pt_th[a],
                              &pval[i], &zdpval[i], &ebnd[i], &debnd[i]);
        }
        if ((cov->retry || sensitive) && !sh->is_gap) {
            int L = sh->kmax - sh->kmin + 1;
            double limit = (sensitive && n >= 1024 ? 2.e-5 : 1.e-4) * L * sh->bnorm;
            int promote;
            if (sensitive) {
                /* The vector Horner path has no centered radial
                 * normalization. Allow for it near the threshold.
                 * Large Newton steps can still use ordinary precision. */
                double d2 = fc_abs2(zdpval[i]);
                /* A centered exponential series grows toward both
                 * edges. Apply the same radial scale to both tests
                 * to prevent alternating precision on weak clusters. */
                if (sh->extra && fabs(pt_s[a])*sh->half_L > 4.) {
                    double x = fabs(pt_s[a])*sh->half_L;
                    limit *= exp(x)/sqrt(1+4*x);
                }
                if (d2 >= 1024.*limit*limit) continue;
                double dp = sqrt(d2);
                if (sid < 0 && pt_s[a] > sh->s0)
                    limit *= exp(0.5*L*(pt_s[a]-sh->s0));
                double weak = sh->extra ? 5.e-6*limit : 1.e-10*L*sh->bnorm;
                promote = dp < limit && (fc_abs(pval[i]) < 0.25*dp/n || dp < weak);
            } else {
                double dp = fc_abs(zdpval[i]);
                promote = dp < limit || (cov->checking && ebnd[i] * L > dp * n * check_tol);
            }
            if (promote) {
                /* Shell assignment is consumed. Reuse the array for
                 * the linked list of targets needing higher precision. */
                pt_sh[a] = sh->precise_first;
                sh->precise_first = a;
                sh->precise_count++;
            }
        }
    }
    if (cov->retry || sensitive) {
        for (int j = 0; j < n_touched; j++) {
            CoverShell *sh = &cov->shells[cov->touched[j]];
            if (!sh->precise_count) continue;
            int L = sh->kmax - sh->kmin + 1;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
            /* Bound the number of direct evaluations per shell. Outside
             * a modest dynamic range use the scaled double-double path. */
            if (cov->retry != PRECISE_SWEEP && cov->proposal && L >= 24 && !sh->precise.grid &&
                sh->precise.hits + sh->precise_count < 512 &&
                L*fabs(sh->s0) < 128. && fabs(sh->gmax-sh->kmin*sh->s0) < 160.) {
                int a = sh->precise_first;
                while (a >= 0 && L*fabs(pt_s[a]) <= 160.) a = pt_sh[a];
                if (a < 0) {
                    for (a = sh->precise_first; a >= 0; a = pt_sh[a]) {
                        int i = active[a];
                        /* Suppress truncation noise in the small value.
                         * Expand by at most one window on either side.
                         * Even with padding, direct work stays O(L). */
                        int lo = sh->kmin, hi = sh->kmax;
                        if (sensitive && 3.*L*fabs(pt_s[a]) <= 320.) {
                            lo = lo < L ? 0 : lo-L;
                            hi = hi > n-L ? n : hi+L;
                        }
                        proposal_compensated(hi-lo+1,lo,coeffs+lo,z[i],pval+i,zdpval+i);
                    }
                    sh->precise.hits += sh->precise_count;
                    continue;
                }
            }
#endif
            /* A small numerator can be dominated by the omitted tail
             * even when the window misses only one coefficient.
             * Extend toward the weak end. The same window is used by
             * all later calls for this slice, including its grid. */
            int first = sh->kmin;
            if (sensitive) {
                int padding = L/2;
                if (sh->s0 > 0.) {
                    int extra = first < padding ? first : padding;
                    L += extra;
                    first -= extra;
                } else {
                    int extra = n-sh->kmax;
                    L += extra < padding ? extra : padding;
                }
            }
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
            if (cov->retry == PRECISE_SWEEP && !sh->precise.grid &&
                (L <= 2048 || sh->precise.hits + sh->precise_count < 2048) &&
                tilt_batch(first,L,sh->s0,sh->gmax,coeffs+first,sh->precise_first,
                           pt_sh,active,z,pval,zdpval)) {
                sh->precise.hits += sh->precise_count;
                continue;
            }
#endif
            sh->precise.batch = cov->proposal;
            if (!precise_batch(&sh->precise, L, coeffs + first, sh->s0,
                               sh->precise_count, sh->precise_first, pt_sh, pt_th)) goto fail;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
            if (cov->proposal && sh->precise.grid && sh->precise_count>=PROPOSAL_WIDTH) {
                if (!proposal_packet(&sh->precise,L,first,coeffs+first,sh->s0,active,
                                     sh->precise_first,pt_sh,pt_th,z,pval,zdpval,n)) goto fail;
                continue;
            }
#endif
            for (int a = sh->precise_first; a >= 0; a = pt_sh[a]) {
                int i = active[a];
                if (!precise_eval(&sh->precise, L, first, coeffs + first,
                                  sh->s0, z[i], pt_th[a], &pval[i], &zdpval[i],
                                  &ebnd[i], &debnd[i], n)) goto fail;
            }
        }
    }

    free(pt_sh);
    free(pt_s);
    free(pt_th);
    return 1;
fail:
    free(pt_sh); free(pt_s); free(pt_th);
    return 0;
}

/* =========================================================================
 * 3. 2D Complex-Analytic Cauchy Fast Multipole Method (FMM)
 *    Optimized with active-target skipping (only evaluate L2P/P2P for active targets!)
 * ========================================================================= */
#define FMM_LEAF_MAX 32
#define FMM_MAX_P 12

typedef struct {
    double cx, cy, h;
    int start, count;
    int active_count;   /* number of active target points inside this box! */
    int child[4];
    int is_leaf;
    cpx M[FMM_MAX_P];
    cpx L[FMM_MAX_P];
    double w_sum;
    double pos_L, count_L;
} FMMNode;

typedef struct {
    FMMNode *nodes;
    int num_nodes, cap_nodes;
    int crowded;
    uint64_t visits_left;
    int *perm, *scratch;
    const cpx *z;
    const unsigned char *is_active;
    const double *w_pos;
    int P, proposal;
    double *x, *y;       /* optional packed positions in tree order */
    double binom[2 * FMM_MAX_P][FMM_MAX_P];
} FMMTree;

static int fmm_alloc_node(FMMTree *tr) {
    if (tr->num_nodes >= tr->cap_nodes) {
        tr->cap_nodes = (tr->cap_nodes == 0) ? 256 : (tr->cap_nodes * 2);
        FMMNode *more = realloc(tr->nodes, (size_t)tr->cap_nodes * sizeof(FMMNode));
        if (!more) { tr->crowded = 1; return -1; }
        tr->nodes = more;
    }
    int id = tr->num_nodes++;
    memset(&tr->nodes[id], 0, sizeof(FMMNode));
    tr->nodes[id].child[0] = tr->nodes[id].child[1] = -1;
    tr->nodes[id].child[2] = tr->nodes[id].child[3] = -1;
    return id;
}

static void fmm_build_rec(FMMTree *tr, int nid, int depth, double h_min) {
    FMMNode *nd = &tr->nodes[nid];
    /* A depth-limited tree alone does not bound the cost of near pairs.
     * Decline an unresolved crowded leaf before any all-pairs work. */
    int leaf_limit = tr->proposal ? 64 : FMM_LEAF_MAX;
    if (nd->count <= leaf_limit || depth >= 50 || nd->h <= h_min) {
        if (nd->count > 2*leaf_limit) tr->crowded = 1;
        nd->is_leaf = 1;
        return;
    }
    double cx = nd->cx, cy = nd->cy, ch = 0.5 * nd->h;
    int start = nd->start, count = nd->count;
    int qcnt[4] = {0, 0, 0, 0};
    for (int i = start; i < start + count; i++) {
        cpx p = tr->z[tr->perm[i]];
        int q = ((p.re >= cx) ? 1 : 0) | ((p.im >= cy) ? 2 : 0);
        qcnt[q]++;
    }
    int qoff[4] = {start, start + qcnt[0], start + qcnt[0] + qcnt[1], start + qcnt[0] + qcnt[1] + qcnt[2]};
    int *tmp = tr->scratch;
    int qpos[4] = {0, qcnt[0], qcnt[0] + qcnt[1], qcnt[0] + qcnt[1] + qcnt[2]};
    for (int i = start; i < start + count; i++) {
        int id = tr->perm[i];
        cpx p = tr->z[id];
        int q = ((p.re >= cx) ? 1 : 0) | ((p.im >= cy) ? 2 : 0);
        tmp[qpos[q]++] = id;
    }
    memcpy(tr->perm + start, tmp, (size_t)count * sizeof(int));

    for (int q = 0; q < 4; q++) {
        if (qcnt[q] == 0) continue;
        int cid = fmm_alloc_node(tr);
        if (cid < 0) return;
        tr->nodes[nid].child[q] = cid;
        tr->nodes[cid].cx = cx + ((q & 1) ? ch : -ch);
        tr->nodes[cid].cy = cy + ((q & 2) ? ch : -ch);
        tr->nodes[cid].h  = ch;
        tr->nodes[cid].start = qoff[q];
        tr->nodes[cid].count = qcnt[q];
        fmm_build_rec(tr, cid, depth + 1, h_min);
        if (tr->crowded) return;
    }
}

/* Normalized upward pass with M[k] = sum_j ((z_j - c) / h)^k. */
static void fmm_upward(FMMTree *tr, int nid) {
    FMMNode *nd = &tr->nodes[nid];
    int P = tr->P;
    double inv_h = 1.0 / nd->h;
    if (nd->is_leaf) {
        double cx = nd->cx, cy = nd->cy;
        double ws = 0.0;
        int acnt = 0;
        for (int i = nd->start; i < nd->start + nd->count; i++) {
            int id = tr->perm[i];
            if (!tr->is_active || tr->is_active[id]) acnt++;
            cpx dz = {(tr->z[id].re - cx) * inv_h, (tr->z[id].im - cy) * inv_h};
            cpx pw = {1.0, 0.0};
            for (int k = 0; k < P; k++) {
                nd->M[k].re += pw.re;
                nd->M[k].im += pw.im;
                pw = fc_mul(pw, dz);
            }
            if (tr->w_pos) ws += tr->w_pos[id];
        }
        nd->w_sum = ws;
        nd->active_count = acnt;
        return;
    }
    double ws = 0.0;
    int acnt = 0;
    for (int q = 0; q < 4; q++) {
        int cid = nd->child[q];
        if (cid < 0) continue;
        fmm_upward(tr, cid);
        FMMNode *ch = &tr->nodes[cid];
        ws += ch->w_sum;
        acnt += ch->active_count;
        cpx dc = {(ch->cx - nd->cx) * inv_h, (ch->cy - nd->cy) * inv_h};
        double hratio = ch->h * inv_h; /* 0.5 */
        cpx dpow[FMM_MAX_P];
        double hrpow[FMM_MAX_P];
        dpow[0] = (cpx){1.0, 0.0};
        hrpow[0] = 1.0;
        for (int k = 1; k < P; k++) {
            dpow[k] = fc_mul(dpow[k - 1], dc);
            hrpow[k] = hrpow[k - 1] * hratio;
        }
        for (int k = 0; k < P; k++) {
            double sr = 0.0, si = 0.0;
            for (int j = 0; j <= k; j++) {
                double c = tr->binom[k][j] * hrpow[j];
                cpx pr = fc_mul(dpow[k - j], ch->M[j]);
                sr += c * pr.re;
                si += c * pr.im;
            }
            nd->M[k].re += sr;
            nd->M[k].im += si;
        }
    }
    nd->w_sum = ws;
    nd->active_count = acnt;
}

static void fmm_interact(FMMTree *tr, int a_id, int b_id, cpx *S_out, double *sigma_out) {
    /* Work guard also covers geometrically degenerate trees, including
     * coincident centers after rounding. A failed pass is discarded. */
    if (!tr->visits_left) { tr->crowded = 1; return; }
    tr->visits_left--;
    FMMNode *A = &tr->nodes[a_id];
    if (A->active_count == 0) return; /* Skip converged target boxes! */
    FMMNode *B = &tr->nodes[b_id];
    double dx = A->cx - B->cx;
    double dy = A->cy - B->cy;
    double d = tr->proposal ? sqrt(dx*dx+dy*dy) : hypot(dx,dy);
    double rA = 1.4142135623730951 * A->h;
    double rB = 1.4142135623730951 * B->h;

    double separation = sigma_out ? 1.75 : (tr->proposal ? 1.9 : 2.05);
    if (a_id != b_id && d >= separation * (rA + rB) && d > 0.0) {
        if (sigma_out) {
            double inv_gap = 1.0 / (d - rA - rB);
            A->pos_L += B->w_sum * inv_gap;
            A->count_L += B->count * inv_gap;
            return;
        }
        /* Expand in hA/D and hB/D only for separated boxes. */
        int P = tr->P;
        cpx invD = fc_div((cpx){1.0, 0.0}, (cpx){dx, dy});
        cpx qA = {A->h * invD.re, A->h * invD.im};
        cpx qB = {B->h * invD.re, B->h * invD.im};
        cpx qApow[FMM_MAX_P], qBpow[FMM_MAX_P];
        qApow[0] = invD; /* includes the single leading 1/D factor */
        qBpow[0] = (cpx){1.0, 0.0};
        for (int k = 1; k < P; k++) {
            qApow[k] = fc_mul(qApow[k - 1], qA);
            qBpow[k] = fc_mul(qBpow[k - 1], qB);
        }
        cpx BM_scaled[FMM_MAX_P];
        for (int k = 0; k < P; k++) BM_scaled[k] = fc_mul(B->M[k], qBpow[k]);

        double sgn = 1.0;
        for (int l = 0; l < P; l++) {
            double sr = 0.0, si = 0.0;
            for (int k = 0; k < P; k++) {
                double c = tr->binom[l + k][k];
                sr += c * BM_scaled[k].re;
                si += c * BM_scaled[k].im;
            }
            cpx term = fc_mul(qApow[l], (cpx){sgn * sr, sgn * si});
            A->L[l].re += term.re;
            A->L[l].im += term.im;
            sgn = -sgn;
        }
        return;
    }

    if (A->is_leaf && B->is_leaf) {
        for (int i = A->start; i < A->start + A->count; i++) {
            int ii = tr->perm[i];
            if (tr->is_active && !tr->is_active[ii]) continue;
            cpx zi = tr->z[ii];
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
            if (tr->x) {
                cpx t = proposal_near(B->count,tr->x+B->start,tr->y+B->start,zi);
                S_out[ii] = fc_add(S_out[ii],t);
                continue;
            }
#endif
            double sr = 0.0, si = 0.0, sig = 0.0;
            for (int j = B->start; j < B->start + B->count; j++) {
                if (a_id == b_id && i == j) continue;
                int jj = tr->perm[j];
                double dr = zi.re - tr->z[jj].re;
                double di = zi.im - tr->z[jj].im;
                double d2 = dr * dr + di * di;
                if (d2 > 0.0) {
                    if (sigma_out) {
                        double gap = isfinite(d2) ? sqrt(d2) : hypot(dr, di);
                        if (!isfinite(gap)) { tr->crowded = 1; return; }
                        sig += (tr->w_pos[ii] + tr->w_pos[jj]) / gap;
                    } else {
                        double inv = 1.0 / d2;
                        sr += dr * inv;
                        si -= di * inv;
                    }
                } else if (sigma_out) {
                    sig = 1e300;
                }
            }
            S_out[ii].re += sr;
            S_out[ii].im += si;
            if (sigma_out) sigma_out[ii] += sig;
        }
        return;
    }

    if (a_id == b_id) {
        for (int q1 = 0; q1 < 4; q1++) {
            int c1 = A->child[q1];
            if (c1 < 0 || tr->nodes[c1].active_count == 0) continue;
            for (int q2 = 0; q2 < 4; q2++) {
                int c2 = A->child[q2];
                if (c2 >= 0) fmm_interact(tr, c1, c2, S_out, sigma_out);
            }
        }
    } else if (!A->is_leaf && (B->is_leaf || A->h >= B->h)) {
        for (int q = 0; q < 4; q++) {
            int c = A->child[q];
            if (c >= 0) fmm_interact(tr, c, b_id, S_out, sigma_out);
        }
    } else {
        for (int q = 0; q < 4; q++) {
            int c = B->child[q];
            if (c >= 0) fmm_interact(tr, a_id, c, S_out, sigma_out);
        }
    }
}

/* Scale-invariant downward pass: L[k] = h^k * L_raw[k] */
static void fmm_downward(FMMTree *tr, int nid, cpx *S_out, double *sigma_out) {
    FMMNode *nd = &tr->nodes[nid];
    if (nd->active_count == 0) return;
    int P = tr->P;
    double inv_h = 1.0 / nd->h;
    if (nd->is_leaf) {
        double cx = nd->cx, cy = nd->cy;
        for (int i = nd->start; i < nd->start + nd->count; i++) {
            int id = tr->perm[i];
            if (tr->is_active && !tr->is_active[id]) continue;
            cpx dz = {(tr->z[id].re - cx) * inv_h, (tr->z[id].im - cy) * inv_h};
            cpx val = nd->L[P - 1];
            for (int l = P - 2; l >= 0; l--) val = fc_add(fc_mul(val, dz), nd->L[l]);
            S_out[id].re += val.re;
            S_out[id].im += val.im;
            if (sigma_out) sigma_out[id] += nd->pos_L + tr->w_pos[id] * nd->count_L;
        }
        return;
    }
    for (int q = 0; q < 4; q++) {
        int cid = nd->child[q];
        if (cid < 0 || tr->nodes[cid].active_count == 0) continue;
        FMMNode *ch = &tr->nodes[cid];
        cpx dc = {(ch->cx - nd->cx) * inv_h, (ch->cy - nd->cy) * inv_h};
        double hratio = ch->h * inv_h; /* 0.5 */
        cpx dpow[FMM_MAX_P];
        double hrpow = 1.0;
        dpow[0] = (cpx){1.0, 0.0};
        for (int k = 1; k < P; k++) dpow[k] = fc_mul(dpow[k - 1], dc);
        for (int k = 0; k < P; k++) {
            double sr = 0.0, si = 0.0;
            for (int l = k; l < P; l++) {
                double c = tr->binom[l][k];
                cpx pr = fc_mul(nd->L[l], dpow[l - k]);
                sr += c * pr.re;
                si += c * pr.im;
            }
            ch->L[k].re += hrpow * sr;
            ch->L[k].im += hrpow * si;
            hrpow *= hratio;
        }
        ch->pos_L += nd->pos_L;
        ch->count_L += nd->count_L;
        fmm_downward(tr, cid, S_out, sigma_out);
    }
}

#include "polar_sum.h"

static int fmm_cauchy_sum(
    int n, const cpx *z, int P, const unsigned char *is_active,
    const double *w_pos, cpx *S_out, double *sigma_out, int proposal
) {
    memset(S_out, 0, (size_t)n * sizeof(cpx));
    if (sigma_out) memset(sigma_out, 0, (size_t)n * sizeof(double));

    /* When only a few iterates remain, a scan per target costs less
     * than constructing the tree. Never use this for many targets. */
    int few = 0;
    if (is_active) {
        int count = 0;
        int cap = 32;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
        if (proposal && n >= 16384) cap = 128;
#endif
        for (int i = 0; i < n && count <= cap; i++) count += is_active[i];
        few = count <= cap;
    }
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    if (proposal && !few && !sigma_out && polar_sum(n,z,P,is_active,S_out)) return 1;
    if (proposal && (few || n <= 320)) {
        size_t stride = n+PROPOSAL_WIDTH;
        double *x = calloc(2*stride,sizeof(*x));
        if (x) {
            double *y = x+stride;
            for (int i = 0; i < n; ++i) { x[i] = z[i].re; y[i] = z[i].im; }
            for (int i = 0; i < n; ++i)
                if (!is_active || is_active[i]) S_out[i] = proposal_near(n,x,y,z[i]);
            free(x);
            return 1;
        }
    }
#endif
    /* A single visit per unordered pair is economical on small blocks. */
    if (n <= 320 && !few) {
        for (int i = 0; i < n; i++) {
            int target = !is_active || is_active[i];
            double sr = 0.0, si = 0.0, sig = 0.0;
            for (int j = i + 1; j < n; j++) {
                if (!target && !is_active[j]) continue;
                double x = z[i].re - z[j].re, y = z[i].im - z[j].im;
                double d2 = x*x + y*y;
                if (sigma_out) {
                    if (!(d2 > 0.0 && isfinite(d2))) return 0;
                    double v = (w_pos[i] + w_pos[j]) / sqrt(d2);
                    sig += v;
                    sigma_out[j] += v;
                } else if (d2 > 0.0) {
                    double inv = 1.0 / d2;
                    double re = x*inv, im = -y*inv;
                    sr += re; si += im;
                    S_out[j].re -= re; S_out[j].im -= im;
                }
            }
            S_out[i].re += sr; S_out[i].im += si;
            if (sigma_out) sigma_out[i] += sig;
        }
        return 1;
    }
    if (few) {
        for (int i = 0; i < n; i++) {
            if (is_active && !is_active[i]) continue;
            cpx zi = z[i];
            double sr = 0.0, si = 0.0;
            for (int j = 0; j < n; j++) {
                if (i == j) continue;
                double dr = zi.re - z[j].re;
                double di = zi.im - z[j].im;
                double d2 = dr * dr + di * di;
                if (d2 > 0.0) {
                    double inv = 1.0 / d2;
                    sr += dr * inv;
                    si -= di * inv;
                }
            }
            S_out[i] = (cpx){sr, si};
        }
        return 1;
    }

    FMMTree tr;
    memset(&tr, 0, sizeof(tr));
    tr.visits_left = UINT64_C(512) * n;
    tr.P = (P > FMM_MAX_P) ? FMM_MAX_P : P;
    tr.proposal = proposal;
    tr.z = z;
    tr.is_active = is_active;
    tr.w_pos = w_pos;
    tr.perm = malloc(2 * (size_t)n * sizeof(int));
    if (!tr.perm) return 0;
    tr.scratch = tr.perm + n;
    for (int i = 0; i < n; i++) tr.perm[i] = i;

    for (int i = 0; i < 2 * tr.P; i++) {
        tr.binom[i][0] = 1.0;
        for (int j = 1; j < tr.P && j <= i; j++) {
            tr.binom[i][j] = tr.binom[i - 1][j - 1] + tr.binom[i - 1][j];
        }
    }

    double xmin = z[0].re, xmax = z[0].re, ymin = z[0].im, ymax = z[0].im;
    for (int i = 1; i < n; i++) {
        if (z[i].re < xmin) xmin = z[i].re;
        if (z[i].re > xmax) xmax = z[i].re;
        if (z[i].im < ymin) ymin = z[i].im;
        if (z[i].im > ymax) ymax = z[i].im;
    }
    double cx = 0.5 * (xmin + xmax), cy = 0.5 * (ymin + ymax);
    double h = 0.5 * fmax(xmax - xmin, ymax - ymin) * 1.001 + 1e-12;

    if (!isfinite(cx) || !isfinite(cy) || !isfinite(h)) { free(tr.perm); return 0; }
    int root = fmm_alloc_node(&tr);
    if (root < 0) { free(tr.perm); return 0; }
    tr.nodes[root].cx = cx; tr.nodes[root].cy = cy; tr.nodes[root].h = h;
    tr.nodes[root].start = 0; tr.nodes[root].count = n;

    double h_min = 1e-15 * h;
    fmm_build_rec(&tr, root, 0, h_min);
    if (tr.crowded) {
        free(tr.nodes); free(tr.perm);
        return 0;
    }
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    if (proposal) {
        size_t stride = n+PROPOSAL_WIDTH;
        tr.x = calloc(2*stride,sizeof(*tr.x));
        if (tr.x) {
            tr.y = tr.x+stride;
            for (int i = 0; i < n; ++i) {
                tr.x[i] = z[tr.perm[i]].re;
                tr.y[i] = z[tr.perm[i]].im;
            }
        }
    }
#endif
    fmm_upward(&tr, root);
    fmm_interact(&tr, root, root, S_out, sigma_out);
    if (!tr.crowded) fmm_downward(&tr, root, S_out, sigma_out);

    free(tr.x);
    free(tr.nodes); free(tr.perm);
    return !tr.crowded;
}

#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
/* Cache the multipole expansions for points that have stopped moving.
 * Initially moving points stay in a separate smaller tree, even if
 * some of them converge. This partition never drops or double counts a
 * source. If an optional allocation or a work limit fails, recompute
 * the entire field on the ordinary path. */
enum { FROZEN_ORDER = 9, DYNAMIC_ORDER = 6 };
static int frozen_sum(FrozenCells *f, int n, const cpx *roots, int count, const int *active,
                      const unsigned char *is_act, cpx *S) {
    if (!f->tried) {
        f->tried = 1;
        if (!polar_run(n, roots, FROZEN_ORDER, is_act, NULL, f)) return 0;
        f->count = count;
        f->points = malloc((size_t)count * sizeof(cpx));
        f->sums = malloc((size_t)count * sizeof(cpx));
        f->mask = malloc((size_t)count);
        if (!f->points || !f->sums || !f->mask) goto fail;
        memcpy(f->work, active, (size_t)count * sizeof(*active));
    }
    if (!f->tree) return 0;
    int nlive = 0;
    for (int k = 0; k < f->count; k++) {
        int j = f->work[k];
        f->points[k] = roots[j];
        f->mask[k] = is_act[j];
        nlive += is_act[j];
    }
    if (nlive != count ||
        !fmm_cauchy_sum(f->count, f->points, DYNAMIC_ORDER, f->mask, NULL, f->sums, NULL, 1))
        goto fail;
    double *x = f->xy, *y = f->xy + n + PROPOSAL_WIDTH;
    int m = f->m;
    uint64_t cost = 0;
    for (int k = 0; k < f->count; ++k) {
        if (!f->mask[k]) continue;
        int j = f->work[k];
        int key = polar_index(roots[j], m);
        if (key < 0) goto fail;
        int level = m;
        while (level > key) level /= 2;
        PolarCell *a = f->tree + key;
        int len = polar_neighbors(f->tree, m, level, key, f->work + n, roots, x, y);
        /* At most one extra n-point gather before the cutoff. */
        cost += len;
        if (cost > UINT64_C(48) * n) goto fail;
        cpx h = fc_sub(roots[j], a->center), acc = a->local[FROZEN_ORDER - 1];
        for (int t = FROZEN_ORDER - 2; t >= 0; --t) acc = fc_add(a->local[t], fc_mul(h, acc));
        S[j] = fc_add(f->sums[k], fc_add(acc, proposal_near(len, x, y, roots[j])));
    }
    return 1;
fail:
    frozen_end(f);
    return 0;
}
#endif

#include "split_pairs.h"
#include "proposal_tail.h"

/* =========================================================================
 * 4. Bounded Ehrlich-Aberth attempt with a numerical acceptance test
 * ========================================================================= */
static int log_polygon(int n, const cpx *coeffs, double *log_a, int *hull) {
    for (int k = 0; k <= n; k++) {
        double av = fc_abs(coeffs[k]);
        if (!isfinite(av)) return 0;
        log_a[k] = (av > 0.0) ? log(av) : -1e300;
    }
    int nh = 0;
    for (int k = 0; k <= n; k++) {
        if (log_a[k] <= -1e200) continue;
        while (nh >= 2) {
            int i1 = hull[nh - 2], i2 = hull[nh - 1];
            if ((log_a[i2] - log_a[i1]) * (double)(k - i2) <=
                (log_a[k] - log_a[i2]) * (double)(i2 - i1)) {
                nh--;
            } else break;
        }
        hull[nh++] = k;
    }
    return nh;
}

/* A badly cancelled numerator can spoil even the low limb of an
 * otherwise excellent Newton correction. Try the third component at
 * a bounded number of such targets per shell. The exact sum of the
 * returned two-limb centers still needs a separate product test. */
static int deep_correction(int len, int lo, const cpx *a, cpx z, cpx *p, cpx *dp) {
    double bounds[2], error;
    cpx v[4], w[3];
    if (polyroots_compensated_jet(len,a,z.re,z.im,v,bounds) ||
        polyroots_jet_deep(len,a,z.re,z.im,w,&error)) return 0;
    cpx value = fc_add(fc_add(w[0],w[1]),w[2]);
    cpx slope = fc_add(fc_add(v[2],v[3]),(cpx){lo*value.re,lo*value.im});
    if (!(fc_abs(slope) > 0.) || !isfinite(fc_abs(value))) return 0;
    *p = value;
    *dp = slope;
    return 1;
}

/* One high-precision Newton proposal. Reuse the polygon work arrays
 * for a linked list of targets per shell. Calling precise_batch before
 * any evaluations limits direct Horner to short or sparsely used slices.
 * Return 1 for large/undefined steps, with the list still untouched. */
static int newton_proposal(int n, const cpx *a, const cpx *z, cpx *result, int split) {
    int *next = malloc((size_t)(n+1) * sizeof(*next));
    double *theta = malloc((size_t)(n+1) * sizeof(*theta));
    cpx *out = malloc((size_t)n * sizeof(*out));
    AnnularCover cover = {0};
    int rc = -1;
    if (!next || !theta || !out) goto done;
    int nh = log_polygon(n, a, theta, next);
    if (nh < 2 || !cover_build(&cover, n, theta, nh, next, 1, 0)) goto done;
    for (int i = 0; i < n; ++i) {
        double r = fc_abs(z[i]);
        if (!(r > 0.0 && isfinite(r))) goto done;
        CoverShell *sh = &cover.shells[cover_find_shell(&cover, log(r))];
        if (sh->is_gap) goto done;
        theta[i] = atan2(z[i].im, z[i].re);
        if (theta[i] < 0) theta[i] += TWO_PI;
        next[i] = sh->precise_count ? sh->precise_first : -1;
        sh->precise_first = i;
        sh->precise_count++;
    }
    for (int j = 0; j < cover.num_shells; ++j) {
        CoverShell *sh = &cover.shells[j];
        if (!sh->precise_count) continue;
        int lo = sh->kmin, len = sh->kmax - lo + 1;
        int direct = 0;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
        if (split == 2 && len >= 32 && (len <= 512 || sh->precise_count < 256) &&
            len*fabs(sh->s0) < 128.) {
            int i = sh->precise_first;
            while (i >= 0 && len*fabs(log(fc_abs(z[i]))) <= 160.) i = next[i];
            direct = i < 0;
        }
#endif
        double scale = 0.;
        if (direct) {
            double m = -INFINITY;
            for (int k = lo; k < lo+len; ++k)
                m = fmax(m,cover.g[k]+(k-lo)*sh->s0);
            scale = exp(m)*len*sqrt((double)len);
        }
        int deep_left = split == 2 ? 64 : 0;
        sh->precise.batch = split == 2;
        if (!direct && !precise_batch(&sh->precise, len, a+lo, sh->s0, sh->precise_count,
                           sh->precise_first, next, theta)) goto done;
        for (int i = sh->precise_first; i >= 0; i = next[i]) {
            cpx p, dp;
            double e, de;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
            if (direct) {
                proposal_compensated(len,lo,a+lo,z[i],&p,&dp);
                de = 0;
            } else
#endif
            if (!precise_eval(&sh->precise, len, lo, a+lo, sh->s0, z[i],
                              theta[i], &p, &dp, &e, &de, n)) goto done;
            if (deep_left && len*fabs(sh->s0) < 320.) {
                double mass = direct ? scale : sh->precise.norm1*sqrt((double)len);
                double s = log(fc_abs(z[i]))-sh->s0;
                if (fc_abs(dp) < 1.e-10*mass*exp(0.5*len*s)) {
                    --deep_left;
                    if (deep_correction(len,lo,a+lo,z[i],&p,&dp)) de = 0.;
                }
            }
            if (!(fc_abs(dp) > de)) { rc = 1; goto done; }
            cpx u = fc_div(p, dp);
            if (!(fc_abs(u) < 1e-11)) { rc = 1; goto done; }
            cpx step = fc_mul(z[i], u);
            cpx candidate = fc_sub(z[i], step);
            double r = fc_abs(candidate);
            if (!(r > 0 && isfinite(r))) goto done;
            out[i] = split ? step : candidate;
        }
    }
    memcpy(result, out, (size_t)n * sizeof(*z));
    rc = 0;
done:
    cover_free(&cover);
    free(next); free(theta); free(out);
    return rc;
}

/* A real polynomial has a conjugation-invariant zero set. Give every
 * hull edge a symmetric set of starts. An odd edge has one real
 * starter with the sign of -a[a]/a[b]. The edge model need not
 * predict the number of real roots, so this is only temporary. */
enum { PAIR_COPY = -1, PAIR_REAL = -2, PAIR_RELEASE = 3, PAIR_END = 10 };

static void paired_starts(cpx *z, int *mate, int pos, int length, int edge, double radius,
                          double left, double right) {
    int pairs = length / 2;
    double shift = .5 + .12 * sin((edge + 1) * 1.813298) + ((length & 1) ? .04 : 0.);
    for (int j = 0; j < pairs; ++j) {
        int i = pos + j, k = pos + length - 1 - j;
        double angle = TWO_PI * (j + shift) / (2 * pairs);
        z[i] = (cpx){radius * cos(angle), radius * sin(angle)};
        z[k] = (cpx){z[i].re, -z[i].im};
        mate[i] = k;
        mate[k] = PAIR_COPY;
    }
    if (length & 1) {
        double x = signbit(left) == signbit(right) ? -radius : radius;
        z[pos + pairs] = (cpx){x, 0.};
        mate[pos + pairs] = PAIR_REAL;
    }
}

static void paired_update(int n, cpx *z, cpx *low, int *mate, int iter, int count,
                          const int *active, unsigned char *moving, const double *step) {
    for (int k = 0; k < count; ++k) {
        int i = active[k], j = mate[i];
        if (j == PAIR_REAL && moving[i]) {
            if (iter < PAIR_RELEASE)
                z[i].im = 0.;
            else {
                z[i].im += 1.e-4 * proposal_abs(z[i]) / n;
                mate[i] = 0;
            }
        }
        if (j <= 0) continue;
        cpx v = z[i];
        z[j] = (cpx){v.re, -v.im};
        if (!moving[i]) {
            if (low) low[j] = (cpx){low[i].re, -low[i].im};
            continue;
        }
        /* Let a pair cross the axis and separate into two real roots.
         * A final release makes every remaining point independent
         * before the cached field or compensated tail is used. */
        int near_axis = fabs(v.im) < 2 * step[i];
        if (iter >= PAIR_END || (iter >= PAIR_RELEASE && near_axis)) {
            if (near_axis) {
                double jitter = 1.e-5 * proposal_abs(v) / n;
                z[j].re += jitter;
                z[j].im -= .72 * jitter;
            }
            mate[i] = 0;
            moving[j] = 1;
        }
    }
}

static int solve_pass_extended(int n, const cpx *coeffs, cpx *roots, FastEAStats *stats_out,
                               int retry, int warm, int early, int proposal, cpx *low) {
    int proposed = 0;
    FastEAStats st = {0, 0, 1e300, 1e300, 0};
    if (stats_out) *stats_out = st;
    if (n < 0 || n > INT_MAX / 256 || !coeffs || (n && !roots)) return -1;
    if (n == 0) {
        return 0;
    }
    if (fc_abs(coeffs[0]) == 0.0 || fc_abs(coeffs[n]) == 0.0) {
        if (stats_out) *stats_out = st;
        return -1;
    }

    double *log_a = (double *)malloc((size_t)(n + 1) * sizeof(double));
    int *hull = (int *)malloc((size_t)(n + 1) * sizeof(int));
    if (!hull || !log_a) {
        free(hull);
        free(log_a);
        return -1;
    }
    int nh = log_polygon(n, coeffs, log_a, hull);
    if (nh < 2) {
        free(hull);
        free(log_a);
        return -1;
    }

    int *partner = NULL;
    if (proposal && !retry && !warm && n >= 512 && !coeffs[0].im) {
        int k = 1;
        while (k <= n && !coeffs[k].im) ++k;
        if (k > n) partner = calloc((size_t)n, sizeof(*partner));
    }
    int pos = 0;
    for (int e = 0; !warm && e < nh - 1; e++) {
        int a = hull[e], b = hull[e + 1];
        int deg_e = b - a;
        double rad = exp(-(log_a[b] - log_a[a]) / (double)deg_e);
        if (!isfinite(rad) || rad <= 0.0) rad = 1.0;
        if (partner) {
            paired_starts(roots, partner, pos, deg_e, e, rad, coeffs[a].re, coeffs[b].re);
            pos += deg_e;
            continue;
        }
        double phase0 = (retry ? 0.717682 : 0.1234567) + 1.61803398875 * (double)e;
        for (int j = 0; j < deg_e && pos < n; j++) {
            double ang = phase0 + TWO_PI * (double)j / (double)deg_e;
            roots[pos++] = (cpx){rad * cos(ang), rad * sin(ang)};
        }
    }

    /* Build the annular cover for both directions of the sweep. */
    AnnularCover cover;
    if (!cover_build(&cover, n, log_a, nh, hull, retry, proposal)) {
        cover_free(&cover);
        free(hull);
        free(log_a);
        free(partner);
        return -1;
    }
    free(hull);
    if (!low && proposal && !retry && n >= 65536)
        for (int i = 0; i < cover.num_shells; ++i)
            cover.shells[i].compact = cover.shells[i].extra != 0;

    cpx *pval = (cpx *)malloc((size_t)n * sizeof(cpx));
    cpx *zdpval = (cpx *)malloc((size_t)n * sizeof(cpx));
    cpx *S = (cpx *)malloc((size_t)n * sizeof(cpx));
    double *ebnd = (double *)malloc((size_t)n * sizeof(double));
    double *debnd = (double *)malloc((size_t)n * sizeof(double));
    int *active = (int *)malloc((size_t)n * sizeof(int));
    unsigned char *is_act = (unsigned char *)malloc((size_t)n);
    double *prev_step = (double *)malloc((size_t)n * sizeof(double));
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    FrozenCells cells = {0};
#endif
    if (!pval || !zdpval || !S || !ebnd || !debnd || !active || !is_act || !prev_step) goto done;
    for (int i = 0; i < n; i++) prev_step[i] = 1e300;
    memset(is_act, 1, (size_t)n);
    if (partner)
        for (int k = 0; k < n; ++k)
            if (partner[k] == PAIR_COPY) is_act[k] = 0;
    if (low) memset(low, 0, (size_t)n * sizeof(*low));

    const double eps = DBL_EPSILON;
    const int MAX_ITERS = retry ? 64 : 56;
    double prev_avg_step = 1e300;
    int converged_all = 0;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    int use_tail = proposal && !retry;
#endif

    for (int iter = 1; iter <= MAX_ITERS; iter++) {
        st.iterations = iter;
        int n_act = 0;
        for (int i = 0; i < n; i++) {
            if (!isfinite(roots[i].re) || !isfinite(roots[i].im)) goto done;
            if (is_act[i]) active[n_act++] = i;
        }
        if (n_act == 0) {
            converged_all = 1;
            break;
        }
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
        if (use_tail && iter >= 12 && n_act <= POLYROOTS_TAIL_COUNT && 4 * n_act <= n) {
            use_tail = 0;
            if (low)
                for (int j = 0; j < n_act; ++j) low[active[j]] = (cpx){0, 0};
            if (proposal_tail(n, coeffs, roots, n_act, active, low)) {
                proposed = 1;
                goto done;
            }
            n_act = 0;
            for (int i = 0; i < n; ++i)
                if (is_act[i]) active[n_act++] = i;
        }
#endif

        /* Ramp precision smoothly via Bini's perturbation law:
         *   y - y_tilde = N^2 / ((1 - N a_tilde)(1 - N a)) * (a - a_tilde)
         * This motivates a short expansion during the first sweeps. The
         * final positive row-sum estimate is separate from these updates. */
        int M_modes, P_fmm;
        if (proposal) {
            /* Switch to the full expansion early so individual roots
             * can stop as soon as they have had a full-order update. */
            if (!retry && iter <= 2 && prev_avg_step > 1.e-3) {
                M_modes = 14;
                P_fmm = 3;
            } else if (!retry && iter <= 4 && prev_avg_step > 1.e-7) {
                M_modes = 20;
                P_fmm = 4;
            } else {
                M_modes = MAX_MODES;
                P_fmm = retry ? 6 : 5;
            }
        } else if (retry) {
            M_modes = MAX_MODES;
            P_fmm = 12;
        } else if (iter <= 4 && prev_avg_step > 1e-3) {
            M_modes = 17;
            P_fmm = 6;
        } else if (iter <= 8 && prev_avg_step > 1e-7) {
            M_modes = 24;
            P_fmm = 8;
        } else {
            M_modes = MAX_MODES;
            P_fmm = 10;
        }

        if (!eval_active_cover(n, coeffs, log_a, &cover, n_act, active, roots, M_modes, pval,
                               zdpval, ebnd, debnd))
            goto done;
        int stop = proposal ? (n >= 16384 ? 44 : 28) : 16;
        if (early && iter >= stop) {
            int stalled = 0;
            for (int k = 0; k < n_act; k++) {
                int i = active[k];
                if (fc_abs(zdpval[i]) < 1e-5 * n && fc_abs(pval[i]) < 1e-7) stalled++;
            }
            if (stalled > n / 16 || (iter >= 21 && stalled && n_act <= n / 16)) goto done;
        }
        /* At a few outlying points p'/p and the repulsion sum can be
         * almost equal. Raise the expansion order before switching
         * to the bounded direct scan. This avoids restarting a large
         * solve for a small number of slow targets. */
        if (proposal && !retry && n >= 16384 && n_act <= n / 32 && n_act > 128) P_fmm = 9;
        int saved = 0;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
        if (proposal && !retry && n >= 4096 && (!partner || iter > PAIR_END) && n_act <= n / 16 &&
            (cells.tree || n_act > 96))
            saved = frozen_sum(&cells, n, roots, n_act, active, is_act, S);
#endif
        if (!saved && !fmm_cauchy_sum(n, roots, P_fmm, is_act, NULL, S, NULL, proposal)) {
            prev_avg_step = 1e300;
            break;
        }

        double sum_rel_step = 0.0;
        int big_steps = 0;

        for (int a = 0; a < n_act; a++) {
            int i = active[a];
            cpx z = roots[i];
            cpx pv = pval[i];
            cpx zdpv = zdpval[i];
            double az = proposal ? proposal_abs(z) : fc_abs(z);

            cpx step;
            double denom2 = INFINITY;
            if (fc_abs2(zdpv) < DBL_MIN) {
                /* A window in the interior can be constant even though
                 * the full degree is large. Use 1/(p'/p - S), which
                 * survives p'=0. Never freeze on this branch. */
                cpx g = {0, 0};
#ifndef POLYROOTS_JITTER_ONLY
                if (az > 0 && fc_abs(pv) > (proposal ? 0. : ebnd[i]))
                    g = fc_sub(fc_div(fc_div(zdpv, pv), z), S[i]);
#endif
                if (!(fc_abs2(g) >= DBL_MIN && isfinite(g.re) && isfinite(g.im))) {
                    roots[i].re += 1e-7 * (az + 1.0);
                    roots[i].im += 1.3e-7 * (az + 1.0);
                    sum_rel_step += 1.0;
                    big_steps++;
                    continue;
                }
                step = fc_div((cpx){1.0, 0.0}, g);
            } else {
                cpx u = fc_mul(z, fc_div(pv, zdpv));
                cpx denom = fc_sub((cpx){1.0, 0.0}, fc_mul(u, S[i]));
                denom2 = fc_abs2(denom);
                step = denom2 < 1e-30 ? u : fc_div(u, denom);
            }

            double astep = proposal ? proposal_abs(step) : fc_abs(step);
            double scale_z = az;
            double rstep = astep / (az > 1e-300 ? az : 1.0);
            if (rstep > 2.0) {
                double sc = 2.0 / rstep;
                step.re *= sc;
                step.im *= sc;
                astep *= sc;
                rstep = 2.0;
            }
            roots[i].re -= step.re;
            roots[i].im -= step.im;

            sum_rel_step += rstep;
            if (rstep > 1e-3) big_steps++;

            if (M_modes == MAX_MODES) {
                /* A close pair near a critical point can have a tiny EA
                 * step solely because |1-u*S| is huge. Let it expand.
                 * The Newton correction must be small as well. */
                if (denom2 <= 4.0 && (astep <= 8. * eps * scale_z ||
                                      (astep <= 1e-13 * scale_z && astep >= 0.75 * prev_step[i]))) {
                    if (low) {
                        low[i].re = dd_sub((DD){z.re, 0}, (DD){step.re, 0}).lo;
                        low[i].im = dd_sub((DD){z.im, 0}, (DD){step.im, 0}).lo;
                    }
                    is_act[i] = 0;
                }
            }
            prev_step[i] = astep;
        }
        if (partner && iter <= PAIR_END)
            paired_update(n, roots, low, partner, iter, n_act, active, is_act, prev_step);
        prev_avg_step = sum_rel_step / (double)n_act;

        if (iter == 20 && big_steps > n / 2 && !retry) {
            break;
        }
    }
    st.num_shells_last = cover.num_materialized;

    /* =====================================================================
     * Numerical normwise and min-max checks for this leaf
     * ===================================================================== */
    if (proposal) {
        /* The caller will check the complete list against the original
         * coefficients. This status never sets st.certified. */
        proposed = converged_all || prev_avg_step < 1.e-12;
        goto done;
    }
    if (converged_all || prev_avg_step < 1e-7) {
        memset(is_act, 1, (size_t)n);
        cover.checking = 1;
        for (int i = 0; i < n; i++) active[i] = i;
        if (!eval_active_cover(
            n, coeffs, log_a, &cover, n, active, roots, MAX_MODES,
            pval, zdpval, ebnd, debnd
        )) goto done;
        /* No signed Cauchy sum is needed here. With v_i >= |p_i/p'_i|
         * the Weierstrass identity yields
         * |w_i| <= v_i (1 + sum_{j != i} (|w_i|+|w_j|)/|z_i-z_j|).
         * Thus |w_i| <= v_i/(1-rho) if rho=max_i sum (v_i+v_j)/d_ij
         * is below 1. One positive tree pass bounds BOTH sums. */

        double norm1_a = 0.0, norm2_a = 0.0, amax = 0.0;
        for (int k = 0; k <= n; k++) amax = fmax(amax, fc_abs(coeffs[k]));
        for (int k = 0; k <= n; k++) {
            double ak = fc_abs(coeffs[k]) / amax;
            norm1_a += ak;
            norm2_a += ak * ak;
        }
        norm2_a = sqrt(norm2_a);
        double l1_over_l2 = (norm2_a > 0.0) ? (norm1_a / norm2_a) : sqrt((double)(n + 1));
        double sqrtn = sqrt((double)n);
        double sqrtn1 = sqrt((double)(n + 1));

        double *v = (double *)malloc((size_t)n * sizeof(double));
        if (!v) goto done;
        int ok = 1;
        double sum_S1 = 0.0, sum_S2 = 0.0, env_sum = 0.0;
        double rel_sq = 0.0, rel_max = 0.0;
        for (int i = 0; i < n; i++) {
            double az = fc_abs(roots[i]);
            double ap_up = fc_abs(pval[i]) + ebnd[i];
            double zdp_lo = fc_abs(zdpval[i]) - debnd[i];
            if (!(zdp_lo > 0.0 && az > 0.0)) {
                ok = 0;
                break;
            }
            double rel = ap_up / zdp_lo;
            double ab = az * rel;
            if (!isfinite(ab) || !isfinite(rel)) { ok = 0; break; }
            rel_sq += rel * rel;
            rel_max = fmax(rel_max, rel);
            v[i] = ab;
            /* Direct min-max bound. At |z_i| the tilted envelope is
             * log-concave. Its mass divided by its peak bounds the
             * scaled synthetic division operator on both sides of the
             * peak. Each omitted term contributes at most exp(-B). */
            int sid = cover_find_shell(&cover, log(az));
            const CoverShell *sh = &cover.shells[sid];
            double width = sh->kmax - sh->kmin + 1.0;
            double mass = fmin(n, width + (n + 1.0) * 7.8e-20);
            if (rel * mass > 1e-5 / n) {
                /* Bound mass by the width one log unit below the peak.
                 * On either side, groups as wide as the first such
                 * group decay by at least exp(-1) per group. Both
                 * first groups contain the peak, so deduct it once. */
                int lo, hi;
                active_interval_logn(cover.g, cover.h0, cover.h1,
                                     log(az), 1.0, &lo, &hi, NULL);
                double geometric = (hi - lo + 2.0) * 1.581976706869327 - 1;
                mass = fmin(mass, geometric);
            }
            env_sum += rel * mass;
            /* Exact l1/l2-sharpened bound on ||q_i||_2:
             *   synthetic division: (sqrt(n) / max(1, |z_i|)) * ||a_tilde||_1
             *   Parseval          : (1 / |1 - |z_i||) * ||a_tilde||_2 */
            double c_syn = sqrtn / (az > 1.0 ? az : 1.0);
            double dist1 = fabs(1.0 - az);
            if (dist1 > 0.0 && (1.0 / dist1) < c_syn * l1_over_l2) {
                sum_S2 += (1.0 / dist1) * ab;
            } else {
                sum_S1 += c_syn * ab;
            }
        }

        if (ok) {
            double *sigma = (double *)malloc((size_t)n * sizeof(double));
            if (!sigma) { free(v); goto done; }
            int valid = fmm_cauchy_sum(n, roots, 1, NULL, v, S, sigma, 0);
            double theta = valid ? 0.0 : INFINITY;
            for (int i = 0; i < n; i++) {
                if (!isfinite(sigma[i])) { theta = INFINITY; break; }
                if (sigma[i] > theta) theta = sigma[i];
            }
            free(sigma);
            theta *= 1.0 + 16.0 * (n + 1.0) * DBL_EPSILON;
            st.cert_theta = theta;

            if (theta <= 0.5) {
                double S1 = sum_S1 / (1.0 - theta);
                double S2 = sum_S2 / (1.0 - theta);
                double alpha = S1 * sqrtn1 + S2;
                /* For V_i = z_i Q/(z-z_i), summed column energies are
                 * <= n(n+1)/2 in relative 2-norm, and <= (n+1)(3n+1)/4
                 * at any envelope-normalized coefficient. Apply Cauchy
                 * to the same relative Weierstrass corrections used
                 * above.
                 * A separate infinity-to-2 bound helps diffuse errors. */
                double r2 = sqrt(rel_sq) / (1.0 - theta);
                double inf_const = n * (log1p((double)n) + 5.087);
                double gamma = fmin(r2 * sqrt(0.5*n*(n+1.0)),
                                    inf_const * rel_max / (1.0 - theta));
                double berr_bound = gamma < 0.5 ? gamma / (1.0 - gamma) : INFINITY;
                if (alpha < 0.5)
                    berr_bound = fmin(berr_bound, (S1 * l1_over_l2 + S2) / (1.0 - alpha));
                double beta = fmin(env_sum / (1.0 - theta), r2 * sqrt((n+1.0)*(0.75*n+0.25)));
                double env_bound = beta < 0.5 ? beta / (1.0 - beta) : INFINITY;
                st.cert_berr_bound = berr_bound;
                /* The same threshold applies to both metrics. */
                double logn = log2((double)n + 2.0);
                double thresh = fmin(1e-4, 64.0 * logn * (double)n * (double)n * eps);
                if (berr_bound <= thresh && env_bound <= thresh)
                    st.certified = 1;
            }
        }
        free(v);
    }

done:
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    frozen_end(&cells);
#endif
    free(partner);
    free(prev_step);
    cover_free(&cover);
    free(log_a);
    free(pval);
    free(zdpval);
    free(S);
    free(ebnd);
    free(debnd);
    free(active);
    free(is_act);

    if (stats_out) *stats_out = st;
    return st.certified || proposed ? 0 : -1;
}

static int solve_pass(int n, const cpx *coeffs, cpx *roots, FastEAStats *stats_out, int retry,
                      int warm, int early, int proposal) {
    return solve_pass_extended(n, coeffs, roots, stats_out, retry, warm, early, proposal, NULL);
}

int fast_ea_accelerated_extra(int n, const cpx *a, cpx *roots, cpx *low) {
    return solve_pass_extended(n, a, roots, NULL, 0, 0, 1, 1, low);
}

/* Nearly aligned coefficient phases can give tiny derivatives over
 * much of a circle. Try the more accurate window on every active
 * point at once. This is a proposal only. Its cost is limited by
 * the same spread/degree test as the locally scaled verifier. */
int fast_ea_coherent(int n, const cpx *a, cpx *z, double tolerance) {
    if (!a || !z || n < 128 || n > 32768 || !(0 < tolerance && tolerance < 1)) return -1;
    double peak = 0.;
    for (int k = 0; k <= n; ++k) {
        if (!isfinite(a[k].re) || !isfinite(a[k].im)) return -1;
        peak = fmax(peak, fmax(fabs(a[k].re), fabs(a[k].im)));
    }
    double small = fmin(fmax(fabs(a[0].re), fabs(a[0].im)),
                        fmax(fabs(a[n].re), fabs(a[n].im)));
    if (!(small > 0. && small < peak*0x1p-50)) return -1;
    if (n > 64*(ilogb(peak) - ilogb(small) + 17 - ilogb(tolerance))) return -1;
    int count = 0;
    cpx sum = {0}, last = {0};
    for (int k = 0; k <= n; ++k) {
        double mag = fc_abs(a[k]);
        cpx d = {0};
        if (mag >= DBL_MIN && isfinite(mag)) {
            d = (cpx){a[k].re/mag, a[k].im/mag};
            if (last.re || last.im) {
                sum.re += d.re*last.re + d.im*last.im;
                sum.im += d.im*last.re - d.re*last.im;
                ++count;
            }
        }
        last = d;
    }
    if (count <= n/2 || fc_abs(sum) <= 0.85*count) return -1;
    return solve_pass(n,a,z,NULL,PRECISE_SWEEP,0,0,1);
}

int fast_ea_fmm_solve_complex(int n, const cpx *coeffs, cpx *roots, FastEAStats *stats) {
    return solve_pass(n, coeffs, roots, stats, 0, 0, 0, 0);
}

/* Vertices of the NONLEADING upper hull using integer height floors.
 * At every radius the largest selected term is within a factor three
 * of the largest nonleading term. A flat envelope needs two endpoints. */
static int retry_hull(int n, const cpx *a, int *indices) {
    int count = 0;
    for (int k = 0; k < n; k++) {
        double x = fmax(fabs(a[k].re), fabs(a[k].im));
        if (x == 0) continue;
        int y = ilogb(x);
        while (count >= 2) {
            int i = indices[count-2], j = indices[count-1];
            int yi = ilogb(fmax(fabs(a[i].re), fabs(a[i].im)));
            int yj = ilogb(fmax(fabs(a[j].re), fabs(a[j].im)));
            if ((int64_t)(yj-yi)*(k-j) > (int64_t)(y-yj)*(j-i)) break;
            count--;
        }
        indices[count++] = k;
    }
    return count;
}

static double retry_scale(int warm) { return warm ? 0x1p-46 : 0x1p-44; }

static cpx *retry_polynomial(int n, const cpx *a, int warm) {
    cpx *b = malloc((size_t)(n + 1) * sizeof(*b));
    if (!b) return NULL;
    /* A two-valued sign pattern can leave an entire multiple root in
     * place through exact cancellation. Use many relative offsets. The
     * xorshift64* stream here is local and reproducible. */
    uint64_t seed = warm ? UINT64_C(3141592653) : UINT64_C(2718281828);
    double scale = retry_scale(warm);
    /* The cold restart also changes the support of the perturbation.
     * For a one- or two-term change, p and its perturbation cannot
     * share a multiple nonzero root. */
    int *indices = warm ? NULL : malloc((size_t)n * sizeof(*indices));
    if (!warm && !indices) { free(b); return NULL; }
    int count = warm ? n : retry_hull(n, a, indices);
    memcpy(b, a, (size_t)(n + 1) * sizeof(*b));
    for (int j = 0; j < count; j++) {
        int k = warm ? j : indices[j];
        seed ^= seed >> 12;
        seed ^= seed << 25;
        seed ^= seed >> 27;
        uint64_t bits = seed * UINT64_C(2685821657736338717);
        double t = ((double)(bits >> 11) * 0x1p-52 - 1.0) * scale;
        if (!warm && fabs(t) < scale/4) t = copysign(scale/4, t);
        b[k] = (cpx){fma(a[k].re, t, a[k].re), fma(a[k].im, t, a[k].im)};
        if (!isfinite(b[k].re) || fabs(a[k].re) < DBL_MIN) b[k].re = a[k].re;
        if (!isfinite(b[k].im) || fabs(a[k].im) < DBL_MIN) b[k].im = a[k].im;
    }
    free(indices);
    return b;
}

/* A Newton step back toward the input can spoil the cancellations
 * that kept a cluster backward stable. When a perturbation was needed,
 * move the WHOLE list to a single nearby polynomial in the original
 * coordinates, then take the step on that very same polynomial. */
int fast_ea_refine(int n, const cpx *a, cpx *z, int perturbed) {
    if (n < 1 || n > INT_MAX/256 || !a || !z ||
        !fc_abs(a[0]) || !fc_abs(a[n])) return -1;
    if (!perturbed) {
        int rc = newton_proposal(n, a, z, z, 0);
        if (rc != 1) return rc;
    }
    cpx *b = retry_polynomial(n, a, 1);
    if (!b) return -1;
    int rc = solve_pass(n, b, z, NULL, 1, 1, 0, 0);
    if (!rc) rc = newton_proposal(n, b, z, z, 0);
    free(b);
    return rc ? -1 : 0;
}

int fast_ea_corrections(int n, const cpx *a, const cpx *z, cpx *correction) {
    if (n < 1 || n > INT_MAX/256 || !a || !z || !correction ||
        !fc_abs(a[0]) || !fc_abs(a[n])) return -1;
    return newton_proposal(n, a, z, correction, 1);
}

int fast_ea_accelerated_corrections(int n, const cpx *a, const cpx *z, cpx *correction) {
    if (n < 1 || n > INT_MAX/256 || !a || !z || !correction ||
        !fc_abs(a[0]) || !fc_abs(a[n])) return -1;
    return newton_proposal(n, a, z, correction, 2);
}

static int fast_ea_retry(int n, const cpx *a, cpx *roots, FastEAStats *stats,
                         int warm, int proposal) {
    cpx *b = retry_polynomial(n, a, warm);
    if (!b) return -1;
    int rc = solve_pass(n, b, roots, stats, 1, warm, 0, proposal);
    if (!proposal && rc == 0) {
        double change = retry_scale(warm) + 2.0 * DBL_EPSILON;
        stats->cert_berr_bound = change + (1.0 + change) * stats->cert_berr_bound;
    }
    free(b);
    return rc;
}

/* Bounded retry. Each pass tests the roots against one common target.
 * The fixed real perturbations preserve sparsity. The deterministic
 * multiscale recovery in step 6 of Algorithm 1 uses a separate grid. */
static int run_leaf(int n, const cpx *a, cpx *roots, FastEAStats *st, int *retries,
                    int proposal) {
    if (!st || !retries) return -1;
    *retries = 0;
    if (solve_pass(n, a, roots, st, 0, 0, 1, proposal) == 0) return 0;
    if (!st->iterations) return -1;
    *retries = 1;
    if (fast_ea_retry(n, a, roots, st, 1, proposal) == 0) return 0;
    *retries = 2;
    return fast_ea_retry(n, a, roots, st, 0, proposal);
}

int fast_ea_solve_leaf(int n, const cpx *a, cpx *roots, FastEAStats *st, int *retries) {
    return run_leaf(n,a,roots,st,retries,0);
}

int fast_ea_propose_leaf(int n, const cpx *a, cpx *roots, FastEAStats *st, int *retries) {
    return run_leaf(n,a,roots,st,retries,1);
}

int fast_ea_fmm_solve_real(
    int n, const double *coeffs, cpx *roots, FastEAStats *stats_out
) {
    if (n < 0 || n > INT_MAX / 256 || !coeffs) return -1;
    cpx *cc = (cpx *)malloc((size_t)(n + 1) * sizeof(cpx));
    if (!cc) return -1;
    for (int k = 0; k <= n; k++) cc[k] = (cpx){coeffs[k], 0.0};
    int res = fast_ea_fmm_solve_complex(n, cc, roots, stats_out);
    free(cc);
    return res;
}

int fast_ea_interactions(int n, const cpx *z, const unsigned char *active, cpx *sums) {
    if (n <= 0 || n > INT_MAX / 256 || !z || !sums || z == sums) return -1;
    for (int i = 0; i < n; ++i) {
        if (!isfinite(z[i].re) || !isfinite(z[i].im) ||
            (z[i].re == 0 && z[i].im == 0)) return -1;
    }
    if (!fmm_cauchy_sum(n, z, 12, active, NULL, sums, NULL, 0)) return -1;
    for (int i = 0; i < n; ++i) {
        if (active && !active[i]) sums[i] = (cpx){0,0};
        if (!isfinite(sums[i].re) || !isfinite(sums[i].im)) return -1;
    }
    return 0;
}
