/* Expose the existing wide product's individual enclosures without
 * changing its code, symbols or layout in the ordinary solver. This
 * separate target compiles checked.c once, here, to share the private
 * WideRow and compensated residual kernels. */
#include "checked.c"
#include <stdint.h>

#ifdef POLYROOTS_HAVE_ARC
enum { CAP_ROWS = 8192, MAX_DEBT = 14, MANTISSA = 24 };

/* The unrounded log hull H is at most F+1 and is exactly F at its
 * endpoints and global maximum. A selected vertex with component
 * exponent g has |a| >= 2^g, where debt = F-g. */
static int transfer(int i, int n, int peak, const int *floors, const int *debt) {
    return debt[i] + (i && i < n && floors[i] < peak);
}

/* Fractional assignment of intermediate entries to their two anchors.
 * Costs are upper bounds in multiples of a single common unit. Every
 * division rounds up. The leading coefficient has zero error. */
static uint64_t charge(int n, const int *floors, const int *debt, const uint32_t *cost,
                       int threshold, int peak) {
    uint64_t bound = 0, pending = 0;
    int left = 0;
    while (left < n) {
        int right = left+1;
        while (debt[right] > threshold) ++right;
        int a = transfer(left,n,peak,floors,debt);
        int b = transfer(right,n,peak,floors,debt);
        uint64_t gap = right-left;
        uint64_t col = pending + ((uint64_t)cost[left] << debt[left]);
        pending = 0;
        for (int i = left+1; i < right; ++i) {
            uint64_t x = cost[i];
            uint64_t l = ((x*(right-i)+gap-1)/gap) << a;
            uint64_t r = ((x*(i-left)+gap-1)/gap) << b;
            col += l;
            pending += r;
            if (l+r > bound) bound = l+r;
        }
        if (col > bound) bound = col;
        left = right;
    }
    return pending > bound ? pending : bound;
}

static int measure(int n, const cpx *a, WideRow row, const int *hull, int *debt,
                   uint32_t *cost, double *upper, double *out) {
    int lead, top = hull[0];
    frexp(arc_peak(a[n]), &lead);
    Coeff h = wide_input(a[n], lead);
    double largest = 0.;
    for (int k = 0; k < n; ++k) {
        /* Same normalization and allowances as wide_compare, but
         * divide each error by 2^hull[k] alone, retaining the vector. */
        int power = lead + (int)row.scale[k];
        int level = power > hull[k]+1 ? power : hull[k]+1;
        if (level > hull[k]+180) return 0;
        double f = ldexp(1.,power-level);
        Coeff c = wide_scale(arc_at(row.c,k),f);
        cpx target = {ldexp(a[k].re,-level),ldexp(a[k].im,-level)};
        double v = arc_residual(h,c,target,ARC_UPPER);
        double propagated = row.error[k] + 2*local_factor(2)*row.mass[k];
        double margin = size1(h)*(propagated*f + 0x1p-415) + 0x1p-410;
        upper[k] = ldexp(ARC_PAD*(v+margin)+ARC_DUST,level-hull[k]);
        if (!(upper[k] >= ARC_DUST && upper[k] <= 1.)) return 0;
        largest = fmax(largest,upper[k]);
        if (hull[k] > top) top = hull[k];
    }
    upper[n] = 0.;
    if (hull[n] > top) top = hull[n];
    int e;
    frexp(largest, &e);
    uint64_t best = 0;
    for (int i = 0; i <= n; ++i) {
        int h;
        double x = arc_peak(a[i]);
        frexp(x,&h);
        debt[i] = x ? hull[i]+1-h : INT_MAX;
        if (debt[i] < 0) return 0;
        cost[i] = (uint32_t)ceil(ldexp(upper[i],MANTISSA-e));
        best += cost[i];
    }
    if (debt[0] || debt[n]) return 0;
    for (int d = 0; d <= MAX_DEBT; ++d) {
        uint64_t t = charge(n,hull,debt,cost,d,top);
        if (t < best) best = t;
    }
    /* The trivial sum bounds best by 2^37. This conversion is exact. */
    *out = ldexp((double)best,e-MANTISSA);
    return 1;
}
#endif

/* No implicit conversion of roots. The optional integer exponents are
 * attached to individual points throughout sorting and reconstruction.
 * On success upper[i]*2^floor[i] bounds the absolute coefficient error.
 * A zero return means inconclusive, including on an unsupported build. */
int polyroots_uniform_rows(int n, const cpx *a, const cpx *z, const int *shifts,
                      double *upper, int *floor, double *out) {
#ifdef POLYROOTS_HAVE_ARC
    volatile double x = DBL_MIN;
    if (n < 1 || n > CAP_ROWS || !a || !z || !upper || !floor || !out ||
        fegetround()!=FE_TONEAREST || (x*0.5)*2.!=x || !arc_peak(a[0]) || !arc_peak(a[n]))
        return 0;
    for (int j = 0; j <= n; ++j) {
        if (!isfinite(a[j].re) || !isfinite(a[j].im)) return 0;
        if (j < n && (!isfinite(z[j].re) || !isfinite(z[j].im) || !arc_peak(z[j]) ||
            (shifts && (shifts[j]<-65536 || shifts[j]>65536)))) return 0;
    }
    if (!polyroots_hull_floors(n,a,floor)) return 0;
    double *data = malloc((size_t)9*(3*n+128*ARC_LANES)*sizeof(*data));
    WideRoot *ordered = malloc((size_t)n*sizeof(*ordered));
    int *debt = malloc((n+1)*sizeof(*debt));
    uint32_t *cost = malloc((n+1)*sizeof(*cost));
    int ok = 0;
    if (data && ordered && debt && cost && wide_order(n,z,shifts,ordered)) {
        WideRow r = wide_row(data,n);
        double *work = data + 9*(n+1+2*ARC_LANES);
        if (wide_tree(r,work,ordered,n,1,0,1))
            ok = measure(n,a,r,floor,debt,cost,upper,out);
    }
    free(data);
    free(ordered);
    free(debt);
    free(cost);
    return ok;
#else
    (void)n; (void)a; (void)z; (void)shifts; (void)upper; (void)floor; (void)out;
    return 0;
#endif
}
