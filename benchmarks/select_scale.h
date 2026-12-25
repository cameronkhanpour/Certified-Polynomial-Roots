#ifndef POLYROOTS_SELECT_SCALE_H
#define POLYROOTS_SELECT_SCALE_H

/* A dyadic change of variable for a polynomial whose logarithmic
 * coefficient profile has a large linear part. Use only an existing
 * split-point certificate for the polynomial on the new scale. */
#ifdef POLYROOTS_HAVE_ARC
#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif

#define SCALE_PAD (1.+0x1p-23)
#define SCALE_ETA 0x1p-49

static int scale_point(double x, double r, double *hi, double *lo) {
    if (!(fabs(x)<=0x1p130) || (x && fabs(x)<0x1p-400)) return 0;
    double a = x*r;
    if (!(fabs(a)<=0x1p94)) return 0;
    *hi = a;
    *lo = fma(x,r,-a);
    return 1;
}

static int scale_component(double a, int e, double v, double *out) {
    double x = ldexp(a,e);
    if (!(fabs(x)<=0x1p30) || (a && fabs(x)<0x1p-400)) return 0;
    *out = x*v;
    return 1;
}

/* b[k] approximates a[k] r^(n-k) / 2^e with relative error at
 * most SCALE_ETA. Preserve the normalized leading coefficient exactly.
 * The maximum relative displacement is measured against the envelope.
 * Return a bound for its amplification in the original 2-norm. */
static double scale_coefficients(int n, const cpx *a, double r, int e, cpx *b) {
    int step;
    double unit = frexp(r,&step), v = 1., low = 0., peak = 0.;
    int shift = -e;
    for (int k = n; k >= 0; --k) {
        if (!scale_component(a[k].re,shift,v,&b[k].re) ||
            !scale_component(a[k].im,shift,v,&b[k].im)) return 0.;
        double size = b[k].re*b[k].re+b[k].im*b[k].im;
        if (size > peak) peak = size;
        if (!k) break;
        double hi = v*unit;
        double correction = fma(unit,low,fma(v,unit,-hi));
        v = hi+correction;
        low = (hi-v)+correction;
        shift += step;
        if (v < .75) {
            v *= 2.;
            low *= 2.;
            --shift;
        }
    }
    /* Evaluate the two positive sums with the larger endpoint
     * assigned weight one. Never form the potentially huge ratio
     * between the first and last weights. */
    double q = r>=1. ? 1./r : r;
    double t = q*q, top = 0., bottom = 0.;
    for (int j = 0; j <= n; ++j) {
        cpx h = b[r>=1. ? j : n-j];
        bottom = t*bottom+(h.re*h.re+h.im*h.im);
        top = t*top+1.;
    }
    if (!(bottom>0.)) return 0.;
    return fmax(1.,sqrt(peak*top/bottom))*SCALE_PAD;
}

static int scale_sorted(int n, const cpx *z, double r, cpx *hi, cpx *lo) {
    Point *v = malloc((size_t)2*n*sizeof(*v));
    if (!v) return 0;
    int ok = 0;
    for (int i = 0; i < n; ++i) {
        if (!(fabs(z[i].re)<=0x1p130 && fabs(z[i].im)<=0x1p130)) goto done;
        v[i] = (Point){z[i],cheap_phase(z[i])};
    }
    Point *order = phase_order(v,n);
    for (int i = 0; i < n; ++i) {
        cpx x = order[i].z;
        if (!scale_point(x.re,r,&hi[i].re,&lo[i].re) ||
            !scale_point(x.im,r,&hi[i].im,&lo[i].im) ||
            !(hi[i].re || hi[i].im)) goto done;
    }
    ok = 1;
done:
    free(v);
    return ok;
}

/* Lattice products of split inputs with one angular sample per transform entry.
 * A loose threshold can often be certified without the denser auxiliary
 * grids used by the high-precision path. No decision on an inconclusive
 * attempt is exposed. */
static int scale_arcs(int n, const cpx *b, const cpx *hi, const cpx *lo, double tol,
                      PolyRootsBounds *proof) {
    int length = arc_length(n);
    ArcPlan p = {0};
    if (!arc_plan(&p,length,1,1)) return ARC_UNDECIDED;
    ArcNode product;
    int ok = lat_tree(&p,&product,hi,lo,n,1,1);
    free(p.data);
    free(p.reverse);
    if (!ok) return ARC_UNDECIDED;
    int decision = arc_compare(&product,b,hi,lo,tol,proof);
    free(product.c);
    return decision;
}

/* A supplied list is immutable, including its order. Only the internal
 * proposed list is divided by the dyadic scale and then rounded. */
static int scale_check(int n, const cpx *a, const cpx *z, cpx *out, double tol,
                       PolyRootsBounds *bounds) {
    if (n<64 || n>(1<<20) || !(tol>SCALE_ETA && tol<1.) || !a || (!out && !z)) return 0;
    if (fegetround()!=FE_TONEAREST) return 0;
    volatile double tiny = DBL_MIN;
    volatile double sub = .5*tiny;
    if (sub*2.!=tiny) return 0;
    double first = arc_peak(a[0]), last = arc_peak(a[n]);
    if (!(first>0. && last>0. && isfinite(first) && isfinite(last))) return 0;
    int e = ilogb(last), slope = e-ilogb(first);
    if (abs(slope)<12) return 0;
    double r = exp2((double)slope/n);
    if (!(r>=0x1p-40 && r<=0x1p40)) return 0;
    /* Sample the middle first to avoid allocating a grid for strongly
     * curved profiles. This is only a rejection heuristic. */
    double center = arc_peak(a[n/2]);
    if (center>0. && isfinite(center) && ilogb(center)>e-slope/2+30) return 0;
    int ok = 0;
    cpx *b = malloc((size_t)(3*n+1)*sizeof(*b));
    if (!b) return 0;
    cpx *hi = b+n+1, *lo = hi+n;
    double amp = scale_coefficients(n,a,r,e,b);
    if (!(amp>=1. && amp*SCALE_ETA<tol && arc_peak(b[0])>=0x1p-60 &&
          arc_peak(b[n])>=0x1p-60)) goto done;
    if (!z) {
        if (n>=385) {
            if (!polyroots_sweep_propose(n,b,out)) goto done;
        } else {
            PolyRootsReport report;
            if (polyroots_dispatch(n,NULL,b,out,&report,POLYROOTS_PROPOSE)) goto done;
        }
        for (int i = 0; i < n; ++i) {
            out[i].re /= r;
            out[i].im /= r;
        }
        z = out;
    }
    if (!scale_sorted(n,z,r,hi,lo)) goto done;
    PolyRootsBounds proof;
    if (scale_arcs(n,b,hi,lo,tol,&proof)!=ARC_ACCEPT) goto done;
    double eb = (proof.envelope+SCALE_ETA)*SCALE_PAD;
    double nb = eb*amp*SCALE_PAD;
    if (!(nb>=0. && nb<=tol && eb>=0. && eb<=tol)) goto done;
    if (bounds) *bounds = (PolyRootsBounds){nb,eb,-19,proof.first_bits};
    ok = 1;
done:
    free(b);
    return ok;
}
#if defined(__clang__)
#pragma clang fp contract(on)
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif
#endif
#endif
