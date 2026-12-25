#ifndef POLYROOTS_RING_POWER_H
#define POLYROOTS_RING_POWER_H

/* Linear-cost special case for (X^m-c)^d, including non-unit c.
 * The center is a proposal. Check all coefficients and the complete
 * multiset against an exact model before returning a backward bound.
 * The stronger location claim requires exact polynomial identities.
 */
#if defined(POLYROOTS_HAVE_MATCHED) && !defined(POLYROOTS_NO_ARC_EXTENSIONS)
#define POLYROOTS_HAVE_RINGS 1

/* Scale a pair together. Reversibility is only needed to test the
 * optional exact identities. Working values have peak in [2^-128,1].
 * A tiny component rounded away here costs <2^-1020 on this scale. */
static int ring_scale_pair(cpx x, cpx y, cpx *a, cpx *b, int *exact) {
    double h = fmax(arc_peak(x),arc_peak(y));
    if (!h || !isfinite(h)) return 0;
    int e;
    frexp(h,&e);
    *a = (cpx){ldexp(x.re,-e),ldexp(x.im,-e)};
    *b = (cpx){ldexp(y.re,-e),ldexp(y.im,-e)};
    if (arc_peak(*a) < 0x1p-128 || arc_peak(*b) < 0x1p-128) return 0;
    if (*exact) {
        double t[] = {a->re,a->im,b->re,b->im};
        double s[] = {x.re,x.im,y.re,y.im};
        for (int j = 0; j < 4; ++j)
            if ((t[j] && fabs(t[j]) < 0x1p-240) || ldexp(t[j],e) != s[j])
                *exact = 0;
    }
    return 1;
}

static inline Coeff ring_value(cpx x) {
    return (Coeff){{x.re,0.},{x.im,0.}};
}

static inline cpx ring_divide(cpx x, cpx y) {
    double q = 1./(y.re*y.re+y.im*y.im);
    return (cpx){(x.re*y.re+x.im*y.im)*q,(x.im*y.re-x.re*y.im)*q};
}

/* Powering a normalized center. The residual in the coefficient
 * recurrence includes the rounding of this complete power. */
static int ring_power(Coeff s, int m, Coeff *u) {
    int first = 1;
    while (first <= m/2) first *= 2;
    Coeff p = s;
    double h = sample_peak(p);
    if (!(h >= 0x1p-64 && h <= 0x1p64)) return 0;
    for (int b = first/2; b; b /= 2) {
        p = orbit_product(p,p);
        if (b&m) p = orbit_product(p,s);
        h = sample_peak(p);
        if (!(h >= 0x1p-64 && h <= 0x1p64)) return 0;
    }
    *u = p;
    return 1;
}

/* The elementary functions and this single Newton correction affect
 * only which dyadic center is tested. No accuracy assumption on them
 * is used to accept a list. */
static int ring_center(cpx before, cpx lead, int d, int m, Coeff *s, Coeff *u) {
    cpx c = ring_divide(before,lead);
    c.re /= -d;
    c.im /= -d;
    double r = exp(log(hypot(c.re,c.im))/m), theta = atan2(c.im,c.re)/m;
    cpx x = {r*cos(theta),r*sin(theta)};
    if (!ring_power(ring_value(x),m,u)) return 0;
    cpx e = {(c.re-u->re.h)-u->re.l,(c.im-u->im.h)-u->im.l};
    e = ring_divide(e,(cpx){u->re.h,u->im.h});
    *s = (Coeff){two_sum(x.re,(x.re*e.re-x.im*e.im)/m),
                 two_sum(x.im,(x.re*e.im+x.im*e.re)/m)};
    return ring_power(*s,m,u);
}

/* Check x*y*f - z*w*g = 0 over the exact dyadics, component by
 * component. At most four signed products per real component, each
 * split into four numbers. No nonzero limb is discarded. */
static inline int ring_grow(double *v, int length, double h) {
    int k = 0;
    for (int i = 0; i < length; ++i) {
        Pair p = two_sum(v[i],h);
        if (p.l) v[k++] = p.l;
        h = p.h;
    }
    if (h) v[k++] = h;
    return k;
}

static int ring_term(double *v, int len, double x, double y, double f) {
    if (!x || !y) return len;
    double h = x*y, l = fma(x,y,-h);
    double p = h*f, q = l*f;
    len = ring_grow(v,len,fma(l,f,-q));
    len = ring_grow(v,len,q);
    len = ring_grow(v,len,fma(h,f,-p));
    return ring_grow(v,len,p);
}

static int ring_equal(cpx x, cpx y, double f, cpx z, cpx w, double g) {
    double v[16];
    int k = ring_term(v,0,x.re,y.re,f);
    k = ring_term(v,k,x.im,y.im,-f);
    k = ring_term(v,k,z.re,w.re,-g);
    if (ring_term(v,k,z.im,w.im,g)) return 0;
    k = ring_term(v,0,x.re,y.im,f);
    k = ring_term(v,k,x.im,y.re,f);
    k = ring_term(v,k,z.re,w.im,-g);
    return !ring_term(v,k,z.im,w.re,-g);
}

typedef struct {
    int m, d, exact;
    double change;
    Coeff s;
} Ring;

/* Try the support step given by the first two nonzero coefficients.
 * Only the screen may use a subset. Every gap and row identity must
 * be checked before the vertices are considered. */
static int ring_shape(int n, const cpx *a, Ring *ring) {
    if (!arc_peak(a[0]) || !arc_peak(a[n])) return 0;
    int m = 1;
    while (m < n && !a[m].re && !a[m].im) ++m;
    if (n%m) return 0;
    int d = n/m;
    if (d > 1) {
        double x = arc_peak(a[m]), y = arc_peak(a[n-m]);
        double b = arc_peak(a[0]), t = arc_peak(a[n]);
        if (fmax(fmax(x,y),fmax(b,t)) < 0x1p400 &&
            x*y < 0.24*d*d*b*t) return 0;
    }
    for (int j = 0; j <= n; ++j) {
        if (!isfinite(a[j].re) || !isfinite(a[j].im)) return 0;
        if (((a[j].re || a[j].im) != 0) != (j%m == 0)) return 0;
    }
    int exact = 1;
    cpx before, lead;
    Coeff u;
    if (!ring_scale_pair(a[n-m],a[n],&before,&lead,&exact) ||
        !ring_center(before,lead,d,m,&ring->s,&u)) return 0;

    double total = 0.;
    for (int j = 0; j < d; ++j) {
        cpx x, y;
        if (!ring_scale_pair(a[j*m],a[(j+1)*m],&x,&y,&exact)) return 0;
        Coeff p = orbit_product(ring_value(x),ring_value((cpx){d-j,0.}));
        Coeff q = orbit_product(orbit_product(ring_value(y),u),ring_value((cpx){j+1,0.}));
        Coeff e = {orbit_add(p.re,q.re),orbit_add(p.im,q.im)};
        /* Relative defect of (d-j)*a[j*m] = -(j+1)*s^m*a[(j+1)*m]. */
        double r = size1(e) + 0x1p-68*(sample_peak(p)+sample_peak(q)) + 0x1p-800;
        total += r/sample_peak(q);
        if (!(total <= 0x1p-12)) return 0;
        if (exact && !ring_equal(x,lead,(double)d*(d-j),y,before,j+1))
            exact = 0;
    }
    ring->m = m;
    ring->d = d;
    ring->exact = exact;
    ring->change = (1.+0x1p-10)*total;
    return 1;
}

/* Form the proposed vertices from a unit grid. Very short grids
 * subsample a longer one so the same small-angle proof applies. */
static Coeff *ring_vertices(const Ring *ring) {
    int m = ring->m, step = m < 16 ? 16 : 1;
    int len = step*m, count = m%4 ? m : m/4;
    Coeff *w = malloc((size_t)len*sizeof(*w));
    if (!w) return NULL;
    if (m >= 16 && !(m&(m-1))) orbit_quadrant(w,count,0);
    else orbit_grid(w,count*step,len,0);
    for (int j = 0; j < count; ++j)
        w[j] = orbit_product(ring->s,w[j*step]);
    for (int j = count; j < m; ++j) {
        Coeff t = w[j-count];
        w[j] = (Coeff){{-t.im.h,-t.im.l},t.re};
    }
    return w;
}

static int ring_compare(const Ring *ring, const Coeff *w, const cpx *src, cpx *dst,
                        double tol, PolyRootsBounds *out, double *relative, int permute) {
    int m = ring->m, d = ring->d, n = m*d;
    double x = ring->s.re.h, y = ring->s.im.h;
    double scale = 1./sqrt(x*x+y*y), phase = permute ? atan2(y,x) : 0.;
    int *counts = permute ? calloc((size_t)m,sizeof(*counts)) : NULL;
    if (permute && !counts) return 0;
    double squares = 0, worst = 0;
    for (int k = 0; k < n; k += src ? 1 : d) {
        int j = k/d;
        if (permute) {
            /* The angle merely suggests an index. Both the geometric
             * distance and exact occupancy must pass afterwards. */
            double h = round((atan2(src[k].im,src[k].re)-phase)*(m/6.283185307179586));
            if (!(fabs(h) <= 2*m)) { free(counts); return 0; }
            j = ((int)h+2*m)%m;
            if (++counts[j] > d) { free(counts); return 0; }
        }
        Coeff v = w[j];
        double dx,dy;
        if (src) {
            Pair a = two_sum(v.re.h,-src[k].re), b = two_sum(v.im.h,-src[k].im);
            dx = fabs(a.h+v.re.l)+fabs(a.l);
            dy = fabs(b.h+v.im.l)+fabs(b.l);
        } else {
            for (int i = 0; i < d; ++i) dst[k+i] = (cpx){v.re.h,v.im.h};
            dx = fabs(v.re.l);
            dy = fabs(v.im.l);
        }
        if (!((dx+dy)*scale <= 0x1p-18/m)) { free(counts); return 0; }
        worst = fmax(worst,dx+dy);
        squares += (dx*dx+dy*dy)*(src ? 1 : d);
    }
    free(counts);
    double rms = ARC_PAD*scale*sqrt(squares/n) + 0x1p-60;
    double delta = (1.+0x1p-10)*n*rms;
    if (!(sqrt((double)m)*delta <= 0x1p-12)) return 0;
    double eta = ring->change;
    double bound = ARC_PAD*((1.+0x1p-10)*delta + eta)/(1.-eta);
    if (!(bound <= tol)) return 0;

    double rel = INFINITY;
    if (ring->exact) {
        double shift = 2*eta/m;
        rel = ARC_PAD*(ARC_PAD*scale*worst + 0x1p-60 + shift)/(1.-shift);
    }
    if (out) *out = (PolyRootsBounds){bound,bound,rel <= 1.e-10 ? -5 : -8,-8};
    if (relative) *relative = rel;
    return 1;
}

/* When m divides four, the entire polygon can be dyadic. Test that
 * possibility by exact product identities on the actual HIGH parts.
 * All factors in ring_equal have nonzero components in [2^-240,2^64]
 * in modulus. Even the residuals of two products are then normal.
 * Every success is exact for the stored input, including multiplicities. */
static int ring_dyadic_pair(cpx x) {
    return (!x.re || (fabs(x.re) >= 0x1p-240 && fabs(x.re) <= 0x1p64)) &&
           (!x.im || (fabs(x.im) >= 0x1p-240 && fabs(x.im) <= 0x1p64));
}

static int ring_exact_center(cpx z, int m, int d, cpx before, cpx lead) {
    const cpx one = {1.,0.};
    if (!ring_dyadic_pair(z)) return 0;
    for (int j=1; j<m; j*=2) {
        Coeff u = orbit_product(ring_value(z),ring_value(z));
        cpx y = {u.re.h,u.im.h};
        if (!ring_dyadic_pair(y) || !ring_equal(z,z,1.,y,one,1.)) return 0;
        z = y;
    }
    return ring_equal(z,lead,d,before,one,-1.);
}

static int ring_exact(const Ring *ring, const cpx *a, const cpx *src, cpx *dst) {
    int m = ring->m, d = ring->d, n = m*d;
    if (!ring->exact || (m!=1 && m!=2 && m!=4)) return 0;
    cpx before, lead;
    int exact = 1;
    if (!ring_scale_pair(a[n-m],a[n],&before,&lead,&exact) || !exact) return 0;
    cpx root = {ring->s.re.h,ring->s.im.h};
    if (!ring_exact_center(root,m,d,before,lead)) {
        /* An axis-aligned proposal can have a tiny perpendicular
         * component from the angle calculation. Recheck from scratch. */
        if (fabs(root.re)<fabs(root.im)) root.re = 0.;
        else root.im = 0.;
        if (!ring_exact_center(root,m,d,before,lead)) return 0;
    }
    cpx v[4] = {root, {-root.re,-root.im}, {-root.im,root.re}, {root.im,-root.re}};
    if (m==4) {
        cpx tmp = v[1];
        v[1] = v[2];
        v[2] = tmp;
    }
    if (src) {
        int counts[4] = {0};
        for (int k=0; k<n; ++k) {
            int i=0;
            while (i<m && (src[k].re!=v[i].re || src[k].im!=v[i].im)) ++i;
            if (i==m || ++counts[i]>d) return 0;
        }
    } else {
        for (int i=0; i<m; ++i)
            for (int k=0; k<d; ++k) dst[i*d+k]=v[i];
    }
    return 1;
}

/* For checking an external multiset, first try the natural order,
 * then a counted permutation. Never change an external list. */
static int matched_ring(int n, const cpx *a, const cpx *src, cpx *dst, double tol,
                        PolyRootsBounds *bounds, double *relative) {
    if (n < 2 || n > ARC_MAX || !a || (!src && !dst)) return 0;
    volatile double tiny = DBL_MIN;
    volatile double sub = tiny*0.5;
    if (fegetround() != FE_TONEAREST || sub*2 != tiny) return 0;
    Ring ring;
    if (!ring_shape(n,a,&ring)) return 0;
    if (ring_exact(&ring,a,src,dst)) {
        if (bounds) *bounds = (PolyRootsBounds){0.,0.,-5,-8};
        if (relative) *relative = 0.;
        return 1;
    }
    Coeff *w = ring_vertices(&ring);
    if (!w) return 0;
    int ok = ring_compare(&ring,w,src,dst,tol,bounds,relative,0);
    if (!ok && src) ok = ring_compare(&ring,w,src,NULL,tol,bounds,relative,1);
    free(w);
    return ok;
}
#endif
#endif
