#ifndef POLYROOTS_MATCHED_ORBIT_H
#define POLYROOTS_MATCHED_ORBIT_H

/* A matched regular polygon in O(m) work. Build a double-double grid
 * and use quarter turns when the size is divisible by four.
 * Known matching replaces the winding and power tests of orbit_check.
 * A supplied list is read only, even when the check fails. */
#if defined(POLYROOTS_HAVE_ARC) && defined(POLYROOTS_HAVE_ORBIT)
#define POLYROOTS_HAVE_MATCHED 1

static inline Coeff orbit_product(Coeff v, Coeff w) {
    Coeff t = {{0,0},{0,0}};
    accumulate(&t,v,w);
    t.re = two_sum(t.re.h,t.re.l);
    t.im = two_sum(t.im.h,t.im.l);
    return t;
}

static inline Pair orbit_div(Pair a, int n) {
    double x = a.h/n;
    return two_sum(x,(fma(-x,n,a.h)+a.l)/n);
}

static inline Pair orbit_add(Pair a, Pair b) {
    Pair t = two_sum(a.h,b.h);
    return two_sum(t.h,t.l+(a.l+b.l));
}

/* For non-power-of-two sizes use one very small angle. Evaluate
 * exp(i*pi/(2m)) through order 18, then double whole blocks at a time
 * instead of calling the trigonometric library for every vertex. */
static void orbit_grid(Coeff *w, int count, int m, int u) {
    const Pair half_pi = {0x1.921fb54442d18p+0,0x1.1a62633145c07p-54};
    Coeff angle = {{0,0},orbit_div(half_pi,m)};
    Coeff s = {{1,0},{0,0}}, term = s;
    w[0] = s;
    for (int k = 1; k <= 18; ++k) {
        term = orbit_product(term,angle);
        term.re = orbit_div(term.re,k);
        term.im = orbit_div(term.im,k);
        s.re = orbit_add(s.re,term.re);
        s.im = orbit_add(s.im,term.im);
    }
    for (int j = 0; j < u; ++j) w[0] = orbit_product(w[0],s);
    Coeff step = orbit_product(s,s);
    step = orbit_product(step,step);
    for (int h = 1; h < count; h *= 2) {
        for (int j = 0; j < h && h+j < count; ++j)
            w[h+j] = orbit_product(w[j],step);
        step = orbit_product(step,step);
    }
}

static void orbit_quadrant(Coeff *w, int count, int u) {
    w[0] = (Coeff){{1,0},{0,0}};
    int k = 0;
    for (int h = 1; h < count; h *= 2, ++k) {
        for (int j = h-1; j >= 0; --j) {
            Coeff v = w[j];
            w[2*j+1] = orbit_product(v,arc_steps[k]);
            w[2*j] = v;
        }
    }
    if (u) {
        /* exp(2 pi i u/(4m)). Index k-1 is the primitive m-th root. */
        Coeff offset = u == 2 ? arc_steps[k] : arc_steps[k+1];
        if (u == 3) offset = orbit_product(offset,arc_steps[k]);
        for (int j = 0; j < count; ++j) w[j] = orbit_product(w[j],offset);
    }
}

/* Pass either an existing list z, or space for a new list dst. In the
 * latter case the coefficients have not yet been validated. */
static int matched_orbit(int n, const cpx *a, const cpx *z, cpx *dst, double tol,
                         PolyRootsBounds *out, PolyRootsReport *report) {
    int u;
    if (n < 16 || n > ARC_MAX || !a || (!z && !dst)) return 0;
    int m = orbit_shape(n,a,&u);
    if (m < 16) return 0;
    int tabulated = !(m & (m-1)) && (!u || m <= ARC_MAX/4);
    int r = n-m, count = m%4 ? m : m/4;
    if (dst) {
        /* The exact middle zero run and both row identities are known.
         * Checking the high row now covers the whole input. */
        for (int k = m; k <= n; ++k)
            if (!isfinite(a[k].re) || !isfinite(a[k].im)) return 0;
        if (!a[n].re && !a[n].im) return 0;
        *report = (PolyRootsReport){0};
        if (r && polyroots_dispatch(r,NULL,a+m,dst,report,1)) return 0;
        report->lifted_roots += m;
        z = dst;
        dst += r;
    }
    double nh = 0, eh = 0;
    if (r) {
        /* The cofactor may have only a few terms. Avoid constructing a
         * packed tree when compensated products resolve it comfortably. */
        PolyRootsBounds small;
        if (short_check(r,a+m,z,tol/8,&small)) {
            nh = small.normwise;
            eh = small.envelope;
        } else if (polyroots_bound_product(r,a+m,z,192,&nh,&eh) || nh > tol || eh > tol) {
            return 0;
        }
    }
    z += r;
    Coeff *w = malloc((size_t)count*sizeof(*w));
    if (!w) return 0;
    if (tabulated) orbit_quadrant(w,count,u);
    else orbit_grid(w,count,m,u);

    double squares = 0;
    for (int j = 0; j < count; ++j) {
        double x = w[j].re.h, y = w[j].im.h;
        double dx = fabs(w[j].re.l), dy = fabs(w[j].im.l);
        if (dst && count == m) {
            dst[j] = (cpx){x,y};
            squares += dx*dx+dy*dy;
        } else if (dst) {
            dst[j]         = (cpx){ x, y};
            dst[j+count]   = (cpx){-y, x};
            dst[j+2*count] = (cpx){-x,-y};
            dst[j+3*count] = (cpx){ y,-x};
            squares += 4*(dx*dx+dy*dy);
        } else {
            for (int l = j; l < m; l += count) {
                double ex = fabs(x-z[l].re)+dx, ey = fabs(y-z[l].im)+dy;
                if (ex+ey > 0x1p-18/m) { free(w); return 0; }
                squares += ex*ex+ey*ey;
                double t = x; x = -y; y = t;
                t = dx; dx = dy; dy = t;
            }
        }
    }
    free(w);
    /* At each vertex use the computed residual plus a uniform error
     * for the high+low grid. Parseval bounds all coefficients at once.
 */
    double rms = ARC_PAD*sqrt(squares/m) + (tabulated ? 0x1p-82 : 0x1p-62);
    double orbit = (1.+0x1p-10)*m*rms*sqrt(0.5*orbit_weight(r,a+m));
    double nb = (orbit+2*nh)*ARC_PAD, eb = (orbit+2*eh)*ARC_PAD;
    if (!(nb <= tol && eb <= tol)) return 0;
    if (out) *out = (PolyRootsBounds){nb,eb,-4,-4};
    return 1;
}

#endif
#endif
