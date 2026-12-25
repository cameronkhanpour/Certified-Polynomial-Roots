/* A single native call keeps the compensated grid private while a
 * candidate reader uses a copy of its leading components. The callback
 * runs outside the parallel region. No data it supplies can replace a
 * sample, phase, weight, mass bound, or coefficient in the disk test. */
#if !defined(CERTIFIED_ROOTS_PAIRED) || defined(CERTIFIED_ROOTS_SPECTRAL) || defined(CERTIFIED_ROOTS_BAND)
#error "retained arc verification requires ordinary paired refinement"
#endif

#ifdef CERTIFIED_ROOTS_ARC_DYAD
typedef int (*ArcReader)(const Z *copy, int count, Z *roots, const Z *ends, int length);

/* Pull both end windows directly from the retained two-site grids.
 * The upper window stays in ascending order. Real packing puts the
 * independent side signal in the imaginary component, so ignore it.
 * Do the cancellation in two limbs before rounding the proposal copy. */
static void dyad_window(const Workspace *q, Z *dst, int start, int length) {
    const int mid = q->n/2;
    const D *weight = q->weights + (q->real ? mid+1 : 0);
    int limit = start+length;
    for (int i = start - start%(2*LANES); i < limit; i += 2*LANES) {
        const B *p = q->pairs + i/LANES;
        B plus = renorm(bplus(p[0],p[1]));
        B minus = renorm(bminus(p[0],p[1]));
        double x[2][LANES], y[2][LANES];
        memcpy(x[0], &plus.x.h, sizeof(V));
        memcpy(x[1], &minus.x.h, sizeof(V));
        memcpy(y[0], &plus.y.h, sizeof(V));
        memcpy(y[1], &minus.y.h, sizeof(V));
        for (int lane = 0; lane < 2*LANES; ++lane) {
            int j = i+lane;
            if (j < start || j >= limit)
                continue;
            double inv = .5 / weight[abs(j-mid)].h;
            dst[j-start] = (Z){x[lane%2][lane/2]*inv, q->real ? 0. : y[lane%2][lane/2]*inv};
        }
    }
}
#else
typedef int (*ArcReader)(const Z *copy, int count, Z *roots);
#endif

/* The polar proposal already lives at a grid angle plus a local
 * displacement. Keep its log radius and angle in turns until a terminal
 * Cartesian solve is needed. Every guard and disk check is still applied. */
static int choose_polar(Guess *g, Z z, int full, int final) {
    double rho = z.x;
    /* Keep exp(rho) strictly between 2^-20 and 2^20 even after
     * converting a terminal proposal to Cartesian coordinates. */
    if (!(fabs(rho) <= 13.86 && fabs(z.y) <= 1.0))
        return -1;
    int r = 0, m = full;
    if (fabs(rho) * m >= 48.) {
        r = 1;
        while (r < final && m * fabs(rho) >= 224.) {
            ++r;
            m /= 2;
        }
    }
    g->reverse = r && rho > 0.;
    const double turn = 0x1.921fb54442d18p+2;
    double theta = g->reverse ? -z.y : z.y;
    if (r == final) {
        double norm = exp(-fabs(rho));
        g->x = (Z){norm*cos(turn*theta), norm*sin(turn*theta)};
        g->j = 0;
        return r;
    }
    double t = theta*m, j = nearbyint(t);
    if (!(j >= -m && j <= m))
        return -1;
    g->j = ((int)j) & (m-1);
    g->x = (Z){t-j, (r ? m*fabs(rho)-168. : -m*rho)/turn};
    return r;
}

static Samples retained_samples(double *base, int m) {
    int stride = m + 2*SIDE_REACH;
    double *x = base + SIDE_REACH;
    return (Samples){x, x+stride, x+2*stride, x+3*stride};
}

static int retain_middle(Workspace *q, int m, double *charge, Z *roots, ArcReader propose,
                         int *polar) {
    Sector empty = {0};
    Guess unused = {0};
    q->charge = charge;
    q->ordered = &unused;
    short_table(q->w, m, q->tab);
    /* The ordinary kernels prepare and wrap their samples, with no
     * candidates yet. Keep their exact upper bounds for the later read. */
    int rc = q->real ? run_pair(q, m, empty, empty, 1) : run_grid(q, m, 0, empty);
    q->ordered = NULL;
    q->charge = NULL;
    if (rc)
        return rc;
    if (!(charge[0] >= 1. && charge[1] >= 1.))
        return -104;
    Samples sm = retained_samples(q->data, m);
    int count = q->real ? m/2+1 : m;
    size_t slots = count;
#ifdef CERTIFIED_ROOTS_ARC_DYAD
    int length = 3*(m/32)+1;
    if (length < 512)
        length = 512;
    if (length > q->n+1)
        return -100;
    slots += 2*length;
    q->stats[2] += slots*sizeof(Z);
#endif
    Z *view = malloc(slots*sizeof(Z));
    if (!view)
        return -102;
    for (int j = 0; j < count; ++j)
        view[j] = (Z){sm.rh[j], sm.ih[j]};
#ifdef CERTIFIED_ROOTS_ARC_DYAD
    Z *ends = view+count;
    dyad_window(q, ends, 0, length);
    dyad_window(q, ends+length, q->n+1-length, length);
    rc = propose(view, count, roots, ends, length);
#else
    rc = propose(view, count, roots);
#endif
    free(view);
    if (rc != 0 && rc != 1)
        return -105;
    *polar = rc;
    return supported() ? 0 : -100;
}

static int retained_sector(Workspace *q, int m, Samples sm, int den, const D *filter,
                           double A, double weighted, Sector group) {
    int reach = !den ? CENTER : den == 42 ? WIDE_REACH : STANDARD_REACH;
    q->stats[6] += (uint64_t)(group.count[0]+group.count[1])*(2*reach+1);
    for (int rev = 0; rev <= !!den; ++rev) {
        for (int i = 0; i < group.count[rev]; i += LANES) {
            int left = group.count[rev]-i;
            int rc = focus_group(q->ordered + group.begin[rev] + i,
                                 left < LANES ? left : LANES, sm, q->w, m, q->anchors,
                                 filter, A, weighted, den, 0, 0, q->out, q->errors);
            if (rc < 0)
                return rc;
        }
    }
    return 0;
}

static int check_retained(Workspace *q, int m, const double *charge, const Sector *sectors) {
    /* Use the original center formula. First-side candidates, if any,
     * are read from the separated side component on real input only. */
    if (sectors[0].count[1])
        return -103;
    D filter[SIDE_REACH+1];
    q->stats[5]++;
    if (sectors[0].count[0]) {
        focus_tables(q->anchors, m, 0, q->tab);
        for (int i = 0; i <= CENTER; ++i)
            filter[i] = exponential((C){line(-(double)i*i/16.), line(0.)}, 10, q->tab).x;
        int rc = retained_sector(q, m, retained_samples(q->data, m), 0, filter,
                                 charge[0], charge[1], sectors[0]);
        if (rc < 0)
            return rc;
    }
    if (q->real && (sectors[1].count[0] || sectors[1].count[1])) {
        int n = q->n, den = pair_den(n, m);
        int reach = den == 42 ? WIDE_REACH : STANDARD_REACH;
        D slope = by(focus_pi, 4./m);
        D d0 = times(slope, slope), delta = by(d0, (double)den/16.);
        int power = 2 + (int)(d0.h*(double)n*n*.36);
        double gain = ldexp(1., power);
        q->stats[5]++;
        pair_anchors(q->anchors, n, m, den, delta, q->w, q->tab);
        for (int i = 0; i <= reach; ++i) {
            D arg = by(q->tab->inv[den], -(double)i*i);
            filter[i] = exponential((C){arg, line(0.)}, 10, q->tab).x;
        }
        Samples side = retained_samples((double *)q->grid, m);
        int rc = retained_sector(q, m, side, den, filter, charge[0],
                                 1. + charge[1]/gain, sectors[1]);
        if (rc < 0)
            return rc - 10;
    }
    return 0;
}
