#ifndef POLYROOTS_ARC_POWER_H
#define POLYROOTS_ARC_POWER_H

/* Find a common repetition factor without changing the order. A tie in
 * phase sorting may hide an opportunity but cannot invent a repetition. */
static inline int arc_repetitions(const cpx *z, int n) {
    int d = n;
    for (int k = 0; k < n; ) {
        int j = k+1;
        while (j < n && z[k].re == z[j].re && z[k].im == z[j].im) ++j;
        for (int r = j-k; r; ) {
            int t = d%r;
            d = r;
            r = t;
        }
        if (d==1) return 1;
        k = j;
    }
    return d;
}

/* Given conjugated grid values in bit-reversed order, recover the
 * monic coefficients. Only the leading term can alias at n == m. */
static void arc_recover(const ArcPlan *p, ArcNode *c) {
    int m = p->length;
    arc_fft(p,p->z,m);
    for (int j = 0; j < c->n; ++j) {
        Coeff x = arc_at(p->z,j);
        x.re = two_sum(x.re.h/m,x.re.l/m);
        x.im = two_sum(-x.im.h/m,-x.im.l/m);
        if (!j && c->n == m) {
            Pair t = two_sum(x.re.h,-1.);
            x.re = two_sum(t.h,t.l+x.re.l);
        }
        c->c[j] = x;
    }
    c->c[c->n] = (Coeff){{1,0},{0,0}};
}

typedef struct { ArcVec v; ArcV size, err; } ArcPower;

static inline int arc_power_step(ArcPower *out, ArcPower a, ArcPower b) {
    ArcV prod = a.size*b.size;
    ArcV err = (a.size+a.err)*b.err+b.size*a.err;
    out->v = arc_times(a.v,b.v);
    out->size = arc_broadcast(ARC_PAD)*prod+arc_broadcast(ARC_DUST);
    out->err = arc_broadcast(ARC_PAD)*(err+arc_broadcast(80.*0x1p-106)*prod)
               +arc_broadcast(ARC_DUST);
    return arc_in_range(out->size+out->err);
}

/* Compute a power in frequency space. A single short product covers
 * one copy. Start each binary powering with its own pointwise bound. */
static int arc_power_grid(const ArcPlan *p, ArcNode *c, const ArcNode *a, int d) {
    int m = p->length, ra = m/a->len;
    int first = 1;
    while (first <= d/2) first *= 2;
    if (arc_forward(p,a,p->x,m)) return 0; /* need ordinary FFT constants */
    ArcV delta = arc_broadcast(16000.*0x1p-106*a->sum+ARC_DUST);
    ArcV hi = arc_broadcast(0.), sq = hi;
    /* The sampled short factor has an L2 discrepancy. It gives
     * sqrt(degree) times that allowance pointwise, used only to
     * majorize the derivative. The arc case has pointwise bounds. */
    ArcV lift = arc_broadcast(sqrt((double)a->n)*a->residual);
    for (int j = 0; j < m; j += ARC_LANES) {
        ArcPower base = {arc_get(p->x,j),
                         arc_broadcast(ARC_PAD)*arc_moduli(p->x,NULL,j)+arc_broadcast(ARC_DUST),
                         arc_broadcast(ARC_PAD)*(arc_children(a->error,j,ra)+delta)};
        if (!arc_in_range(base.size+base.err)) return 0;
        ArcPower t = base;
        ArcV start = arc_maximum(arc_broadcast(1.),arc_broadcast(ARC_PAD)*(base.size+base.err+lift));
        ArcV r = start, derivative = arc_broadcast(1.);
        for (int b = first/2; b; b /= 2) {
            if (!arc_power_step(&t,t,t)) return 0;
            if ((b&d) && !arc_power_step(&t,t,base)) return 0;
            if (a->residual) {
                derivative *= r+r;
                r *= r;
                if (b&d) {
                    derivative = arc_fma(derivative,start,r);
                    r *= start;
                }
                if (!arc_in_range(derivative) || !arc_in_range(r)) return 0;
            }
        }
        if (a->residual) {
            hi = arc_maximum(hi,derivative);
            sq = arc_fma(derivative,derivative,sq);
        }
        t.v.i = arc_neg(t.v.i);
        arc_put(p->x,j,t.v);
        arc_store(c->error+j,t.err);
    }
    double peak = arc_transform_peak(p->x,m);
    double last = 17000.*0x1p-106*(1.+peak)+ARC_DUST;
    double gain = 0., squares = 0.;
    if (a->residual) {
        double v[ARC_LANES], w[ARC_LANES];
        arc_store(v,hi);
        arc_store(w,sq);
        for (int i = 0; i < ARC_LANES; ++i) {
            gain = fmax(gain,v[i]);
            squares += w[i];
        }
    }
    /* Cauchy-Schwarz for the mean of the absolute errors, maximum
     * derivative for their RMS. */
    c->uniform = ARC_PAD*(last + a->residual*sqrt(squares/m));
    c->residual = ARC_PAD*(last + a->residual*gain);
    for (int j = 0; j < m; ++j) {
        arc_set(p->z,p->reverse[j],arc_at(p->x,j));
    }
    arc_recover(p,c);
    return arc_measure(c);
}

#endif
