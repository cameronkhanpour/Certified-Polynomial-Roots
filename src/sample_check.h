#ifndef POLYROOTS_SAMPLE_CHECK_H
#define POLYROOTS_SAMPLE_CHECK_H

/* Independent global check by sampling the factored polynomial.
 * No assumption on separation, root order,
 * or accuracy of the proposed list. Only ARC_ACCEPT authorizes a list. */

#define SAMPLE_ORDER 52
#define SAMPLE_DIRECT 64

typedef struct {
    Coeff v;
    int exponent;
} ScaledProduct;

typedef struct {
    ArcPlan *plan;
    Coeff reciprocal[SAMPLE_ORDER+1];
} SampleWork;

static inline Coeff sample_one(void) {
    return (Coeff){{1.,0.},{0.,0.}};
}

static inline Coeff sample_scale(Coeff a, double r) {
    return (Coeff){{r*a.re.h,r*a.re.l},{r*a.im.h,r*a.im.l}};
}

static inline double sample_peak(Coeff a) {
    return fmax(fabs(a.re.h),fabs(a.im.h));
}

static inline Pair sample_sum(Pair a, Pair b) {
    Pair s = two_sum(a.h,b.h);
    return two_sum(s.h,s.l+(a.l+b.l));
}

static inline Coeff sample_add(Coeff a, Coeff b) {
    return (Coeff){sample_sum(a.re,b.re),sample_sum(a.im,b.im)};
}

static inline Coeff sample_factor(Coeff x, cpx z) {
    Pair a = two_sum(x.re.h,-z.re), b = two_sum(x.im.h,-z.im);
    return (Coeff){two_sum(a.h,a.l+x.re.l),two_sum(b.h,b.l+x.im.l)};
}

static inline Coeff sample_mul(Coeff a, Coeff b) {
    Coeff v = {0};
    accumulate(&v,a,b);
    v.re = two_sum(v.re.h,v.re.l);
    v.im = two_sum(v.im.h,v.im.l);
    return v;
}

static inline void sample_normalize(ScaledProduct *p) {
    double peak = sample_peak(p->v);
    if ((peak < 0x1p-80 && peak) || peak > 0x1p80) {
        int e;
        frexp(peak,&e);
        p->v = sample_scale(p->v,ldexp(1.,-e));
        p->exponent += e;
    }
}

static inline void sample_multiply(ScaledProduct *p, Coeff d) {
    p->v = sample_mul(p->v,d);
    sample_normalize(p);
}

static inline ArcVec sample_fill(Coeff x) {
    return (ArcVec){{arc_broadcast(x.re.h),arc_broadcast(x.re.l)},
                    {arc_broadcast(x.im.h),arc_broadcast(x.im.l)}};
}

static inline ArcVec sample_plus(ArcVec x, ArcVec y) {
    return (ArcVec){arc_add(x.r,y.r),arc_add(x.i,y.i)};
}

static inline ArcVec sample_scaled(ArcVec x, ArcV s) {
    return (ArcVec){{x.r.h*s,x.r.l*s},{x.i.h*s,x.i.l*s}};
}

static inline ArcVec sample_factors(ArcVec x, cpx z) {
    ArcPair a = arc_sum(x.r.h,arc_broadcast(-z.re)), b = arc_sum(x.i.h,arc_broadcast(-z.im));
    return (ArcVec){arc_sum(a.h,a.l+x.r.l),arc_sum(b.h,b.l+x.i.l)};
}

static inline int sample_within(ArcV x, double lo, double hi) {
#if ARC_LANES == 8
    __mmask8 mask = _mm512_cmp_pd_mask(x,arc_broadcast(lo),_CMP_GE_OQ);
    return _mm512_mask_cmp_pd_mask(mask,x,arc_broadcast(hi),_CMP_LE_OQ)==255;
#elif ARC_LANES == 4
    return _mm256_movemask_pd(_mm256_and_pd(_mm256_cmp_pd(x,arc_broadcast(lo),_CMP_GE_OQ),
                                            _mm256_cmp_pd(x,arc_broadcast(hi),_CMP_LE_OQ)))==15;
#else
    return x>=lo && x<=hi;
#endif
}

static inline Coeff sample_normal(Coeff c) {
    return (Coeff){two_sum(c.re.h,c.re.l),two_sum(c.im.h,c.im.l)};
}

/* Retain the residual of both limb differences before scaling up.
 * Their exact sums can be closer than a single floating-point ulp. */
static inline ArcPair sample_delta(ArcPair a, ArcPair b) {
    ArcPair h = arc_sum(a.h,b.h), l = arc_sum(a.l,b.l);
    ArcPair z = arc_sum(h.h,l.h);
    return arc_sum(z.h,(z.l+h.l)+l.l);
}

static inline ArcVec sample_displacement(ArcVec x, ArcVec minus) {
    return (ArcVec){sample_delta(x.r,minus.r),sample_delta(x.i,minus.i)};
}

/* A corrected reciprocal for all the far differences in a batch.
 * Dummy lanes use the denominator one and a zero multiplier. */
static inline ArcVec sample_ratios(ArcVec d, ArcV size) {
    ArcV scale = arc_broadcast(1.)/(d.r.h*d.r.h+d.i.h*d.i.h);
    ArcVec a = {{d.r.h*scale,arc_broadcast(0.)},{-d.i.h*scale,arc_broadcast(0.)}};
    ArcVec y = arc_times(d,a);
    ArcVec e = sample_plus(sample_fill(sample_one()),(ArcVec){arc_neg(y.r),arc_neg(y.i)});
    return sample_scaled(sample_plus(a,arc_times(a,e)),size);
}

static inline ArcVec sample_renormalize(ArcVec x, int *ex, ArcArray tmp, double threshold) {
    ArcV h = arc_maximum(arc_unsigned(x.r.h),arc_unsigned(x.i.h));
    if (sample_within(h,1./threshold,threshold)) return x;
    arc_put(tmp,0,x);
    for (int i = 0; i < ARC_LANES; ++i) {
        ScaledProduct u = {arc_at(tmp,i),ex[i]};
        sample_normalize(&u);
        ex[i] = u.exponent;
        arc_set(tmp,i,u.v);
    }
    return arc_get(tmp,0);
}

/* A whole batch shares the range reduction. The largest log controls
 * the number of squarings, and binary scales are tracked separately. */
static int sample_exp(const SampleWork *w, int first, int *ex, ArcArray out) {
    const ArcPlan *p = w->plan;
    double peak = 0.;
    for (int i = 0; i < ARC_LANES; ++i) {
        Coeff z = arc_at(p->y,first+i);
        if (!(fabs(z.re.h) <= p->length && fabs(z.im.h) <= p->length)) return 0;
        peak = fmax(peak,sample_peak(z));
        ex[i] = 0;
    }
    ArcVec one = sample_fill(sample_one()), t = one;
    if (peak) {
        int s;
        frexp(peak,&s);
        s = s < -6 ? 0 : s+6;
        ArcVec x = sample_scaled(arc_get(p->y,first),arc_broadcast(ldexp(1.,-s)));
        for (int j = 16; j; --j) {
            ArcVec v = arc_times(arc_times(t,x),sample_fill(w->reciprocal[j]));
            t = sample_plus(one,v);
        }
        for (int j = 0; j < s; ++j) {
            for (int i = 0; i < ARC_LANES; ++i) ex[i] *= 2;
            t = sample_renormalize(arc_times(t,t),ex,out,0x1p80);
        }
    }
    arc_put(out,0,t);
    return 1;
}

/* Consecutive targets in a leaf see the same source list. Renormalize
 * only when needed. Starting at 2^+-300 an additional four factors
 * of magnitude in [2^-96,2^98] still leave ample exponent room. */
static int sample_direct(const SampleWork *w, int start, int length, ScaledProduct base,
                         const cpx *z, int count) {
    const ArcPlan *p = w->plan;
    double row[4*ARC_LANES];
    ArcArray tmp = arc_array(row,ARC_LANES);
    for (int j = start; j < start+length; j+=ARC_LANES) {
        ArcVec x = arc_get(p->x,j), q = sample_fill(base.v);
        int ex[ARC_LANES] = {0};
        for (int k = 0; k < count; ++k) {
            ArcVec d = sample_factors(x,z[k]);
            ArcV mag = arc_maximum(arc_unsigned(d.r.h),arc_unsigned(d.i.h));
            if (!sample_within(mag,0x1p-96,0x1p98)) {
                arc_put(tmp,0,d);
                for (int i = 0; i < ARC_LANES; ++i) {
                    double h = sample_peak(arc_at(tmp,i));
                    if (h && h < 0x1p-96) return 0;
                }
            }
            q = arc_times(q,d);
            if ((k&3)!=3 && k+1 < count) continue;
            q = sample_renormalize(q,ex,tmp,0x1p300);
        }
        arc_put(tmp,0,q);
        double buf[4*ARC_LANES];
        ArcArray e = arc_array(buf,ARC_LANES);
        int offset[ARC_LANES];
        if (!sample_exp(w,j,offset,e)) return 0;
        for (int i = 0; i < ARC_LANES; ++i) {
            ScaledProduct value = {sample_normal(arc_at(tmp,i)),base.exponent+ex[i]+offset[i]};
            sample_normalize(&value);
            sample_multiply(&value,sample_normal(arc_at(e,i)));
            Coeff y = {0};
            if (sample_peak(value.v) && value.exponent >= -540) {
                if (value.exponent > 256) return 0;
                y = sample_scale(value.v,ldexp(1.,value.exponent));
                if (!(sample_peak(y) <= 0x1p150)) return 0;
            }
            y.im.h = -y.im.h;
            y.im.l = -y.im.l;
            arc_set(p->z,p->reverse[j+i],y);
        }
    }
    return 1;
}

/* Sum inverse powers in parallel across sources in the current box. */
static void sample_far(const SampleWork *w, int start, int length, Coeff center, double radius,
                       ScaledProduct *base, const cpx *z, int count) {
    const ArcPlan *p = w->plan;
    ArcVec total[SAMPLE_ORDER+1] = {0}, parts[SAMPLE_ORDER+1] = {0};
    ArcVec *sum = total;
    const int batch = 512;
    double row[4*ARC_LANES];
    ArcArray tmp = arc_array(row,ARC_LANES);
    for (int k = 0; k < count; k+=ARC_LANES) {
        if (k && !(k%batch)) {
            if (sum != total) {
                for (int j = 1; j <= SAMPLE_ORDER; ++j)
                    total[j] = sample_plus(total[j],parts[j]);
                memset(parts,0,sizeof(parts));
            }
            sum = parts;
        }
        double r[ARC_LANES];
        for (int i = 0; i < ARC_LANES; ++i) {
            Coeff d = sample_one();
            if (k+i < count) {
                d = sample_factor(center,z[k+i]);
                sample_multiply(base,d);
            }
            r[i] = k+i < count ? radius : 0.;
            arc_set(tmp,i,d);
        }
        ArcVec u = sample_ratios(arc_get(tmp,0),arc_load(r));
        ArcVec v = arc_times(u,u);
        ArcVec x = u, y = v;
        sum[1] = sample_plus(sum[1],u);
        sum[2] = sample_plus(sum[2],v);
        for (int j = 3; j <= SAMPLE_ORDER; j+=2) {
            x = arc_times(x,v);
            y = arc_times(y,v);
            sum[j] = sample_plus(sum[j],x);
            sum[j+1] = sample_plus(sum[j+1],y);
        }
    }
    if (sum != total) {
        for (int j = 1; j <= SAMPLE_ORDER; ++j)
            total[j] = sample_plus(total[j],parts[j]);
    }
    sum = total;
    for (int j = 1; j <= SAMPLE_ORDER; ++j) {
        Coeff s = {0};
        arc_put(tmp,0,sum[j]);
        for (int i = 0; i < ARC_LANES; ++i)
            s = sample_add(s,sample_normal(arc_at(tmp,i)));
        s = sample_mul(s,w->reciprocal[j]);
        sum[j] = sample_fill(j&1 ? s : sample_scale(s,-1.));
    }
    ArcVec minus = sample_fill(sample_scale(center,-1.));
    for (int k = start; k < start+length; k+=ARC_LANES) {
        ArcVec x = arc_get(p->x,k);
        ArcVec v = sample_scaled(sample_displacement(x,minus),arc_broadcast(1./radius));
        ArcVec h = sum[SAMPLE_ORDER];
        for (int j = SAMPLE_ORDER-1; j; --j)
            h = sample_plus(arc_times(h,v),sum[j]);
        arc_put(p->y,k,sample_plus(arc_get(p->y,k),arc_times(h,v)));
    }
}

/* Each source is either handled here, or left in the prefix passed
 * to both children. The children may permute that prefix in place.
 * The partial product at the center and the log of the relative
 * variation are accumulated separately. */
static int sample_box(const SampleWork *w, int start, int length, ScaledProduct base,
                      cpx *z, int count) {
    if (length <= SAMPLE_DIRECT || count < 8)
        return sample_direct(w,start,length,base,z,count);
    const ArcPlan *p = w->plan;
    Coeff center = arc_at(p->x,start+length/2);
    double radius = 4.*length/p->length;
    int near_count = 0;
    for (int k = 0; k < count; ++k) {
        double x = center.re.h-z[k].re, y = center.im.h-z[k].im;
        if (x*x+y*y < 6.25*radius*radius) {
            cpx swap = z[near_count];
            z[near_count++] = z[k];
            z[k] = swap;
        }
    }
    if (near_count < count)
        sample_far(w,start,length,center,radius,&base,z+near_count,count-near_count);
    int half = length/2;
    return sample_box(w,start,half,base,z,near_count) &&
           sample_box(w,start+half,half,base,z,near_count);
}

/* Sample and recover the coefficients of the monic product. A
 * residual in coefficient 2-norm suffices, also for the power path.
 * Only a small base polynomial uses the optional all-direct loop. */
static int sample_recover(ArcNode *c, cpx *z, int n, int direct) {
    int m = 8;
    while (m < n) m *= 2;
    ArcPlan p = {0};
    if (!arc_plan(&p,m,1,0)) return 0;
    SampleWork w = {.plan=&p};
    for (int j = 1; j <= SAMPLE_ORDER; ++j) {
        double x = 1./j;
        w.reciprocal[j].re = (Pair){x,fma(-x,j,1.)*x};
    }
    for (int j = 0; j < m/2; ++j) {
        Coeff x = arc_at(p.w,m/2+j);
        arc_set(p.x,j,x);
        arc_set(p.x,j+m/2,sample_scale(x,-1.));
    }
    memset(p.y.rh,0,(size_t)4*m*sizeof(double));
    int ok = 0;
    ScaledProduct one = {sample_one(),0};
    if (direct ? !sample_direct(&w,0,m,one,z,n) : !sample_box(&w,0,m,one,z,n)) goto done;
    if (!arc_node(c,n,1,0)) goto done;
    arc_recover(&p,c);
    ok = arc_measure(c);
    if (ok) {
        double rho = direct ? (n+8.)*0x1p-94 : (n+1.)*0x1p-89;
        c->uniform = c->residual = rho*c->norm+ARC_DUST;
        c->error[0] = 0.;
    } else free(c->c);
done:
    free(p.data);
    free(p.reverse);
    return ok;
}

static int sample_base(ArcNode *base, const cpx *z, int n, int stride) {
    cpx *roots = malloc((size_t)n*sizeof(*roots));
    if (!roots) return 0;
    for (int i = 0; i < n; ++i) roots[i] = z[i*stride];
    int ok = sample_recover(base,roots,n,stride > 1 && n<=1024);
    free(roots);
    return ok;
}

/* Automatic dispatch uses the expected error floor as a cost screen.
 * The estimate cannot authorize a list. All bounds are recomputed
 * from the actual evaluated product, on a private copy of the roots. */
static int sample_try(int n, const cpx *a, const cpx *z, double tol, int screen,
                      PolyRootsBounds *out) {
    if (n < 1 || n > ARC_MAX || fegetround() != FE_TONEAREST) return ARC_UNDECIDED;
    volatile double tiny = DBL_MIN;
    volatile double sub = tiny*0.5;
    double low = fmin(arc_peak(a[0]),arc_peak(a[n]));
    if (sub*2 != tiny || low < 0x1p-96) return ARC_UNDECIDED;
    double sum = 0.;
    for (int j = 0; j <= n; ++j) {
        if (arc_peak(a[j]) > 0x1p96 || (j<n && arc_peak(z[j]) > 0x1p96))
            return ARC_UNDECIDED;
        if (screen) sum += a[j].re*a[j].re + a[j].im*a[j].im;
    }
    if (screen && (n+1.)*0x1p-89*sqrt(sum) > 0.85*tol*low) return ARC_UNDECIDED;
    ArcNode product;
    if (!sample_base(&product,z,n,1)) return ARC_UNDECIDED;
    int decision = arc_compare(&product,a,NULL,NULL,tol,out);
    free(product.c);
    if (decision != ARC_UNDECIDED) out->first_bits = out->last_bits = -6;
    return decision;
}
#endif
