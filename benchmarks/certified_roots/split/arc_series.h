/* Certified Taylor recurrence in Q100 for arcs.py.
 *
 * Each input complex number is a pair of real and imaginary two-limb
 * digits. The recurrence uses one series row per term, followed by one
 * extra row for the output, and no factorials.
 */
#ifndef CERTIFIED_ROOTS_ARC_SERIES_H
#define CERTIFIED_ROOTS_ARC_SERIES_H
enum { ARC_ORDER=64, ARC_TERMS=64 };
typedef struct { wide x,y; } arc_z;
static const wide AUNIT = (wide)1<<100;

static inline arc_z arc_join(fixed x) { return (arc_z){join(x.r),join(x.i)}; }
static inline wide arc_abs(wide x) { return x<0?-x:x; }
static inline wide arc_size(arc_z v) { return arc_abs(v.x)+arc_abs(v.y); }
static inline arc_z arc_add(arc_z a, arc_z b) {
    return (arc_z){a.x+b.x,a.y+b.y};
}
static inline arc_z arc_mul(arc_z a, arc_z b) {
    digit x=split(a.x),y=split(a.y),u=split(b.x),v=split(b.y);
    return (arc_z){mul(x,u)-mul(y,v),mul(x,v)+mul(y,u)};
}
static inline arc_z arc_real(arc_z a, digit r) {
    return (arc_z){mul(split(a.x),r),mul(split(a.y),r)};
}
static inline arc_z arc_div(arc_z a, int k) {
    return (arc_z){floor_div(a.x,k),floor_div(a.y,k)};
}

/* Called only when |z|_1 <= 0.51. The exact degree-24 exponential
 * has an absolute tail below 16 grid units even at this cutoff. */
static inline arc_z arc_exp(arc_z z) {
    arc_z x={AUNIT,0};
    for (int j=24;j>0;j--) {
        x=arc_div(arc_mul(x,z),j);
        x.x+=AUNIT;
    }
    return x;
}

static int arc_phase(const fixed *powers, uint64_t index, arc_z *value) {
    while (index) {
        if (index&1) {
            if (!good(powers->r) || !good(powers->i)) return 0;
            *value=arc_mul(*value,arc_join(*powers));
            if (arc_size(*value)>2*AUNIT) return 0;
        }
        powers++;
        index>>=1;
    }
    return 1;
}

typedef struct {
    digit t, speed;
    arc_z c, deriv, g[ARC_ORDER+1];
} arc_row;

/* Refine the root and the negative derivative reciprocal together.
 * An unsuccessful iteration only declines this fast implementation. */
static int arc_center(arc_row *rows, int n, arc_z *reciprocal, wide *mass, wide *xnorm) {
    arc_z x={0,0}, r={AUNIT,0};
    for (int it=0;it<12;it++) {
        wide norm=arc_size(x), sum=0;
        if (norm>AUNIT || arc_size(r)>4*AUNIT) return 0;
        arc_z f={0,0}, d={0,0};
        for (int i=0;i<=n;i++) {
            arc_row *a=rows+i;
            a->g[0]=arc_mul(a->c,arc_exp(arc_real(x,a->t)));
            a->deriv=arc_real(a->g[0],a->t);
            sum+=arc_size(a->g[0]);
            if (i<n) {
                f=arc_add(f,a->g[0]);
                d=arc_add(d,a->deriv);
            }
        }
        if (sum>16*AUNIT) return 0;
        arc_z delta=arc_mul(d,r);
        delta.x+=AUNIT;
        if (arc_size(f)<=((wide)1<<18) && arc_size(delta)<=((wide)1<<18)) {
            *mass=sum;
            *xnorm=norm;
            *reciprocal=r;
            return 1;
        }
        r=arc_add(r,arc_mul(r,delta));
        if (arc_size(r)>4*AUNIT) return 0;
        x=arc_add(x,arc_mul(f,r));
    }
    return 0;
}

/* Extend the coefficient arrays in order. Before the step through k,
 * sum |x_j|_1 <= 1 and the sum over the g rows is at most 16.
 * Compute the weighted convolution BEFORE multiplying by a->t. */
static int arc_extend(arc_row *rows, int n, int degree, arc_z inv, wide mass, wide norm) {
    arc_z x[ARC_ORDER+1];
    for (int k=1;k<=degree;k++) {
        arc_z f={0,0};
        for (int i=0;i<=n;i++) {
            arc_row *a=rows+i;
            arc_z s={0,0};
            for (int j=1;j<k;j++) {
                arc_z z=arc_mul(x[j],a->g[k-j]);
                s.x+=z.x*j;
                s.y+=z.y*j;
            }
            arc_z w=arc_real(a->g[k-1],a->speed);
            a->g[k]=arc_div(arc_add(arc_real(s,a->t),(arc_z){-w.y,w.x}),k);
            if (i<n) f=arc_add(f,a->g[k]);
        }
        x[k]=arc_mul(f,inv);
        norm+=arc_size(x[k]);
        if (norm>AUNIT) return 0;
        for (int i=0;i<=n;i++) {
            arc_row *a=rows+i;
            a->g[k]=arc_add(a->g[k],arc_mul(a->deriv,x[k]));
            mass+=arc_size(a->g[k]);
        }
        if (mass>16*AUNIT) return 0;
    }
    return 1;
}

/* Spec contains pairs c, (t+i*speed), including the output term.
 * Exponent powers rows[0..n-1] use the product equation.
 * The last row's exponent is 1 and t=1/m, including the anchor. */
EXPORT int certified_roots_arc_models100(fixed *coeff, const uint32_t *centers, const fixed *powers,
    const fixed *spec, const uint32_t *exps, size_t m, size_t count, size_t boxes,
    size_t degree) {
    if (!coeff || !centers || !powers || !spec || !exps ||
        m<2 || m>((uint64_t)1<<31) || !count || count>ARC_TERMS ||
        degree>ARC_ORDER || !boxes || boxes>SIZE_MAX/(1+degree)) return 0;
    arc_row rows[ARC_TERMS+1];
    int n=(int)count;
    for (int i=0;i<=n;i++) {
        const fixed *s=spec+2*i;
        if (exps[i]>m || !good(s->r) || !good(s->i) ||
            !good(s[1].r) || !good(s[1].i) || arc_size(arc_join(*s))>2*AUNIT ||
            arc_abs(join(s[1].r))>AUNIT/2+2 || arc_abs(join(s[1].i))>AUNIT+2)
            return 0;
        rows[i].t=s[1].r;
        rows[i].speed=s[1].i;
    }
    for (size_t j=0;j<boxes;j++) {
        if (centers[j]>=m) return 0;
        for (int i=0;i<=n;i++) {
            rows[i].c=arc_join(spec[2*i]);
            uint64_t h=((uint64_t)centers[j]*exps[i])%m;
            if (!arc_phase(powers,h,&rows[i].c)) return 0;
        }
        wide mass,norm;
        arc_z r;
        if (!arc_center(rows,n,&r,&mass,&norm)) return 0;
        if (!arc_extend(rows,n,(int)degree,r,mass,norm)) return 0;
        for (size_t k=0;k<=degree;k++)
            if (!store(coeff+k,rows[n].g[k].x,rows[n].g[k].y)) return 0;
        coeff+=degree+1;
    }
    return 1;
}
#endif
