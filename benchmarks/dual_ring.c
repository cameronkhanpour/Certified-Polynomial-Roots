/* Lift a quadratic or two binomials to two regular polygons. Reuse
 * the ring grid and its full-list arithmetic, including the guard
 * against invalid floating-point environments.
 * Compile this target instead of a separate copy of checked.c. */
#include "checked.c"

#ifdef POLYROOTS_HAVE_RINGS
static inline Coeff dual_add(Coeff u,Coeff v) {
    return (Coeff){orbit_add(u.re,v.re),orbit_add(u.im,v.im)};
}

static int dual_scaled(cpx x,int e,cpx *y) {
    *y=(cpx){ldexp(x.re,-e),ldexp(x.im,-e)};
    return ring_dyadic_pair(*y) && ldexp(y->re,e)==x.re && ldexp(y->im,e)==x.im;
}

/* The leading coefficient is common. For unequal degrees the two
 * middle indices are distinct. An exact coefficient identity is then
 * enough to justify the two factorizations and their multiplicities. */
static int dual_distinct(int m,int l,cpx a,cpx b,cpx d,cpx c,cpx *z,double tol,
                         PolyRootsBounds *out,double *relative) {
    if (!ring_equal(b,d,1.,a,c,1.)) return 0;
    cpx *row=calloc((size_t)l+1,sizeof(*row));
    if (!row) return 0;
    PolyRootsBounds first,second;
    double r,s;
    row[0]=d;
    row[m]=a;
    int ok=matched_ring(m,row,NULL,z,tol,&first,&r);
    if (ok) {
        row[0]=b;
        row[m]=(cpx){0.,0.};
        row[l]=a;
        ok=matched_ring(l,row,NULL,z+m,tol,&second,&s);
    }
    free(row);
    if (!ok || !(r<=1.e-10 && s<=1.e-10)) return 0;
    double u=fmax(first.normwise,first.envelope),v=fmax(second.normwise,second.envelope);
    double err=ARC_PAD*(2.*(u+v)+m*u*v);
    if (!(err<=tol)) return 0;
    if (out) *out=(PolyRootsBounds){err,err,-13,-17};
    if (relative) *relative=fmax(r,s);
    return 1;
}

typedef struct {
    Ring ring;
    Coeff u;
    double max_radius,value,linear,linear_error;
} DualModel;

static int dual_model(int m,cpx q,Coeff a,Coeff b,Coeff c,DualModel *v) {
    Ring *r=&v->ring;
    *r=(Ring){m,1,1,0.,{{0.,0.},{0.,0.}}};
    if (!ring_center((cpx){-q.re,-q.im},(cpx){1.,0.},1,m,&r->s,&v->u)) return 0;
    Coeff u=v->u, au=orbit_product(a,u);
    Coeff h=dual_add(dual_add(orbit_product(au,u),orbit_product(b,u)),c);
    Coeff g=dual_add(sample_scale(au,2.),b);
    double scale=size1(a)*size1(u)*2.+size1(b);
    v->value=size1(h)+0x1p-66*(scale*size1(u)+size1(c))+0x1p-700;
    v->linear=sample_peak(g);
    v->linear_error=0x1p-66*scale+0x1p-700;
    v->max_radius=m*0x1p-36*sample_peak(u);
    return 1;
}

/* Linear dominance counts one root of the quadratic in a small
 * disjoint disk. Quadratic dominance counts both in a larger disk
 * about either center, allowing any assignment of the two copies. */
static int dual_one(const DualModel *v,double a,double gap) {
    double r=fmin(v->max_radius,.25*gap);
    return v->linear*r>2.*(v->value+r*(v->linear_error+a*r));
}
static int dual_both(const DualModel *v,double a) {
    double r=v->max_radius;
    return a*r*r>2.*(v->value+r*(2.*v->linear+v->linear_error));
}

static int dual_vertices(DualModel *v,cpx *z,double tol,double *error) {
    Coeff *points=ring_vertices(&v->ring);
    if (!points) return 0;
    PolyRootsBounds b;
    double rel;
    int ok=ring_compare(&v->ring,points,NULL,z,tol,&b,&rel,0);
    free(points);
    if (!ok || !(rel<0x1p-38)) return 0;
    *error=b.envelope;
    return 1;
}

static int dual_equal(int m,cpx x,cpx y,cpx w,cpx *z,double tol,PolyRootsBounds *out,
                      double *relative) {
    Coeff a=ring_value(x),b=ring_value(y),c=ring_value(w);
    if (ring_equal(y,y,1.,x,w,4.)) return 0; /* Exact power, use the ring solver. */
    Coeff disc=dual_add(orbit_product(b,b),sample_scale(orbit_product(a,c),-4.));
    double d=disc.re.h,e=disc.im.h;
    double q=sqrt(.5*(hypot(d,e)+fabs(d)));
    if (!(q>0.)) return 0;
    double k=.5*e/q;
    cpx t=d>=0 ? (cpx){q,k} : (cpx){fabs(k),copysign(q,e)};
    if (t.re*y.re+t.im*y.im<0.) t=(cpx){-t.re,-t.im};
    t=(cpx){-.5*(y.re+t.re),-.5*(y.im+t.im)};
    DualModel p1,p2;
    if (!dual_model(m,ring_divide(t,x),a,b,c,&p1) ||
        !dual_model(m,ring_divide(w,t),a,b,c,&p2)) return 0;

    Coeff u=p1.u,v=p2.u;
    double a1=size1(a),sa=sample_peak(a),sc=sample_peak(c);
    double gap=fmax(fabs(u.re.h-v.re.h),fabs(u.im.h-v.im.h));
    if (!(gap>0x1p-40*fmax(sample_peak(u),sample_peak(v)) &&
          dual_one(&p1,a1,gap) && dual_one(&p2,a1,gap)) &&
        !(dual_both(&p1,sa) && dual_both(&p2,sa))) return 0;

    /* Coefficient residuals of the exact model at its two nonleading
     * indices. Use a scale lower bound at the potentially small center. */
    Coeff bb=dual_add(dual_add(b,orbit_product(a,u)),orbit_product(a,v));
    Coeff cc=dual_add(c,sample_scale(orbit_product(orbit_product(a,u),v),-1.));
    double eb=size1(bb)+0x1p-66*(size1(b)+a1*(size1(u)+size1(v)))+0x1p-700;
    double ec=size1(cc)+0x1p-66*(size1(c)+a1*size1(u)*size1(v))+0x1p-700;
    double middle=fmax(sample_peak(b),sqrt(sa*sc));
    double defect=eb/middle+ec/sc;
    double envelope=fmax(1.+ec/sc,a1*fmax(size1(u),size1(v))/middle);
    double weight=a1*fmax(1.,size1(u))*fmax(1.,size1(v));
    double peak=fmax(fmax(sa,sc),sample_peak(b));
    double factor=fmax(envelope,1.5*fmin(envelope,weight/peak));
    if (!(defect<tol)) return 0;
    double l,r;
    if (!dual_vertices(&p1,z,tol,&l) || !dual_vertices(&p2,z+m,tol,&r)) return 0;
    double err=ARC_PAD*(defect+factor*(l+r+sqrt((double)m)*l*r));
    if (!(err<=tol)) return 0;
    if (out) *out=(PolyRootsBounds){err,err,-13,-18};
    if (relative) *relative=0x1p-34;
    return 1;
}
#endif

int polyroots_dual(int n,const cpx *a,cpx *z,double tolerance,PolyRootsBounds *out,double *relative) {
    if (!a || !z || n<4 || !(tolerance>0. && tolerance<1.)) return POLYROOTS_BAD_INPUT;
#ifdef POLYROOTS_HAVE_RINGS
    if (n>ARC_MAX || fegetround()!=FE_TONEAREST) return POLYROOTS_UNRESOLVED;
    volatile double tiny=DBL_MIN;
    volatile double sub=tiny*.5;
    if (sub*2!=tiny) return POLYROOTS_UNRESOLVED;
    int m=1;
    while (m<=n/2 && !a[m].re && !a[m].im) ++m;
    if (m<2 || m>n/2) return POLYROOTS_UNRESOLVED;
    int l=n-m;
    double peak=0.;
    for (int i=0;i<=n;++i) {
        if (!isfinite(a[i].re) || !isfinite(a[i].im)) return POLYROOTS_BAD_INPUT;
        if (i==0 || i==n || i==m || i==l) {
            if (!arc_peak(a[i])) return POLYROOTS_UNRESOLVED;
            peak=fmax(peak,arc_peak(a[i]));
        } else if (a[i].re || a[i].im) return POLYROOTS_UNRESOLVED;
    }
    int shift;
    frexp(peak,&shift);
    cpx x,y,b,c;
    if (!dual_scaled(a[n],shift,&x) || !dual_scaled(a[m],shift,&y) ||
        !dual_scaled(a[l],shift,&b) || !dual_scaled(a[0],shift,&c) ||
        arc_peak(x)<0x1p-60 || arc_peak(c)<0x1p-60) return POLYROOTS_UNRESOLVED;
    int ok=m==l ? dual_equal(m,x,y,c,z,tolerance,out,relative) :
                  dual_distinct(m,l,x,y,b,c,z,tolerance,out,relative);
    if (ok) return 0;
#else
    (void)out;
    (void)relative;
#endif
    return POLYROOTS_UNRESOLVED;
}
