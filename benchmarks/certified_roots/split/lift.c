/* Two independent kernels for products g(X) h(X^s).  Integer arithmetic only
 * after decoding the IEEE fields. No changes to the ordinary solver. */
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <float.h>
#include <limits.h>

#if !defined(__SIZEOF_INT128__) || DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024
#error "Requires binary64 and signed 128-bit integers"
#endif

#if defined(_WIN32)
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

typedef __int128 wide;
typedef unsigned __int128 uwide;
typedef struct { double r, i; } zd;
typedef struct { int64_t v; int exponent; } scalar;
typedef struct { scalar r, i; } pair;

static inline scalar part(double x) {
    uint64_t u;
    memcpy(&u,&x,sizeof u);
    int e = (int)((u>>52)&2047);
    int64_t q = (int64_t)(u & ((UINT64_C(1)<<52)-1));
    if (e) q |= INT64_C(1)<<52;
    return (scalar){u>>63 ? -q:q, (e ? e:1)-1075};
}

static inline pair decode(const zd *z) {
    return (pair){part(z->r),part(z->i)};
}

/* Truncate toward zero at the common exponent. The discarded magnitude
 * is strictly below one unit per product. Reject large shifts before any
 * signed addition, leaving more than five high guard bits. */
static inline wide term(scalar a, scalar b, int exponent, int *bad) {
    if (!a.v || !b.v) return 0;
    int e = a.exponent+b.exponent-exponent;
    if (e <= -106) return 0;
    if (e > 14) { *bad = 1; return 0; }
    wide v = (wide)a.v * b.v;
    if (e>=0) return v * ((wide)1<<e);
    return v<0 ? -((-v)>>(-e)) : (v>>(-e));
}

static inline int near(pair a, pair b, pair c, pair d, int e) {
    int bad=0;
    wide re=term(a.r,b.r,e,&bad)-term(a.i,b.i,e,&bad)
            -term(c.r,d.r,e,&bad)+term(c.i,d.i,e,&bad);
    wide im=term(a.r,b.i,e,&bad)+term(a.i,b.r,e,&bad)
            -term(c.r,d.i,e,&bad)-term(c.i,d.r,e,&bad);
    return !bad && re>=-12 && re<=12 && im>=-12 && im<=12;
}

/* A successful check bounds both components by 16*2^(exponent-5).
 * Input shape and finiteness are checked by the caller. */
EXPORT int certified_roots_rank_one(const zd *a, size_t n, size_t s, int exponent) {
    if (!a || s<2 || n%s || s>n || exponent < -16000 || exponent>16000) return 0;
    pair g = decode(a+s-1);
    for (size_t j=s;j<n;j+=s) {
        pair h=decode(a+j+s-1);
        for (size_t i=0;i+1<s;++i)
            if (!near(decode(a+j+i),g,decode(a+i),h,exponent-5)) return 0;
    }
    return 1;
}

typedef struct { int64_t hi,lo; } digit;
typedef struct { digit r,i; } fixed;
enum { STEP=50 };
#define MASK ((INT64_C(1)<<STEP)-1)

/* The signed high part may be negative, the low part is in [0,2^50).
 * Check the compiler's signed right shift before relying on floor. */
_Static_assert((-1LL>>1)==-1, "arithmetic signed right shift required");
_Static_assert(sizeof(fixed)==4*sizeof(int64_t), "unexpected padding");
_Static_assert(sizeof(zd)==2*sizeof(double), "unexpected padding");

static inline int good(digit a) {
    return a.lo>=0 && a.lo<=MASK && a.hi >= -(INT64_C(2)<<STEP)
           && a.hi < (INT64_C(2)<<STEP);
}

static inline wide mul(digit x, digit y) {
    wide cross=(wide)x.hi*y.lo+(wide)x.lo*y.hi+(((wide)x.lo*y.lo)>>STEP);
    return (wide)x.hi*y.hi+(cross>>STEP);
}

static inline digit split(wide x) {
    return (digit){(int64_t)(x>>STEP),(int64_t)((uwide)x&MASK)};
}

EXPORT int certified_roots_lift100(const fixed *bases, const fixed *steps, fixed *out,
                         size_t rows, size_t s) {
    if (!bases || !steps || !out || s<2 || !rows || s>SIZE_MAX/2 || rows>SIZE_MAX/s) return 0;
    for (size_t i=0;i<rows;i++) {
        fixed *z=out+i*s;
        if (!good(bases[i].r) || !good(bases[i].i)) return 0;
        z[0]=bases[i];
    }
    for (size_t start=1,k=0;start<s;start*=2,++k) {
        fixed w=steps[k];
        if (!good(w.r) || !good(w.i)) return 0;
        size_t count=s-start < start ? s-start : start;
        for (size_t i=0;i<rows;i++) {
            fixed *z=out+i*s;
            for (size_t j=0;j<count;j++) {
                fixed v=z[j];
                wide x=mul(v.r,w.r)-mul(v.i,w.i);
                wide y=mul(v.r,w.i)+mul(v.i,w.r);
                fixed u={split(x),split(y)};
                if (!good(u.r) || !good(u.i)) return 0;
                z[start+j]=u;
            }
        }
    }
    return 1;
}

/* A trinomial expansion represents w * exp(+/- log(x)/N) in powers
 * of a local dyadic phase. A row of five integers contains the first
 * coefficient slot, the degree, the center, the shift and the exponent.
 * Every point is multiplied by the corresponding N-th root of unity. */
static inline wide join(digit a) {
    return (wide)a.hi*((wide)1<<STEP)+a.lo;
}

EXPORT int certified_roots_phase100(fixed *out, int32_t *scale, const uint32_t *index,
                          const int64_t *meta, const fixed *coeff, size_t n,
                          size_t step, size_t boxes, size_t count) {
    if (!out || !scale || !index || !meta || !coeff || !n || step>=n
        || n>SIZE_MAX/2 || boxes>SIZE_MAX/5) return 0;
    for (size_t h=0;h<count;h++)
        if (!good(coeff[h].r) || !good(coeff[h].i)) return 0;
    for (size_t i=0,j=0;i<n;++i) {
        size_t b=index[j];
        if (b>=boxes) return 0;
        const int64_t *m=meta+5*b;
        size_t off=(size_t)m[0], d=(size_t)m[1];
        if (off>=count || d>=count-off || m[2]<0 || (size_t)m[2]>n
            || m[3]<0 || m[3]>22 || m[4]<INT32_MIN || m[4]>INT32_MAX) return 0;
        unsigned r=(unsigned)m[3];
        int64_t u=(int64_t)j-m[2], width=INT64_C(1)<<r;
        if (u < -width || u>width) return 0;
        const fixed *a=coeff+off;
        wide x=join(a[d].r), y=join(a[d].i);
        const wide lim=(wide)1<<102;
        while (d) {
            --d;
            x=join(a[d].r)+((x*u)>>r);
            y=join(a[d].i)+((y*u)>>r);
            if (x<=-lim || x>=lim || y<=-lim || y>=lim) return 0;
        }
        digit z=split(x), t=split(y);
        fixed w=out[i];
        if (!good(z) || !good(t) || !good(w.r) || !good(w.i)) return 0;
        out[i].r=split(mul(w.r,z)-mul(w.i,t));
        out[i].i=split(mul(w.r,t)+mul(w.i,z));
        scale[i]=(int32_t)m[4];
        j+=step;
        if (j>=n) j-=n;
    }
    return 1;
}

/* Normalized autonomous Taylor system. Only seed intervals need arbitrary
 * precision. Each recurrence coefficient is rounded down on a 100-bit
 * grid. */
static inline int store(fixed *p, wide x, wide y) {
    const wide lim=(wide)2<<100;
    if (x < -lim || x>=lim || y < -lim || y>=lim) return 0;
    p->r=split(x);
    p->i=split(y);
    return 1;
}

static inline wide floor_div(wide x, int d) {
    return x<0 ? -((-x+d-1)/d) : x/d;
}

static inline int coefficient(const fixed *u, const fixed *v, int j, fixed *z) {
    wide x=0,y=0;
    for (int k=0;k<=j;k++) {
        fixed a=u[k],b=v[j-k];
        x+=mul(a.r,b.r)-mul(a.i,b.i);
        y+=mul(a.r,b.i)+mul(a.i,b.r);
    }
    return store(z,x,y);
}

EXPORT int certified_roots_integrate100(const fixed *seeds, const int64_t *meta,
                              fixed *coeff, size_t boxes, size_t count) {
    enum { MAX_D=64 };
    if (!seeds || !meta || !coeff || !boxes || boxes>SIZE_MAX/6) return 0;
    size_t off=0;
    for (size_t i=0;i<boxes;i++) {
        const fixed *s=seeds+6*i;
        int64_t d=meta[5*i+1];
        if (d<0 || d>MAX_D || (size_t)meta[5*i]!=off || off>=count || (size_t)d>=count-off)
            return 0;
        for (int k=0;k<6;k++)
            if (!good(s[k].r) || !good(s[k].i)) return 0;
        fixed *y=coeff+off;
        fixed u[MAX_D],v[MAX_D];
        u[0]=s[0];
        y[0]=s[1];
        for (int j=0;j<d;j++) {
            fixed w;
            if (!coefficient(u,y,j,&w)) return 0;
            if (!store(y+j+1, floor_div(mul(s[5].r,w.i),j+1),
                      floor_div(-mul(s[5].r,w.r),j+1))) return 0;
            if (j+1==d) break;
            if (!coefficient(u,u,j,&w)) return 0;
            wide a=mul(s[3].r,u[j].r)+mul(s[4].r,w.r);
            wide b=mul(s[3].r,u[j].i)+mul(s[4].r,w.i);
            if (!j) a+=join(s[2].r);
            if (!store(v+j,a,b) || !coefficient(u,v,j,&w)) return 0;
            if (!store(u+j+1, floor_div(-join(w.i),j+1),
                      floor_div(join(w.r),j+1))) return 0;
        }
        off+=1+(size_t)d;
    }
    return off==count;
}

/* Refinement of a certified analytic expansion on a dyadic phase interval.
 * At height h its children use x = (u +/- 1)/2. An independent Cauchy
 * estimate supplies the permitted degree at each depth.
 * We check a coefficient bound before any multiplication by a binomial. */
enum { BAND_MAX = 64, BAND_LEVELS = 8 };
typedef struct { wide x, y; } band_coeff;
typedef struct {
    uint64_t binom[BAND_MAX+1][BAND_MAX+1];
    int degree[BAND_LEVELS+1];
    size_t min_points;
    int levels;
} band_table;

static int band_span(fixed *out, const band_coeff *a, int d, int shift,
                     int depth, const band_table *table) {
    const int64_t half = INT64_C(1)<<shift;
    const wide lim = (wide)1<<102;
    for (int k=0;k<=d;k++) {
        wide bound=lim>>k;
        if (a[k].x <= -bound || a[k].x >= bound ||
            a[k].y <= -bound || a[k].y >= bound) return 0;
    }
    if (shift && depth < table->levels && (size_t)half >= table->min_points) {
        int nd = table->degree[depth+1];
        if (nd>d) nd=d;
        band_coeff left[BAND_MAX+1], right[BAND_MAX+1];
        for (int j=0;j<=nd;j++) {
            wide ax=0,ay=0,bx=0,by=0;
            for (int k=j;k<=d;k++) {
                /* Each product is strictly below 2^102 by binom(k,j) <= 2^k.
                 * Negative nonmultiples require a separate floor. */
                wide x=a[k].x * table->binom[k][j];
                wide y=a[k].y * table->binom[k][j];
                ax += ((k-j)&1 ? -x : x) >> k;
                ay += ((k-j)&1 ? -y : y) >> k;
                bx += x >> k;
                by += y >> k;
            }
            left[j]=(band_coeff){ax,ay};
            right[j]=(band_coeff){bx,by};
        }
        return band_span(out,left,nd,shift-1,depth+1,table) &&
               band_span(out+half,right,nd,shift-1,depth+1,table);
    }
    /* The certified input has 1-norm below 8 from the geometric
     * coefficient bound above. Hence 8*2^(100+shift) fits in int128. */
    for (int64_t j=-half;j<half;j++) {
        wide x=a[d].x, y=a[d].y;
        for (int k=d;k>0;) {
            --k;
            x=a[k].x+((x*j)>>shift);
            y=a[k].y+((y*j)>>shift);
        }
        if (!store(out+(j+half),x,y)) return 0;
    }
    return 1;
}

EXPORT int certified_roots_band100(fixed *out, const int64_t *meta, const fixed *data,
                         size_t n, size_t rows, size_t count,
                         int accuracy, int levels, size_t min_points) {
    if (!out || !meta || !data || !rows || !n || rows>SIZE_MAX/5 ||
        levels<0 || levels>BAND_LEVELS || !min_points || accuracy<1 || accuracy>86)
        return 0;
    band_table table;
    table.min_points=min_points;
    table.levels=levels;
    for (int i=0;i<=BAND_MAX;i++) {
        table.binom[i][0]=table.binom[i][i]=1;
        for (int j=1;j<i;j++)
            table.binom[i][j]=table.binom[i-1][j-1]+table.binom[i-1][j];
    }
    for (int h=1;h<=levels;h++) {
        /* q_h <= (7/13)/2^h <= 2^(-h-7/8). */
        table.degree[h]=(8*(accuracy+6))/(8*h+7);
    }
    size_t off=0,start=0;
    for (size_t i=0;i<rows;i++) {
        const int64_t *m=meta+5*i;
        if (m[0]<0 || (size_t)m[0]!=off || m[1]<0 || m[1]>BAND_MAX ||
            off>=count || (size_t)m[1]>=count-off ||
            m[2]<0 || m[3]<0 || m[3]>22 || m[4]<=0) return 0;
        size_t length=(size_t)m[4];
        if (length>n-start || (size_t)m[2]!=start+length/2) return 0;
        const int d=(int)m[1];
        band_coeff a[BAND_MAX+1];
        for (int k=0;k<=d;k++) {
            const fixed f=data[off+k];
            if (!good(f.r) || !good(f.i)) return 0;
            a[k]=(band_coeff){join(f.r),join(f.i)};
        }
        if (length==1) {
            if (d!=0) return 0;
            out[start]=data[off];
        } else {
            if (length!=((size_t)2<<m[3]) ||
                !band_span(out+start,a,d,(int)m[3],0,&table)) return 0;
        }
        start+=length;
        off+=(size_t)d+1;
    }
    return start==n && off==count;
}


#include "ring.h"
#include "arcs.h"
#include "arc_series.h"
