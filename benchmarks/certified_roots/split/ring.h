/* Private implementation for lift.c. The public entry point uses Q100
 * directions and Q60 polynomial corrections. Only ring_propose() may
 * use floating arithmetic. No floating value can authorize an answer.
 * See the scalar reference in ring.py. */
#ifndef CERTIFIED_ROOTS_SPLIT_RING_H
#define CERTIFIED_ROOTS_SPLIT_RING_H
#include <math.h>

enum { RING_BITS=60, RING_TERMS=128, RING_DEGREE=24 };
#define QONE (INT64_C(1)<<RING_BITS)
typedef struct {int64_t x,y;} qpair;
_Static_assert(sizeof(qpair)==2*sizeof(int64_t), "unexpected Q60 layout");

static inline wide ring_div(wide x, wide d) {
    return x<0 ? -((-x+d-1)/d) : x/d;
}

static inline wide ring_abs(int64_t x) {
    return x<0 ? -(wide)x : x;
}

static inline int ring_inside(qpair z) {
    const wide r=31*(QONE/32);
    return ring_abs(z.x)<QONE && ring_abs(z.y)<QONE
        && (wide)z.x*z.x+(wide)z.y*z.y<=r*r;
}

/* Generate the integer Taylor coefficients. With the seed 1-norm
 * checked below, even a sum before the shift is below 5*2^120 in
 * magnitude. The low bits of negative terms are never rounded up. */
static inline void ring_row(qpair *poly, const int64_t *base, const int64_t *weights,
                           const qpair *c, size_t count, size_t d) {
    for (size_t l=0;l<=d;l++) {
        wide x=0,y=0;
        const int64_t *w=weights+l*count;
        for (size_t j=0;j<count;j++) {
            x+=(wide)c[j].x*w[j];
            y+=(wide)c[j].y*w[j];
        }
        poly[l]=(qpair){base[l]+(int64_t)(x>>RING_BITS),(int64_t)(y>>RING_BITS)};
    }
}

/* A short evaluation followed by progressively more accurate Newton
 * updates. The derivative is evaluated by simultaneous Horner. */
static int ring_propose(const qpair *poly, size_t d, qpair *point) {
    const size_t cap[]={1,4,8,RING_DEGREE,RING_DEGREE};
    double x=0,y=0;
    for (size_t i=0;i<sizeof(cap)/sizeof(cap[0]);++i) {
        size_t l=cap[i]<d ? cap[i] : d;
        double a=(double)poly[l].x, b=(double)poly[l].y;
        double u=0,v=0;
        while (l) {
            --l;
            double next=a+(u*x-v*y);
            v=b+(v*x+u*y);
            u=next;
            next=(double)poly[l].x+(a*x-b*y);
            b=(double)poly[l].y+(b*x+a*y);
            a=next;
        }
        double den=u*u+v*v;
        if (!(den>0)) return 0;
        double dx=(a*u+b*v)/den, dy=(b*u-a*v)/den;
        x-=dx;
        y-=dy;
        if (!(fabs(x)<1 && fabs(y)<1)) return 0;
        if (i>=3 && dx*dx+dy*dy<0x1p-82) break;
    }
    point->x=(int64_t)(x*0x1p60);
    point->y=(int64_t)(y*0x1p60);
    return ring_inside(*point);
}

/* Independent, integer-only acceptance test. If the proposed point
 * fails, iterate x -> x + G(x) on the fixed grid. Check every update.
 * The iteration count is capped, also outside the guaranteed class. */
static inline int ring_certify(const qpair *a, size_t d, size_t bits, qpair initial,
                               qpair *point, int64_t *report) {
    const wide lim=INT64_C(1)<<(RING_BITS-bits-5);
    qpair z=initial;
    for (size_t count=0;count<2*(bits+12);count++) {
        if (!ring_inside(z)) return 0;
        int64_t u=a[d].x,v=a[d].y;
        for (size_t l=d;l>0;l--) {
            wide x=(((wide)u*z.x-(wide)v*z.y)>>RING_BITS)+a[l-1].x;
            wide y=(((wide)u*z.y+(wide)v*z.x)>>RING_BITS)+a[l-1].y;
            if (x<INT64_MIN || x>INT64_MAX || y<INT64_MIN || y>INT64_MAX) return 0;
            u=(int64_t)x;
            v=(int64_t)y;
        }
        wide residual=ring_abs(u)+ring_abs(v);
        if (residual<=lim) {
            if (residual>report[0]) report[0]=(int64_t)residual;
            if ((int64_t)count>report[1]) report[1]=(int64_t)count;
            *point=z;
            return 1;
        }
        if (residual>4*(wide)QONE) return 0;
        z.x+=u;
        z.y+=v;
    }
    return 0;
}

static inline int ring_multiply(fixed a, fixed b, fixed *out) {
    return store(out,mul(a.r,b.r)-mul(a.i,b.i),
                     mul(a.r,b.i)+mul(a.i,b.r));
}

static inline wide ring_scale(int64_t x, wide reciprocal) {
    return x*(reciprocal>>RING_BITS)+(((wide)x*(reciprocal&(QONE-1)))>>RING_BITS);
}

static inline int ring_compose(size_t n, wide reciprocal, qpair x, fixed z, fixed w,
                               fixed *out) {
    int64_t r,s;
    if (n>=32768) {
        /* t=x/(2n) has norm below 2^-16. Three updates include
         * x(1+t+t^2+t^3). The discarded term is below one grid unit. */
        int64_t f=(int64_t)(reciprocal>>41);
        wide u=((wide)f*x.x)>>RING_BITS,v=((wide)f*x.y)>>RING_BITS;
        r=x.x;
        s=x.y;
        for (int i=0;i<3;i++) {
            int64_t next=x.x+(int64_t)((u*r-v*s)>>RING_BITS);
            s=x.y+(int64_t)((u*s+v*r)>>RING_BITS);
            r=next;
        }
    } else {
        wide u=QONE-ring_div(x.x,2*n);
        wide v=-ring_div(x.y,2*n);
        wide den=(u*u+v*v)>>RING_BITS;
        wide h=(u*x.x+v*x.y)>>RING_BITS;
        wide k=(u*x.y-v*x.x)>>RING_BITS;
        if (den<QONE/2) return 0;
        r=(int64_t)ring_div(h*QONE,den);
        s=(int64_t)ring_div(k*QONE,den);
    }
    wide one=(wide)1<<100;
    fixed correction,base;
    return store(&correction,one+ring_scale(r,reciprocal),ring_scale(s,reciprocal))
        && ring_multiply(z,w,&base) && ring_multiply(base,correction,out);
}

/* Independent proposals may be evaluated together. Fused operations are
 * confined to untrusted proposals and the acceptance test is unchanged. */
#if defined(__x86_64__) && defined(__GNUC__) && !defined(CERTIFIED_ROOTS_NO_AVX2)
#include <immintrin.h>
#define RING_AVX2 1
__attribute__((target("avx2,fma")))
static void ring_propose4(qpair a[4][RING_DEGREE+1], size_t d, qpair *point) {
    __m256d r[RING_DEGREE+1],s[RING_DEGREE+1];
    for (size_t l=0;l<=d;l++) {
        r[l]=_mm256_set_pd((double)a[3][l].x,(double)a[2][l].x,
                           (double)a[1][l].x,(double)a[0][l].x);
        s[l]=_mm256_set_pd((double)a[3][l].y,(double)a[2][l].y,
                           (double)a[1][l].y,(double)a[0][l].y);
    }
    __m256d zero=_mm256_setzero_pd(), one=_mm256_set1_pd(1.0);
    __m256d x=zero,y=zero;
    const size_t cap[]={1,4,8,RING_DEGREE,RING_DEGREE};
    for (size_t i=0;i<sizeof(cap)/sizeof(cap[0]);i++) {
        size_t l=cap[i]<d ? cap[i] : d;
        __m256d re=r[l],im=s[l],u=zero,v=zero;
        while (l) {
            l--;
            __m256d next=_mm256_fmadd_pd(u,x,_mm256_fnmadd_pd(v,y,re));
            v=_mm256_fmadd_pd(v,x,_mm256_fmadd_pd(u,y,im));
            u=next;
            next=_mm256_fmadd_pd(re,x,_mm256_fnmadd_pd(im,y,r[l]));
            im=_mm256_fmadd_pd(im,x,_mm256_fmadd_pd(re,y,s[l]));
            re=next;
        }
        __m256d den=_mm256_max_pd(_mm256_fmadd_pd(u,u,_mm256_mul_pd(v,v)),one);
        __m256d inv=_mm256_div_pd(one,den);
        __m256d dx=_mm256_mul_pd(inv,_mm256_fmadd_pd(re,u,_mm256_mul_pd(im,v)));
        __m256d dy=_mm256_mul_pd(inv,_mm256_fmsub_pd(im,u,_mm256_mul_pd(re,v)));
        x=_mm256_sub_pd(x,dx);
        y=_mm256_sub_pd(y,dy);
        __m256d mag=_mm256_fmadd_pd(x,x,_mm256_mul_pd(y,y));
        __m256d ok=_mm256_cmp_pd(mag,one,_CMP_LT_OQ);
        x=_mm256_and_pd(x,ok);
        y=_mm256_and_pd(y,ok);
        if (i==3) {
            __m256d err=_mm256_fmadd_pd(dx,dx,_mm256_mul_pd(dy,dy));
            if (_mm256_movemask_pd(_mm256_cmp_pd(err,_mm256_set1_pd(0x1p-82),_CMP_LT_OQ))==15)
                break;
        }
    }
    double xr[4],yr[4];
    _mm256_storeu_pd(xr,_mm256_mul_pd(x,_mm256_set1_pd(0x1p60)));
    _mm256_storeu_pd(yr,_mm256_mul_pd(y,_mm256_set1_pd(0x1p60)));
    for (size_t b=0;b<4;b++) point[b]=(qpair){(int64_t)xr[b],(int64_t)yr[b]};
}
#endif

static inline qpair ring_turn(qpair a,qpair b) {
    wide u=b.x,v=b.y;
    return (qpair){(int64_t)((u*a.x>>RING_BITS)-(v*a.y>>RING_BITS)),
                   (int64_t)((u*a.y>>RING_BITS)+(v*a.x>>RING_BITS))};
}

static inline int ring_phase(fixed value, qpair *phase) {
    if (!good(value.r) || !good(value.i)) return 0;
    phase->x=(int64_t)(join(value.r)>>40);
    phase->y=(int64_t)(join(value.i)>>40);
    return ring_abs(phase->x)<=QONE+16 && ring_abs(phase->y)<=QONE+16;
}

EXPORT int certified_roots_cayley100(fixed *out, const fixed *anchor, const fixed *omega,
                         const int64_t *powers, const qpair *seeds,
                         const int64_t *base, const int64_t *weights,
                         size_t n, size_t count, size_t d, size_t bits, size_t reflect,
                         int64_t *report) {
    if (!out || !anchor || !omega || !base || !report || n<2 || n>UINT32_MAX
        || count>RING_TERMS || !d || d>RING_DEGREE || bits>50 || reflect>2
        || (count && (!powers || !seeds || !weights))) return 0;
    if (!good(anchor->r) || !good(anchor->i)) return 0;
    if (!count) weights=base;
    wide sum=0;
    size_t pos[RING_TERMS]={0};
    for (size_t k=0;k<count;k++) {
        if (powers[k]<1 || (size_t)powers[k]>=n) return 0;
        sum+=ring_abs(seeds[k].x)+ring_abs(seeds[k].y);
    }
    if (sum>2*(wide)QONE) return 0;
    for (size_t i=0;i<(d+1)*count;i++) if (ring_abs(weights[i])>QONE) return 0;
    for (size_t i=0;i<=d;i++) if (ring_abs(base[i])>QONE) return 0;
    const wide reciprocal=((wide)1<<100)/n;
    report[0]=report[1]=0;
    int vector=0;
#ifdef RING_AVX2
    __builtin_cpu_init();
    vector=__builtin_cpu_supports("avx2") && __builtin_cpu_supports("fma");
#endif
    /* Split j into a block start and a short offset. The small table
     * replaces one strided read into a long phase row per term per root.
     * The second phase multiply is included in the certificate budget. */
    enum { CACHE=2048 };
    qpair phases[CACHE],start[RING_TERMS],c[RING_TERMS];
    size_t group=128;
    while (group*count>CACHE) group>>=1;
    for (size_t t=0;t<group;t++) {
        for (size_t k=0;k<count;k++) {
            if (!ring_phase(omega[pos[k]],&phases[t*count+k])) return 0;
            pos[k]+=(size_t)powers[k];
            if (pos[k]>=n) pos[k]-=n;
        }
    }
    /* For real input, reflection pairs j with -j for a positive ratio
     * and -j-1 for a negative one. Do not replace a self-paired point. */
    size_t need=reflect==1 ? n/2+1 : reflect==2 ? (n+1)/2 : n;
    for (size_t first=0;first<need;first+=group) {
        for (size_t k=0;k<count;k++) {
            qpair ph;
            size_t i=(size_t)(((uint64_t)first*(uint64_t)powers[k])%n);
            if (!ring_phase(omega[i],&ph)) return 0;
            start[k]=ring_turn(seeds[k],ph);
        }
        size_t width=need-first<group ? need-first : group;
        for (size_t t=0;t<width;) {
            qpair poly[4][RING_DEGREE+1],z,proposals[4];
            size_t batch=vector && width-t>=4 ? 4 : 1;
            for (size_t b=0;b<batch;b++) {
                const qpair *phase=&phases[(t+b)*count];
                for (size_t k=0;k<count;k++) c[k]=ring_turn(start[k],phase[k]);
                ring_row(poly[b],base,weights,c,count,d);
            }
#ifdef RING_AVX2
            if (batch==4) ring_propose4(poly,d,proposals);
            else
#endif
            if (!ring_propose(poly[0],d,proposals)) proposals[0]=(qpair){0,0};
            for (size_t b=0;b<batch;b++) {
                size_t j=first+t+b;
                if (!ring_certify(poly[b],d,bits,proposals[b],&z,report)
                    && !ring_certify(poly[b],d,bits,(qpair){0,0},&z,report)) return 0;
                if (!good(omega[j].r) || !good(omega[j].i)
                    || !ring_compose(n,reciprocal,z,omega[j],*anchor,out+j)) return 0;
            }
            t+=batch;
        }
    }
    if (reflect) {
        for (size_t j=need;j<n;j++) {
            fixed v=out[n-j-(reflect-1)];
            out[j]=(fixed){v.r,split(-join(v.i))};
        }
    }
    return vector && need>=4 ? 4 : 1;
}
#undef QONE
#endif
