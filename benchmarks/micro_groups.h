/* Exact multiplicity proposals for a short, low-height dyadic row.
 * Based on exact_factors.py. Two finite-field images suggest groups.
 * The lifted product must equal the input up to a common scalar over
 * the Gaussian integers before a single multiplicity can be trusted. */
#ifndef SOLVER_MICRO_GROUPS_H
#define SOLVER_MICRO_GROUPS_H

#include <stdint.h>
#if defined(__SIZEOF_INT128__)

enum { MICRO_PRIME=65537 };
typedef struct { int d; unsigned v[TINY_MAX+1]; } TinyMod;
typedef struct {
    int count, d[TINY_MAX], m[TINY_MAX];
    unsigned v[2*TINY_MAX];
} TinyGroups;
typedef struct { int64_t re,im; } TinyInteger;

static inline unsigned micro_mod(int64_t x) {
    int t=(int)(x%MICRO_PRIME);
    return t<0 ? (unsigned)(t+MICRO_PRIME) : (unsigned)t;
}
static inline unsigned micro_modmul(unsigned x,unsigned y) {
    return (unsigned)(((uint64_t)x*y)%MICRO_PRIME);
}
static unsigned micro_inverse(unsigned x) {
    /* 65535 = 2^16-1. The caller has checked the leading term. */
    unsigned r=x;
    for (int j=1;j<16;++j) r=micro_modmul(micro_modmul(r,r),x);
    return r;
}

static void micro_monic(TinyMod *p) {
    if (p->d<0 || p->v[p->d]==1) return;
    unsigned inv=micro_inverse(p->v[p->d]);
    for (int j=0;j<=p->d;++j) p->v[j]=micro_modmul(p->v[j],inv);
}
static void micro_trim(TinyMod *p) {
    while (p->d>=0 && !p->v[p->d]) --p->d;
}

/* Division by a monic row. Leave the remainder in p. */
static void micro_remainder(TinyMod *p,const TinyMod *v,TinyMod *q) {
    if (q) q->d=p->d-v->d;
    for (int j=p->d;j>=v->d;--j) {
        unsigned c=p->v[j];
        if (q) q->v[j-v->d]=c;
        if (c) for (int i=0;i<v->d;++i) {
            unsigned *t=p->v+j-v->d+i;
            unsigned sub=micro_modmul(c,v->v[i]);
            *t=(*t<sub ? *t+MICRO_PRIME : *t)-sub;
        }
    }
    if (p->d>=v->d) p->d=v->d-1;
    micro_trim(p);
}

static void micro_gcd(const TinyMod *first,const TinyMod *second,TinyMod *out) {
    TinyMod x=*first,y=*second;
    TinyMod *u=&x,*v=&y;
    while (v->d>=0) {
        micro_monic(v);
        micro_remainder(u,v,NULL);
        TinyMod *t=u; u=v; v=t;
    }
    micro_monic(u);
    *out=*u;
}

static int micro_image(int n,const TinyInteger *a,int reverse,int sign,TinyGroups *out) {
    TinyMod p={0}, dp={0}, repeated={0}, radical={0}, common={0}, tmp={0};
    p.d=n;
    for (int i=0;i<=n;++i) {
        TinyInteger x=a[reverse?n-i:i];
        p.v[i]=micro_mod(x.re+sign*256*x.im);
    }
    unsigned lead=p.v[n];
    if (!lead) return 0;
    micro_monic(&p);
    dp.d=n-1;
    for (int j=1;j<=n;++j) dp.v[j-1]=micro_modmul(p.v[j],(unsigned)j);
    micro_gcd(&p,&dp,&repeated);
    if (repeated.d<=0) return 0;
    micro_remainder(&p,&repeated,&radical);
    if (p.d>=0) return 0;
    out->count=0;
    int entries=0;
    for (int m=1;radical.d>0 && m<=n;++m) {
        micro_gcd(&repeated,&radical,&common);
        if (common.d<0) return 0;
        micro_remainder(&radical,&common,&tmp);
        if (radical.d>=0 || tmp.d<0) return 0;
        if (tmp.d>0) {
            if (out->count>=n || entries+tmp.d+1>2*n) return 0;
            out->d[out->count]=tmp.d;
            out->m[out->count++]=m;
            for (int j=0;j<=tmp.d;++j)
                out->v[entries++]=micro_modmul(lead,tmp.v[reverse?tmp.d-j:j]);
        }
        radical=common;
        micro_remainder(&repeated,&common,&tmp);
        if (repeated.d>=0 || tmp.d<0) return 0;
        repeated=tmp;
    }
    return radical.d==0 && repeated.d==0 && out->count;
}

static int micro_center(unsigned x) {
    return x>MICRO_PRIME/2 ? (int)x-MICRO_PRIME : (int)x;
}
static int64_t micro_content(int64_t a,int64_t b) {
    if (b<0) b=-b;
    while (b) { int64_t t=a%b; a=b; b=t; }
    return a;
}

/* Exact convolution. Stop well before an unrepresentable coefficient.
 * Each factor component is bounded by 2^15. */
static int micro_multiply(int n,const TinyInteger *p,int d,const TinyInteger *q,TinyInteger *v) {
    for (int j=0;j<=n+d;++j) {
        __int128 re=0,im=0;
        int l=j>d?j-d:0, r=j<n?j:n;
        for (int i=l;i<=r;++i) {
            TinyInteger x=p[i], y=q[j-i];
            re+=(__int128)x.re*y.re-(__int128)x.im*y.im;
            im+=(__int128)x.re*y.im+(__int128)x.im*y.re;
        }
        const int64_t lim=INT64_C(1)<<54;
        if (re>lim || re< -lim || im>lim || im< -lim) return 0;
        v[j]=(TinyInteger){(int64_t)re,(int64_t)im};
    }
    return 1;
}
static int micro_same_product(TinyInteger a,TinyInteger b,TinyInteger c,TinyInteger d) {
    return (__int128)a.re*b.re-(__int128)a.im*b.im==(__int128)c.re*d.re-(__int128)c.im*d.im &&
           (__int128)a.re*b.im+(__int128)a.im*b.re==(__int128)c.re*d.im+(__int128)c.im*d.re;
}

static int micro_groups(int n,const cpx *a,cpx *z) {
    if (n<2 || n>TINY_MAX) return 0;
    double peak=0.;
    for (int j=0;j<=n;++j) {
        double x=fabs(a[j].re)+fabs(a[j].im);
        if (!(x<=DBL_MAX)) return 0;
        if (x>peak) peak=x;
    }
    if (!peak || (!a[n].re && !a[n].im) || (!a[0].re && !a[0].im)) return 0;
    int e=20-ilogb(peak);
    TinyInteger p[TINY_MAX+1];
    int64_t g=0;
    for (int j=0;j<=n;++j) {
        double x=ldexp(a[j].re,e), y=ldexp(a[j].im,e);
        if (!(fabs(x)<=0x1p21 && fabs(y)<=0x1p21 && x==trunc(x) && y==trunc(y) &&
              ldexp(x,-e)==a[j].re && ldexp(y,-e)==a[j].im)) return 0;
        p[j]=(TinyInteger){(int64_t)x,(int64_t)y};
        g=micro_content(micro_content(g,p[j].re),p[j].im);
    }
    if (g<=0) return 0;
    for (int j=0;j<=n;++j) { p[j].re/=g; p[j].im/=g; }
    int reverse=llabs(p[0].re)+llabs(p[0].im)<llabs(p[n].re)+llabs(p[n].im);
    TinyGroups plus,minus;
    if (!micro_image(n,p,reverse,1,&plus) || !micro_image(n,p,reverse,-1,&minus)
        || plus.count!=minus.count) return 0;

    TinyInteger lifted[2*TINY_MAX], f[TINY_MAX+1], h[TINY_MAX+1];
    TinyInteger *curr=f,*next=h;
    curr[0]=(TinyInteger){1,0};
    int pos=0,degree=0;
    for (int k=0;k<plus.count;++k) {
        int m=plus.m[k], d=plus.d[k];
        if (m!=minus.m[k] || d!=minus.d[k] || degree+m*d>n) return 0;
        g=0;
        for (int i=pos;i<=pos+d;++i) {
            int64_t x=plus.v[i], y=minus.v[i];
            /* 32769 is the inverse of 2, and -128 of 2*256. */
            lifted[i].re=micro_center(micro_mod((x+y)*32769));
            lifted[i].im=micro_center(micro_mod((y-x)*128));
            g=micro_content(micro_content(g,lifted[i].re),lifted[i].im);
        }
        if (!g) return 0;
        for (int i=pos;i<=pos+d;++i) { lifted[i].re/=g; lifted[i].im/=g; }
        for (int j=0;j<m;++j) {
            if (!micro_multiply(degree,curr,d,lifted+pos,next)) return 0;
            TinyInteger *t=curr; curr=next; next=t;
            degree+=d;
        }
        pos+=d+1;
    }
    if (degree!=n || (!curr[n].re && !curr[n].im)) return 0;
    for (int j=0;j<=n;++j)
        if (!micro_same_product(p[j],curr[n],curr[j],p[n])) return 0;

    pos=0;
    int offset=0;
    for (int k=0;k<plus.count;++k) {
        int m=plus.m[k], d=plus.d[k];
        cpx q[TINY_MAX+1];
        for (int i=0;i<=d;++i) q[i]=(cpx){lifted[pos+i].re,lifted[pos+i].im};
        if (!propose(d,q,z+offset,NULL) || polyroots_micro_location(d,q,z+offset)) return 0;
        for (int j=1;j<m;++j)
            memcpy(z+offset+j*d,z+offset,(size_t)d*sizeof(*z));
        offset+=m*d;
        pos+=d+1;
    }
    return offset==n;
}
#else
static int micro_groups(int n,const cpx *a,cpx *z) {
    (void)n;
    (void)a;
    (void)z;
    return 0;
}
#endif
#endif
