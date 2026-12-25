#ifndef POLYROOTS_NEWTON_IFMA_H
#define POLYROOTS_NEWTON_IFMA_H

/* Exact batches of complex Horner evaluations, including the derivative.
 * The grid is B^-s, B=2^52, and the signed registers have s+1 digits.
 * This is optional. All certificates use the same GMP comparisons. */
#if defined(__AVX512IFMA__) && !defined(POLYROOTS_NO_IFMA)
#include <immintrin.h>
#include <stdint.h>
#define POLYROOTS_NEWTON_IFMA
#define NEWTON_DIGITS 7
#define NEWTON_INLINE static inline __attribute__((always_inline))
typedef __m512i NWord;
typedef struct { uint64_t re[NEWTON_DIGITS], im[NEWTON_DIGITS]; } NExact;
typedef struct { NWord re[NEWTON_DIGITS], im[NEWTON_DIGITS]; } NBatch;
typedef struct { NWord d[NEWTON_DIGITS-1]; __mmask8 neg; } NPart;

/* Return c + floor((a*u+b*v)/B^s), allowing c to be NULL and out to
 * alias either input. a,b have s+1 signed digits. u,v are signed
 * fractions with absolute value less than the unit.
 *
 * Form unsigned products, propagate the low carries before the shift,
 * then subtract the four sign corrections modulo B^(s+1). */
NEWTON_INLINE void newton_linear(int s, const NWord *a, const NWord *b,
                                const NPart *u, const NPart *v,
                                const NWord *c, const uint64_t *coefficient,
                                NWord *out) {
    const NWord mask = _mm512_set1_epi64((INT64_C(1)<<52)-1);
    NWord t[2*NEWTON_DIGITS-1];
    for (int i=0; i<=2*s; ++i) t[i] = _mm512_setzero_si512();
    for (int i=0; i<=s; ++i) {
        for (int j=0; j<s; ++j) {
            t[i+j] = _mm512_madd52lo_epu64(t[i+j],a[i],u->d[j]);
            t[i+j+1] = _mm512_madd52hi_epu64(t[i+j+1],a[i],u->d[j]);
            t[i+j] = _mm512_madd52lo_epu64(t[i+j],b[i],v->d[j]);
            t[i+j+1] = _mm512_madd52hi_epu64(t[i+j+1],b[i],v->d[j]);
        }
    }
    const NWord negative = _mm512_set1_epi64(INT64_C(1)<<51);
    __mmask8 sa = _mm512_test_epi64_mask(a[s],negative);
    __mmask8 sb = _mm512_test_epi64_mask(b[s],negative);
    for (int i=0; i<s; ++i)
        t[i+1] = _mm512_add_epi64(t[i+1],_mm512_srli_epi64(t[i],52));
    NWord carry = _mm512_setzero_si512();
    for (int i=0; i<=s; ++i) {
        NWord value = _mm512_add_epi64(t[s+i],c ? c[i] : _mm512_set1_epi64(coefficient[i]));
        value = _mm512_mask_sub_epi64(value,u->neg,value,a[i]);
        value = _mm512_mask_sub_epi64(value,v->neg,value,b[i]);
        if (i) {
            value = _mm512_mask_sub_epi64(value,sa,value,u->d[i-1]);
            value = _mm512_mask_sub_epi64(value,sb,value,v->d[i-1]);
        }
        value = _mm512_add_epi64(value,carry);
        carry = _mm512_srai_epi64(value,52);
        out[i] = _mm512_and_si512(value,mask);
    }
}

NEWTON_INLINE void newton_step(int s, NBatch *a, const NPart *x,
                               const NPart *y, const NPart *ny,
                               const NBatch *b, const NExact *c) {
    NWord tmp[NEWTON_DIGITS];
    newton_linear(s,a->re,a->im,x,ny,b ? b->re : NULL,c ? c->re : NULL,tmp);
    newton_linear(s,a->re,a->im,y,x,b ? b->im : NULL,c ? c->im : NULL,a->im);
    for (int i=0; i<=s; ++i) a->re[i] = tmp[i];
}

typedef struct {
    uint64_t x[NEWTON_DIGITS][8],y[NEWTON_DIGITS][8],ny[NEWTON_DIGITS][8];
    uint64_t v[2][NEWTON_DIGITS][8],d[2][NEWTON_DIGITS][8];
    unsigned mx,my,mny;
} NPacket;

NEWTON_INLINE void newton_run(int s, const NExact *c, int n, int rev, NPacket *b) {
    NPart x,y,ny;
    x.neg = b->mx;
    y.neg = b->my;
    ny.neg = b->mny;
    for (int i=0; i<s; ++i) {
        x.d[i] = _mm512_loadu_si512(b->x[i]);
        y.d[i] = _mm512_loadu_si512(b->y[i]);
        ny.d[i] = _mm512_loadu_si512(b->ny[i]);
    }
    NBatch v,d;
    for (int i=0; i<=s; ++i) {
        v.re[i] = _mm512_set1_epi64(c[rev ? 0 : n].re[i]);
        v.im[i] = _mm512_set1_epi64(c[rev ? 0 : n].im[i]);
        d.re[i] = d.im[i] = _mm512_setzero_si512();
    }
    for (int j=1; j<=n; ++j) {
        newton_step(s,&d,&x,&y,&ny,&v,NULL);
        newton_step(s,&v,&x,&y,&ny,NULL,c+(rev ? j : n-j));
    }
    for (int i=0; i<=s; ++i) {
        _mm512_storeu_si512(b->v[0][i],v.re[i]);
        _mm512_storeu_si512(b->v[1][i],v.im[i]);
        _mm512_storeu_si512(b->d[0][i],d.re[i]);
        _mm512_storeu_si512(b->d[1][i],d.im[i]);
    }
}

static void newton_dispatch(int s, const NExact *c, int n, int rev, NPacket *b) {
    switch (s) {
    case 2: newton_run(2,c,n,rev,b); return;
    case 3: newton_run(3,c,n,rev,b); return;
    case 4: newton_run(4,c,n,rev,b); return;
    case 5: newton_run(5,c,n,rev,b); return;
    case 6: newton_run(6,c,n,rev,b); return;
    }
}

static void newton_encode(uint64_t *words, const mpz_t v, int width, mpz_t tmp) {
    memset(words,0,(size_t)width*sizeof(uint64_t));
    mpz_fdiv_r_2exp(tmp,v,52*width);
    mpz_export(words,NULL,-1,sizeof(uint64_t),0,12,tmp);
}

static unsigned newton_pack(uint64_t words[][8], int lane, const mpz_t v,
                            int s, mpz_t tmp) {
    uint64_t a[NEWTON_DIGITS];
    newton_encode(a,v,s,tmp);
    for (int i=0; i<s; ++i) words[i][lane] = a[i];
    return (unsigned)(mpz_sgn(v)<0) << lane;
}

static void newton_decode(mpz_t v, uint64_t words[][8], int lane,
                          int s, const mpz_t base) {
    uint64_t a[NEWTON_DIGITS];
    for (int i=0; i<=s; ++i) a[i] = words[i][lane];
    mpz_import(v,s+1,-1,sizeof(uint64_t),0,12,a);
    if (a[s] >> 51) mpz_sub(v,v,base);
}

/* n <= 8192, |z| <= 1 and each coefficient component < 2^(bits+16).
 * Even the derivative is then smaller than 2^(bits+46), including
 * every component floor. Decline other sizes before conversion. */
static NExact *newton_coeffs(const Gaussian *a,int n,DiskWork *w) {
    int p = w->bits;
    if (n < 16 || n>8192 || p%52 || p<104 || p>312) return NULL;
    for (int i=0; i<=n; ++i)
        if (mpz_sizeinbase(a[i].x,2) > (size_t)p+16 ||
            mpz_sizeinbase(a[i].y,2) > (size_t)p+16) return NULL;
    NExact *c = malloc(((size_t)n+1)*sizeof(*c));
    if (!c) return NULL;
    for (int i=0; i<=n; ++i) {
        newton_encode(c[i].re,a[i].x,1+p/52,w->x);
        newton_encode(c[i].im,a[i].y,1+p/52,w->x);
    }
    return c;
}

static void newton_batch(const NExact *c,int n,Gaussian *z,int count,
                         const unsigned char *inv,const unsigned char *ready,
                         Gaussian *jet,unsigned char *done,DiskWork *w) {
    int s = w->bits/52;
    mpz_t base;
    mpz_init_set_ui(base,0);
    mpz_setbit(base,w->bits+52);
    memset(done,0,(size_t)count);
    for (int rev=0; rev<2; ++rev) {
        int i=0;
        while (i<count) {
            int ids[8], lanes=0;
            NPacket b = {0};
            for (; i<count && lanes<8; ++i) {
                if (ready[i] || inv[i]!=rev ||
                    mpz_sizeinbase(z[i].x,2)>(size_t)w->bits ||
                    mpz_sizeinbase(z[i].y,2)>(size_t)w->bits) continue;
                norm2(w->den,z+i);
                if (mpz_cmp(w->den,w->square)>0) continue;
                b.mx |= newton_pack(b.x,lanes,z[i].x,s,w->x);
                b.my |= newton_pack(b.y,lanes,z[i].y,s,w->x);
                mpz_neg(w->y,z[i].y);
                b.mny |= newton_pack(b.ny,lanes,w->y,s,w->x);
                ids[lanes++] = i;
            }
            if (!lanes) break;
            newton_dispatch(s,c,n,rev,&b);
            for (int j=0; j<lanes; ++j) {
                int k=ids[j];
                newton_decode(jet[2*k].x,b.v[0],j,s,base);
                newton_decode(jet[2*k].y,b.v[1],j,s,base);
                newton_decode(jet[2*k+1].x,b.d[0],j,s,base);
                newton_decode(jet[2*k+1].y,b.d[1],j,s,base);
                done[k] = 1;
            }
        }
    }
    mpz_clear(base);
}
#undef NEWTON_INLINE
#endif
#endif
