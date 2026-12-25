#ifndef POLYROOTS_PRECISE_PACKET_H
#define POLYROOTS_PRECISE_PACKET_H
/* Batch the difficult angular evaluations of a proposed list. Each
 * lane reads one column from the cached moment grid. No bound in the
 * verifier uses these values. */
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
#if defined(__clang__)
#pragma clang fp contract(off)
#else
#pragma GCC push_options
#pragma GCC optimize ("fp-contract=off")
#endif
#if PROPOSAL_WIDTH == 8
typedef __m256i Cols;
#define gather_offsets(c) _mm256_loadu_si256((const __m256i *)(c))
#define gather_row(x,c) _mm512_i32gather_pd((c),(x),8)
#else
typedef __m128i Cols;
#define gather_offsets(c) _mm_loadu_si128((const __m128i *)(c))
#define gather_row(x,c) _mm256_i32gather_pd((const double *)(x),(c),8)
#endif

static inline PropComplex gather_coeff(const DDC *row, Cols offset) {
    return (PropComplex){{gather_row(&row->re.hi,offset),gather_row(&row->re.lo,offset)},
                         {gather_row(&row->im.hi,offset),gather_row(&row->im.lo,offset)}};
}

static int proposal_packet(PreciseSlice *s,int L,int first,const cpx *coeff,double center,
                           const int *active,int head,const int *links,
                           const double *angles,const cpx *z,cpx *pv,cpx *dp,int n) {
    const int N=s->N, stride=s->stride;
    while (head>=0) {
        int col[PROPOSAL_WIDTH]={0}, point[PROPOSAL_WIDTH], conjugate[PROPOSAL_WIDTH];
        DDC delta[PROPOSAL_WIDTH];
        PropComplex x={0};
        int k=0;
        while (head>=0 && k<PROPOSAL_WIDTH) {
            int i = active[head];
            double angle = angles[head];
            int q = precise_index(N,angle);
            int loc = s->slots ? s->slots[q] : q;
            head = links[head];
            if (loc<0) {
                double e,de;
                if (!precise_eval(s,L,first,coeff,center,z[i],angle,pv+i,dp+i,&e,&de,n))
                    return 0;
                continue;
            }
            DDC a = s->w[q], b = {a.re,dd_neg(a.im)};
            DDC w = dd_real_mul(dd_z(z[i]),s->inv_radius);
            DDC t = dd_cscale(dd_times(dd_minus(w,a),b),.5*L);
            conjugate[k] = s->slots && s->real && q>N/2;
            if (conjugate[k]) t.im = dd_neg(t.im);
            point[k] = i;
            col[k] = loc*(sizeof(DDC)/sizeof(double));
            x.x.h[k] = t.re.hi; x.x.l[k] = t.re.lo;
            x.y.h[k] = t.im.hi; x.y.l[k] = t.im.lo;
            delta[k++] = t;
        }
        if (!k) continue;
        s->hits += k;
        Cols offsets=gather_offsets(col);
        int order=precise_orders(s);
        PropComplex v=gather_coeff(s->grid+(size_t)(order-1)*stride,offsets), d={0};
        for (int j=order-2; j>=0; --j) {
            PropComplex c=gather_coeff(s->grid+(size_t)j*stride,offsets);
            d=prop_step(d,x,v);
            v=prop_step(v,x,c);
        }
        for (int t=0;t<k;++t) {
            int i=point[t];
            DDC b={{v.x.h[t],v.x.l[t]},{v.y.h[t],v.y.l[t]}};
            DDC a={{d.x.h[t],d.x.l[t]},{d.y.h[t],d.y.l[t]}};
            b=dd_plus(b,(DDC){0}); a=dd_plus(a,(DDC){0});
            DDC u=delta[t];
            u.re=dd_add(u.re,(DD){.5*L,0});
            pv[i]=dd_hi(b);
            dp[i]=dd_hi(dd_plus(dd_times(u,a),dd_cscale(b,first+L/2)));
            if (conjugate[t]) {pv[i].im=-pv[i].im; dp[i].im=-dp[i].im;}
        }
    }
    return 1;
}
#undef gather_offsets
#undef gather_row
#if defined(__clang__)
#pragma clang fp contract(on)
#else
#pragma GCC pop_options
#endif
#endif
#endif
