/* Batched correction of already good points for tight requests.
 * Uses the same annular tables as the ordinary generator. These are
 * numerical estimates. Only the external coefficient test can accept
 * the two-limb output. Included after fast_ea_fmm.c in power_trial.c. */
#ifndef SOLVER_PACKET_REFINE_H
#define SOLVER_PACKET_REFINE_H

#if defined(POLYROOTS_PRECISE_GRID) && ARC_LANES > 1
/* Keep the same contraction options as arc_vector.h. GCC 13 for
 * Win64 can otherwise emit out-of-line AVX aggregate returns to
 * insufficiently aligned call slots. */
#if defined(__clang__)
#pragma clang fp contract(off)
#else
#pragma GCC push_options
#pragma GCC optimize ("fp-contract=off")
#endif
#define REF_LANES ARC_LANES
static inline ArcVec ref_load(const DDC *g, const int *offset) {
    /* DDC stores four contiguous scalar components. Use member addresses
     * as the gather bases and measure the offsets in units of double. */
    typedef char check_ddc_layout[sizeof(DDC)==4*sizeof(double) ? 1 : -1];
    (void)sizeof(check_ddc_layout);
#if ARC_LANES == 8
    __m256i ids=_mm256_loadu_si256((const __m256i *)offset);
#define REF_LOAD(member) _mm512_i32gather_pd(ids,&g->member,8)
#else
    __m128i ids=_mm_loadu_si128((const __m128i *)offset);
#define REF_LOAD(member) _mm256_i32gather_pd(&g->member,ids,8)
#endif
    return (ArcVec){{REF_LOAD(re.hi),REF_LOAD(re.lo)},{REF_LOAD(im.hi),REF_LOAD(im.lo)}};
#undef REF_LOAD
}

static inline ArcVec ref_add(ArcVec a, ArcVec b) {
    return (ArcVec){arc_add(a.r,b.r),arc_add(a.i,b.i)};
}

/* Together evaluate the centered polynomial and its derivative. At a real
 * input, a reflected column uses the conjugate Taylor argument. */
static int ref_packet(PreciseSlice *s,int l,int len,const cpx *z,const int *id,
                      const double *angle,cpx *v,cpx *d) {
    int offset[ARC_LANES], flip[ARC_LANES];
    double data[8*ARC_LANES];
    ArcArray arg=arc_array(data,ARC_LANES);
    ArcArray der=arc_array(data+4*ARC_LANES,ARC_LANES);
    for (int i=0;i<ARC_LANES;++i) {
        int k=id[i];
        int q=precise_index(s->N,angle[k]);
        int slot=s->slots ? s->slots[q] : q;
        if (slot<0) return 0;
        offset[i]=4*slot;
        flip[i]=s->slots && s->real && q>s->N/2;
        DDC p=dd_real_mul(dd_z(z[k]),s->inv_radius);
        DDC w=s->w[q], wc={w.re,dd_neg(w.im)};
        DDC t=dd_cscale(dd_times(dd_minus(p,w),wc),0.5*len);
        if (flip[i]) t.im=dd_neg(t.im);
        pg_put(arg,i,t);
    }
    ArcVec x=arc_get(arg,0), f={0}, h={0};
    int top=precise_orders(s)-1;
    f=ref_load(s->grid+(size_t)top*s->stride,offset);
    for (int j=top-1;j>=0;--j) {
        ArcVec c=ref_load(s->grid+(size_t)j*s->stride,offset);
        h=ref_add(arc_times(h,x),f);
        f=ref_add(arc_times(f,x),c);
    }
    x.r=arc_add(x.r,(ArcPair){arc_broadcast(0.5*len),arc_broadcast(0.)});
    ArcPair scalar={arc_broadcast((double)(l+len/2)),arc_broadcast(0.)};
    h=ref_add(arc_times(x,h),(ArcVec){arc_mul(f.r,scalar),arc_mul(f.i,scalar)});
    arc_put(arg,0,f);
    arc_put(der,0,h);
    for (int i=0;i<ARC_LANES;++i) {
        v[i]=(cpx){arg.rh[i],flip[i] ? -arg.ih[i] : arg.ih[i]};
        d[i]=(cpx){der.rh[i],flip[i] ? -der.ih[i] : der.ih[i]};
    }
    return 1;
}
#if defined(__clang__)
#pragma clang fp contract(on)
#else
#pragma GCC pop_options
#endif
#else
#define REF_LANES 1
#endif

static int ref_shell(int n,const cpx *a,const cpx *z,cpx *step,int *next,double *angle,
                     AnnularCover *cover,CoverShell *sh,int cutoff) {
    int l=sh->kmin, len=sh->kmax-l+1, current=sh->precise_first;
    PreciseSlice *s=&sh->precise;
    s->batch=1;
    double mass=0.;
    int direct=0;
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    /* For a small set of angles the grid costs more than a direct pass. */
    if (len>=32 && (len<=512 || sh->precise_count<256) && len*fabs(sh->s0)<128.) {
        direct=1;
        for (int k=current;k>=0;k=next[k]) {
            if (len*fabs(log(fc_abs(z[k])))>160.) {direct=0; break;}
        }
        if (direct) {
            double peak=-INFINITY;
            for (int k=0;k<len;++k) peak=fmax(peak,cover->g[k+l]+k*sh->s0);
            mass=exp(peak)*len*sqrt((double)len);
        }
    }
#else
    (void)cover;
#endif
    if (!direct && !precise_batch(s,len,a+l,sh->s0,sh->precise_count,current,next,angle))
        return 0;

    int remaining=96;
    while (current>=0) {
        cpx f[REF_LANES], d[REF_LANES];
        int id[REF_LANES], count=0, filled=0;
        do {
            id[count++]=current;
            current=next[current];
        } while (count<REF_LANES && current>=0);
#if REF_LANES > 1
        if (count==REF_LANES && s->grid)
            filled=ref_packet(s,l,len,z,id,angle,f,d);
#endif
        for (int j=0;j<count;++j) {
            int k=id[j];
            if (!filled) {
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
                if (direct) proposal_compensated(len,l,a+l,z[k],f+j,d+j);
                else
#endif
                {
                    double e,de;
                    if (!precise_eval(s,len,l,a+l,sh->s0,z[k],angle[k],f+j,d+j,&e,&de,n))
                        return 0;
                }
            }
            /* Only the most cancelled derivatives need a third limb.
             * Compare after adjusting for displacement in this shell. */
            if (remaining && len*fabs(sh->s0)<320.) {
                double norm=direct ? mass : s->norm1*sqrt((double)len);
                double scale=exp(0.5*len*(log(fc_abs(z[k]))-sh->s0));
                if (fc_abs(d[j])<ldexp(norm,-cutoff)*scale) {
                    --remaining;
                    deep_correction(len,l,a+l,z[k],f+j,d+j);
                }
            }
            if (!(fc_abs(d[j])>0.)) return 0;
            cpx u=fc_div(f[j],d[j]);
            if (!(fc_abs(u)<1.e-9)) return 0;
            step[k]=fc_mul(z[k],u);
            if (!isfinite(step[k].re) || !isfinite(step[k].im)) return 0;
        }
    }
    return 1;
}

int polyroots_packet_correction(int n,const cpx *a,const cpx *z,cpx *step,int cutoff) {
    if (n<32 || n>POWER_MAX || !a || !z || !step || cutoff<24 || cutoff>100 ||
        (!a[0].re && !a[0].im) || (!a[n].re && !a[n].im)) return 0;
    for (int j=0;j<=n;++j)
        if (!isfinite(a[j].re) || !isfinite(a[j].im)) return 0;
    int ok=0, *next=malloc((size_t)(n+1)*sizeof(*next));
    double *angle=malloc((size_t)(n+1)*sizeof(*angle));
    AnnularCover cover={0};
    if (!next || !angle) goto end;
    int count=log_polygon(n,a,angle,next);
    if (count<2 || !cover_build(&cover,n,angle,count,next,1,0)) goto end;
    for (int i=0;i<n;++i) {
        double r=fc_abs(z[i]);
        if (!(r>0.) || !isfinite(r)) goto end;
        CoverShell *sh=cover.shells+cover_find_shell(&cover,log(r));
        if (sh->is_gap) goto end;
        angle[i]=atan2(z[i].im,z[i].re);
        if (angle[i]<0.) angle[i]+=TWO_PI;
        next[i]=sh->precise_count ? sh->precise_first : -1;
        sh->precise_first=i;
        ++sh->precise_count;
    }
    for (int k=0;k<cover.num_shells;++k) {
        CoverShell *sh=cover.shells+k;
        if (sh->precise_count && !ref_shell(n,a,z,step,next,angle,&cover,sh,cutoff)) goto end;
    }
    ok=1;
end:
    cover_free(&cover);
    free(angle);
    free(next);
    return ok;
}

#undef REF_LANES
#endif
