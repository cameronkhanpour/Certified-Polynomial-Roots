/* Native tests for the accelerated routines. Use the production floating-point flags. */
/* Include the verifier here to exercise its private transform kernels. */
#include "checked.c"
#include <assert.h>
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <string.h>

#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC optimize ("fp-contract=off")
#endif

#if defined(__AVX2__) && defined(__FMA__) && defined(__GNUC__) && !defined(POLYROOTS_PROPOSAL_SCALAR)
static double magnitude(cpx z) {
    return fmax(fabs(z.re),fabs(z.im));
}
#endif
#include "forward_vector.h"

static void check_batch(void) {
#ifdef POLYROOTS_HAVE_PROPOSAL_SIMD
    if (!polyroots_jet_ready()) return;
    cpx a[1025];
    ForwardJob jobs[23];
    int sizes[] = {1,7,25,63,128,459,1024};
    for (int m = 0; m < 7; ++m) {
        int n = sizes[m];
        for (int j = 0; j <= n; ++j) {
            int exp = (j*31+m*73)%1131-820;
            a[j] = (cpx){ldexp(sin(j+0.3),exp),ldexp(cos(13*j+0.55),exp)};
        }
        for (int i = 0; i < 23; ++i) {
            double r = i == 0 ? 0x1p-110 : i <= 5 ? 0.4 : 1.;
            jobs[i] = (ForwardJob){.index=i,.w={r*cos(17*i),r*sin(17*i)}};
        }
        forward_compensate(n,a,jobs,23);
        for (int i = 0; i < 23; ++i) {
            ForwardJob e = jobs[i];
            cpx v[4];
            double b[2];
            assert(polyroots_compensated_jet(n+1,a,e.w.re,e.w.im,v,b)==0);
            assert(e.p.re == v[0].re+v[1].re && e.p.im == v[0].im+v[1].im);
            assert(e.d.re == v[2].re+v[3].re && e.d.im == v[2].im+v[3].im);
            assert(e.error == (n+1)*0x1p-95*b[0]+0x1p-48*b[1]+0x1p-800);
        }
        forward_batch(n,a,jobs,23);
        /* Compaction preserves one job per point. */
        int seen = 0;
        for (int k = 0; k < 23; ++k) seen |= 1 << jobs[k].index;
        assert(seen == (1<<23)-1);
    }
#endif
}


#ifdef POLYROOTS_HAVE_ARC
#include "dyadic_wide_exact.h"
#include "dyadic_band_exact.h"

/* Check every possible product on these diagonals, including the
 * pairs that pruning will not visit. The two limits must move
 * monotonically for SIMD lanes to share a single support window. */
static void check_wide_cuts(void) {
    enum {DIM = 260};
    double a[DIM], b[DIM];
    int h[DIM];
    int64_t x[DIM], y[DIM];
    uint32_t seed = 152219;
    for (int trial=0; trial<250; ++trial) {
        int l=2+trial, r=l-trial%2;
        for (int v=0; v<2; ++v) {
            double *s = v ? b : a;
            int d = v ? r : l;
            for (int j=0;j<=d;++j) {
                seed=seed*1664525u+1013904223u;
                int g=j-(v?d/3:2*d/3);
                switch (trial%6) {
                case 0: s[j]=-(g*g)+(int)(seed%7); break;
                case 1: s[j]=(seed&1)?-67108863:67108863; break;
                case 2: s[j]=((int)(seed%2001)-1000); break;
                case 3: s[j]=-32768+j*((int)(seed%11)-5); break;
                case 4: s[j]=j%3 ? -160 : -1; break;
                default: s[j]=0;
                }
            }
            int64_t *z=v?y:x;
            wide_majorant(z,h,s,d);
            for (int j=0; j<=d; ++j) {
                assert(z[j]>=(int64_t)s[j]*WIDE_UNIT);
                if (j>=2) assert(z[j]-z[j-1]<=z[j-1]-z[j-2]);
            }
        }
        WideRange w={x,y,l,r,0,0,0};
        for (int k=0; k<=l+r; ++k) {
            int lo=w.first, hi=w.last;
            double e=wide_cut(&w,k);
            assert(w.first>=lo && w.last>=hi && w.first<=w.pivot && w.last>=w.pivot);
            assert(w.last<=l && w.last<=k && w.first>=k-r);
            int64_t peak=x[w.pivot]+y[k-w.pivot];
            assert((int64_t)e*WIDE_UNIT>=peak && (int64_t)(e-1)*WIDE_UNIT<peak);
            for (int i=k>r?k-r:0; i<=l && i<=k; ++i) {
                int j=k-i;
                assert(x[i]+y[j]<=peak);
                assert(a[i]+b[j]<=e);
                assert((x[i]+y[j]>=peak-WIDE_CUTOFF)==(w.first<=i && i<=w.last));
                if (i<w.first || i>w.last) assert(a[i]+b[j]<e-159.);
            }
        }
    }
}

/* Almost reciprocal pairs. The exact residual is a single missing
 * 2^-2908 term. Two products exceed binary64 range and an interior
 * weight hits the -512 clamp. Move one root to force a certain miss. */
static void check_wide(void) {
    cpx a[]={{0x1p-968,0},{0,0},{-0x1p972,0},{0,0},{0x1p-968,0}};
    cpx z[]={{0x1p970,0},{0x1p-970,0},{-0x1p970,0},{-0x1p-970,0}};
    PolyRootsBounds b;
    assert(wide_product(4,a,z,1.e-10,&b)==ARC_ACCEPT);
    assert(b.first_bits==-9 && 0<b.normwise && b.normwise<1.e-10);
    assert(0<b.envelope && b.envelope<1.e-10);
    z[1].re*=1.25;
#ifndef POLYROOTS_NO_ARC_REJECTION
    assert(wide_product(4,a,z,1.e-10,&b)==ARC_REJECT);
    assert(b.envelope>=0.25);
#endif
    assert(polyroots_check_candidate_accelerated(4,a,z,1.e-10,&b)==POLYROOTS_NOT_VERIFIED);
    assert(wide_product(32769,a,z,1.e-10,&b)==ARC_UNDECIDED);
}

/* Compare full two-limb vectors. A high-only comparison would miss the
 * entire budget of the delayed normalization in a single ulp. */
static double difference(Pair x, Pair y) {
    Pair z = two_sum(x.h,-y.h);
    return z.h+(z.l+(x.l-y.l));
}

static void check_transform(const ArcPlan *p, int m, int levels, int odd, int form) {
    int count = odd ? m/2 : m;
    double sum = 0., squared = 0.;
    for (int k=0; k<m; ++k) {
        Coeff z = {{0.,0.},{0.,0.}};
        if (k<count) {
            /* Include a coherent mode with heavy cancellation at other
             * angles, general two-limb inputs and a wide dynamic range. */
            int e = form==2 ? (k*31)%1091-999 : 0;
            double x = ldexp(form ? sin(k*.714) : 1.,e);
            double y = ldexp(form ? cos(k*.491) : -1.,e);
            z = (Coeff){{x,0x1p-54*x},{y,-0x1p-54*y}};
            double h = hypot(x,y);
            sum += h;
            squared += h*h;
            arc_set(p->y,odd ? p->reverse[2*k] : k,z);
        }
        arc_set(p->x,p->reverse[k],z);
    }
    arc_fft(p,p->x,m);
    if (odd) arc_odd_fft(p,p->y,m/2);
    else arc_dif(p,p->y,m);
    double norm = 0., peak = 0.;
    double delta = 0x1p-106*(88*levels+40*(levels-1)*(levels-2));
    for (int k=0; k<count; ++k) {
        Coeff a=arc_at(p->x,odd ? 2*k+1 : k);
        Coeff b=arc_at(p->y,odd ? k : p->reverse[k]);
        b.re = two_sum(b.re.h,b.re.l);
        b.im = two_sum(b.im.h,b.im.l);
        double d=hypot(difference(a.re,b.re),difference(a.im,b.im));
        norm += d*d;
        if (d>peak) peak=d;
    }
    assert(peak <= 4.01*delta*sum);
    assert(sqrt(norm) <= 4.01*delta*sqrt(m*squared));
}

static void check_fft(void) {
    int maximum = getenv("POLYROOTS_TEST_LARGE_FFT") ? 22 : 18;
    for (int l=8; l<=maximum; ++l) {
        int m=1<<l;
        ArcPlan p={0};
        assert(arc_plan(&p,m,1,1));
        for (int form=0; form<3; ++form) {
            check_transform(&p,m,l,0,form);
            if (l>=9) check_transform(&p,m,l,1,form);
        }
        free(p.data);
        free(p.reverse);
    }
}
#endif

int main(void) {
#ifdef POLYROOTS_HAVE_ARC
    check_fft();
    check_wide_cuts();
    check_wide_exact();
    band_exact_dot();
    band_frequencies();
    band_products();
    band_mirrors();
    check_wide();
#endif
    check_batch();
    PolyRootsBounds b;
    const cpx a[] = {{-1,0},{0,0},{1,0}};
    const cpx wrong[] = {{1,0},{1,0}}, right[] = {{1,0},{-1,0}};
    const cpx lo[] = {{0x1p-55,0},{0,0}};
    cpx z[2];
    double r;
    assert(polyroots_solve_complex_accelerated(2,a,z,1.e-10,&b,NULL)==0);
    assert(b.normwise <= 1.e-10 && b.envelope <= 1.e-10);
    assert(polyroots_solve_complex_accelerated(2,a,NULL,1.e-10,&b,NULL)==POLYROOTS_BAD_INPUT);
    assert(polyroots_solve_complex_accelerated(2,NULL,z,1.e-10,&b,NULL)==POLYROOTS_BAD_INPUT);
    assert(polyroots_solve_complex_accelerated(-1,a,z,1.e-10,&b,NULL)==POLYROOTS_BAD_INPUT);
    assert(polyroots_solve_complex_accelerated(2,a,z,NAN,&b,NULL)==POLYROOTS_BAD_INPUT);
    assert(polyroots_check_candidate_accelerated(2,a,wrong,1.e-10,&b)==POLYROOTS_NOT_VERIFIED);
    assert(polyroots_check_split_accelerated(2,a,right,lo,0x1p-60,&b)==POLYROOTS_NOT_VERIFIED);
    assert(polyroots_check_split_accelerated(2,a,right,lo,1.e-10,&b)==0);
    cpx correction[2];
    assert(polyroots_solve_split_accelerated(2,a,z,NULL,1.e-10,&b)==POLYROOTS_BAD_INPUT);
    assert(polyroots_solve_split_accelerated(2,a,z,correction,2.,&b)==POLYROOTS_BAD_INPUT);
    assert(polyroots_solve_split_accelerated(2,a,z,correction,1.e-10,&b)==0);
    assert(polyroots_check_split_accelerated(2,a,z,correction,1.e-10,&b)==0);
    int shifts[2] = {0,0};
    assert(polyroots_check_scaled_accelerated(2,a,right,NULL,1.e-10,&b)==POLYROOTS_BAD_INPUT);
    assert(polyroots_check_scaled_accelerated(2,a,NULL,shifts,1.e-10,&b)==POLYROOTS_BAD_INPUT);
#ifdef POLYROOTS_HAVE_ARC
    assert(polyroots_check_scaled_accelerated(2,a,right,shifts,1.e-10,NULL)==0);
    assert(polyroots_check_scaled_accelerated(2,a,right,shifts,1.e-10,&b)==0 && b.first_bits==-9);
    shifts[0] = INT_MAX;
    assert(polyroots_check_scaled_accelerated(2,a,right,shifts,1.e-10,&b)==POLYROOTS_NOT_VERIFIED);
    assert(isinf(b.normwise));
    shifts[0] = 0;
#endif
    assert(polyroots_check_band_accelerated(2,a,NULL,1.e-10,&b)==POLYROOTS_BAD_INPUT);
    assert(polyroots_check_band_accelerated(2,a,right,1.e-10,&b)==POLYROOTS_NOT_VERIFIED);
    assert(polyroots_check_arcs_accelerated(2,a,right,2.,&b)==POLYROOTS_BAD_INPUT);
    assert(polyroots_check_samples_accelerated(2,a,NULL,1.e-10,&b)==POLYROOTS_BAD_INPUT);
    assert(polyroots_check_samples_accelerated(2,a,wrong,1.e-10,&b)==POLYROOTS_NOT_VERIFIED);
    assert(polyroots_solve_ring_accelerated(2,a,NULL,1.e-10,&b,&r)==POLYROOTS_BAD_INPUT);
    int mode = fegetround();
    if (!fesetround(FE_DOWNWARD)) {
        assert(polyroots_check_scaled_accelerated(2,a,right,shifts,1.e-10,&b)==POLYROOTS_NOT_VERIFIED);
        assert(polyroots_check_samples_accelerated(2,a,right,1.e-10,&b)==POLYROOTS_NOT_VERIFIED);
        assert(polyroots_solve_ring_accelerated(2,a,z,1.e-10,&b,&r)==POLYROOTS_NOT_VERIFIED);
        assert(isinf(r));
        assert(!fesetround(mode));
    }
    if (!polyroots_check_samples_accelerated(2,a,right,1.e-10,&b)) {
        assert(b.first_bits==-6 && b.last_bits==-6);
        assert(b.normwise <= 1.e-10 && b.envelope <= 1.e-10);
        assert(polyroots_check_samples_accelerated(2,a,right,1.e-10,NULL)==0);
    }
    if (!polyroots_solve_ring_accelerated(2,a,z,1.e-10,&b,&r)) {
        assert(b.first_bits==-5 && b.last_bits==-8);
        assert(r >= 0 && r <= 1.e-10);
    }
    if (polyroots_jet_ready()) {
        assert(polyroots_polish_accelerated(2,a,right,z,1.e-10,1.e-10,&b,&r)==0);
        assert(r >= 0 && r <= 1.e-10);
        assert(polyroots_polish_accelerated(2,a,wrong,z,1.e-10,1.e-10,&b,&r)!=0);
        int old = fegetround();
        if (!fesetround(FE_UPWARD)) {
            assert(!polyroots_jet_ready());
            assert(polyroots_polish_accelerated(2,a,right,z,1.e-10,1.e-10,&b,&r)!=0);
            assert(!fesetround(old));
        }
    }
    puts("Accelerated native tests passed");
    return 0;
}
