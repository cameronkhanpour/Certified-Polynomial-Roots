/* Recover a global power by transporting local choices of an m-th root
 * around a circle. Branch choices are proposals. Accept only after
 * reconstructing and comparing ALL coefficients. */
#include "power.h"
#include "fft.h"
#include <float.h>
#include <string.h>

static const double pi = 3.14159265358979323846;

static inline cpx add(cpx a, cpx b) { return (cpx){a.re+b.re, a.im+b.im}; }
static inline cpx sub(cpx a, cpx b) { return (cpx){a.re-b.re, a.im-b.im}; }
static inline cpx mul(cpx a, cpx b) {
    return (cpx){a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re};
}
static inline cpx times(cpx a, double b) { return (cpx){a.re*b, a.im*b}; }
static inline cpx bar(cpx a) { return (cpx){a.re, -a.im}; }
static inline double mag2(cpx a) { return a.re*a.re+a.im*a.im; }
static inline cpx ratio(cpx a, cpx b) { return times(mul(a,bar(b)), 1.0/mag2(b)); }

static cpx branch(cpx z, int m) {
    double r = hypot(z.re, z.im);
    if (m == 2) {
        double x = sqrt((r+fabs(z.re))*0.5);
        double y = 0.5*z.im/x;
        return z.re >= 0 ? (cpx){x,y} : (cpx){fabs(y),copysign(x,z.im)};
    }
    double phase = atan2(z.im,z.re)/3.0;
    return times((cpx){cos(phase),sin(phase)}, cbrt(r));
}

/* Return an m-th root of unity that maximizes Re(z * rotation). */
static cpx align(cpx z, int m) {
    if (m == 2) return (cpx){z.re < 0 ? -1 : 1, 0};
    const double t = 0.86602540378443864676;
    return 1.5*z.re >= t*fabs(z.im) ? (cpx){1,0} : (cpx){-0.5,-copysign(t,z.im)};
}

/* A short power series may rule out a proposed power very cheaply.
 * m p q' = p' q and ||q||_2^2 <= ||p||_2^(2/m) if p=q^m.
 * Abandon this filter when the recurrence itself looks ill-conditioned. */
static int possible(const cpx *a, int step, int m, double norm2) {
    cpx q[17] = {{1,0}};
    double scale = mag2(a[0]);
    double cap = 2.0*pow(norm2/scale, 1.0/m), total = 1;
    double sensitivity[17] = {0}, inv = 1.0/sqrt(scale);
    for (int k = 1; k <= 16; k++) {
        cpx sum = {0,0};
        double err = 0;
        for (int i = 1; i <= k; i++) {
            double t = (m+1)*i - m*k;
            cpx b = a[step*i];
            sum = add(sum, times(mul(b,q[k-i]),t));
            err += fabs(t)*(sqrt(mag2(b))*sensitivity[k-i] + sqrt(mag2(q[k-i])));
        }
        q[k] = times(ratio(sum,a[0]), 1.0/(m*k));
        total += mag2(q[k]);
        sensitivity[k] = (err/(m*k) + sqrt(mag2(q[k]))) * inv;
        if (sensitivity[k]*(64*DBL_EPSILON) > 0.01*sqrt(cap)) return 1;
        if (!(total <= cap)) return 0;
    }
    return 1;
}

/* Nodes use a half-grid rotation to avoid sampling exact low-order
 * roots of unity. The FFT tables supply all but one rotation factor. */
static inline cpx twist(const cpx *w, cpx half, int k) {
    return k&1 ? mul(w[k/2],half) : w[k/2];
}

typedef struct { cpx value, first, second; } Jet;

/* Samples and two derivatives in units of one grid step, with the
 * frequency centered. The Taylor predictors of adjacent samples live
 * at the same midpoint after multiplication by the carrier. */
static int transport(cpx *v, const cpx *dv, const cpx *ddv, int N, int d,
                     int m, double norm2) {
    cpx carrier = {cos(pi*d/N),-sin(pi*d/N)};
    Jet prev = {{0,0},{0,0},{0,0}};
    for (int j = 0; j < N; j++) {
        if (!(mag2(v[j]) > 1e-26*norm2)) return 0;
        cpx y = branch(v[j],m);
        cpx dy = times(mul(y,ratio(dv[j],v[j])),1.0/m);
        cpx ddy = sub(times(mul(y,ratio(ddv[j],v[j])),1.0/m),
                      times(ratio(mul(dy,dy),y),m-1));
        cpx mid = add(y,times(ddy,0.125));
        cpx a = times(dy,0.5), b = times(ddy,0.5);
        cpx rot = {1,0};
        if (j) {
            cpx inner = add(mul(bar(prev.value),sub(mid,a)),
                        add(times(mul(bar(prev.first),sub(dy,b)),0.05),
                            times(mul(bar(prev.second),ddy),0.0025)));
            rot = align(mul(inner,carrier),m);
        }
        v[j] = mul(y,rot);
        prev = (Jet){mul(add(mid,a),rot),mul(add(dy,b),rot),mul(ddy,rot)};
    }
    return 1;
}

/* Correct the two short ends by direct convolution. A large middle
 * coefficient can otherwise pollute an FFT check at a tiny endpoint. */
#define EDGE 32
static void edge(int n, int m, const cpx *q, int dir, cpx *work, double N) {
    cpx sq[EDGE];
    for (int k = 0; k < EDGE; k++) {
        cpx v = {0,0};
        for (int j = 0; j <= k; j++) v = add(v,mul(q[dir*j],q[dir*(k-j)]));
        sq[k] = v;
        if (m == 3) {
            v = (cpx){0,0};
            for (int j = 0; j <= k; j++) v = add(v,mul(q[dir*j],sq[k-j]));
        }
        work[dir == 1 ? k : n-k] = times(bar(v),N);
    }
}

/* Compare the power of the recovered polynomial to the scaled input.
 * The smaller of the prefix and suffix maxima is a lower bound on
 * the log-concave envelope at each coefficient. */
static int check_power(int n, const cpx *a, int m, const cpx *q, double norm2,
                       int N, const cpx *w, cpx *work, cpx *scratch) {
    int d = n/m;
    memset(work,0,(size_t)N*sizeof(*work));
    memcpy(work,q,(size_t)(d+1)*sizeof(*q));
    polyroots_fft(N,work,w);
    for (int i = 0; i < N; i++) {
        cpx z = work[i], sq = mul(z,z);
        work[i] = bar(m == 2 ? sq : mul(sq,z));
    }
    polyroots_fft(N,work,w);
    edge(n,m,q,1,work,N);
    edge(n,m,q+d,-1,work,N);
    double err = 0, left = 0, right = 0;
    for (int i = 0; i <= n; i++) scratch[i].re = left = fmax(left,mag2(a[i]));
    for (int i = n; i >= 0; i--) {
        right = fmax(right, mag2(a[i]));
        cpx t = times(bar(work[i]),1.0/N);
        double delta = mag2(sub(t,a[i]));
        if (!(delta <= 4e-24*fmin(right,scratch[i].re))) return 0;
        err += delta;
    }
    return err <= 1e-26*norm2;
}

static cpx *attempt(int n, int m, const double *real, const cpx *p, int e) {
    int N = 8, d = n/m;
    while (N < 2*n) N *= 2;
    int sign = real && real[0] < 0 ? -1 : 1;
    if (real && m == 2 && sign*real[n] <= 0) return NULL;
    int integers = 1, ok = 0;
    cpx *a = malloc((size_t)(n+1)*sizeof(*a));
    cpx *q = NULL, *w = NULL, *mem = NULL;
    if (!a) return NULL;
    double norm2 = 0, pos = 0, neg = 0;
    for (int k = 0; k <= n; k++) {
        cpx z = real ? (cpx){real[k],0} : p[k];
        if (integers && (z.re != trunc(z.re) || z.im != trunc(z.im))) integers = 0;
        a[k] = (cpx){sign*ldexp(z.re,-m*e),sign*ldexp(z.im,-m*e)};
        norm2 += mag2(a[k]);
        pos += a[k].re;
        neg += (k&1) ? -a[k].re : a[k].re;
    }
    if (real && m == 2 && fmin(pos,neg) < -1e-10*sqrt(norm2)) goto done;
    if (mag2(a[0]) < 1e-22 || mag2(a[n]) < 1e-22 ||
        !possible(a,1,m,norm2) || !possible(a+n,-1,m,norm2)) goto done;

    w = polyroots_twiddles(N);
    q = malloc((size_t)(d+1)*sizeof(*q));
    mem = calloc((size_t)N*3,sizeof(*mem));
    if (!w || !mem || !q) goto done;
    cpx *v = mem, *dv = v+N, *ddv = dv+N;
    cpx half = {cos(pi/N),sin(pi/N)};
    for (int k = 0; k <= n; k++) {
        double omega = (2*pi/N)*(k-0.5*n);
        v[k] = mul(a[k],twist(w,half,k));
        dv[k] = (cpx){-omega*v[k].im,omega*v[k].re};
        ddv[k] = times(v[k],-omega*omega);
    }
    polyroots_fft(N,v,w);
    polyroots_fft(N,dv,w);
    polyroots_fft(N,ddv,w);
    if (!transport(v,dv,ddv,N,d,m,norm2)) goto done;
    for (int k = 0; k < N; k++) dv[k] = v[k] = bar(v[k]);
    polyroots_fft(N,v,w);

    double in = 0, out = 0;
    for (int k = 0; k <= d; k++) in += mag2(v[k]);
    for (int k = d+1; k < N; k++) out += mag2(v[k]);
    if (!(out <= 1e-18*in && in > 0)) goto done;
    /* Small values of q give ill-conditioned pointwise m-th roots.
     * Replace these samples by predictions from the projected coefficients,
     * keeping trusted samples fixed. Stay in the twisted coordinates. */
    if (out > 1e-28*in) {
        double floor2 = 0.01*in/((double)N*N);
        for (int pass = 0; pass < 4; pass++) {
            for (int k = 0; k <= d; k++) v[k] = times(bar(v[k]),1.0/N);
            memset(v+d+1,0,(size_t)(N-d-1)*sizeof(*v));
            polyroots_fft(N,v,w);
            for (int k = 0; k < N; k++)
                v[k] = mag2(dv[k]) < floor2 ? bar(v[k]) : dv[k];
            polyroots_fft(N,v,w);
        }
    }
    cpx rot = real ? align(bar(v[0]),m) : (cpx){1,0};
    for (int k = 0; k <= d; k++) {
        q[k] = times(mul(rot, bar(mul(v[k],twist(w,half,k)))),1.0/N);
        if (real) q[k].im = 0;
    }
    /* Recover the two endpoints from the one-term identities, preserving
     * the chosen branches. Avoid a spurious change of leading scale. */
    for (int k = 0; k <= d; k += d) {
        cpx z = branch(a[m*k],m);
        q[k] = mul(z, align(mul(bar(q[k]),z),m));
        if (real) q[k].im = 0;
    }
    /* An integer input can be the exact power of an integer polynomial.
     * Only snap when the whole vector passes the test. */
    if (integers && e >= 0 && e < 22) {
        for (int k = 0; k <= d; k++) {
            cpx z = {ldexp(q[k].re,e),ldexp(q[k].im,e)};
            if (fabs(z.re-round(z.re)) > 1e-7 || fabs(z.im-round(z.im)) > 1e-7) {
                integers = 0;
                break;
            }
        }
        if (integers)
            for (int k = 0; k <= d; k++) {
                q[k].re = ldexp(round(ldexp(q[k].re,e)),-e);
                q[k].im = ldexp(round(ldexp(q[k].im,e)),-e);
            }
    }
    ok = check_power(n,a,m,q,norm2,N,w,v,dv);
done:
    free(mem);
    free(w);
    free(a);
    if (!ok) { free(q); return NULL; }
    return q;
}

cpx *polyroots_power_factor(int n, const double *real, const cpx *a, int *power) {
    if (n < 2*EDGE || (n%2 && n%3)) return NULL;
    double peak = 0;
    for (int k = 0; k <= n; k++)
        peak = fmax(peak,real ? fabs(real[k]) : fmax(fabs(a[k].re),fabs(a[k].im)));
    if (!(peak > 0) || !isfinite(peak)) return NULL;
    for (int m = 2; m <= 3; m++) {
        /* Edge reconstruction reads EDGE coefficients at both ends
         * of the proposed factor. Apply the cutoff to its own degree. */
        if (n%m || n/m < EDGE) continue;
        cpx *q = attempt(n,m,real,a,ilogb(peak)/m);
        if (q) { *power = m; return q; }
    }
    return NULL;
}
