/* Proposal only. Positive-sign DFT at each Taylor order.
 * One complex FFT represents two consecutive real rows on real input.
 * The CPU supplies the same twiddle table used for point evaluation. */
#pragma OPENCL EXTENSION cl_khr_fp64 : enable
typedef double2 Z;
inline Z product(Z a, Z b) {
    return (Z)(fma(a.x,b.x,-a.y*b.y), fma(a.x,b.y,a.y*b.x));
}
inline Z times_i(Z x) { return (Z)(-x.y,x.x); }

__kernel void fold(__global const Z *a, __global Z *g, __constant const double *inv,
                   int n, int N, int real, int c, double H) {
    int j = get_global_id(0), m = get_global_id(1)*8;
    Z s[8];
    for (int t=0; t<8; ++t) s[t]=(Z)(0.);
    for (int k=(j+c)&(N-1); k<=n; k+=N) {
        double x = (k-c)/H, step = real ? x*x : x;
        double x2=step*step, x4=x2*x2, x8=x4*x4, f=1.;
        for (int l=m/8; l; l>>=1, x8*=x8) if (l&1) f*=x8;
        Z v = real ? (Z)(a[k].x,a[k].x*x) : a[k];
        #pragma unroll
        for (int t=0; t<8; ++t, f*=step) s[t]=fma(v,(Z)(f),s[t]);
    }
    for (int t=0; t<8; ++t) {
        int b = m+t;
        Z factor = real ? (Z)(inv[2*b],inv[2*b+1]) : (Z)(inv[b]);
        g[b*N+j]=s[t]*factor;
    }
}

/* Stockham passes. On entry h contiguous frequencies have already
 * been computed. Each item finishes one butterfly across their rows. */
inline void pair_sum(__private Z *a, __private Z *b) {
    Z old=*a;
    *a=old+*b;
    *b=old-*b;
}
inline void four(__private Z *a,__private Z *b,__private Z *c,__private Z *d) {
    pair_sum(a,c); pair_sum(b,d);
    *d=times_i(*d);
    pair_sum(a,b); pair_sum(c,d);
}
__kernel void stage(__global const Z *src, __global Z *dst, __global const Z *w,
                    int N, int h, int r) {
    int i = get_global_id(0), row = get_global_id(1)*N;
    int k = i&(h-1), step = k*(N/(h*r)), o = row+(i-k)*r+k;
    Z v[8];
    v[0]=src[row+i];
    for (int j=1; j<r; ++j)
        v[j]=product(src[row+i+j*(N/r)], w[step*j]);
    if (r==8) {
        four(&v[0],&v[2],&v[4],&v[6]);
        four(&v[1],&v[3],&v[5],&v[7]);
        const double t=0.70710678118654752440;
        v[5]=product(v[5],(Z)(t,t));
        v[3]=times_i(v[3]);
        v[7]=product(v[7],(Z)(-t,t));
        pair_sum(&v[0],&v[1]); pair_sum(&v[4],&v[5]);
        pair_sum(&v[2],&v[3]); pair_sum(&v[6],&v[7]);
        dst[o]=v[0]; dst[o+h]=v[4]; dst[o+2*h]=v[2]; dst[o+3*h]=v[6];
        dst[o+4*h]=v[1]; dst[o+5*h]=v[5]; dst[o+6*h]=v[3]; dst[o+7*h]=v[7];
    } else if (r==4) {
        four(&v[0],&v[1],&v[2],&v[3]);
        dst[o]=v[0]; dst[o+h]=v[2]; dst[o+2*h]=v[1]; dst[o+3*h]=v[3];
    } else {
        dst[o]=v[0]+v[1]; dst[o+h]=v[0]-v[1];
    }
}

/* Convert order-major to angle-major. The output includes the real
 * Nyquist bin. Inactive lanes must participate in the barrier. */
__kernel void unpack(__global const Z *g, __global Z *table, int N, int real) {
    __local Z tile[16][17];
    int x=get_local_id(0), y=get_local_id(1);
    int a=16*get_group_id(0), b=16*get_group_id(1);
    int j=a+x, order=b+y, len=real ? N/2+1 : N;
    if (j<len) {
        if (real) {
            int base=(order/2)*N;
            Z A=g[base+j], B=g[base+((-j)&(N-1))]*(Z)(1.,-1.);
            tile[y][x]=(order&1) ? times_i((B-A)*.5) : (A+B)*.5;
        } else tile[y][x]=g[order*N+j];
    }
    barrier(CLK_LOCAL_MEM_FENCE);
    if (a+y<len) table[(a+y)*80+b+x]=tile[x][y];
}
