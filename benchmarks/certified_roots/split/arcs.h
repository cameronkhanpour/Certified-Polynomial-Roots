/* Explicit Q100 evaluation of the Taylor models from arcs.py.
 * Multiplication is only by a real signed displacement <= 2^21.
 * A checked component sum <= 16*2^100 bounds every partial value.
 * No floating operations or rounded polynomial division. */
#ifndef CERTIFIED_ROOTS_SPLIT_ARCS_H
#define CERTIFIED_ROOTS_SPLIT_ARCS_H

_Static_assert(((wide)-1>>1)==-1, "arithmetic signed right shift required");

#include "arc_stream.h"

EXPORT int certified_roots_arc100(fixed *out, const uint32_t *sizes, const fixed *coeff,
                        size_t m, size_t boxes, size_t degree, size_t width,
                        int need, int use_stream, uint64_t *counts) {
    if (!out || !sizes || !coeff || !counts || !m || !boxes || degree>96 || width>21 ||
        boxes>SIZE_MAX/(1+degree)) return 0;
    int vector=0;
#ifdef ARC_SIMD
    __builtin_cpu_init();
    vector=use_stream>1 && __builtin_cpu_supports("avx512f") &&
           __builtin_cpu_supports("avx512vbmi2");
#endif
    counts[0]=counts[1]=counts[2]=0;
    size_t at=0;
    wide x[97],y[97];
    for (size_t arc=0;arc<boxes;arc++) {
        size_t count=sizes[arc];
        if (!count || count>m-at || count>((size_t)2<<width)) return 0;
        wide bound=0;
        for (size_t l=0;l<=degree;l++) {
            x[l]=join(coeff[l].r);
            y[l]=join(coeff[l].i);
            bound+=(x[l]<0?-x[l]:x[l])+(y[l]<0?-y[l]:y[l]);
        }
        if (bound>((wide)16<<100)) return 0;
        int kind=use_stream ? arc_stream(out+at,x,y,(int)degree,(int)width,
                                         (int)count,need,vector) : 0;
        counts[kind]+=count;
        if (!kind) for (size_t j=0;j<count;j++) {
            int64_t v=(int64_t)j-(int64_t)(count/2);
            wide a=x[degree],b=y[degree];
            for (size_t l=degree;l>0;l--) {
                a=x[l-1]+((v*a)>>width);
                b=y[l-1]+((v*b)>>width);
            }
            if (!store(out+at+j,a,b)) return 0;
        }
        at+=count;
        coeff+=degree+1;
    }
    return at==m;
}
#endif
