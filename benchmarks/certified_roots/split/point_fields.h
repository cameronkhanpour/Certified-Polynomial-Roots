/* The two storage layouts share this one rounding path. */
#ifndef CERTIFIED_ROOTS_POINT_FIELDS_H
#define CERTIFIED_ROOTS_POINT_FIELDS_H
#include "enclose_kernels.h"
#define LOW_MASK ((UINT64_C(1) << 38) - 1)

/* |v.h| < 2 and |v.l| <= 2^-49 on entry. Use a nearby high part
 * so the subtraction is exact, then canonicalize the sign of the low part. */
static inline int64_t split_value(D v, uint64_t *lo) {
    double u = nearbyint(v.h * 0x1p30);
    double w = nearbyint(((v.h - u * 0x1p-30) + v.l) * 0x1p68);
    *lo = (uint64_t)(int64_t)w & LOW_MASK;
    return (int64_t)u - (w < 0.);
}

typedef struct {
    int64_t ix, iy;
    uint64_t rx, ry;
    unsigned flags;
} MeshPoint;

static inline int on_mesh(C z, MeshPoint *out) {
    int swap = fabs(z.x.h) < fabs(z.y.h);
    D x = swap ? z.y : z.x, y = swap ? z.x : z.y;
    if (!(fabs(x.h) < 2. && fabs(y.h) < .875 && fabs(x.l) <= 0x1p-49 && fabs(y.l) <= 0x1p-49 &&
          x.h * x.h + y.h * y.h >= .8125))
        return 0;
    int negative = x.h < 0.;
    if (negative)
        x = neg(x);
    uint64_t rx, ry;
    int64_t ix = split_value(x, &rx), iy = split_value(y, &ry);
    *out = (MeshPoint){ix, iy, rx, ry, (unsigned)(negative * 2 + swap)};
    return 1;
}

static inline int conjugates(C a, C b) {
    return a.x.h == b.x.h && a.x.l == b.x.l && a.y.h == -b.y.h && a.y.l == -b.y.l;
}

#endif
