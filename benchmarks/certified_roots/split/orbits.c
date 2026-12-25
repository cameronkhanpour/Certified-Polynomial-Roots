/* Forward differences on the 2^-120 mesh. Each coordinate occupies its own
 * 128-bit integer. The recurrence bound leaves seven guard bits.
 * Input and output use little-endian signed integers, even for negative lows.
 * Compile with GCC or Clang on a target with arithmetic signed right shifts. */
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#if defined(_WIN32)
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
#if !defined(__SIZEOF_INT128__) || ((-1 >> 1) != -1)
#error "This optional implementation needs 128-bit integers and arithmetic shifts"
#endif

typedef __int128 I;
typedef unsigned __int128 U;
typedef struct { I x, y; } point;
typedef struct { U x, y; } difference;
_Static_assert(sizeof(point)==32 && sizeof(difference)==32, "unexpected padding");

static inline I mul(I a, I b) {
    /* Signed floor of a*b/2^120. The middle column needs at most 124 bits. */
    const I mask = ((I)1 << 60)-1;
    I x = a >> 60, y = b >> 60;
    I u = a & mask, v = b & mask;
    I mid = x*v + y*u + ((u*v) >> 60);
    return x*y + (mid >> 60);
}
static inline point rotate(point a, point b) {
    return (point){mul(a.x,b.x)-mul(a.y,b.y), mul(a.x,b.y)+mul(a.y,b.x)};
}
static inline int valid(point a) {
    const I two = (I)1 << 121;
    return a.x > -two && a.x < two && a.y > -two && a.y < two;
}

/* Constants are the advance by a whole chunk followed by powers of omega-1.
 * The finite precision path is optional and fails closed on range errors. */
EXPORT int certified_roots_orbit_expand(const void *bases, const void *constants, void *output,
                             size_t rows, size_t width, size_t chunk, size_t orders) {
    if (!rows || !width || !chunk || !orders || orders>64 || chunk>width ||
        rows > SIZE_MAX / sizeof(point) / width) return 0;
    const unsigned char *src = bases;
    unsigned char *out = output;
    point w[65];
    difference v[64];
    memcpy(w,constants,(orders+1)*sizeof(point));
    for (size_t j=0; j<=orders; ++j) if (!valid(w[j])) return 0;
    for (size_t i=0; i<rows; ++i) {
        point base;
        memcpy(&base,src+i*sizeof(point),sizeof(point));
        for (size_t k=0; k<width; k+=chunk) {
            if (!valid(base)) return 0;
            for (size_t j=0; j<orders; ++j) {
                point z = rotate(base,w[j+1]);
                v[j]=(difference){(U)z.x,(U)z.y};
            }
            size_t take = width-k < chunk ? width-k : chunk;
            for (size_t t=0; t<take; ++t) {
                /* Unsigned addition implements exact reduction modulo 2^128.
                 * Each emitted signed component is in the proven range. */
                if (t) for (size_t j=0; j+1<orders; ++j) {
                    v[j].x += v[j+1].x;
                    v[j].y += v[j+1].y;
                }
                memcpy(out,v,sizeof(difference));
                out += sizeof(difference);
            }
            if (k+take < width) base = rotate(base,w[0]);
        }
    }
    return 1;
}
