/* The exact values in the short records are dyadics on a 2^-68 grid.
 * Unrepresentable points are left exactly as supplied. */
#include "point_fields.h"
#define EXCEPTION (UINT64_C(1) << 63)

/* Recover a starting ordinate from the smaller component. The stored
 * format depends only on the integer square root. A failed floating
 * estimate cannot change it. */
static int64_t ordinate(int64_t y) {
    uint64_t z = (UINT64_C(1) << 60) - (uint64_t)(y * y);
    double r = sqrt((double)z);
    if (!(r >= 0 && r < 0x1p31))
        return -1;
    uint64_t a = (uint64_t)r;
    if (a * a > z)
        --a;
    else if ((a + 1) * (a + 1) <= z)
        ++a;
    if (a * a > z || (a + 1) * (a + 1) <= z)
        return -1;
    return (int64_t)a;
}

static inline int small_record(C z, uint64_t *dst) {
    MeshPoint v;
    if (!on_mesh(z, &v))
        return 0;
    int64_t ix = v.ix, iy = v.iy;
    uint64_t rx = v.rx, ry = v.ry;
    int64_t base = ordinate(iy);
    if (base < 0)
        return 0;
    int64_t d = ix - base;
    if (d < -(1 << 18) || d >= (1 << 18))
        return 0;
    /* Signed iy (31), unsigned ry (38), unsigned rx (38),
       signed d (19), negative and swap (one bit each). */
    dst[0] = ((uint64_t)iy << 33) | (ry >> 5);
    dst[1] = (ry << 59) | (rx << 21) | (((uint64_t)d & 0x7ffffu) << 2) | v.flags;
    return 1;
}

/* One header bit per logical point in paired mode. Headers also carry
 * the number of omissions before each group of 64 positions. */
API int certified_roots_encode_points(const C *point, int n, int pairs, uint64_t *data, uint64_t *mask,
                            uint32_t *before, int *exceptions) {
    if (!point || !data || !exceptions || n < 1 || n > (1 << 20) || (pairs && (!mask || !before)) ||
        !supported())
        return -1;
    int used = 0, missing = 0, previous = 0;
    for (int i = 0; i < n; ++i) {
        C z = point[i];
        if (!(isfinite(z.x.h) && isfinite(z.y.h) && isfinite(z.x.l) && isfinite(z.y.l)))
            return -2;
        if (pairs) {
            if (!(i & 63)) {
                mask[i >> 6] = 0;
                before[i >> 6] = (uint32_t)(i - used);
            }
            if (previous && conjugates(z, point[i - 1])) {
                mask[i >> 6] |= UINT64_C(1) << (i & 63);
                previous = 0;
                continue;
            }
            previous = 1;
        }
        uint64_t *dst = data + 2 * used++;
        if (!small_record(z, dst)) {
            dst[0] = EXCEPTION;
            dst[1] = (uint64_t)i;
            ++missing;
        }
    }
    *exceptions = missing;
    return used;
}

/* Exact expansion into an API pair of complex binary64 arrays. Accept
 * internal read-only buffers
 * and still check counts on every indirect access. */
API int certified_roots_unpack_points(int n, int used, int missing, const uint64_t *data,
                            const uint64_t *mask, const C *exceptions, Z *hi, Z *lo) {
    if (n < 1 || n > (1 << 20) || used < 1 || used > n || missing < 0 || missing > used || !data ||
        !hi || !lo || (missing && !exceptions) || !supported())
        return -1;
    int j = 0, m = 0;
    for (int i = 0; i < n; ++i) {
        if (mask && (mask[i >> 6] >> (i & 63) & 1)) {
            if (!i)
                return -2;
            hi[i] = (Z){hi[i - 1].x, -hi[i - 1].y};
            lo[i] = (Z){lo[i - 1].x, -lo[i - 1].y};
            continue;
        }
        if (j >= used)
            return -2;
        uint64_t a = data[2 * j], b = data[2 * j + 1];
        ++j;
        C z;
        if (a == EXCEPTION) {
            if (m >= missing || b != (uint64_t)m)
                return -2;
            z = exceptions[m++];
        } else {
            int64_t y = (int64_t)((a >> 33) ^ (1u << 30)) - (1 << 30);
            int64_t d = (int64_t)(((b >> 2) & 0x7ffffu) ^ (1u << 18)) - (1 << 18);
            int64_t base = ordinate(y);
            if (base < 0)
                return -2;
            uint64_t ry = ((a << 5) | (b >> 59)) & LOW_MASK;
            uint64_t rx = (b >> 21) & LOW_MASK;
            D u = sum((base + d) * 0x1p-30, rx * 0x1p-68);
            D v = sum(y * 0x1p-30, ry * 0x1p-68);
            if (b & 2)
                u = neg(u);
            z = (b & 1) ? (C){v, u} : (C){u, v};
        }
        hi[i] = (Z){z.x.h, z.y.h};
        lo[i] = (Z){z.x.l, z.y.l};
    }
    return j == used && m == missing ? 0 : -2;
}
