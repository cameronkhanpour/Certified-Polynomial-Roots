/* Optional stream of sorted, exact dyadic points. The output order changes.
 * All buffers are native-endian in memory. */
#include "point_fields.h"
#include <limits.h>

#define SCALE (1u << 20)
#define LAST_KEY (2u * SCALE - 1)
#define RESTART 128
#define SECOND (1u << 31)

typedef struct {
    uint64_t x, y;    /* Low 48 bits of each coordinate. */
    uint32_t key;     /* Biased smaller component, or LAST_KEY for a full point. */
    uint32_t payload; /* Coarse larger component or input index, then three flags. */
} Entry;
_Static_assert(CHAR_BIT == 8 && sizeof(C) == 32 && sizeof(Entry) == 24, "unexpected point layout");

/* Sign bits are in the flags. The argument is the biased smaller component. */
static inline int32_t predict(uint32_t key) {
    int64_t y = (int64_t)key - SCALE;
    int64_t r = ((int64_t)1 << 40) - y * y;
    int64_t f = (int64_t)sqrt((double)r);
    if (f * f > r)
        --f;
    else if ((f + 1) * (f + 1) <= r)
        ++f;
    if (f < 0 || f * f > r || (f + 1) * (f + 1) <= r)
        return -1;
    return (int32_t)f;
}

static inline uint8_t *write_uint(uint8_t *p, uint32_t x) {
    while (x >= 128) {
        *p++ = (uint8_t)(128 | (x & 127));
        x >>= 7;
    }
    *p++ = (uint8_t)x;
    return p;
}

static inline void low48(uint8_t *p, uint64_t x) {
    uint32_t a = (uint32_t)x;
    uint16_t b = (uint16_t)(x >> 32);
    memcpy(p, &a, 4);
    memcpy(p + 4, &b, 2);
}

static int prepare(const C *z, int n, int pairs, Entry *a, Entry *tmp) {
    uint32_t low[2048] = {0}, high[1024] = {0};
    int count = 0;
    for (int i = 0; i < n; ++i) {
        C v = z[i];
        if (!(isfinite(v.x.h) && isfinite(v.x.l) && isfinite(v.y.h) && isfinite(v.y.l)))
            return -2;
        unsigned pair = pairs && i + 1 < n && conjugates(v, z[i + 1]) ? 4u : 0u;
        MeshPoint b;
        Entry e;
        if (on_mesh(v, &b)) {
            e.key = (uint32_t)(b.iy + ((int64_t)1 << 30)) >> 10;
            if (e.key >= LAST_KEY || b.ix < 0 || b.ix > ((int64_t)1 << 31))
                return -1;
            e.payload = (((uint32_t)b.ix >> 10) << 3) | b.flags | pair;
            e.x = (((uint64_t)b.ix & 1023) << 38) | b.rx;
            e.y = (((uint64_t)b.iy & 1023) << 38) | b.ry;
        } else {
            e = (Entry){0, 0, LAST_KEY, ((uint32_t)i << 3) | pair};
        }
        low[e.key & 2047]++;
        high[e.key >> 11]++;
        a[count++] = e;
        i += (int)(pair >> 2);
    }
    for (unsigned i = 1; i < 2048; ++i)
        low[i] += low[i - 1];
    for (unsigned i = 1; i < 1024; ++i)
        high[i] += high[i - 1];
    for (int i = count - 1; i >= 0; --i)
        tmp[--low[a[i].key & 2047]] = a[i];
    for (int i = count - 1; i >= 0; --i)
        a[--high[tmp[i].key >> 11]] = tmp[i];
    return count;
}

/* dst has space for 34*n bytes. restart has 2*ceil(n/128) uint32_t entries.
 * Only point boundaries need random access. A restart may be on a mate. */
API int certified_roots_sorted_write(const C *points, int n, int pairs, uint8_t *dst, uint32_t *restart,
                           int *used, int *exceptions) {
    if (!points || !dst || !restart || !used || !exceptions || n < 1 || n > (1 << 20) ||
        !supported())
        return -1;
    Entry *a = malloc(2 * (size_t)n * sizeof(Entry));
    if (!a)
        return -3;
    int count = prepare(points, n, pairs, a, a + n);
    if (count < 0) {
        free(a);
        return count;
    }
    uint32_t prev = 0;
    uint8_t *p = dst;
    int logical = 0, missing = 0;
    for (int i = 0; i < count; ++i) {
        Entry e = a[i];
        uint32_t flags = e.payload & 7, pair = flags >> 2;
        int next = (logical + RESTART - 1) / RESTART;
        if (next * RESTART <= logical + (int)pair) {
            restart[2 * next] = (uint32_t)(p - dst) | (next * RESTART == logical ? 0u : SECOND);
            restart[2 * next + 1] = prev;
        }
        logical += 1 + (int)pair;
        if (e.key == LAST_KEY) {
            *p++ = (uint8_t)(24 | flags);
            *p++ = 0; /* For a regular gap >=3 the extension is at least one. */
            memcpy(p, &points[e.payload >> 3], 32);
            p += 32;
            ++missing;
            continue;
        }
        int32_t center = predict(e.key);
        if (center < 0) {
            free(a);
            return -1;
        }
        int32_t d = (int32_t)(e.payload >> 3) - center;
        uint32_t g = e.key - prev, b = (uint32_t)(d >= 0 ? 2 * d : -1 - 2 * d);
        *p++ = (uint8_t)(flags | ((g < 3 ? g : 3) << 3) | ((b < 7 ? b : 7) << 5));
        if (g >= 3)
            p = write_uint(p, g - 2);
        if (b >= 7)
            p = write_uint(p, b - 7);
        low48(p, e.x);
        low48(p + 6, e.y);
        p += 12;
        prev = e.key;
    }
    free(a);
    if (logical != n)
        return -1;
    *used = count;
    *exceptions = missing;
    return (int)(p - dst);
}

static inline int read_uint(const uint8_t **pos, const uint8_t *end, uint32_t *result) {
    uint32_t k = 0;
    for (int i = 0; i < 28; i += 7) {
        if (*pos == end)
            return 0;
        uint8_t x = *(*pos)++;
        k |= (uint32_t)(x & 127) << i;
        if (!(x & 128)) {
            *result = k;
            return 1;
        }
    }
    return 0;
}

static inline uint64_t read48(const uint8_t *p) {
    uint32_t a;
    uint16_t b;
    memcpy(&a, p, 4);
    memcpy(&b, p + 4, 2);
    return (uint64_t)a | ((uint64_t)b << 32);
}

/* Decode any contiguous subrange. Check lengths before every access, even
 * though the producer is local. Return two exact binary64 limbs per component. */
API int certified_roots_sorted_read(const uint8_t *data, int bytes, const uint32_t *restart, int n, int start,
                          int stop, Z *hi, Z *lo) {
    if (!data || !restart || !hi || !lo || n < 1 || n > (1 << 20) || start < 0 || stop > n ||
        start >= stop || bytes < 1 || bytes > 34 * n || !supported())
        return -1;
    const int block = start / RESTART;
    const uint32_t rec = restart[2 * block], offset = rec & ~SECOND;
    uint32_t prev = restart[2 * block + 1];
    int pos = block * RESTART - (int)(rec >> 31);
    if (pos < 0 || offset >= (uint32_t)bytes || prev >= LAST_KEY)
        return -2;
    const uint8_t *p = data + offset, *end = data + bytes;
    while (pos < stop) {
        if (p == end)
            return -2;
        uint8_t head = *p++;
        uint32_t g = (head >> 3) & 3, b = head >> 5;
        int pair = (head >> 2) & 1, raw = 0;
        if (g == 3) {
            uint32_t more;
            if (!read_uint(&p, end, &more))
                return -2;
            raw = !more;
            g = more + 2;
        }
        C v;
        if (raw) {
            if (end - p < 32 || (head & ~4u) != 24)
                return -2;
            memcpy(&v, p, 32);
            p += 32;
        } else {
            if (b == 7) {
                uint32_t more;
                if (!read_uint(&p, end, &more))
                    return -2;
                b = more + 7;
            }
            if (end - p < 12 || prev + g >= LAST_KEY)
                return -2;
            prev += g;
            int32_t base = predict(prev);
            if (base < 0)
                return -2;
            int32_t ix = base + ((b & 1) ? -(int32_t)(b >> 1) - 1 : (int32_t)(b >> 1));
            int32_t iy = (int32_t)prev - (int32_t)SCALE;
            if (ix < 0 || ix > (int32_t)(2 * SCALE))
                return -2;
            D x = sum(ix * 0x1p-20, read48(p) * 0x1p-68);
            D y = sum(iy * 0x1p-20, read48(p + 6) * 0x1p-68);
            if (head & 2)
                x = neg(x);
            v = (head & 1) ? (C){y, x} : (C){x, y};
            p += 12;
        }
        if (pos + pair >= n)
            return -2;
        if (pos >= start) {
            hi[pos - start] = (Z){v.x.h, v.y.h};
            lo[pos - start] = (Z){v.x.l, v.y.l};
        }
        ++pos;
        if (pair) {
            if (pos >= start && pos < stop) {
                hi[pos - start] = (Z){v.x.h, -v.y.h};
                lo[pos - start] = (Z){v.x.l, -v.y.l};
            }
            ++pos;
        }
    }
    if (stop == n && (pos != n || p != end))
        return -2;
    return 0;
}
