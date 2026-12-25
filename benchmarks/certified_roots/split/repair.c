/* Three commuting queries, four prediction rows and four routing labels.
 * A reduced, finite Walsh recursion for the stochastic Fourier experiment.
 */
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

#if !defined(__SIZEOF_INT128__)
#error "Signed 128-bit arithmetic is required"
#endif
typedef int64_t I;
typedef uint64_t U;
typedef __int128 Wide;
_Static_assert((-1 >> 1) == -1 && (I)UINT64_MAX == -1,
               "two's complement and arithmetic shift required");
enum { DIRECT = 0, CHECK = 1, ROUTED = 2, FRAC = 62, DIGIT = 31 };
#define ONE (INT64_C(1) << FRAC)
#define MAX_IN (INT64_C(1) << 61)
#define HALF_SQRT INT64_C(3260954456333195553)

static inline int escape(I v) { return (U)v + MAX_IN >= 2 * (U)MAX_IN; }
static int supported(int n, int b, int code, int jobs) {
    return n >= 256 && n <= (1 << 21) && !(n & (n - 1)) && (b == 8 || b == 16) && n >= (1 << b) &&
           code >= DIRECT && code <= ROUTED && jobs >= 1 &&
#ifdef _OPENMP
           jobs <= 64;
#else
           jobs == 1;
#endif
}

/* The ordinary transform is an independent control with no row mixing. */
static void plain(U *a, int r) {
    for (int stride = 1; stride < r; stride *= 2)
        for (int start = 0; start < r; start += 2 * stride)
            for (int i = start; i < start + stride; ++i) {
                U x = a[i], y = a[i + stride];
                a[i] = x + y;
                a[i + stride] = x - y;
            }
}

/* Each axis contains f adjacent pairs of bits. The unnormalized matrix
 * of one pair is all ones except for -1 at the complementary input.
 * V_axis is its f-fold tensor, with no twiddles or floating operations. */
static inline void pair(U *a, int r, int h) {
    for (int start = 0; start < r; start += 4 * h)
        for (int i = start; i < start + h; ++i) {
            U x = a[i], y = a[i + h], z = a[i + 2 * h], t = a[i + 3 * h];
            U s = (x + y) + (z + t);
            a[i] = s - 2 * t;
            a[i + h] = s - 2 * z;
            a[i + 2 * h] = s - 2 * y;
            a[i + 3 * h] = s - 2 * x;
        }
}
static inline void axis(U *a, int r, int f, int j) {
    int h = 1 << (2 * f * j);
    pair(a, r, h);
    if (f == 2)
        pair(a, r, 4 * h);
}
static inline void all(U *a, int r) {
    for (int h = 1; h < r; h *= 4)
        pair(a, r, h);
}

static inline int exchange(int i, int f, int j) {
    int a = 2 * f * j, b = 6 * f;
    int t = ((i >> a) ^ (i >> b)) & ((1 << (2 * f)) - 1);
    return i ^ (t << a) ^ (t << b);
}
static inline int flip(int i) { return ((i & 0x5555) << 1) | ((i >> 1) & 0x5555); }
static inline U signed_value(U x, int i) {
    return __builtin_parity(i & (i >> 1) & 0x5555) ? -x : x;
}
static inline U coefficient(int beta, int j) {
    return (__builtin_parity((unsigned)beta) ^ ((beta >> j) & 1)) ? 1 : (U)-1;
}

/* Input four rows of the same shift beta. Output 2*l^2 P_beta, l=2^f.
 * The comparison bypasses routing, keeping prediction and repair. */
static void pencil_plain(const U *x, U *out, U *tmp, int r, int f, int beta) {
    for (int v = 0; v < 4; v++) {
        U *y = out + v * r;
        memset(y, 0, sizeof(U) * r);
        for (int j = 0; j < 3; j++) {
            U a = 2 * coefficient(beta, j);
            memcpy(tmp, x + v * r, sizeof(U) * r);
            axis(tmp, r, f, j);
            for (int i = 0; i < r; i++)
                y[i] += a * tmp[i];
        }
        axis(y, r, f, 3);
    }
}

/* Gamma is parity agreement. The four parity-crossing pairs are the
 * four equal-bit rectangles. Free transfers first share their endpoint
 * transforms, then sum over the three queries between the endpoints. */
static void pencil_rect(const U *x, U *out, U *tmp, int r, int f, int beta) {
    const int label[2][2] = {{0, 3}, {1, 2}};
    memset(out, 0, 4 * r * sizeof(*out));
    for (int j = 0; j < 3; ++j) {
        U a = coefficient(beta, j);
        for (int s = 0; s < 2; ++s)
            for (int t = 0; t < 2; ++t) {
                int e = r * label[0][s], o = r * label[1][t];
                for (int i = 0; i < r; ++i)
                    tmp[i] = x[e + i] + x[o + exchange(i, f, j)];
                axis(tmp, r, f, j);
                axis(tmp, r, f, 3);
                for (int i = 0; i < r; ++i)
                    out[e + i] += a * tmp[i];
                for (int i = 0; i < r; ++i)
                    out[o + i] += a * tmp[exchange(i, f, j)];
            }
    }
    U *middle = tmp + r;
    for (int g = 0; g < 2; ++g) {
        int u = r * label[g][0], v = r * label[g][1];
        for (int i = 0; i < r; i++)
            tmp[i] = x[u + i] + x[v + i];
        axis(tmp, r, f, 3);
        memset(middle, 0, sizeof(U) * r);
        for (int j = 0; j < 3; j++) {
            U a = coefficient(beta, j);
            for (int i = 0; i < r; i++)
                middle[i] += a * tmp[exchange(i, f, j)];
        }
        axis(middle, r, f, 3);
        for (int j = 0; j < 2; ++j) {
            U *y = out + r * label[1 - g][j];
            for (int i = 0; i < r; i++)
                y[i] -= middle[i];
        }
    }
}

static void pencil(const U *x, U *out, U *tmp, int r, int f, int beta, int code) {
    if (code == ROUTED)
        pencil_rect(x, out, tmp, r, f, beta);
    else
        pencil_plain(x, out, tmp, r, f, beta);
}

/* In the common frequency basis exactly one of the four P_beta differs
 * from F at any frequency, and it equals -3 F there. Then
 * Z=(sum X - F sum PX)/4 picks that row of X. The answer at every row
 * is PX + FZ - PZ. All sums run over beta independently at each label.
 * Do the entire calculation modulo 2^64 and remove the known common
 * scale only at the end. On a signed 31-bit part the exact final
 * integer fits in 60 bits even for the larger of the two schedules. */
static void repair(U *x, int r, int f, int code) {
    U *y = x + 16 * r, *z = y + 16 * r, *fz = z + 4 * r, *a = fz + 4 * r, *b = a + r;
    const U d = 2u << (2 * f), c = 1u << (4 * f);
    for (int beta = 0; beta < 4; beta++)
        pencil(x + 4 * r * beta, y + 4 * r * beta, a, r, f, beta, code);
    for (int v = 0; v < 4; v++) {
        for (int i = 0; i < r; i++) {
            int h = v * r + i;
            a[i] = x[h] + x[h + 4 * r] + x[h + 8 * r] + x[h + 12 * r];
            b[i] = y[h] + y[h + 4 * r] + y[h + 8 * r] + y[h + 12 * r];
            z[h] = d * c * a[i];
            fz[h] = -(c / d) * b[i];
        }
        all(a, r);
        all(b, r);
        for (int i = 0; i < r; i++) {
            z[v * r + i] -= b[i];
            fz[v * r + i] += a[i];
        }
    }
    for (int beta = 0; beta < 4; beta++) {
        U *o = x + 4 * r * beta;
        pencil(z, o, a, r, f, beta, code);
        for (int i = 0; i < 4 * r; i++)
            o[i] = 4 * d * c * y[4 * r * beta + i] + d * d * fz[i] - o[i];
    }
}

static inline U part(I v, int high) {
    return high ? (U)(v >> DIGIT) : ((U)v & ((1u << DIGIT) - 1));
}

/* A batch may cross between components and limbs. Check even padded
 * rows. Use unsigned arithmetic for all large temporary expressions. */
static int run_chunk(const I *src, I *dst, U *work, int count, int b, int code, int off, int n) {
    int r = 1 << b;
    if (code == DIRECT) {
        for (int start = 0; start < count; start += r) {
            for (int i = 0; i < r; i++)
                work[i] = part(src[(off + start) % (2 * n) + i], off + start >= 2 * n);
            plain(work, r);
            for (int i = 0; i < r; i++)
                dst[start + i] = (I)work[i];
        }
        return 0;
    }
    for (int start = 0; start < count; start += r) {
        int index = (off + start) % (2 * n), high = (off + start >= 2 * n);
        for (int i = 0; i < r; i++)
            work[start + i] = signed_value(part(src[index + i], high), i);
    }
    memset(work + count, 0, (16 * r - count) * sizeof(*work));
    repair(work, r, b / 8, code);
    const int shift = 4 + b / 2;
    U residues = 0;
    for (int start = 0; start < count; start += r)
        for (int i = 0; i < r; i++) {
            U t = signed_value(work[start + flip(i)], i);
            residues |= t;
            dst[start + i] = (I)t >> shift;
        }
    for (int i = count; i < 16 * r; ++i)
        if (work[i])
            return 1;
    return (residues & (((U)1 << shift) - 1)) != 0;
}

static inline U draw(const U *tape, U seed, U index) {
    if (tape)
        return tape[index];
    U x = seed + UINT64_C(0x9e3779b97f4a7c15) * (index + 1);
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

/* Pack the four digit planes into complete batches first. The scratch
 * cap also limits simultaneous allocations when many CPUs are requested. */
API int certified_roots_repair_walsh(const I *v, I *out, int n, int b, int code, const U *tape, U seed,
                           int jobs) {
    if (!v || !out || !supported(n, b, code, jobs))
        return -1;
    for (int i = 0; i < 2 * n; i++)
        if (escape(v[i]))
            return -3;
    int stride = (code == DIRECT ? 1 : 16) << b, groups = (4 * n + stride - 1) / stride;
    size_t scratch = (size_t)(code == DIRECT ? 1 : 42) << b;
    if (jobs > groups)
        jobs = groups;
    if (jobs > 8)
        jobs = 8;
    I *digits = malloc((size_t)4 * n * sizeof(*digits));
    U *work = malloc(scratch * jobs * sizeof(*work));
    if (!work || !digits) {
        free(work);
        free(digits);
        return -102;
    }
    int err = 0;
#ifdef _OPENMP
#pragma omp parallel for reduction(| : err) num_threads(jobs) schedule(static) if (jobs > 1)
#endif
    for (int task = 0; task < groups; task++) {
        int off = task * stride, count = 4 * n - off < stride ? 4 * n - off : stride;
        U *buf = work;
#ifdef _OPENMP
        buf += scratch * omp_get_thread_num();
#endif
        err |= run_chunk(v, digits + off, buf, count, b, code, off, n);
    }
    free(work);
    if (err) {
        free(digits);
        return -5;
    }
    const int power = b / 2;
#ifdef _OPENMP
#pragma omp parallel for reduction(| : err) num_threads(jobs)                                      \
    schedule(static) if (jobs > 1 && n >= 65536)
#endif
    for (int i = 0; i < 2 * n; i++) {
        Wide z = (Wide)digits[2 * n + i] * ((I)1 << DIGIT) + digits[i];
        z = (z + (draw(tape, seed, i) & ((1u << power) - 1))) >> power;
        if (z < -MAX_IN || z >= MAX_IN)
            err = 1;
        else
            out[i] = (I)z;
    }
    free(digits);
    return err ? -3 : 0;
}

static inline unsigned reversed(unsigned x, int s) {
    x = ((x & 0x55555555u) << 1) | ((x >> 1) & 0x55555555u);
    x = ((x & 0x33333333u) << 2) | ((x >> 2) & 0x33333333u);
    x = ((x & 0x0f0f0f0fu) << 4) | ((x >> 4) & 0x0f0f0f0fu);
    x = __builtin_bswap32(x);
    return x >> (32 - s);
}
static inline I snap(Wide t, U a) { return (I)((t + (a & (ONE - 1))) >> FRAC); }

/* Pull the binary Hadamards of a cyclic FFT to the output. A conjugated
 * phase updates (x,y) to (x+s,y-s) with s=(w-1)(x-y)/2. The two outputs
 * share a carry and their sum is unchanged. The phase table initially
 * stores w/sqrt(2) in the standard binary lane order. */
API int certified_roots_repair_phases(I *ph, int n) {
    if (!ph || !supported(n, 8, 0, 1))
        return -1;
    for (int i = 0; i < 2 * (n - 1); ++i) {
        if (ph[i] < -ONE || ph[i] > ONE)
            return -1;
        ph[i] = snap((Wide)ph[i] * HALF_SQRT, ONE / 2) - (i < n - 1 ? ONE / 2 : 0);
    }
    return 0;
}

API int certified_roots_repair_fft(const I *v, I *out, int n, const I *ph, int b, int code, int inverse,
                         const U *tape, U seed, int jobs) {
    if (!v || !out || !ph || !supported(n, b, code, jobs))
        return -1;
    for (int i = 0; i < 2 * n; i++)
        if (escape(v[i]))
            return -3;
    /* These ranges make the two real weights a convex pair up to eight
     * last places. Each final component is bounded by 2*MAX_IN+32. */
    for (int i = 0; i < n - 1; i++)
        if (ph[i] < -ONE - 8 || ph[i] > 8 || ph[n - 1 + i] < -ONE / 2 - 8 ||
            ph[n - 1 + i] > ONE / 2 + 8)
            return -1;
    I *u = malloc(2 * (size_t)n * sizeof(I));
    if (!u)
        return -102;
    memcpy(u, v, 2 * (size_t)n * sizeof(I));
    const int s = __builtin_ctz(n);
    int err = 0;
    U pos = 0;
    for (int h = n / 2; h >= 2; h /= 2, pos += n) {
#ifdef _OPENMP
#pragma omp parallel for reduction(| : err) num_threads(jobs)                                      \
    schedule(static) if (jobs > 1 && n >= 16384)
#endif
        for (int k = 0; k < n / 2; k++) {
            int j = k & (h - 1), i = 2 * k - j;
            I c = ph[h - 1 + j], d = ph[n + h - 2 + j];
            if (inverse)
                d = -d;
            I x = u[i] - u[i + h], y = u[n + i] - u[n + i + h];
            I dx = snap((Wide)c * x - (Wide)d * y, draw(tape, seed, pos + 2 * k));
            I dy = snap((Wide)c * y + (Wide)d * x, draw(tape, seed, pos + 2 * k + 1));
            u[i] += dx;
            u[n + i] += dy;
            u[i + h] -= dx;
            u[n + i + h] -= dy;
            err |= escape(u[i]) | escape(u[n + i]) | escape(u[i + h]) | escape(u[n + i + h]);
        }
        if (err) {
            free(u);
            return -3;
        }
    }
    /* The high address bits are independent Walsh axes. Complete these
     * first. All remaining positions form streams for the b-bit kernel. */
    for (int h = 1 << b; h < n; h *= 2, pos += 2 * n) {
#ifdef _OPENMP
#pragma omp parallel for reduction(| : err) num_threads(jobs)                                      \
    schedule(static) if (jobs > 1 && n >= 16384)
#endif
        for (int k = 0; k < n; ++k) {
            int i = 2 * k - (k & (h - 1));
            I a = u[i], d = u[i + h];
            u[i] = snap((Wide)HALF_SQRT * (a + d), draw(tape, seed, pos + i));
            u[i + h] = snap((Wide)HALF_SQRT * (a - d), draw(tape, seed, pos + i + h));
            err |= escape(u[i]) | escape(u[i + h]);
        }
        if (err) {
            free(u);
            return -3;
        }
    }
    int rc = certified_roots_repair_walsh(u, u, n, b, code, tape ? tape + pos : NULL,
                                seed + UINT64_C(0x9e3779b97f4a7c15) * pos, jobs);
    if (!rc) {
#ifdef _OPENMP
#pragma omp parallel for num_threads(jobs) schedule(static) if (jobs > 1 && n >= 16384)
#endif
        for (int k = 0; k < n; k++) {
            unsigned j = reversed(k, s);
            out[k] = u[j];
            out[k + n] = u[j + n];
        }
    }
    free(u);
    return rc;
}
