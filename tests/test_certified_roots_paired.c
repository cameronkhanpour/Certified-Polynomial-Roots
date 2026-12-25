/* Exercise both wrap directions and check allocation boundaries, including
 * on platforms without a heap sanitizer. Compile this file on its own.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { GUARD = 128 };

static void *guarded_alloc(size_t bytes) {
    if (bytes > SIZE_MAX - 2 * GUARD)
        return NULL;
    unsigned char *raw = malloc(bytes + 2 * GUARD);
    if (!raw)
        return NULL;
    memset(raw, 0xa5, GUARD);
    memcpy(raw, &bytes, sizeof(bytes));
    memset(raw + GUARD + bytes, 0x5a, GUARD);
    return raw + GUARD;
}

static void guarded_free(void *ptr) {
    if (ptr) {
        size_t bytes;
        unsigned char *raw = (unsigned char *)ptr - GUARD;
        memcpy(&bytes, raw, sizeof(bytes));
        for (int j = 0; j < GUARD; ++j) {
            if ((j >= (int)sizeof(bytes) && raw[j] != 0xa5) || raw[GUARD + bytes + j] != 0x5a) {
                fprintf(stderr, "sample guard failed at offset %d\n", j);
                abort();
            }
        }
        free(raw);
    }
}

#define CERTIFIED_ROOTS_PAIRED
#define CERTIFIED_ROOTS_COMPACT
#define CERTIFIED_ROOTS_SHORT_SWEEP
#define malloc guarded_alloc
#define free guarded_free
#include "../benchmarks/certified_roots/split/focus.c"
#undef malloc
#undef free

/* (z^(n-1)-1)(z-r), with one root in a specified first side. */
static int test_ring(int n, double depth, int real, int workers) {
    int m = 1;
    while (m < 2 * n)
        m *= 2;
    Z *p = guarded_alloc((size_t)(n + 1) * sizeof(Z));
    Z *z = guarded_alloc((size_t)n * sizeof(Z));
    C *out = guarded_alloc((size_t)n * sizeof(C));
    double *errors = guarded_alloc((size_t)n * sizeof(double));
    if (!p || !z || !out || !errors)
        abort();
    memset(p, 0, (size_t)(n + 1) * sizeof(Z));
    double radius = exp(depth / m);
    double theta = real ? 0. : -0.25 / m;
    Z a = {radius * cos(theta), radius * sin(theta)};
    p[0] = (Z){a.x / 2, a.y / 2};
    p[1].x = -.5;
    p[n - 1] = (Z){-a.x / 2, -a.y / 2};
    p[n].x = .5;
    z[n - 1] = a;
    for (int i = 0; i < n - 1; ++i) {
        double angle = (2 * focus_pi.h / (n - 1)) * i;
        z[i] = (Z){cos(angle), sin(angle)};
    }
    uint64_t stats[10];
    int rc = certified_roots_focus(p, z, n, real, workers, out, errors, stats);
    int success = (rc == 0 || rc == 1) && stats[1] == (uint64_t)n - 1 &&
                  stats[7] == (uint64_t)m * (real ? 1 : 2) &&
                  mass((Z){out[n - 1].x.h - a.x, out[n - 1].y.h - a.y}) < 1e-15;
    if (!success)
        fprintf(stderr, "n=%d depth=%g real=%d team=%d rc=%d\n", n, depth, real, workers, rc);
    guarded_free(errors);
    guarded_free(out);
    guarded_free(z);
    guarded_free(p);
    return success;
}

int main(void) {
    const int lengths[] = {4096, 4097, 6553, 6554, 8191, 8192, 8193};
    const double depths[] = {-223.99, -48.01, 48.01, 223.99};
    int checks = 0;
    for (size_t i = 0; i < sizeof(lengths) / sizeof(*lengths); ++i)
        for (size_t j = 0; j < sizeof(depths) / sizeof(*depths); ++j)
            for (int real = 0; real < 2; ++real) {
                int workers = 1;
#ifdef _OPENMP
                if ((i + j + real) % 2)
                    workers = 4;
#endif
                if (!test_ring(lengths[i], depths[j], real, workers))
                    return EXIT_FAILURE;
                ++checks;
            }
    printf("Checked %d paired-grid boundaries (vector width %d).\n", checks, LANES);
    return EXIT_SUCCESS;
}
