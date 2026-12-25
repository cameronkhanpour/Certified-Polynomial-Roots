/* Independent slow tail oracle for the read-only tilted grid verifier.
 * Compile this translation unit by itself (it includes arc_radial.c).
 */
#include <stdio.h>
#include "arc_radial.c"

static uint64_t state = UINT64_C(0xf261cdffe9b7ab49);

static unsigned pick(unsigned m) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return (unsigned)(state >> 32) % m;
}

int main(void) {
    enum { RANGE = 4096, BATCH = 17 };
    int h[RANGE + 1];
    Job seq[BATCH];
    int accepted = 0, rejected = 0;
    for (int rep = 0; rep < 20000; ++rep) {
        int n = 4 + pick(RANGE - 3);
        for (int j = 0; j <= n; ++j) {
            h[j] = (int)pick(2098) - 1074;
            if (j && j < n && pick(5) == 0)
                h[j] = ZERO_HEIGHT;
            if (rep % 7 == 0)
                h[j] = 0;
        }
        h[0] = -1074;
        h[n] = 1023;
        int jobs = 1 + pick(BATCH), bad = 0;
        int reject_at = rep % 2 ? (int)pick(jobs) : -1;
        for (int i = 0; i < jobs; ++i) {
            int m = 128 << pick(15), a = pick(n + 1), b = a + pick(n + 1 - a);
            int origin = (a + b + 1) / 2;
            int k = a + pick(b + 1 - a);
            int64_t t = (int64_t)(int)pick(4401) * ONE - (int64_t)2200 * ONE;
            if (i % 2)
                t = (int64_t)pick(2 * ONE) - ONE;
            int64_t D = 40 * (int64_t)ONE / m, high = INT64_MIN;
            for (int j = 0; j <= n; ++j)
                if ((j < a || j > b) && h[j] != ZERO_HEIGHT) {
                    int64_t x = (int64_t)h[j] * ONE + (j - k) * t + abs(j - origin) * D;
                    if (x > high)
                        high = x;
                }
            int q = 0;
            if (high != INT64_MIN) {
                q = (int)(-floor_unit(-high)) + 122 - (i == reject_at);
                if (high > (int64_t)(q - 122) * ONE)
                    bad = 1;
            }
            seq[i] = (Job){m, a, b, k, q, 0, 0, t};
        }
        int rc = outer_tails(seq, jobs, h, n);
        if (rc != (bad ? -24 : 0)) {
            fprintf(stderr, "trial %d returned %d (expected rejection=%d)\n", rep, rc, bad);
            return 1;
        }
        if (bad)
            rejected++;
        else
            accepted++;
    }
    printf("%d accepted, %d rejected\n", accepted, rejected);
    return 0;
}
