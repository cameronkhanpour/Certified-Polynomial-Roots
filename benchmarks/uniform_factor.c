/* Optional all-scales coefficient certificate.
 * Integer hull of lower approximations in units of 1/32 bit. The scan
 * tests every interval containing a hull vertex, with no radius grid. */
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>

#if FLT_RADIX != 2 || DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024
#error "polyroots_uniform_factor needs IEEE binary64 doubles"
#endif

/* ceil(2^(46+j/16)). Verified by integer powers in test_uniform.py. */
static const uint64_t cuts[48] = {
    70368744177664, 73484234647077, 76737659663686, 80135126111625,
    83683011249885, 87387974682833, 91256970860713, 95297262133585,
    99516432383216, 103922401258503, 108523439041156, 113328182169539,
    118345649449807, 123585258984779, 129056845852307, 134770680566340,
    140737488355328, 146968469294153, 153475319327372, 160270252223250,
    167366022499769, 174775949365666, 182513941721426, 190594524267170,
    199032864766431, 207844802517005, 217046878082311, 226656364339077,
    236691298899614, 247170517969557, 258113691704613, 269541361132679,
    281474976710656, 293936938588305, 306950638654744, 320540504446500,
    334732044999538, 349551898731331, 365027883442851, 381189048534339,
    398065729532861, 415689605034009, 434093756164622, 453312728678154,
    473382597799227, 494341035939114, 516227383409225, 539082722265358,
};

/* floor(2^(14-j/32)) */
static const uint16_t discount[32] = {
    16384, 16032, 15689, 15353, 15024, 14702, 14387, 14078,
    13777, 13482, 13193, 12910, 12633, 12363, 12098, 11838,
    11585, 11336, 11094, 10856, 10623, 10396, 10173, 9955,
    9741, 9533, 9328, 9129, 8933, 8742, 8554, 8371,
};

enum { COST = 17485, VERTEX = 32768, ZERO_HEIGHT = -100000 };

static int lower(double x, double y) {
    int h;
    frexp(fmax(x,y), &h);
    --h;
    uint64_t a = (uint64_t)ldexp(x,23-h), b = (uint64_t)ldexp(y,23-h);
    uint64_t s = a*a + b*b;
    int left = 0, right = 48;
    while (right > left+1) {
        int mid = (left + right)/2;
        if (s >= cuts[mid]) left = mid;
        else right = mid;
    }
    return 32*h + left;
}

/* Prefix maximum at the most recent vertex covers all permissible
 * starts of intervals ending at i. n <= 2^22, k <= n, weights <= 2^14,
 * so even the sum over all entries is smaller in magnitude than 2^59. */
static int works(const uint16_t *w, int n, int k) {
    int64_t sum = 0, peak = 0, active = 0;
    for (int i = 0; i <= n; ++i) {
        if (w[i] & VERTEX) active = peak;
        sum += (int64_t)k * (w[i] & (VERTEX-1)) - COST;
        if (sum < active) return 0;
        if (sum > peak) peak = sum;
    }
    return 1;
}

/* Interleaved real,imaginary data, ascending powers, nonzero endpoints.
 * Return zero on bad input or an unavailable workspace. */
int polyroots_uniform_factor(int n, const double *a) {
    volatile double tiny = 0x1p-1074;
    if (!a || n < 1 || n > (1<<22) || tiny == 0. || tiny*0x1p1023 != 0x1p-51)
        return 0;
    int *h = malloc((n+1)*sizeof(*h));
    int *v = malloc((n+1)*sizeof(*v));
    uint16_t *w = malloc((n+1)*sizeof(*w));
    int count = 0, best = 0;
    if (!h || !v || !w) goto cleanup;
    for (int i = 0; i <= n; ++i) {
        double x = fabs(a[2*i]), y = fabs(a[2*i+1]);
        if (!isfinite(x) || !isfinite(y)) goto cleanup;
        if (x == 0. && y == 0.) {
            if (i == 0 || i == n) goto cleanup;
            h[i] = ZERO_HEIGHT;
            continue;
        }
        h[i] = lower(x,y);
        while (count >= 2) {
            int l = v[count-2], m = v[count-1];
            if ((int64_t)(h[m]-h[l])*(i-m) > (int64_t)(h[i]-h[m])*(m-l)) break;
            --count;
        }
        v[count++] = i;
    }
    int edge = 1;
    for (int i = 0; i <= n; ++i) {
        if (i > v[edge]) ++edge;
        int l = v[edge-1], r = v[edge];
        int64_t num = (int64_t)h[l]*(r-i) + (int64_t)h[r]*(i-l);
        if (num < 0) num -= r-l-1;
        int debt = (int)(num/(r-l)) - h[i];
        if (debt < 0) goto cleanup;
        w[i] = debt >= 480 ? 0 : discount[debt & 31] >> (debt >> 5);
        if (i == l || i == r) w[i] |= VERTEX;
    }
    /* n is valid even when the density test fails. */
    int low = 1;
    best = n;
    while (low < best) {
        int mid = (low+best)/2;
        if (works(w,n,mid)) best = mid;
        else low = mid+1;
    }
cleanup:
    free(h);
    free(v);
    free(w);
    return best;
}
