/* Short model search for mode="sweep". The cache and the rejection
 * thresholds affect the cost and hit rate only. Every list is checked
 * independently against the original coefficients. */
enum { KSUM = 12, SWEEP_CENTER = 40, SWEEP_SIDE = 64, SWEEP_GROW = 8 };

/* Seed with a ratio of successive inverse power sums. On any successful
 * removal, subtract the powers of the discovered inverse. Near the origin
 * the subtraction would cancel too many bits, so recompute from f. */
typedef struct {
    Z sums[KSUM + 1];
    int valid;
} InverseCache;

static int sweep_seed(InverseCache *c, const Z *f, int d, Z *z, double *peak, int *order) {
    *z = (Z){0, 0};
    *peak = 0;
    *order = KSUM;
    if (!c->valid) {
        if (!(sq(f[0]) > 1.e-180))
            return 1;
        Z inv = divide((Z){1, 0}, f[0]);
        for (int j = 1; j <= KSUM; j++) {
            Z u = j <= d ? scale(f[j], -j) : (Z){0, 0};
            for (int i = 1; i < j && i <= d; i++)
                u = sub(u, mul(f[i], c->sums[j - i]));
            c->sums[j] = mul(u, inv);
            if (!(sq(c->sums[j]) < 1.e110))
                return 1;
        }
        c->valid = 1;
    }
    for (int j = KSUM / 2 + 1; j <= KSUM; j++) {
        double v = sq(c->sums[j]);
        if (v > *peak) {
            *peak = v;
            *order = j;
        }
    }
    if (*peak < .82 * .82)
        return 0;
    Z t = divide(c->sums[*order - 1], c->sums[*order]);
    if (sq(t) < 1.5)
        *z = t;
    return 1;
}

static inline void sweep_remove(InverseCache *c, Z z) {
    if (!c->valid || sq(z) < .28 * .28) {
        c->valid = 0;
        return;
    }
    Z v = divide((Z){1, 0}, z), u = v;
    for (int j = 1; j <= KSUM; j++) {
        c->sums[j] = sub(c->sums[j], u);
        u = mul(u, v);
    }
}

/* Try Halley only with a margin against cancellation in its denominator.
   The scaled evaluator uses the same ratio test as the plain one. */
static int sweep_search(const Z *f, int d, Z *z, double peak, int order, int starts,
                        uint64_t *stats) {
    double radius = .93;
    for (int s = 0; s < starts; s++) {
        if (s > 0) {
            /* Delay this power until an alternative start is actually needed. */
            if (s == 1 && peak > 0)
                radius = pow(peak, -.5 / order);
            if (s >= 3 && radius > 1.05)
                break;
            double theta = 2.3999632297286533 * s;
            *z = (Z){radius * cos(theta), radius * sin(theta)};
        }
        for (int k = 0; k < 11; k++) {
            Z dz = step(f, d, *z, 2);
            *z = sub(*z, dz);
            stats[2]++;
            if (!(sq(*z) < 2.))
                break;
            if (sq(dz) < 1.e-8)
                return 1;
        }
    }
    return 0;
}

/* Leave extra overlap here. Exact ownership is always tested again
   after the Newton steps on the unchanged local polynomial. */
static inline int sweep_near(Z z, double r, double half, double a, double R) {
    if (!(sq(z) < 1.04))
        return 0;
    if (!a)
        return fabs(z.x) * R <= r + .02 * R && fabs(z.y) * R <= half + .02 * R;
    Z u = scale(z, R);
    Z y = scale(divide(add((Z){1, 0}, u), sub((Z){1, 0}, u)), a);
    return fabs(y.y) <= 1.08 * half && y.x >= .92 * r && y.x <= 1.08 * SWEEP_GROW * r;
}

static int sweep_scan(const Z *g, int d, int v, Z *out, uint64_t *stats, double r, double half,
                      double a, double R) {
    InverseCache cache;
    cache.valid = 0;
    Z f[LIMIT];
    memcpy(f, g, (v + 1) * sizeof(Z));
    int c = 0;
    for (int l = v; l >= 1; l--) {
        stats[0]++;
        Z z;
        double peak;
        int order;
        if (!sweep_seed(&cache, f, l, &z, &peak, &order))
            break;
        stats[1]++;
        if (!sweep_search(f, l, &z, peak, order, 15, stats)) {
            stats[4]++;
            break;
        }
        sweep_remove(&cache, z);
        Z tail = f[l];
        for (int j = l - 1; j >= 0; j--) {
            Z u = add(f[j], mul(z, tail));
            f[j] = tail;
            tail = u;
        }
        if (!sweep_near(z, r, half, a, R))
            continue;
        for (int t = 0; t < 6; t++) {
            Z dz = step(g, d, z, 0);
            z = sub(z, dz);
            stats[3]++;
            if (sq(dz) < 1.e-18)
                break;
        }
        if (sq(z) < 1.00001)
            out[c++] = z;
    }
    return c;
}
