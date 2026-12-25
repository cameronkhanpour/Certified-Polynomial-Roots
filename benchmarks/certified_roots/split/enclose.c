/* Independent second pass on baseline proposals.
 * The guesses choose the disks to try. There is no hypothesis on their quality.
 * Compile with contraction OFF. Only explicit fused operations may contract. */
#include "enclose_kernels.h"

static void decay(D *table, int length, double a, const Tables *tab) {
    table[0] = line(1.);
    for (int b = 1; b < length; b *= 2) {
        D t = exponential((C){line(-a * b), line(0.)}, 11, tab).x;
        for (int i = 0; i < b && b + i < length; ++i)
            table[b + i] = times(table[i], t);
    }
}

static inline void fold(B *grid, const Z *coeff, const D *exps, const Tables *tab, int n, int m,
                        int N, int i, int real, int reverse, double a) {
    P ar[SIDE], ai[SIDE];
    int h = a ? SIDE : MID;
    for (int j = 0; j < h; ++j)
        ar[j] = ai[j] = pzero();
    /* Independent recurrences at residues i + q*m hide the dependency
       chain of the two-limb Cayley update. Add them in coefficient order.
       Missing lanes are padded by exactly zero. */
    enum { WIDTH = 4 };
    for (int k = i; k < N; k += WIDTH * m) {
        V u[WIDTH], v[WIDTH], arg[WIDTH];
        P c[WIDTH], prev[WIDTH];
        for (int q = 0; q < WIDTH; ++q) {
            double r[LANES], s[LANES], x[LANES];
            D init[LANES];
            for (int t = 0; t < LANES; ++t) {
                int j = k + q * m + t;
                Z z = j < N ? coeff[reverse ? n - j : j] : (Z){0, 0};
                r[t] = z.x;
                s[t] = real && a ? (j < N ? coeff[n - j].x : 0.) : z.y;
                init[t] = a && j < N ? exps[j] : line(a ? 0. : 1.);
                x[t] = j < N ? (a ? 2. * a * j : (4. / m) * (j - .5 * n)) : 0.;
            }
            u[q] = loadv(r);
            v[q] = loadv(s);
            arg[q] = loadv(x);
            c[q] = gather(init);
            prev[q] = pzero();
        }
        if (a) {
            for (int l = 0; l < h; ++l) {
                P d[WIDTH];
                for (int q = 0; q < WIDTH; ++q) {
                    ar[l] = padd(ar[l], pby(c[q], u[q]));
                    ai[l] = padd(ai[l], pby(c[q], v[q]));
                    d[q] = psub(pby(c[q], SPLAT(2. * l) - arg[q]),
                                pby(prev[q], SPLAT((double)(l - 1))));
                    prev[q] = c[q];
                }
                for (int q = 0; q < WIDTH; ++q)
                    c[q] = norm(pmul(d[q], pack(tab->inv[l + 1])));
            }
        } else {
            for (int l = 0; l < h; ++l) {
                for (int q = 0; q < WIDTH; ++q) {
                    ar[l] = padd(ar[l], pby(c[q], u[q]));
                    if (!real)
                        ai[l] = padd(ai[l], pby(c[q], v[q]));
                    c[q] = norm(pmul(pby(c[q], arg[q]), pack(tab->inv[l + 1])));
                }
            }
        }
    }
    if (real && !a) {
        for (int l = 0; l < h / 2; l += LANES) {
            P r[LANES], s[LANES];
            for (int t = 0; t < LANES; ++t) {
                r[t] = ar[2 * (l + t)];
                s[t] = ar[2 * (l + t) + 1];
            }
            put(grid + (size_t)(l / LANES) * m, i, r, s);
        }
    } else {
        for (int l = 0; l < h; l += LANES)
            put(grid + (size_t)(l / LANES) * m, i, ar + l, ai + l);
    }
}
/* Read the true model for one direction (including the real unpack). */
static inline void read_model(C *f, const B *grid, int m, int j, int h, int real, int reverse) {
    int i = bitrev(j, m), twin = bitrev((-j) & (m - 1), m);
    int paired = real && h == MID;
    for (int l = 0; l < (paired ? h / 2 : h); l += LANES, grid += m) {
        B a = grid[i];
        if (real) {
            B b = grid[twin];
            B sum = bplus(a, b), diff = bminus(a, b);
            P re = pby(sum.x, SPLAT(.5)), im = pby(diff.y, SPLAT(.5));
            P re2 = pby(sum.y, SPLAT(.5)), im2 = pby(pneg(diff.x), SPLAT(.5));
            if (paired) {
                D x[LANES], y[LANES], s[LANES], t[LANES];
                part(x, norm(re));
                part(y, norm(im));
                part(s, norm(re2));
                part(t, norm(im2));
                for (int b = 0; b < LANES; ++b) {
                    f[(l + b) * 2] = (C){x[b], y[b]};
                    f[(l + b) * 2 + 1] = (C){s[b], t[b]};
                }
                continue;
            }
            a = reverse ? (B){re2, im2} : (B){re, im};
        }
        D x[LANES], y[LANES];
        part(x, norm(a.x));
        part(y, norm(a.y));
        for (int b = 0; b < LANES; ++b)
            f[l + b] = (C){x[b], y[b]};
    }
}

typedef struct {
    int m;
    double a;
    int offset, count, nrev;
} Ring;
static int parameter(Z z, Guess *q, const Ring *rings, int count) {
    double d = z.x * z.x + z.y * z.y;
    if (!(d >= 0x1p-40 && d <= 0x1p40))
        return -1;
    double rho = .5 * log(d);
    int r = 0;
    while (r + 1 < count && fabs(rho) >= rings[r + 1].a / 3.5)
        ++r;
    int m = rings[r].m;
    int rev = r && rho > 0;
    const double turn = 0x1.921fb54442d18p+2;
    double theta = atan2(rev ? -z.y : z.y, z.x);
    double t = nearbyint(theta * (m / turn));
    if (!(t >= -m && t <= m))
        return -1;
    int j = (int)t;
    double y = theta - t * (turn / m);
    if (r) {
        double a = rings[r].a;
        q->x = zdiv((Z){fabs(rho) - a, -y}, (Z){fabs(rho) + a, -y});
    } else {
        q->x = (Z){m * .25 * rho, m * .25 * y};
    }
    q->j = j & (m - 1);
    q->reverse = rev;
    return r;
}
static inline int domain(Z x, double a) {
    double norm2 = x.x * x.x + x.y * x.y;
    if (!a)
        return norm2 <= 2.89 && fabs(x.x) <= 1.501;
    double v = 1. - x.x;
    return norm2 <= .435 && (1. - norm2) >= .28 * (v * v + x.y * x.y);
}
/* Only the final linear model is trusted. An initial binary64 step
   improves the trial center even if the proposal was already accurate. */
static inline int corrected(Z x, Z v, Z b, double a, int m, C w, int rev, const Tables *tab,
                            double A, C *out, double *err) {
    if (!domain(x, a))
        return -1;
    C t = with(x);
    double B = mass(b);
    if (!(B > 0x1p-90 && B < 0x1p90 && mass(v) < 0x1p70))
        return -2;
    Z step = zdiv(v, b);
    double D = mass(step);
    if (!(D < 0x1p-17))
        return -2;
    double edge = x.x * x.x + x.y * x.y;
    double F = (a ? 0x1p-73 : edge <= 1.21 ? 0x1p-66 : edge <= 1.83 ? 0x1p-63 : 0x1p-59) * A;
    double K = (a ? 64. : fabs(x.x) <= .76 ? 32768. : fabs(x.x) <= 1.13 ? 524288. : 8388608.) * A;
    double R = (4. / B) * (F * (1. + 16384. * D) + 0x1p-46 * mass(v) + 4. * K * D * D);
    if (!(R > 0. && R < 0x1p-17 && 16. * K * R < B && 65536. * F < B))
        return -3;
    C loc = add(t, with((Z){-step.x, -step.y}));
    C z;
    double lim;
    if (a) {
        C y = add(one(), loc), u = add(one(), (C){neg(loc.x), neg(loc.y)});
        C p = scale(mul(y, inverse_c(u)), line(rev ? a : -a));
        if (!(mass(mainpart(p)) <= 24.))
            return -4;
        if (rev)
            w.y = neg(w.y);
        z = mul(w, exponential(p, 8, tab));
        lim = 2.1 * a / ((1. - x.x) * (1. - x.x) + x.y * x.y);
    } else {
        C p = scale(loc, line(4. / m));
        C g = one();
        int terms = m >= 65536 ? 6 : m >= 4096 ? 8 : 10;
        for (int j = terms; j > 0; --j)
            g = add(one(), scale(mul(p, g), tab->inv[j]));
        z = mul(w, g);
        lim = 4.1 / m;
    }
    *out = z;
    *err = lim * R + 0x1p-82;
    if (!(*err < 0x1p-44 && mass(mainpart(z)) < 0x1p22 && mass(mainpart(z)) > 0x1p-22))
        return -5;
    return 0;
}

static inline int check_group(const Guess *list, int count, const B *grid, const C *w, int full,
                              int m, int h, int real, double a, const Tables *tab, double A, C *out,
                              double *errors) {
    B buf[SIDE];
    double xs[LANES], ys[LANES];
    C model[SIDE];
    int prev = -1;
    for (int b = 0; b < LANES; ++b) {
        Guess q = list[b < count ? b : 0];
        if (!domain(q.x, a))
            return -1;
        xs[b] = q.x.x;
        ys[b] = q.x.y;
        if (prev != 2 * q.j + q.reverse) {
            read_model(model, grid, m, q.j, h, real, q.reverse);
            prev = 2 * q.j + q.reverse;
        }
        for (int l = 0; l < h; ++l) {
#if LANES == 8
            buf[l].x.h[b] = model[l].x.h;
            buf[l].x.l[b] = model[l].x.l;
            buf[l].y.h[b] = model[l].y.h;
            buf[l].y.l[b] = model[l].y.l;
#else
            buf[l] = (B){pack(model[l].x), pack(model[l].y)};
#endif
        }
    }
    W v = {loadv(xs), loadv(ys)}, p = top(buf[h - 1]), q = {SPLAT(0.), SPLAT(0.)};
    for (int j = h - 2; j >= 0; --j) {
        q = basic(q, v, p);
        p = basic(p, v, top(buf[j]));
    }
    V scale = SPLAT(1.) / (q.x * q.x + q.y * q.y);
    W x = {v.x - (p.x * q.x + p.y * q.y) * scale, v.y - (p.y * q.x - p.x * q.y) * scale};
    memcpy(xs, &x.x, sizeof(V));
    memcpy(ys, &x.y, sizeof(V));
    for (int i = 0; i < count; ++i)
        if (!domain((Z){xs[i], ys[i]}, a))
            return -1;
    B g = buf[h - 1], d = {pzero(), pzero()};
    for (int j = h - 2; j >= 0; --j) {
        d = hh(d, x, g);
        g = hh(g, x, buf[j]);
    }
    D rx[LANES], ry[LANES], sx[LANES], sy[LANES];
    part(rx, norm(g.x));
    part(ry, norm(g.y));
    part(sx, norm(d.x));
    part(sy, norm(d.y));
    for (int b = 0; b < count; ++b) {
        Guess u = list[b];
        int k = u.at;
        int rc = corrected((Z){xs[b], ys[b]}, (Z){rx[b].h, ry[b].h}, (Z){sx[b].h, sy[b].h}, a, m,
                           w[(full / m) * u.j], u.reverse, tab, A, &out[k], &errors[k]);
        if (rc < 0)
            return rc;
        if (u.pair) {
            out[k + 1] = (C){out[k].x, neg(out[k].y)};
            errors[k + 1] = errors[k];
        }
    }
    return 0;
}

/* Ascending coefficients are scaled to have all components at most one.
   A success here must still pass disjointness and product-energy tests. */
API int certified_roots_enclose(const Z *coeff, const Z *roots, int n, int real, int workers, C *out,
                      double *errors, uint64_t *stats) {
    if (!coeff || !roots || !out || !errors || !stats || n < 4096 || n > (1 << 20) || real < 0 ||
        real > 1 || workers < 1 || workers > 64 || !supported())
        return -100;
    memset(stats, 0, sizeof(uint64_t) * 10);
    Tables tab;
    for (int i = 1; i <= SIDE; ++i)
        tab.inv[i] = inverse(line((double)i));
    int full = 1;
    while (4 * full < n)
        full *= 2;
    Ring rings[CHARTS] = {{full, 0., 0, 0, 0}};
    int nr = 1, m = full / 4;
    for (double a = 21. / full; a <= 84.; a *= 16) {
        if (nr >= CHARTS)
            return -100;
        rings[nr++] = (Ring){m, a, 0, 0, 0};
        m = m >= 128 ? m / 16 : 8;
    }
    for (int i = 0; i <= n; ++i) {
        if (!(fabs(coeff[i].x) <= 1. && fabs(coeff[i].y) <= 1. && (!real || coeff[i].y == 0.)))
            return -101;
    }
    int status = 0;
    void *storage = NULL;
    B *grid = NULL;
    C *w = NULL;
    D *exps = NULL;
    Guess *ordered = malloc((size_t)n * sizeof(Guess));
    int *bin = malloc((size_t)n * sizeof(int));
    if (!ordered || !bin) {
        status = -102;
        goto done;
    }
    int t = 0;
    for (int i = 0; i < n;) {
        Z z = roots[i];
        Guess *q = ordered + t;
        int r = parameter(z, q, rings, nr);
        if (r < 0) {
            status = -103;
            goto done;
        }
        q->at = i;
        q->pair = real && i + 1 < n && z.x == roots[i + 1].x && z.y == -roots[i + 1].y;
        i += 1 + q->pair;
        bin[t++] = r;
        rings[r].count++;
        if (!real)
            rings[r].nrev += q->reverse;
    }
    stats[0] = t;
    stats[1] = rings[0].count;
    size_t capacity = 0;
    int start = 0;
    int revpos[CHARTS];
    for (int r = 0; r < nr; ++r) {
        if (rings[r].count > 0) {
            size_t bytes = (size_t)(r ? SIDE : real ? MID / 2 : MID) * rings[r].m * sizeof(C);
            if (capacity < bytes)
                capacity = bytes;
        }
        rings[r].offset = start;
        start += rings[r].count;
        revpos[r] = start - rings[r].nrev;
        rings[r].count = 0;
    }
    Guess *list = malloc((size_t)t * sizeof(Guess));
    if (!list) {
        status = -102;
        goto done;
    }
    for (int i = 0; i < t; ++i) {
        Ring *q = rings + bin[i];
        if (!real && ordered[i].reverse)
            list[revpos[bin[i]]++] = ordered[i];
        else
            list[q->offset + q->count++] = ordered[i];
    }
    for (int r = 0; r < nr; ++r)
        rings[r].count += rings[r].nrev;
    free(ordered);
    ordered = list;
    free(bin);
    bin = NULL;
    storage = malloc(capacity + 63);
    if (storage)
        grid = (B *)(((uintptr_t)storage + 63) & ~(uintptr_t)63);
    w = malloc(full * sizeof(C));
    exps = malloc((size_t)(n + 1) * sizeof(D));
    if (!grid || !w || !exps) {
        status = -102;
        goto done;
    }
    stats[2] = capacity;
    stats[3] = (size_t)full * sizeof(C) + (size_t)(n + 1) * sizeof(D) + (size_t)t * sizeof(Guess);
    stats[4] = 1;
    twiddles(w, full, &tab);
    for (int r = 0; r < nr; ++r) {
        Ring row = rings[r];
        if (!row.count)
            continue;
        int h = r ? SIDE : MID;
        int count = (r || !real ? h : h / 2) / LANES;
        m = row.m;
        double a = row.a;
        int N = a && n * a > 248 ? 1 + (int)(248. / a) : n + 1;
        if (!(N >= 1 && N <= n + 1 && (N > n || N * a >= 247.) && N <= 55 * m)) {
            status = -104;
            goto done;
        }
        if (a)
            decay(exps, N, a, &tab);
        double A = 1.;
        for (int i = 0; i < N; ++i) {
            A += mass(coeff[i]);
            if (a)
                A += mass(coeff[n - i]);
        }
        A *= 1.000001;
        stats[5] += 1;
        stats[6] += row.count * h;
        for (int side = 0; side <= (!real && r != 0); ++side) {
            uint64_t total = (uint64_t)count * LANES * m;
            stats[7] += total;
            stats[8] += total / 2 * __builtin_ctz(m);
            stats[9] += (uint64_t)N * h;
            int bad = 0;
            int end = side ? row.nrev : row.count - row.nrev;
            int begin = row.offset + (side ? row.count - row.nrev : 0);
#ifdef _OPENMP
#pragma omp parallel num_threads(workers) reduction(min : bad)
#endif
            {
                if (!supported())
                    bad = -100;
#ifdef _OPENMP
#pragma omp single nowait
                {
                    stats[4] = omp_get_num_threads();
                }
#pragma omp for
#endif
                for (int i = 0; i < m; i += LANES) {
                    if (a)
                        fold(grid, coeff, exps, &tab, n, m, N, i, real, side, a);
                    else
                        fold(grid, coeff, exps, &tab, n, m, N, i, real, 0, 0.);
                }
#ifdef _OPENMP
#pragma omp for
#endif
                for (int j = 0; j < count; ++j)
                    fourier(grid + (size_t)j * m, m, w, full);
#ifdef _OPENMP
#pragma omp for
#endif
                for (int i = 0; i < end; i += LANES) {
                    int rc = check_group(list + begin + i, end - i < LANES ? end - i : LANES, grid,
                                         w, full, m, h, real, a, &tab, A, out, errors);
                    if (rc < bad)
                        bad = rc;
                }
            }
            if (bad < 0) {
                status = -10 * r + bad;
                goto done;
            }
        }
    }
done:
    free(bin);
    free(ordered);
    free(w);
    free(exps);
    free(storage);
    return status;
}
