/* Local cluster proposals. All tests here are heuristic.
 *
 * Apply Laguerre formally to f^(1/m) using logarithmic derivatives.
 * This never evaluates or chooses a branch of the m-th root. */
static Z multi_step(const Z *f, int d, Z z, int power) {
    Z v = f[d], a = {0, 0}, b = {0, 0};
    for (int j = d - 1; j >= 0; j--) {
        b = add(mul(z, b), a);
        a = add(mul(z, a), v);
        v = add(mul(z, v), f[j]);
    }
    if (sq(v) == 0)
        return (Z){0, 0};
    double r = (double)power / d, c = 1. - r;
    Z t = square_root(sub(scale(mul(a, a), c * (power - r)), scale(mul(v, b), 2 * power * c)));
    Z h = scale(a, r);
    return divide(scale(v, power), h.x * t.x + h.y * t.y >= 0 ? add(h, t) : sub(h, t));
}

/* Write f(z+u) modulo u^2-h as e+u*o. Track de/dh and do/dh during
 * Horner evaluation. Solve for the center and squared displacement,
 * so the Jacobian remains nonsingular at an isolated double root. */
static Z pair_root(const Z *f, int d, Z *center, uint64_t *stats) {
    Z z = *center, h = {0, 0};
    for (int it = 0; it < 4; it++) {
        stats[3]++;
        Z e = f[d], o = {0, 0}, de = {0, 0}, d_o = {0, 0};
        for (int j = d - 1; j >= 0; j--) {
            Z f0 = add(add(mul(z, e), mul(h, o)), f[j]);
            Z e0 = add(add(mul(z, de), o), mul(h, d_o));
            o = add(e, mul(z, o));
            d_o = add(de, mul(z, d_o));
            e = f0;
            de = e0;
        }
        Z ez = add(o, scale(mul(h, d_o), 2));
        Z det = sub(mul(ez, d_o), scale(mul(de, de), 2));
        Z dz = divide(sub(mul(e, d_o), mul(de, o)), det);
        Z dh = divide(sub(mul(ez, o), scale(mul(de, e), 2)), det);
        h = sub(h, dh);
        z = sub(z, dz);
        if (!(sq(z) < 3.0 && sq(h) < .01))
            return (Z){0, 0};
        if (sq(dh) + sq(dz) < 1e-28)
            break;
    }
    *center = z;
    return square_root(h);
}

/* Refine a proposed common center on g^(m-1). A pair gets a further
 * symmetric update. Larger clusters suggest m equal copies, which the
 * independent check may of course reject. */
static int power_scan(const Z *g, int d, Z *out, uint64_t *stats, int power) {
    Z diff[LIMIT], f[LIMIT];
    int dd = d + 1 - power, c = 0;
    for (int j = 0; j <= dd; j++) {
        double w = 1;
        for (int u = 1; u < power; u++)
            w *= j + u;
        diff[j] = scale(g[j + power - 1], w);
    }
    memcpy(f, g, (d + 1) * sizeof(Z));
    double tolerance = power == 2 ? 1e-4 : pow(1e-7, 1. / power);
    for (int l = d; l >= power; l -= power) {
        stats[0]++;
        Z z = {0, 0};
        double r;
        if (skip_disk(f, l, &z, &r))
            break;
        stats[1]++;
        int solved = 0;
        for (int a = 0; a <= 14; a++) {
            if (a > 0) {
                double theta = 2.3999632297286533 * a;
                z = (Z){r * cos(theta), r * sin(theta)};
            }
            for (int t = 0; t < 11; t++) {
                Z dz = multi_step(f, l, z, power);
                z = sub(z, dz);
                stats[2]++;
                if (!(sq(z) < 2.0))
                    break;
                if (sq(dz) < tolerance * tolerance) {
                    solved = 1;
                    break;
                }
            }
            if (solved)
                break;
            if (r > 1.05 && a >= 2)
                break;
        }
        if (!solved) {
            stats[4]++;
            break;
        }
        for (int t = 0; t < 8; t++) {
            Z dz = step(diff, dd, z, 0);
            z = sub(z, dz);
            stats[3]++;
            if (sq(dz) < 1e-26)
                break;
        }
        if (!(sq(z) < 2.5))
            break;
        if (power > 2) {
            Z value = g[d];
            double peak = 0;
            for (int j = d - 1; j >= 0; j--) {
                value = add(mul(value, z), g[j]);
                peak += sq(g[j]);
            }
            if (sq(value) > peak * 1e-20)
                break;
        }
        Z sep = power == 2 ? pair_root(g, d, &z, stats) : (Z){0, 0};
        for (int j = 0; j < power; j++) {
            Z u0 = j ? sub(z, sep) : add(z, sep);
            out[c++] = u0;
            Z a = f[l - j];
            for (int h = l - j - 1; h >= 0; h--) {
                Z u = add(f[h], mul(u0, a));
                f[h] = a;
                a = u;
            }
        }
    }
    return c;
}
