/* Read both orientations of the shared side annulus from one strip.
 * Input w contains the even/odd filter after the common angular shift
 * to n/2. The stored samples are centered at floor(n/2). For odd degree
 * include a half-index rotation on each side of the window and correct
 * the induced radial tilt when accepting a candidate. No value produced
 * here enters the compensated certificate as a function value. */

#ifndef CERTIFIED_ROOTS_ARC_SYMMETRY_H
#define CERTIFIED_ROOTS_ARC_SYMMETRY_H

static void both_scalar(const ArcGrid *q, int j, Z *forward, Z *reverse) {
    Z e[ARC_TAPS + 1], o[ARC_TAPS + 1];
    int center = q->step * j, pitch = q->reach + 1;
    e[0] = fetch(q, center);
    for (int l = 1; l < pitch; ++l)
        pair_values(q, center, l, &e[l], &o[l]);
    for (int d = 0; d < ARC_TERMS; ++d) {
        const double *w = q->weights + 2 * pitch * d;
        Z even = scale(e[0], w[0]), odd = {0};
        for (int l = 1; l < pitch; ++l) {
            even = add(even, scale(e[l], w[l]));
            odd = add(odd, scale(o[l], w[l + pitch]));
        }
        forward[d] = add(even, odd);
        reverse[d] = sub(even, odd);
    }
}

#ifdef SWEEP_BATCH
static void both_eight(const ArcGrid *q, const ArcWindow *t, int j, C8 *forward, C8 *reverse) {
    C8 e[ARC_TAPS + 1], o[ARC_TAPS + 1];
    int center = j - t->begin + t->pad;
    int pitch = q->reach + 1;
    e[0] = load_strip(t, 0, center);
    for (int l = 1; l < pitch; ++l) {
        int pos = l % 16, block = l / 16;
        C8 a = load_strip(t, pos, center + block);
        C8 b = load_strip(t, (16-pos) % 16, center - block - !!pos);
        if (q->recenter) {
            C8 w = {cn8(q->rotation[l].x), cn8(q->rotation[l].y)};
            a = mul8(a, w);
            w.y = -w.y;
            b = mul8(b, w);
        }
        e[l] = scale8(add8(a, b), cn8(.5));
        o[l] = (C8){.5*(a.y-b.y), .5*(b.x-a.x)};
    }
    for (int d = 0; d < ARC_TERMS; d += 4) {
        const double *w = q->weights + 2 * d * pitch;
        C8 a = scale8(e[0], cn8(w[0])), u = zero8();
        C8 b = scale8(e[0], cn8(w[2*pitch])), v = zero8();
        C8 c = scale8(e[0], cn8(w[4*pitch])), x = zero8();
        C8 f = scale8(e[0], cn8(w[6*pitch])), y = zero8();
        for (int l = 1; l < pitch; ++l) {
            a = arc_dot(a, e[l], w[l]);           u = arc_dot(u, o[l], w[l + pitch]);
            b = arc_dot(b, e[l], w[l + 2*pitch]); v = arc_dot(v, o[l], w[l + 3*pitch]);
            c = arc_dot(c, e[l], w[l + 4*pitch]); x = arc_dot(x, o[l], w[l + 5*pitch]);
            f = arc_dot(f, e[l], w[l + 6*pitch]); y = arc_dot(y, o[l], w[l + 7*pitch]);
        }
        forward[d] = add8(a, u);
        reverse[d] = sub8(a, u);
        forward[d+1] = add8(b, v);
        reverse[d+1] = sub8(b, v);
        forward[d+2] = add8(c, x);
        reverse[d+2] = sub8(c, x);
        forward[d+3] = add8(f, y);
        reverse[d+3] = sub8(f, y);
    }
}
#endif

static int both_setup(ArcGrid *q, const Z *samples, const double *weights, int reach,
                      int length, int m, int real, int odd) {
    if (length < 1024 || length > (1 << 21) || m != length / 16 || (unsigned)odd > 1 ||
        !setup_arc(q, samples, weights, reach, length, m, real, 0, 0, 0))
        return 0;
    if (odd) {
        q->recenter = 1;
        for (int l = 1; l <= reach; ++l) {
            double x = -.5*TURN*l/length;
            q->rotation[l] = (Z){cos(x), sin(x)};
        }
    }
    return 1;
}

/* Return adjacent series before a root calculation for numerical tests. */
API int certified_roots_arc_both_series(const Z *samples, const double *weights, int reach, int length,
                              int m, int real, int odd, int j, Z *out) {
    ArcGrid q;
    if (!out || j < 0 || j >= m || !both_setup(&q, samples, weights, reach, length, m, real, odd))
        return -3;
    both_scalar(&q, j, out, out+ARC_TERMS);
    return 0;
}

API int certified_roots_arc_both(const Z *samples, const double *weights, int reach, int length,
                       int m, int real, int odd, double r, double a, double R, int v,
                       Z *out, int extent, uint64_t *stats) {
    ArcGrid q;
    if (!stats || !out || extent < 0 || extent > (1<<20)+2 || v < KSUM || v >= ARC_TERMS ||
        !(r > 0. && a > 0. && a < 40. && R > 0.) ||
        !both_setup(&q, samples, weights, reach, length, m, real, odd))
        return -3;
    unsigned short saved = set_x87();
    const double tilt = odd ? 4.*TURN*TURN/((double)length*length) : 0.;
    const double half = .5*TURN/m, slip = 2.e-6/m;
    int total = 0, limit = real ? m/2+1 : m;
    stats[7] += 2*limit;
    stats[8] = 1;
    stats[9] += (uint64_t)(2*reach+1)*limit;
    stats[10] += (uint64_t)(2*reach+1)*limit*ARC_TERMS;
#ifdef SWEEP_BATCH
    ArcWindow strip;
    strip.end = 0;
    C8 jets[2][ARC_TERMS];
#endif
    for (int j = 0; j < limit;) {
        int width = 1;
        Z one[2][ARC_TERMS];
#ifdef SWEEP_BATCH
        if (j+8 <= limit) {
            width = 8;
            if (j == strip.end)
                share_samples(&q, j, limit, &strip, stats+11);
            both_eight(&q, &strip, j, jets[0], jets[1]);
        } else
#endif
        {
            both_scalar(&q, j, one[0], one[1]);
            stats[11] += 2*reach+1;
        }

        for (int rev = 0; rev <= 1; ++rev) {
            unsigned redo = 1;
            int lens[8] = {0};
            Z roots[8][SWEEP_CENTER];
#ifdef SWEEP_BATCH
            if (width == 8)
                redo = sweep_models(jets[rev], m, v, R, r, a, ARC_TERMS, stats, roots, lens);
#endif
            for (int k = 0; k < width; ++k) {
                if (redo & (1u << k)) {
#ifdef SWEEP_BATCH
                    if (width == 8) {
                        for (int t = 0; t < ARC_TERMS; ++t)
                            one[rev][t] = (Z){jets[rev][t].x[k], jets[rev][t].y[k]};
                        stats[4]++;
                    }
#endif
                    lens[k] = sweep_scan(one[rev], ARC_TERMS-1, v, roots[k], stats, r, half, a, R);
                }
                int idx = j+k;
                int angle = (rev && idx) ? m-idx : idx;
                double left = -half + (real && !idx ? slip : -slip);
                double right = half + (real && idx == m/2 ? slip : -slip);
                for (int l = 0; l < lens[k]; ++l) {
                    Z u = scale(roots[k][l], R);
                    Z z = scale(divide(add((Z){1,0}, u), sub((Z){1,0}, u)), -a);
                    z.x += rev ? -tilt : tilt;
                    if (!(z.y >= left && z.y < right && z.x <= -r && z.x > -SWEEP_GROW*r))
                        continue;
                    double theta = (double)angle/m + z.y/TURN;
                    int pair = real && idx && idx != m/2;
                    if (real && !pair && fabs(z.y) < 1.e-15)
                        theta = (double)angle/m;
                    Z t = rev ? (Z){-z.x,-theta} : (Z){z.x,theta};
                    if (total < extent)
                        out[total] = t;
                    ++total;
                    if (pair) {
                        if (total < extent)
                            out[total] = (Z){t.x,-t.y};
                        ++total;
                    }
                }
            }
        }
        j += width;
    }
    restore_x87(saved);
    return total;
}

#endif
