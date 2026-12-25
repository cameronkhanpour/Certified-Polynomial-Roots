#ifndef POLYROOTS_BAND_SEEDS_H
#define POLYROOTS_BAND_SEEDS_H

/* A stricter starting enclosure for large, tight, two-limb checks.
 * At each of the 256 directions multiply at most 128 factors. The
 * stored directions avoid recurring phase error near small factors.
 * cos(j*pi/128), 0 <= j <= 64, high part followed by its residual. */
static const Pair cardinal_cos[65] = {
    {0x1.0000000000000p+0, 0x0.0p+0},
    {0x1.ffd886084cd0dp-1, -0x1.1354d4556e4cbp-55},
    {0x1.ff621e3796d7ep-1, -0x1.c57bc2e24aa15p-57},
    {0x1.fe9cdad01883ap-1, 0x1.521ecd0c67e35p-57},
    {0x1.fd88da3d12526p-1, -0x1.87df6378811c7p-55},
    {0x1.fc26470e19fd3p-1, 0x1.1ec8668ecaceep-55},
    {0x1.fa7557f08a517p-1, -0x1.7a0a8ca13571fp-55},
    {0x1.f8764fa714ba9p-1, 0x1.ab256778ffcb6p-56},
    {0x1.f6297cff75cb0p-1, 0x1.562172a361fd3p-56},
    {0x1.f38f3ac64e589p-1, -0x1.d7bafb51f72e6p-56},
    {0x1.f0a7efb9230d7p-1, 0x1.52c7adc6b4989p-56},
    {0x1.ed740e7684963p-1, 0x1.e82c791f59cc2p-56},
    {0x1.e9f4156c62ddap-1, 0x1.760b1e2e3f81ep-55},
    {0x1.e6288ec48e112p-1, -0x1.16b56f2847754p-57},
    {0x1.e212104f686e5p-1, -0x1.014c76c126527p-55},
    {0x1.ddb13b6ccc23cp-1, 0x1.83c37c6107db3p-55},
    {0x1.d906bcf328d46p-1, 0x1.457e610231ac2p-56},
    {0x1.d4134d14dc93ap-1, -0x1.4ef5295d25af2p-55},
    {0x1.ced7af43cc773p-1, -0x1.e7b6bb5ab58aep-58},
    {0x1.c954b213411f5p-1, -0x1.2fb761e946603p-58},
    {0x1.c38b2f180bdb1p-1, -0x1.6e0b1757c8d07p-56},
    {0x1.bd7c0ac6f952ap-1, -0x1.825a732ac700ap-55},
    {0x1.b728345196e3ep-1, -0x1.bc69f324e6d61p-55},
    {0x1.b090a58150200p-1, -0x1.926da300ffccep-55},
    {0x1.a9b66290ea1a3p-1, 0x1.9f630e8b6dac8p-60},
    {0x1.a29a7a0462782p-1, -0x1.128bb015df175p-56},
    {0x1.9b3e047f38741p-1, -0x1.30ee286712474p-55},
    {0x1.93a22499263fbp-1, 0x1.3d419a920df0bp-55},
    {0x1.8bc806b151741p-1, -0x1.2c5e12ed1336dp-55},
    {0x1.83b0e0bff976ep-1, -0x1.6f420f8ea3475p-56},
    {0x1.7b5df226aafafp-1, -0x1.0f537acdf0ad7p-56},
    {0x1.72d0837efff96p-1, 0x1.0d4ef0f1d915cp-55},
    {0x1.6a09e667f3bcdp-1, -0x1.bdd3413b26456p-55},
    {0x1.610b7551d2cdfp-1, -0x1.251b352ff2a37p-56},
    {0x1.57d69348ceca0p-1, -0x1.75720992bfbb2p-55},
    {0x1.4e6cabbe3e5e9p-1, 0x1.3c293edceb327p-57},
    {0x1.44cf325091dd6p-1, 0x1.8076a2cfdc6b3p-57},
    {0x1.3affa292050b9p-1, 0x1.e3e25e3954964p-56},
    {0x1.30ff7fce17035p-1, -0x1.efcc626f74a6fp-57},
    {0x1.26d054cdd12dfp-1, -0x1.5da743ef3770cp-55},
    {0x1.1c73b39ae68c8p-1, 0x1.b25dd267f6600p-55},
    {0x1.11eb3541b4b23p-1, -0x1.ef23b69abe4f1p-55},
    {0x1.073879922ffeep-1, -0x1.a5a014347406cp-55},
    {0x1.f8ba4dbf89abap-2, -0x1.2ec1fc1b776b8p-60},
    {0x1.e2b5d3806f63bp-2, 0x1.e0d891d3c6841p-58},
    {0x1.cc66e9931c45ep-2, 0x1.6850e59c37f8fp-58},
    {0x1.b5d1009e15cc0p-2, 0x1.5b362cb974183p-57},
    {0x1.9ef7943a8ed8ap-2, 0x1.6da81290bdbabp-57},
    {0x1.87de2a6aea963p-2, -0x1.72cedd3d5a610p-57},
    {0x1.7088530fa459fp-2, -0x1.44b19e0864c5dp-56},
    {0x1.58f9a75ab1fddp-2, -0x1.efdc0d58cf620p-62},
    {0x1.4135c94176601p-2, 0x1.0c97c4afa2518p-56},
    {0x1.294062ed59f06p-2, -0x1.5d28da2c4612dp-56},
    {0x1.111d262b1f677p-2, 0x1.824c20ab7aa9ap-56},
    {0x1.f19f97b215f1bp-3, -0x1.42deef11da2c4p-57},
    {0x1.c0b826a7e4f63p-3, -0x1.af1439e521935p-62},
    {0x1.8f8b83c69a60bp-3, -0x1.26d19b9ff8d82p-57},
    {0x1.5e214448b3fc6p-3, 0x1.531ff779ddac6p-57},
    {0x1.2c8106e8e613ap-3, 0x1.13000a89a11e0p-58},
    {0x1.f564e56a9730ep-4, 0x1.a2704729ae56dp-59},
    {0x1.917a6bc29b42cp-4, -0x1.e2718d26ed688p-60},
    {0x1.2d52092ce19f6p-4, -0x1.9a088a8bf6b2cp-59},
    {0x1.91f65f10dd814p-5, -0x1.912bd0d569a90p-61},
    {0x1.92155f7a3667ep-6, -0x1.b1d63091a0130p-64},
    {0x0.0p+0, 0x0.0p+0},
};
static void band_prepare_direct(const ArcPlan *p, int m) {
    int stride = 256 / m;
    for (int i = 0; i < m / 2; ++i) {
        int k = i * stride;
        Pair a = cardinal_cos[k <= 64 ? k : 128 - k];
        if (k > 64) {
            a.h = -a.h;
            a.l = -a.l;
        }
        Pair b = cardinal_cos[abs(k - 64)];
        arc_set(p->w, m / 2 + i, (Coeff){a, b});
    }
}

/* Optional accuracy kernel for a single short row. */
static int band_points(const ArcPlan *p, BandRow *v, const cpx *z, const cpx *lo, int n, int stride,
                       int m) {
    if (m != 256 || n > 128 || !band_row(v, m)) return 0;
    for (int j = 0; j < m; j += ARC_LANES) {
        ArcV zero = arc_broadcast(0.);
        arc_put(v->x, j, (ArcVec){{arc_broadcast(1.), zero}, {zero, zero}});
        arc_store(v->r + j, zero);
    }
    /* Each stage first bounds the error in the new factor, then
     * its interaction with the old product and the DD multiply. */
    for (int t = 0; t < n; t++) {
        int i = t * stride;
        cpx q = z[i], u = lo ? lo[i] : (cpx){0, 0};
        Pair r = two_sum(-q.re, -u.re), a = two_sum(-q.im, -u.im);
        ArcVec x = {{arc_broadcast(r.h), arc_broadcast(r.l)},
                    {arc_broadcast(a.h), arc_broadcast(a.l)}};
        ArcV de = arc_broadcast((18. + 16. * (fabs(r.h) + fabs(a.h))) * 0x1p-106);
        ArcV peak = arc_broadcast(0.);
        for (int side = 0; side < 2; ++side)
            for (int k = 0; k < m / 2; k += ARC_LANES) {
                int j = side * m / 2 + k;
                ArcVec w = arc_get(p->w, m / 2 + k);
                if (side) {
                    w.r = arc_neg(w.r);
                    w.i = arc_neg(w.i);
                }
                ArcVec prod = arc_get(v->x, j);
                ArcV err = arc_load(v->r + j);
                ArcVec y = {arc_add(w.r, x.r), arc_add(w.i, x.i)};
                ArcV ay = band_size(y), ap = band_size(prod);
                prod = arc_times(prod, y);
                err = arc_broadcast(ARC_PAD) *
                      (err * ay + (ap + err) * de + ap * ay * arc_broadcast(80 * 0x1p-106) +
                       arc_broadcast(ARC_DUST));
                peak = arc_maximum(peak, arc_maximum(err, arc_maximum(arc_unsigned(prod.r.h),
                                                                      arc_unsigned(prod.i.h))));
                arc_put(v->x, j, prod);
                arc_store(v->r + j, err);
            }
        if (!arc_in_range(peak)) goto fail;
    }
    for (int j = 0; j < m; ++j) {
        Coeff c = arc_at(v->x, j);
        if (j & 1) {
            Pair t = c.im;
            c.im.h = -c.re.h;
            c.im.l = -c.re.l;
            c.re = t;
        }
        double sign = (j & 2) ? -1. : 1.;
        c.re = two_sum(sign * c.re.h, sign * c.re.l);
        c.im = two_sum(sign * c.im.h, sign * c.im.l);
        arc_set(v->x, j, c);
    }
    if (band_seal(v, m)) return 1;
fail:
    free(v->memory);
    return 0;
}

#endif
