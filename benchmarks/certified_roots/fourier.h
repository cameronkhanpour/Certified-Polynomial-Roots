/* The large joins have too few siblings to occupy a team. Retain
 * exactly the original high/low butterfly arithmetic and twiddles.
 * The first/last SIMD lane shuffles stay in the serial kernels. */
#ifdef POLYROOTS_HAVE_ARC
/* MinGW's OpenMP trampoline need only align the stack to 16 bytes.
 * Never pass a 64-byte vector by value from the outlined function. */
__attribute__((noinline)) static void vi_butterflies(ArcArray x, ArcArray w, int h, int j, int k,
                                  int count, int kind, double scale) {
    ArcV bias = arc_broadcast(scale);
    int end = k + count;
    for (; k < end; k += ARC_LANES) {
        ArcVec a = arc_get(x, j+k), b = arc_get(x, j+k+h);
        ArcVec tw = arc_get(w, h+k), u, v;
        switch (kind) {
        case VI_DIT:
            b = arc_times(b, tw);
            u = (ArcVec){arc_add(a.r,b.r),arc_add(a.i,b.i)};
            v = (ArcVec){arc_add(a.r,arc_neg(b.r)),arc_add(a.i,arc_neg(b.i))};
            break;
        case VI_LATTICE:
            b = lat_rotate(b, tw, bias);
            u = lat_add(a, b);
            v = lat_sub(a, b);
            break;
        case VI_LATTICE_DIF:
            u = lat_add(a, b);
            v = lat_rotate(lat_sub(a, b), tw, bias);
            break;
        default:
            if (kind == VI_ODD) b = arc_rotate(b, tw);
            u = (ArcVec){arc_lazy(a.r,b.r),arc_lazy(a.i,b.i)};
            v = (ArcVec){arc_lazy(a.r,arc_neg(b.r)),arc_lazy(a.i,arc_neg(b.i))};
            if (kind == VI_DIF) v = arc_rotate(v, tw);
        }
        arc_put(x, j+k, u);
        arc_put(x, j+k+h, v);
    }
}

/* A run of short layers fits inside one cache-resident block.
 * Longer layers split into uniform strips of independent pairs.
 * Each omp for ends in a barrier before any dependent layer. */
static int vi_layers(ArcArray w, ArcArray x, int n, int kind, double scale) {
    enum { BLOCK = 2048, TILE = 128 };
    int inverse = kind == VI_DIF || kind == VI_LATTICE_DIF;
    int workers = vi_workers, bad = 0, actual = 1;
    #pragma omp parallel num_threads(workers) shared(bad,actual)
    {
        if (!select_nearest()) {
            #pragma omp atomic write
            bad = 1;
        }
        #pragma omp single
        actual = omp_get_num_threads();
        if (!bad) {
            for (int phase = 0; phase < 2; ++phase) {
                if (phase == inverse) {
                    #pragma omp for schedule(static)
                    for (int base = 0; base < n; base += BLOCK) {
                        for (int h = inverse ? BLOCK/2 : ARC_LANES;
                             h >= ARC_LANES && h < BLOCK; h = inverse ? h/2 : 2*h)
                            for (int j = base; j < base + BLOCK; j += 2*h)
                                vi_butterflies(x, w, h, j, 0, h, kind, scale);
                    }
                } else {
                    for (int h = inverse ? n/2 : BLOCK;
                         h >= BLOCK && h < n; h = inverse ? h/2 : 2*h) {
                        #pragma omp for schedule(static)
                        for (int t = 0; t < n/2; t += TILE)
                            vi_butterflies(x, w, h, 2*(t & -h), t & (h-1), TILE, kind, scale);
                    }
                }
            }
        }
    }
    if (actual > vi_used) vi_used = actual;
    return !bad; /* Caller uses the serial layers if the team was ineligible. */
}

/* Final bit-reversal gather. A row has no cross-coefficient carries.
 * If any thread has an unsuitable environment the caller overwrites
 * all entries serially. No partial result can become a certificate. */
static int vi_coefficients(const ArcPlan *p, ArcNode *c, ArcArray x, int m, double scale) {
    int step = p->length / m, count = c->n < m ? c->n : m;
    int bad = 0, workers = vi_workers;
    #pragma omp parallel num_threads(workers) reduction(|:bad)
    {
        bad = !select_nearest();
        #pragma omp for schedule(static)
        for (int j = 0; j < count; ++j) {
            if (bad) continue;
            Coeff v = arc_at(x, p->reverse[j * step]);
            c->c[j] = (Coeff){two_sum(v.re.h * scale, v.re.l * scale),
                              two_sum(-v.im.h * scale, -v.im.l * scale)};
        }
    }
    return !bad;
}
#endif
