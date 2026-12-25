/* Included only by the optional verifier, after the serial tree kernels.
 * Keep the original node arithmetic and the same order of factors.
 * At depth log2(s), slot s+i contains the points i, i+s, i+2s, ...
 * The children have slots 2s+i and 3s+i. */
#ifdef POLYROOTS_HAVE_ARC
typedef struct {
    ArcNode value;
    int active, reflect;
} BaselineNode;

enum { VI_PLAIN = 1, VI_MIRROR = 2 };

/* A conjugate pair can straddle two parallel subtrees. Decide ownership
 * before starting either one. The lower bit-reversed index is exactly
 * the first visitor in the original depth-first walk. Once a shared
 * product is chosen, it has no further reflected descendants. */
static void vi_layout(BaselineNode *nodes, int width, const ArcPlan *p, const Mirror *r) {
    nodes[1].active = r && r->saved ? VI_MIRROR : VI_PLAIN;
    for (int s = 1; s <= width; s *= 2) {
        int step = p->length / s;
        for (int i = 0; i < s; ++i) {
            BaselineNode *item = nodes + s + i;
            if (!item->active) continue;
            if (item->active == VI_MIRROR) {
                if (r->share[s+i]) {
                    int j = (r->shift - i) & (s - 1);
                    if (p->reverse[i * step] > p->reverse[j * step]) {
                        item->active = 0;
                        continue;
                    }
                    item->reflect = s + j;
                    item->active = VI_PLAIN;
                }
                if (s == r->width) item->active = VI_PLAIN;
            }
            if (s < width) nodes[2*s+i].active = nodes[3*s+i].active = item->active;
        }
    }
}

/* Share read-only reverse and twiddle tables. Each product has its
 * own contiguous four-limb x, y and z scratch slices. The two pairs
 * in z must stay adjacent for arc_interpolate's padded stencils. */
static int vi_evaluate(const ArcPlan *p, BaselineNode *nodes, const cpx *z, int n, int s,
                       int i, int width, int lattice, int last) {
    BaselineNode *item = nodes + s + i;
    if (!item->active) return 1;
    int count = (n - 1 - i) / s + 1;
    int span = p->length / s;
    if (arc_length(count) > span) return 0;
    ArcPlan local = *p;
#if defined(POLYROOTS_TIGHT)
    /* Each sampled join has 2*m <= length/64 <= span.
     * Its additional interpolation and sample rows are private. */
    if (p->length >= (1 << 17)) local.samples = p->samples + i*span;
#endif
    local.x = arc_array(p->x.rh + 4*i*span, span);
    local.y = arc_array(p->y.rh + 4*i*span, span);
    local.z = arc_array(p->z.rh + 4*i*span, span);
    ArcNode value;
    int ok;
    if (s == width) {
        ok = lattice ? lat_tree(&local, &value, z+i, NULL, count, s, 0)
                     : arc_tree(&local, &value, z+i, NULL, count, s, 0);
    } else {
        ArcNode *a = &nodes[2*s+i].value, *b = &nodes[3*s+i].value;
        if (!a->c || !b->c) return 0;
        ok = lattice ? lat_join(&local, &value, a, b, last && s == 1)
                     : arc_join(&local, &value, a, b, last && s == 1);
        free(a->c);
        free(b->c);
        a->c = b->c = NULL;
    }
    /* Serial routines free their partial output on failure. Publish
     * only complete nodes so the cleanup pass can be unconditional. */
    if (!ok) return 0;
    item->value = value;
    if (item->reflect) {
#if defined(POLYROOTS_INTERLEAVE)
        ArcNode *peer = lattice ? lat_reflect(&value) : mirror_arc(p, &value);
#else
        ArcNode *peer = mirror_arc(p, &value);
#endif
        if (!peer) return 0;
        nodes[item->reflect].value = *peer;
        free(peer);
    }
    return 1;
}

static int vi_tree(const ArcPlan *p, ArcNode *out, const cpx *z, const cpx *lo,
                   int n, int last, int lattice, Mirror *mirror) {
    int workers = vi_workers;
#if defined(POLYROOTS_INTERLEAVE)
    int pairs = lattice && mirror && mirror->saved;
    if ((workers < 2 && !pairs) || n < 4096 || lo || p->rate != 1 ||
        p->length > ARC_MAX || omp_in_parallel()) {
#else
    if (workers < 2 || n < 4096 || lo || p->rate != 1 || p->length > ARC_MAX ||
        omp_in_parallel()) {
#endif
        if (lattice) return lat_tree(p, out, z, lo, n, 1, last);
        return arc_mirror_tree(p, out, z, lo, n, 1, 0, mirror);
    }
    int width = 1;
#if defined(POLYROOTS_TIGHT)
    while (width < 64 && width < workers * 4 && 2 * width <= n / 1024) width *= 2;
#else
    while (width < workers * 4 && 2 * width <= n / 1024) width *= 2;
#endif
    if (mirror && mirror->width > width) width = mirror->width;
#if defined(POLYROOTS_TIGHT)
    /* Bound the number of disjoint sample slices, even on atypical plans. */
    if (width > 64) return 0;
#else
    /* Only split nodes above the serial SIMD batching threshold.
     * At rate one and up to ARC_MAX, no join uses p->samples. */
#endif
    if (n / width < 512 || p->length / width < 512) return 0;
    BaselineNode *nodes = calloc(2 * (size_t)width, sizeof(*nodes));
    if (!nodes) return 0;
    vi_layout(nodes, width, p, mirror);
    int failed = 0, actual = 1;
    int top = n >= 65536 ? 2 : 1;
    #pragma omp parallel num_threads(workers) shared(failed, actual)
    {
        if (!select_nearest()) {
            #pragma omp atomic write
            failed = 1;
        }
        #pragma omp single
        actual = omp_get_num_threads();
        for (int s = width; s > top; s /= 2) {
            /* All readers must finish before the next reduction. */
            int stop = failed;
            #pragma omp barrier
            if (stop) break;
            #pragma omp for schedule(dynamic, 1) reduction(|:failed)
            for (int i = 0; i < s; ++i)
                failed |= !vi_evaluate(p, nodes, z, n, s, i, width, lattice, last);
        }
    }
    if (actual > vi_used) vi_used = actual;
    /* Once only a few products remain, split each transform instead.
     * No thread pool is nested inside another. */
    for (int s = top; s && !failed; s /= 2)
        for (int i = 0; i < s && !failed; ++i)
            failed |= !vi_evaluate(p, nodes, z, n, s, i, width, lattice, last);
    if (!failed) *out = nodes[1].value;
    for (int k = failed ? 1 : 2; k < 2*width; ++k) free(nodes[k].value.c);
    free(nodes);
    return !failed;
}
#endif
