/* Read-only plans for the four grid lengths used by the short verifier
 * and ordinary outer grids.
 * A slot is initialized under the same rounding guard as a fresh grid.
 * No source row, samples or candidate-dependent quantities enter a plan.
 * A contender uses ordinary setup while the first owner is filling it.
 * Only fully initialized plans can be read. */
#ifndef CERTIFIED_ROOTS_ARC_CACHE_H
#define CERTIFIED_ROOTS_ARC_CACHE_H

#include <stdatomic.h>

enum { MINI_LENGTH = 8192, MINI_LEVELS = 4 };
typedef struct {
    atomic_int state;
    C w[MINI_LENGTH / LANES + LANES];
    D weights[MINI_LENGTH / 2 + 1], filter[SIDE_REACH + 1];
    Anchors anchors;
#if LANES == 8 && defined(CERTIFIED_ROOTS_FOCUS_SIDES)
    /* Byte arrays accept the exact object representation at any alignment.
     * As in Focus, actual vector work uses the aligned grid allocation. */
    unsigned char phases[(PHASE_STEP + 2) * sizeof(B)];
#endif
} ArcPlan;

static const ArcPlan *arc_constants(const Workspace *q, int m, int side) {
#ifdef CERTIFIED_ROOTS_ARC_QUICK
    /* For the paired first grid the radial window depends on degree.
     * Keep the ordinary side plans only. */
    if (!side)
        return NULL;
    static ArcPlan plans[MINI_LEVELS][1];
    const int col = 0;
#else
    static ArcPlan plans[MINI_LEVELS][2];
    const int col = side;
#endif
    if (m < 1024 || m > MINI_LENGTH || (m & (m - 1)))
        return NULL;
    ArcPlan *p = &plans[__builtin_ctz(m) - 10][col];
    int state = atomic_load_explicit(&p->state, memory_order_acquire);
    if (state == 2)
        return p;
    if (state || !atomic_compare_exchange_strong_explicit(&p->state, &state, 1, memory_order_relaxed,
                                                          memory_order_relaxed))
        return NULL;
    D slope = by(focus_pi, 4. / m);
    D delta = times(slope, slope);
    if (side)
        delta = by(delta, 2.);
    D ratio = exponential((C){by(delta, 2.), line(0.)}, 0, q->tab).x;
    for (int j = 0; j <= (side ? STANDARD_REACH : CENTER); ++j)
        p->filter[j] =
            exponential((C){line(-(double)j * j / (side ? 32. : 16.)), line(0.)}, 10, q->tab).x;
    focus_tables(&p->anchors, m, side, q->tab);
    short_table(p->w, m, q->tab);
    fast_weights(p->weights, 0, (side ? m / 2 : m / 4) + 1, delta, ratio, side ? -168. / m : 0.,
                 q->tab);
#if LANES == 8 && defined(CERTIFIED_ROOTS_FOCUS_SIDES)
    B *tw = q->grid + m / LANES;
    phase_grid(tw, p->w, m);
    int live = m / LANES < PHASE_STEP ? m / LANES : PHASE_STEP;
    int high = (m / LANES + PHASE_STEP - 1) / PHASE_STEP;
    memcpy(p->phases, tw, live * sizeof(B));
    memcpy(p->phases + PHASE_STEP * sizeof(B), tw + PHASE_STEP, high * sizeof(B));
#endif
    atomic_store_explicit(&p->state, 2, memory_order_release);
    return p;
}

#endif
