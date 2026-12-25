/* Lazy stochastic rounding for the binary and synchronized transforms.
 * Include from lanes.c only, with CERTIFIED_ROOTS_BYTE. For division by 2^62,
 * reserve one uniform byte per decision. Read a separate suffix on a
 * carry ambiguity. For division by two use one bit of that byte.
 * The optional expanded tape supports bit-for-bit validation. */
#ifndef CERTIFIED_ROOTS_BYTE_LANE_H
#define CERTIFIED_ROOTS_BYTE_LANE_H

#include <stdatomic.h>
#define certified_roots_lane_fft certified_roots_byte_fft
#define certified_roots_lane_sync certified_roots_byte_sync
enum { CHUNK = 256, REST = BITS - 8 };
#define TAILMASK ((UINT64_C(1) << REST) - 1)

typedef struct {
    const uint8_t *prefix;
    const U *tail;
    U *expanded;
    U digits, capacity, used;
} TapeInput;

typedef struct {
    TapeInput *source;
    _Atomic U reserved;
    _Atomic U used;
} Refill;

typedef struct {
    Refill *refill;
    const uint8_t *bytes;
    U next, end, used;
} Reader;
typedef Reader *Tape;

#define INIT_POOL(name, count)                                                                     \
    if (!(name) || !(name)->prefix || !(name)->tail || (name)->digits != (count))                  \
        return -1;                                                                                 \
    Refill shared = {(name), 0, 0}
#define BEGIN_READER(name)                                                                         \
    Reader local = {&shared, (name)->prefix, 0, 0, 0};                                             \
    Tape tape = &local
#define END_READER() atomic_fetch_add_explicit(&shared.used, local.used, memory_order_relaxed)
#define END_POOL(name)                                                                             \
    do {                                                                                           \
        (name)->used = atomic_load_explicit(&shared.used, memory_order_relaxed);                   \
        if (atomic_load_explicit(&shared.reserved, memory_order_relaxed) > (name)->capacity)       \
            return -4;                                                                             \
    } while (0)

/* Only the identities of unused independent words depend on scheduling.
 * Allocate in chunks so that the usual inner loops never need an atomic. */
static inline U suffix(Tape tape, U at) {
    TapeInput *s = tape->refill->source;
    if (tape->next == tape->end) {
        tape->next =
            atomic_fetch_add_explicit(&tape->refill->reserved, CHUNK, memory_order_relaxed);
        tape->end = tape->next + CHUNK;
    }
    ++tape->used;
    U i = tape->next++;
    U bits = i < s->capacity ? s->tail[i] & TAILMASK : 0;
    if (s->expanded)
        s->expanded[at] = ((U)tape->bytes[at] << REST) | bits;
    return bits;
}

static inline U bit_draw(Tape tape, U seed, U at) {
    (void)seed;
    return tape->bytes[at] & 1;
}

static inline I round_one(T128 v, Tape tape, U seed, U at) {
    (void)seed;
    v += (T128)tape->bytes[at] << REST;
    /* The highest eight remainder bits all one is a conservative
     * decision. Even an exactly aligned remainder can request a suffix. */
    if ((((U)v >> REST) & 255) == 255)
        v += suffix(tape, at);
    return (I)(v >> BITS);
}
#endif
