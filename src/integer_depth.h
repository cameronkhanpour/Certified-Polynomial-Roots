#ifndef POLYROOTS_INTEGER_DEPTH_H
#define POLYROOTS_INTEGER_DEPTH_H

/* Multiscale traversal for short models. Included by integer_cells.h.
 * The schedule, fine grid and acceptance inequalities are shared with
 * benchmarks/dyadic_depth.py. Direct triangular translations here are
 * restricted to the fixed short-row cap. No product packing is needed.
 */
enum { DEPTH_FULL = CELL_STATS, DEPTH_LONG, DEPTH_PRUNED, DEPTH_STATS };

typedef struct {
    CellWork *s;
    CellLevel *rows;
    int *anchor;
    int *gap;
    int floor_shift;
    uint64_t credit;
} DepthWork;

/* Translate from a full ancestor over r >= 1 edges. Its normalized
 * variable receives (x+iy+128 X)/2^(r+7), with signed odd x,y.
 * Clear the denominator once, use the exact Pascal shift, floor once. */
static void depth_move(CellLevel *child, const CellLevel *parent, int r, CellWork *s) {
    int d = parent->degree, keep = child->degree;
    Gaussian *v = child->v;
    if (r == 1) {
        cell_translate_grid(v, parent->v, d, keep, child->sx, child->sy, 8, s);
        return;
    }
    Gaussian *z = &s->w.diff;
    mpz_mul_2exp(z->x, parent->center.x, r);
    mpz_mul_2exp(z->y, parent->center.y, r);
    subtract(z, &child->center, z);
    for (int j = 0; j <= d; ++j) {
        int scale = (r + 7) * (d - j);
        mpz_mul_2exp(v[j].x, parent->v[j].x, scale);
        mpz_mul_2exp(v[j].y, parent->v[j].y, scale);
    }
    for (int i = 0; i <= keep; ++i) {
        for (int j = d; j > i; --j) cell_muladd(v + j - 1, v + j, z, 0);
    }
    for (int j = 0; j <= keep; ++j) {
        int drop = (r + 7) * d - 7 * j;
        mpz_fdiv_q_2exp(v[j].x, v[j].x, drop);
        mpz_fdiv_q_2exp(v[j].y, v[j].y, drop);
    }
}

/* Process the stack in increasing level order. A probe never replaces
 * the full ancestor in a later long move. */
static void depth_materialize(DepthWork *w, int level) {
    CellWork *s = w->s;
    int start = level;
    while (!w->rows[start].exact) --start;
    for (int i = start + 1; i <= level; ++i) {
        int from = w->anchor[i];
        depth_move(w->rows + i, w->rows + from, i - from, s);
        w->rows[i].exact = 1;
        if (w->gap[i] >= 0) {
            ++s->stats[DEPTH_FULL];
            if (w->gap[i] > 1) ++s->stats[DEPTH_LONG];
        }
    }
}

/* One scan computes the mass of V and the sum of the separately
 * floored terms of its radius-1/64 norm. The latter excludes the
 * constant in the count case. */
static void depth_mass(const Gaussian *v, int d, CellWork *s) {
    mpz_set_ui(s->mass, 0);
    mpz_set_ui(s->radius, 0);
    for (int j = !s->count; j <= d; ++j) {
        cell_norm(s->norm, v + j, s->tmp);
        if (!s->count) mpz_mul_ui(s->norm, s->norm, j);
        mpz_add(s->mass, s->mass, s->norm);
        if (j) {
            mpz_fdiv_q_2exp(s->a, s->norm, 6 * (j - 1 + s->count));
            mpz_add(s->radius, s->radius, s->a);
        }
    }
}

static int depth_block(const Gaussian *v, int level, CellWork *s) {
    if (!write_pair(s->output, v, s->stride) || s->visit(level, s->output) != 1) return -1;
    return CELL_DONE;
}

/* The derivative error is already in s->err on this grid, unlike
 * the short cell tree where only the value error is on that grid. */
static int depth_exclude(const Gaussian *v, int q, int level, DepthWork *w) {
    CellWork *s = w->s;
    if (w->rows[level].deferred > 0) {
        --w->rows[level].deferred;
        ++s->stats[CELL_LAZY];
        return CELL_SPLIT;
    }
    int saved = s->d;
    s->d = q;
    s->deferred = &w->rows[level].deferred;
    int done = cell_empty(v, q - 1 + s->count, 0, s);
    s->d = saved;
    return done ? CELL_DONE : CELL_SPLIT;
}

static int depth_select(const Gaussian *v, int d, int level, DepthWork *w) {
    CellWork *s = w->s;
    if (mpz_cmp(s->mass, s->xi) <= 0) return depth_block(v, level, s);
    mpz_add(s->a, s->radius, s->err);
    mpz_add_ui(s->a, s->a, d + 63);
    mpz_fdiv_q_2exp(s->a, s->a, 6);
    mpz_add(s->a, s->a, s->err);
    mpz_fdiv_q_2exp(s->b, s->step, 3);
    mpz_add(s->a, s->a, s->b);
    if (mpz_cmpabs(v->y, s->a) > 0) goto skip;
    mpz_add(s->b, v->x, s->grid_lo);
    if (mpz_cmp(s->b, s->a) > 0) goto skip;
    mpz_add(s->b, v->x, s->grid_hi);
    mpz_neg(s->a, s->a);
    if (mpz_cmp(s->b, s->a) < 0) goto skip;
    mpz_mul_2exp(s->a, s->step, 1);
    if (mpz_cmp(s->radius, s->a) <= 0) return depth_block(v, level, s);
    cell_norm(s->a, v + 1, s->tmp);
    mpz_sub(s->a, s->radius, s->a);
    mpz_add_ui(s->a, s->a, d);
    mpz_add(s->a, s->a, s->err);
    mpz_add(s->a, s->a, s->threshold);
    peak(s->b, v + 1);
    if (mpz_cmp(s->b, s->a) > 0) goto skip;
    if (level == s->stop) return -1;
    for (int j = 1; j <= d; ++j) {
        mpz_mul_ui(s->derivative[j - 1].x, v[j].x, j);
        mpz_mul_ui(s->derivative[j - 1].y, v[j].y, j);
    }
    return depth_exclude(s->derivative, d, level, w);
skip:
    ++s->stats[CELL_PELLET];
    return CELL_DONE;
}

/* In the normalized coordinates R=128*2^-level. Coarse count and
 * refinement use R/32, except at the last level where R=h already. */
static int depth_count(const Gaussian *v, int d, int level, DepthWork *w) {
    CellWork *s = w->s;
    const Gaussian *center = &w->rows[level].center;
    const int terminal = level == s->stop;
    if (mpz_cmp(s->mass, s->xi) <= 0) return CELL_DONE;
    mpz_add(s->e, s->err, s->xi);
    int eligible = s->polish && level >= 3 && level <= s->target - 2 && w->credit;
    if ((terminal || eligible) && cell_inside(center, level, terminal ? -5 : 0, s)) {
        const Gaussian *u = v;
        if (!terminal) {
            u = s->g[0];
            for (int j = 0; j <= d; ++j) {
                mpz_fdiv_q_2exp(s->g[0][j].x, v[j].x, 5 * j);
                mpz_fdiv_q_2exp(s->g[0][j].y, v[j].y, 5 * j);
            }
            mpz_add_ui(s->e, s->e, 2 * (d + 1));
            cell_mass(s->mass, u, d, s);
        }
        cell_norm(s->a, u + 1, s->tmp);
        mpz_sub(s->a, s->mass, s->a);
        mpz_add(s->a, s->a, s->e);
        peak(s->b, u + 1);
        if (mpz_cmp(s->b, s->a) > 0) {
            int success = terminal;
            uint64_t charge = (5 + cell_log(s->target)) * (d + 1);
            if (!terminal && charge <= w->credit) {
                w->credit -= charge;
                success = cell_polish(u, d, level, 0, s);
            }
            if (success) {
                Gaussian *val = &s->w.diff;
                mpz_mul_2exp(val->x, center->x, s->p - level);
                mpz_mul_2exp(val->y, center->y, s->p - level);
                if (!terminal) {
                    mpz_fdiv_q_2exp(s->a, s->w.sum.x, level - 2);
                    mpz_fdiv_q_2exp(s->b, s->w.sum.y, level - 2);
                    mpz_add(val->x, val->x, s->a);
                    mpz_add(val->y, val->y, s->b);
                }
                if (!write_pair(s->output, val, s->stride)) return -1;
                int ok = s->visit(terminal ? s->target + 2 : level, s->output);
                if (ok < 0) return -1;
                if (ok) return ok == 2 ? CELL_COMPLETE : CELL_DONE;
            }
        }
    }
    if (terminal) return CELL_DONE;
    mpz_add(s->a, s->radius, s->err);
    mpz_add_ui(s->a, s->a, d + 1);
    mpz_add(s->a, s->a, s->xi);
    peak(s->b, v);
    if (mpz_cmp(s->b, s->a) > 0) {
        ++s->stats[CELL_PELLET];
        return CELL_DONE;
    }
    return depth_exclude(v, d, level, w);
}

static void depth_schedule(DepthWork *w, int length) {
    CellWork *s = w->s;
    int first = 12 + (cell_log(length) + 3) / 4;
    int next = 0, previous = 0, d = s->d;
    for (int j = 0; j <= s->stop; ++j) {
        CellLevel *t = w->rows + j;
        if (j == next) {
            w->anchor[j] = previous;
            previous = j;
            if (j > 12) {
                int k = s->shift_bound / (j - 12);
                if (k < d) d = k;
            }
            int h = cell_log(d + 3);
            int span = j < first ? 1 : j - 12;
            if (span > h * h * h) span = h * h * h;
            if (span > s->stop - j) span = s->stop - j;
            w->gap[j] = span;
            next += span;
        } else {
            w->anchor[j] = j - 1;
            w->gap[j] = -1;
        }
        t->degree = d;
        t->deferred = s->screen ? CELL_DEFER * s->d : 0;
    }
}

/* Restore a low-cost enclosure directly from the current fine-grid
 * vector. A Y coefficient at radius R/64 uses a shift of 6*j.
 * One extra grid unit covers truncating the fine error itself. */
static void depth_model(CellLevel *t, CellWork *s) {
    WordModel *m = t->model;
    const Gaussian *u = t->v;
    int d = t->degree;
    int height = (int)mpz_sizeinbase(s->count ? s->xi : s->grid_hi, 2);
    for (int j = 0; j <= d; ++j) {
        int x = (int)mpz_sizeinbase(u[j].x, 2) - 6 * j;
        int y = (int)mpz_sizeinbase(u[j].y, 2) - 6 * j;
        if (x > height) height = x;
        if (y > height) height = y;
    }
    int width = s->d <= 256 ? 40 : 38;
    int shift = height > width ? height - width : 0;
    m->shift = shift;
    m->error = 2 * (d + 1) + 1 + screen_word(s->err, shift, s);
    m->degree = 0;
    for (int j = 0; j <= d; ++j) {
        m->v[j] = (CellWord){screen_word(u[j].x, shift + 6 * j, s),
                             screen_word(u[j].y, shift + 6 * j, s)};
        if (m->v[j].re || m->v[j].im) m->degree = j;
    }
}

static int depth_screen(DepthWork *w, CellLevel *here, int level) {
    CellWork *s = w->s;
    int test = screen_cell(here - 1, here, level, s);
    if (test == SCREEN_DROP) {
        ++s->stats[CELL_SAVED];
        return CELL_DONE;
    }
    if (test == SCREEN_LINEAR && s->grid_bits && level <= s->target &&
        cell_inside(&here->center, level, 1, s)) {
        s->w.bits = s->grid_bits;
        int ok = cell_chart_newton(here->model, &here->center, level, s);
        s->w.bits = s->p;
        if (ok < 0) return -1;
        if (ok) {
            ++s->stats[CELL_HALF];
            return ok == 2 ? CELL_COMPLETE : CELL_DONE;
        }
    }
    if (here->deferred && level < s->stop &&
        (here->model->degree < 0 || screen_resolved(here->model))) {
        --here->deferred;
        ++s->stats[CELL_LAZY];
        return CELL_SPLIT;
    }
    return -2; /* need a fine vector */
}

static int depth_traverse(CellWork *s, const unsigned char *input, int length) {
    size_t n = (size_t)s->stop + 1;
    CellLevel *rows = calloc(n, sizeof(*rows));
    int *data = malloc(2 * n * sizeof(*data));
    if (!rows || !data) {
        free(rows);
        free(data);
        return -1;
    }
    int height = s->d;
    if (s->target + 7 > height) height = s->target + 7;
    if (s->stop > height) height = s->stop;
    DepthWork w = {s,
                   rows,
                   data,
                   data + n,
                   5 * s->d + 2 * cell_log(height) + 4,
                   s->polish ? (uint64_t)128 * s->d * length : 0};
    int allocated = -1, level = 0, result = 0;
    depth_schedule(&w, length);
    CellLevel *root = rows;
    root->next = -1;
    root->exact = 1;
    root->v = cell_rows(s->d + 1);
    if (!root->v) {
        result = -1;
        goto done;
    }
    allocated = 0;
    init_pair(&root->center);
    for (int j = 0; j <= s->d; ++j) read_pair(root->v + j, input + 2 * j * s->stride, s->stride);
    if (s->screen) {
        root->model = screen_buffer(CELL_MAX);
        if (!root->model) {
            result = -1;
            goto done;
        }
        if (s->d >= 24) {
            s->source = screen_buffer(s->d);
            if (!s->source) {
                result = -1;
                goto done;
            }
            screen_source(root->v, s);
            root->model->degree = -1;
        } else
            screen_model(root, 0, s);
        if (!s->count || !s->polish || s->grid_bits > s->p || s->grid_bits < s->target + 6 ||
            !cell_prepare_chart(root->v, s))
            s->grid_bits = 0;
    }
    /* Common input is at radius four. The fine row uses radius 128. */
    for (int j = 1; j <= s->d; ++j) {
        mpz_mul_2exp(root->v[j].x, root->v[j].x, 5 * j);
        mpz_mul_2exp(root->v[j].y, root->v[j].y, 5 * j);
    }
    ++s->stats[DEPTH_FULL];
    while (level >= 0) {
        CellLevel *here = rows + level;
        if (here->next < 0) {
            ++s->stats[CELL_VISITS];
            if (s->stats[CELL_DEEPEST] < (uint64_t)level) s->stats[CELL_DEEPEST] = level;
            if (s->stats[CELL_VISITS] > 1 + ((uint64_t)s->d << 25) * (s->target + 2)) {
                result = -2;
                break;
            }
            if (cell_outside(&here->center, level, s)) {
                --level;
                continue;
            }
            int action = level && s->screen ? depth_screen(&w, here, level) : -2;
            if (action == -2) {
                depth_materialize(&w, level);
                mpz_set_ui(s->err, level + 1);
                mpz_mul_2exp(s->err, s->err, w.floor_shift);
                if (level && s->screen) depth_model(here, s);
                depth_mass(here->v, here->degree, s);
                action = s->count ? depth_count(here->v, here->degree, level, &w)
                                  : depth_select(here->v, here->degree, level, &w);
            }
            if (action == CELL_DONE) {
                --level;
                continue;
            }
            if (action == CELL_COMPLETE) break;
            if (action != CELL_SPLIT || level >= s->stop) {
                result = -2;
                break;
            }
            here->next = 0;
        }
        if (here->next == 4) {
            --level;
            continue;
        }
        int h = here->next++;
        int sx = (h & 2) ? -1 : 1, sy = (h & 1) ? -1 : 1;
        CellLevel *child = rows + (++level);
        if (level > allocated) {
            child->v = cell_rows(rows[w.anchor[level]].degree + 1);
            if (!child->v) {
                result = -1;
                break;
            }
            init_pair(&child->center);
            allocated = level;
            if (s->screen) child->model = screen_buffer(CELL_MAX);
            if (s->screen && !child->model) {
                result = -1;
                break;
            }
        }
        child->exact = 0;
        child->next = -1;
        cell_child(child->center.x, here->center.x, sx);
        cell_child(child->center.y, here->center.y, sy);
        child->sx = sx;
        child->sy = sy;
    }
done:
    for (int j = 0; j <= allocated; ++j) {
        free(rows[j].model);
        cell_release(rows[j].v, rows[w.anchor[j]].degree + 1);
        clear_pair(&rows[j].center);
    }
    free(s->source);
    free(s->wide);
    free(data);
    free(rows);
    return result;
}
#endif
