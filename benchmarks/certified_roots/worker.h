/* Only the speculative sweep uses OpenMP. All device calls originate
 * from the calling thread, outside the parallel sections. */
#include <omp.h>
typedef int (*BaselineGrid)(int, int, int, int, double, const cpx *, const cpx *, cpx *);
static _Thread_local BaselineGrid certified_roots_grid;
static _Thread_local int certified_roots_device_grids;
