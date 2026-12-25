/* Optional solver routing experiment. Keep the frozen proposal and
   certificate code intact. The disjoint single-root disk proposal
   cannot count an exact multiple root. Where the bounded deflation code
   finds a repeated unit factor, move on to its normal dispatch instead.
   This predicate can only skip an attempt. It never accepts a result. */
#include "product_internal.h"
#include "lift.h"
#include <math.h>
#include <stdlib.h>

int polyroots_original_forward(int n, const cpx *a, cpx *out, double tolerance,
                          PolyRootsBounds *bounds);

int polyroots_try_forward(int n, const cpx *a, cpx *out, double tolerance,
                     PolyRootsBounds *bounds) {
    if (a && out && n >= 4 && n <= 1024 && tolerance >= 0x1p-48 &&
        a[0].re != 0.0 && a[n].re != 0.0) {
        double v[1025];
        int k = 0;
        for (; k <= n; ++k) {
            if (a[k].im != 0.0 || !isfinite(a[k].re)) break;
            v[k] = a[k].re;
        }
        if (k > n) {
            int count = 0;
            double *q = polyroots_deflate_exact(n, v, out, &count);
            if (q) {
                free(q);
                return 0;
            }
        }
    }
    return polyroots_original_forward(n,a,out,tolerance,bounds);
}
