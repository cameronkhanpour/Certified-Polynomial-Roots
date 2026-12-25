"""Unpaired solver used as the baseline in the timing comparisons."""
from select_roots import locate_select as locate, verify_select, solve_select

__all__ = ["solve", "locate", "verify"]


def solve(
    a,
    tolerance=1.0e-10,
    *,
    backend="serial",
    workers=None,
    verification_workers=None,
    device=0,
    real=False,
    uniform=False,
    info=None
):
    """Return the complete certified list. Preserve its precision and exponents.

    serial takes the unchanged default path. cpu uses an optional OpenMP
    proposal, gpu also requests an OpenCL Fourier grid. Both can fall
    back. Pass an empty dict as info to inspect the actual execution.
    workers sets the CPU team size for both the proposal and certificate.
    Set verification_workers=1 to use the original single-thread certificate.
    """
    if backend not in ("serial", "cpu", "gpu"):
        raise ValueError("backend must be 'serial', 'cpu' or 'gpu'")
    if info is not None:
        info.update(
            requested=backend, used="serial", grids=0, reason="", workers=1, verification_workers=1
        )
    if backend != "serial":
        from .parallel import attempt

        answer = attempt(
            a, tolerance, backend, workers, device, real, uniform, info, verification_workers
        )
        if answer is not None:
            return answer
    elif workers not in (None, 1) or verification_workers not in (None, 1) or device != 0:
        raise ValueError("choose cpu or gpu for parallel execution")
    return solve_select(a, tolerance, real=real, uniform=uniform)


def verify(a, roots, tolerance=1.0e-10, *, exponents=None, low=None, workers=1, info=None):
    """Check an existing list without altering it. Extra CPU workers are optional.

    If a parallel sufficient test declines, use the complete original audit
    with its one-percent separation between acceptance and rejection.
    """
    if info is not None:
        info.update(verification_workers=1)
    if workers != 1:
        from .parallel import audit, _threads

        count = _threads(workers)
        if low is None and exponents is None:
            result = audit(a, roots, tolerance, count, info)
            if result is not None:
                return result
    return verify_select(a, roots, tolerance, exponents=exponents, low=low)
