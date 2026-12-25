"""Optional GPU for the 80 central Taylor rows only. Imported on demand."""
import ctypes as ct
from pathlib import Path
from threading import local

import numpy as np
import pyopencl as cl

_P = ct.POINTER(ct.c_double)
_CALLBACK = ct.CFUNCTYPE(ct.c_int, ct.c_int, ct.c_int, ct.c_int, ct.c_int, ct.c_double, _P, _P, _P)
_cache = local()


def grid(index):
    if getattr(_cache, "index", None) != index:
        try:
            devices = [
                d
                for p in cl.get_platforms()
                for d in p.get_devices(cl.device_type.GPU)
                if d.double_fp_config
            ]
            if index >= len(devices):
                raise RuntimeError("no such double-precision GPU")
            _cache.active = Grid(devices[index])
            _cache.index = index
        except cl.Error as exc:
            raise RuntimeError(str(exc)) from exc
    _cache.active.error = ""
    return _cache.active


class Grid:
    def __init__(self, device):
        self.name = device.name
        self.ctx = cl.Context([device])
        self.queue = cl.CommandQueue(self.ctx)
        program = cl.Program(self.ctx, Path(__file__).with_name("grid.cl").read_text()).build()
        self.fold, self.stage, self.unpack = program.fold, program.stage, program.unpack
        f = np.ones(80)
        for i in range(1, 80):
            f[i] = f[i - 1] / i
        self.factor = cl.Buffer(
            self.ctx, cl.mem_flags.READ_ONLY | cl.mem_flags.COPY_HOST_PTR, hostbuf=f
        )
        self.callback = _CALLBACK(self.call)
        self.error = ""

    def call(self, n, size, real, center, half, coeff, twiddle, table):
        # All three pointers belong to C only during this synchronous call.
        try:

            def view(ptr, length):
                return np.ctypeslib.as_array(ptr, (2 * length,)).view(np.complex128)

            if not table:
                self.pending = self.submit(
                    view(coeff, n + 1), view(twiddle, size), bool(real), center, half
                )
            else:
                buf, self.pending = self.pending, None
                target = view(table, 80 * (size // 2 + 1 if real else size))
                cl.enqueue_copy(self.queue, target, buf, is_blocking=True)
            return 1
        except Exception as exc:
            # A partially filled table is never consumed. Recompute it on CPU.
            self.error = str(exc)
            return 0

    def submit(self, a, w, real, center, half):
        size, n = len(w), len(a) - 1
        width = 40 if real else 80
        length = size // 2 + 1 if real else size
        if size < 16 or size & (size - 1):
            raise ValueError("invalid grid")
        f = cl.mem_flags
        v = cl.Buffer(self.ctx, f.READ_ONLY | f.COPY_HOST_PTR, hostbuf=a)
        coeff = cl.Buffer(self.ctx, f.READ_ONLY | f.COPY_HOST_PTR, hostbuf=w)
        cap = max(80 * length, width * size) * 16
        u, t = (cl.Buffer(self.ctx, f.READ_WRITE, cap) for _ in range(2))
        q, I = self.queue, np.int32
        self.fold(
            q,
            (size, width // 8),
            None,
            v,
            u,
            self.factor,
            I(n),
            I(size),
            I(real),
            I(center),
            np.float64(half),
        )
        h = 1
        while h < size:
            r = min(8, size // h)
            self.stage(q, (size // r, width), None, u, t, coeff, I(size), I(h), I(r))
            u, t = t, u
            h *= r
        self.unpack(q, ((length + 15) // 16 * 16, 80), (16, 16), u, t, I(size), I(real))
        q.flush()
        return t
