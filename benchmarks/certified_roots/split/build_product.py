"""Build the tight or interleaved product check from the shared headers."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from ..build import ROOT

HERE = Path(__file__).resolve().parent


def build(name=None, extra_flags=(), *, kernel="tight"):
    if kernel not in ("tight", "interleave"):
        raise ValueError("unknown product kernel")
    if name is None:
        name = "certified_roots_" + kernel
    target = ROOT / "build"
    target.mkdir(exist_ok=True)
    windows = sys.platform == "win32"
    suffix = "dll" if windows else "dylib" if sys.platform == "darwin" else "so"
    flags = [
        os.environ.get("CC", "gcc"),
        "-std=c11",
        "-O3",
        "-march=native",
        "-Wall",
        "-Wextra",
        "-Wno-unused-function",
        "-ffp-contract=off",
        "-fopenmp",
        "-shared",
    ]
    if windows:
        flags.extend(["-static", "-mmove-max=128", "-mstore-max=128"])
    else:
        flags.append("-fPIC")
    with TemporaryDirectory(dir=target) as home:
        temp = Path(home)
        out = temp / ("certified_roots_" + kernel + "." + suffix)
        subprocess.run(
            [
                *flags,
                *extra_flags,
                "-DPOLYROOTS_PRODUCT",
                "-DPOLYROOTS_ORDER_ONLY",
                "-DPOLYROOTS_" + kernel.upper(),
                "-Isrc",
                "-Ibenchmarks",
                "-Ibenchmarks/certified_roots",
                str(HERE / (kernel + ".c")),
                "-o",
                str(out),
                *(["-lgomp", "-ldl"] if windows else ["-lm"]),
            ],
            cwd=ROOT,
            check=True,
        )
        dst = target / (name + "." + suffix)
        out.replace(dst)
        print("Built", dst)


if __name__ == "__main__":
    build()
