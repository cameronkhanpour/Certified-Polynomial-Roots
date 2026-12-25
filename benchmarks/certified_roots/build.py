"""Build the optional OpenMP proposal and certificate without modifying the serial sources."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def main():
    cc = os.environ.get("CC", "gcc")
    target = ROOT / "build"
    target.mkdir(exist_ok=True)
    windows = sys.platform == "win32"
    suffix = "dll" if windows else "dylib" if sys.platform == "darwin" else "so"
    flags = ["-std=c99", "-O3", "-march=native", "-Wall", "-Wextra", "-fopenmp"]
    if not windows:
        flags.append("-fPIC")
    elif subprocess.check_output([cc, "-dumpversion"], text=True).split(".")[0].strip() == "13":
        flags.extend(["-mmove-max=128", "-mstore-max=128"])
    with tempfile.TemporaryDirectory(dir=target) as name:
        tmp = Path(name)
        out = tmp / ("certified_roots." + suffix)
        # Both OpenMP objects are private. Keep explicit fused arithmetic
        # in the verifier and disable implicit contraction there.
        link = [
            "benchmarks/select_graded.c",
            "benchmarks/sweep_power.c",
            "benchmarks/unit_grid.c",
            "src/packed_check.c",
            "src/separated.c",
            "src/integer_disks.c",
            "src/forward_polish.c",
            "src/polyroots.c",
            "src/tropical_split.c",
            "src/lift.c",
            "src/ms_amvw.c",
            "src/amvw_baseline.c",
            "src/compensated.c",
        ]
        serial = [f for f in flags if f != "-fopenmp"]
        obj = tmp / "sweep.o"
        subprocess.run(
            [
                cc,
                *flags,
                "-DPOLYROOTS_SWEEP",
                "-Isrc",
                "-Ibenchmarks",
                "-Ibenchmarks/certified_roots",
                "-o",
                str(obj),
                "-c",
                "benchmarks/sweep_trial.c",
            ],
            cwd=ROOT,
            check=True,
        )
        cert = tmp / "cert.o"
        subprocess.run(
            [
                cc,
                *flags,
                "-ffp-contract=off",
                "-DPOLYROOTS_PRODUCT",
                "-Isrc",
                "-Ibenchmarks",
                "-Ibenchmarks/certified_roots",
                "-o",
                str(cert),
                "-c",
                "benchmarks/certified_roots/accept.c",
            ],
            cwd=ROOT,
            check=True,
        )
        subprocess.run(
            [
                cc,
                *serial,
                "-Isrc",
                "-shared",
                "-o",
                str(out),
                str(obj),
                str(cert),
                *link,
                "-lgmp",
                "-lm",
                "-lgomp",
            ],
            cwd=ROOT,
            check=True,
        )
        out.replace(target / out.name)
        print("Built", target / out.name)


if __name__ == "__main__":
    main()
