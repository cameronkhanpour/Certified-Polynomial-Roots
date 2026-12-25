"""Build the optional exact lift and the independent tile proposal library."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--enclose", action="store_true", help="also build two-limb dense refinement"
    )
    parser.add_argument(
        "--focus", action="store_true", help="also build localized Fourier refinement"
    )
    parser.add_argument("--serial", action="store_true", help="build tiles without OpenMP")
    parser.add_argument(
        "--portable", action="store_true", help="omit host-specific vector extensions"
    )
    parser.add_argument(
        "--tight", action="store_true", help="also build the tighter OpenMP verifier"
    )
    parser.add_argument(
        "--interleave", action="store_true", help="also build the interleaved OpenMP verifier"
    )
    parser.add_argument("--band", action="store_true", help="also build direct Gaussian readout")
    parser.add_argument(
        "--spectral", action="store_true", help="also build certified spectral synthesis"
    )
    parser.add_argument(
        "--compact", action="store_true", help="also build compact grids and point records"
    )
    parser.add_argument(
        "--short-sweep", action="store_true", help="also build 32-term local proposals and grids"
    )
    parser.add_argument(
        "--paired", action="store_true", help="also build shared first-side Fourier grids"
    )
    parser.add_argument("--grid-arcs", action="store_true", help="build the retained grid reader")
    parser.add_argument("--grid-table", action="store_true",
                        help="precompute the checked 60-site matrix cache")
    parser.add_argument("--grid-gmp", action="store_true",
                        help="also accelerate exact arc factor checks using GMP")
    parser.add_argument("--repair", action="store_true", help="also build the Walsh repair trial")
    parser.add_argument(
        "--lanes", action="store_true", help="also build stochastic packet kernels"
    )
    parser.add_argument("--fold", action="store_true", help="also build the Fourier quantizer")
    parser.add_argument("--schur", action="store_true", help="also build causal Schur rounding")
    parser.add_argument(
        "--cepstrum", action="store_true", help="also build the shared cluster fit"
    )
    parser.add_argument("--orbits", action="store_true", help="build the additive polygon and analytic arc kernels")
    args = parser.parse_args()
    if args.grid_gmp or args.grid_table:
        args.grid_arcs = True
    if (args.tight or args.interleave) and (args.serial or args.portable):
        parser.error("product verification requires the host OpenMP build")
    if args.tight or args.interleave:
        from .build_product import build as build_product

        for kernel in ("tight", "interleave"):
            if getattr(args, kernel):
                build_product(kernel=kernel)
    here = Path(__file__).resolve().parent
    build = here.parents[2] / "build"
    build.mkdir(exist_ok=True)
    windows = sys.platform == "win32"
    ext = "dll" if windows else "dylib" if sys.platform == "darwin" else "so"
    cc = [os.environ.get("CC", "gcc"), "-std=c11", "-O3", "-Wall", "-Wextra", "-shared"]
    cc.append("-static-libgcc" if windows else "-fPIC")

    with TemporaryDirectory(dir=build) as tmp:

        def compile(source, name, flags=(), libs=()):
            out = Path(tmp) / ("certified_roots_" + name + "." + ext)
            subprocess.run([*cc, *flags, str(here / source), "-o", str(out), *libs], check=True)
            out.replace(build / out.name)
            print("Built", build / out.name)

        if args.orbits:
            compile("orbits.c", "orbits")
            compile("arcs.c", "arcs")
            return
        compile("lift.c", "lift")
        # These flags apply only to heuristic point generation. All product
        # checks remain in the separate unpaired solver libraries.
        flags = ["-ffp-contract=fast", "-fno-math-errno"]
        if not args.portable:
            flags.append("-march=native")
        if args.grid_arcs:
            compile("grid_arcs.c", "grid_arcs", flags, [] if windows else ["-lm"])
            compile("arc_window.c", "arc_window", flags, [] if windows else ["-lm"])
            compile("arc_lift.c", "arc_lift", flags, [])
            compile("arc_strip.c", "arc_strip", flags, [])
            leaf = [f for f in flags if not f.startswith("-ffp-contract")]
            compile("arc_leaf.c", "arc_leaf", leaf + ["-ffp-contract=off"],
                    [] if windows else ["-lm"])
            compile("arc_tensor.c", "arc_tensor", leaf + ["-ffp-contract=off"],
                    [] if windows else ["-lm"])
            radial = leaf + ["-ffp-contract=off"]
            if windows:
                radial.extend(("-mmove-max=128", "-mstore-max=128"))
            compile("arc_radial.c", "arc_radial", radial, [] if windows else ["-lm"])
            if args.grid_table:
                from .arc_tensor import write_table
                table = Path(tmp) / "certified_roots_arc_tensor.table"
                write_table(table)
                table.replace(build / table.name)
                print("Built", build / table.name)
            if args.grid_gmp:
                compile("arc_fit.c", "arc_fit", leaf + ["-ffp-contract=off"],
                        ["-lgmp"] if windows else ["-lgmp", "-lm"])
        if args.cepstrum:
            compile("quotient.c", "quotient", flags, [] if windows else ["-lm"])
        if args.schur:
            compile("schur_grid.c", "schur_grid", flags, [] if windows else ["-lm"])
        if args.fold:
            extra = [v for v in flags if not v.startswith("-ffp-contract")]
            for name in ("fold", "inverse"):
                compile(
                    name + ".c", name, extra + ["-ffp-contract=off"], [] if windows else ["-lm"]
                )
        if args.grid_arcs:
            args.paired = True
        if args.paired:
            args.short_sweep = True
        if args.short_sweep:
            args.compact = True
        if args.repair:
            args.lanes = True
        if args.enclose or args.focus or args.lanes or args.band or args.spectral or args.compact:
            extra = [flag for flag in flags if not flag.startswith("-ffp-contract")]
            extra.append("-ffp-contract=off")
            if windows:
                extra.extend(("-mmove-max=128", "-mstore-max=128"))
            if not args.serial:
                extra += ["-fopenmp", "-static"] if windows else ["-fopenmp"]
            libs = ([] if args.serial else ["-lgomp", "-ldl"]) if windows else ["-lm"]
            if args.compact:
                compile("sorted_records.c", "sorted_records", extra, libs)
                compile(
                    "focus.c",
                    "compact",
                    extra + ["-DCERTIFIED_ROOTS_COMPACT", str(here / "compact.c")],
                    libs,
                )
            if args.short_sweep:
                short = extra + ["-DCERTIFIED_ROOTS_COMPACT", "-DCERTIFIED_ROOTS_SHORT_SWEEP"]
                compile("focus.c", "short_grid", short, libs)
                if args.spectral:
                    compile("focus.c", "short_spectral", short + ["-DCERTIFIED_ROOTS_SPECTRAL"], libs)
                if args.grid_arcs:
                    compile("focus.c", "arc_small", short + ["-DCERTIFIED_ROOTS_GRID_SMALL"], libs)
                    mini = [f for f in short if f not in ("-static", "-fopenmp")]
                    compile("focus.c", "arc_mini", mini + ["-DCERTIFIED_ROOTS_ARC_MINI"],
                            [] if windows else ["-lm"])
                if args.paired:
                    paired = short + ["-DCERTIFIED_ROOTS_PAIRED"]
                    compile("focus.c", "paired_grid", paired, libs)
                    if args.grid_arcs:
                        retained = paired + ["-DCERTIFIED_ROOTS_RETAINED"]
                        compile("focus.c", "arc_retained", retained, libs)
                        compile("focus.c", "arc_mixed", retained + ["-DCERTIFIED_ROOTS_ARC_MIXED"], libs)
                        from .arc_check_table import write_header
                        write_header(Path(tmp) / "arc_check_weights.h")
                        serial = [f for f in retained if f not in ("-static", "-fopenmp")]
                        local = ["-DCERTIFIED_ROOTS_ARC_LOCAL", "-I"+tmp]
                        serial = serial + ["-DCERTIFIED_ROOTS_ARC_MIXED"]
                        serial_libs = [] if windows else ["-lm"]
                        compile("focus.c", "arc_merged", serial + local, serial_libs)
                        cached = serial + ["-DCERTIFIED_ROOTS_ARC_QUICK"]
                        compile("focus.c", "arc_quick", cached, serial_libs)
                        compile("focus.c", "arc_quick_local", cached + local, serial_libs)
                        compile("focus.c", "arc_dyad", cached + ["-DCERTIFIED_ROOTS_ARC_LOCAL",
                                "-DCERTIFIED_ROOTS_ARC_DYAD"], serial_libs)
                        compile("focus.c", "arc_anchored", cached + ["-DCERTIFIED_ROOTS_ARC_LOCAL",
                                "-DCERTIFIED_ROOTS_ARC_DYAD", "-DCERTIFIED_ROOTS_ARC_CENTER_ONLY"], serial_libs)
                    if args.spectral:
                        compile("focus.c", "paired_spectral", paired + ["-DCERTIFIED_ROOTS_SPECTRAL"], libs)
                # The proposal alone permits implicit contractions.
                hints = [
                    "-ffp-contract=fast" if f.startswith("-ffp-contract") else f for f in extra
                ]
                compile("tiles.c", "short_sweep", hints + ["-DCERTIFIED_ROOTS_SHORT_SWEEP"], libs)
                compile(
                    "tiles.c", "spare_sweep",
                    hints + ["-DCERTIFIED_ROOTS_SHORT_SWEEP", "-DCERTIFIED_ROOTS_SPARE"], libs,
                )
            if args.repair:
                compile("repair.c", "repair", extra, libs)
            if args.band:
                compile("focus.c", "band", extra + ["-DCERTIFIED_ROOTS_BAND"], libs)
            if args.spectral:
                compile("focus.c", "spectral", extra + ["-DCERTIFIED_ROOTS_SPECTRAL"], libs)
            if args.lanes or args.band or args.spectral:
                compile("round_budget.c", "round_budget", extra, libs)
                compile("lanes.c", "lanes", extra, libs)
                compile("lanes.c", "byte_lanes", extra + ["-DCERTIFIED_ROOTS_BYTE"], libs)
            if args.enclose:
                compile("enclose.c", "enclose", extra, libs)
            if args.focus:
                compile("focus.c", "focus", extra, libs)
        if not args.serial:
            omp = ["-fopenmp", "-static"] if windows else ["-fopenmp"]
            libs = ["-lgomp", "-ldl"] if windows else ["-lm"]
            try:
                compile("tiles.c", "tiles", flags + omp, libs)
                return
            except subprocess.CalledProcessError:
                print("OpenMP build failed, trying serial tiles", file=sys.stderr)
        compile("tiles.c", "tiles", flags, [] if windows else ["-lm"])


if __name__ == "__main__":
    main()
