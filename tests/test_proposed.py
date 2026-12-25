"""Scale certificate, recovery and exact small reconstructions."""
from pathlib import Path
from types import SimpleNamespace
import sys
import unittest
from unittest.mock import patch

import numpy as np
from flint import acb, arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from recovery import polynomial
from certified_roots import proposed
from certified_roots.proposed_audit import reconstruct
from certified_roots.split import compact, tiles
from uniform_rows import _library

BUILT = compact._PAIRED_LIBRARY.is_file() and tiles._SPARE_LIBRARY.is_file()


class TestProposed(unittest.TestCase):
    def test_joint_disk_bound(self):
        # Each of these cases has exact dyadic displacements, including
        # collisions, zero roots, widely varying magnitudes and complex phases.
        with ctx.workprec(320):
            from flint import acb_poly

            for roots in (
                [1, 1, 1, -1, -1, 1j],
                [0, 0, 2, -1j, 1j, 2**-16, 2**16],
                [complex(j, j % 4) for j in range(-7, 9)],
            ):
                n = len(roots)
                r = list(map(acb, roots))
                delta = [acb((j - 3) * 2.0**-18, (j % 5) * 2.0**-18) for j in range(n)]
                q = [z * (1 + d) for z, d in zip(r, delta)]
                g = (sum(abs(d) ** 2 for d in delta) * (n * (n + 1) // 2)).sqrt()
                bound = g / (1 - 2 * g)
                a = acb_poly.from_roots(r)
                e = acb_poly.from_roots(q) - a
                for radius in (2.0**-25, 0.5, 1.0, 2.0, 2.0**25):

                    def masses(p):
                        return sorted(
                            [abs(p[j]) * arb(radius) ** j for j in range(n + 1)],
                            key=float,
                            reverse=True,
                        )

                    base, error = arb(0), arb(0)
                    for x, y in zip(masses(a), masses(e)):
                        base += x
                        error += y
                        self.assertTrue(error <= bound * base)

    def test_discount(self):
        rng = np.random.default_rng(121)
        for n in (1, 2, 3, 4, 7, 8, 15, 16, 17, 255, 256):
            for complex_row in (False, True):
                a = rng.normal(size=n + 1)
                if complex_row:
                    a = a + 1j * rng.normal(size=n + 1)
                k = proposed.transfer_factor(a)
                self.assertTrue(1 <= k <= n)
                if k < n:
                    with ctx.workprec(200):
                        x = [abs(acb(complex(z))) for z in a]
                        for v in (x, x[::-1]):
                            s = arb(0)
                            for j, y in enumerate(v):
                                s += y
                                self.assertTrue(k * s >= (j + 1) * max(x))

    def test_extremes(self):
        for z in (2.0**-1074, 2.0**-1022, 1.0, 2.0**1023):
            c = np.full(4097, complex(z, -z))
            self.assertLessEqual(proposed.transfer_factor(c), 4)
        a = np.ones(40)
        a[0] = 2.0**-1074
        self.assertEqual(proposed.transfer_factor(a), 39)
        a[0] = 0
        self.assertEqual(proposed.transfer_factor(a), 39)

    def test_anchor(self):
        with ctx.workprec(250):
            for z in (1, -2, 1e308, 1e-309, 1 + 2j, 0.25j, -7 - 3j):
                h = proposed._anchor(z)
                m = arb(max(abs(complex(z).real), abs(complex(z).imag)))
                self.assertTrue(arb((1, h)) <= m**32 < arb((1, h + 1)))

    def test_bad_row_declined(self):
        c = np.ones(1025)
        upper = np.zeros(1025)
        upper[0] = 1.0
        data = SimpleNamespace(upper=upper, floors=np.zeros(1025, dtype=int))
        self.assertGreater(proposed._transport(c, data, 1e-10), 1e-10)
        data.upper[0] = float("nan")
        self.assertGreater(proposed._transport(c, data, 1e-10), 1e-10)

    def test_adjacent_promotion_and_rejection(self):
        from five_stage import FiveStageResult

        a = np.zeros(16385)
        a[[0, -1]] = 1
        report = SimpleNamespace(adjacent=1e-10)
        candidate = FiveStageResult(np.ones(16384), 1e-12, 1e-12, "accelerated", "packed-192", report)
        result = proposed._promote(a, candidate, 1e-10)
        self.assertEqual(result.proof, "adjacent")
        self.assertIs(result.roots, candidate.roots)
        self.assertEqual(result.uniform, 1e-10)
        for invalid in (float("nan"), float("inf"), -1., np.nextafter(1e-10, 1.)):
            report.adjacent = invalid
            self.assertIsNone(proposed._promote(a, candidate, 1e-10))
        report.adjacent = 1e-11
        candidate.exponents = np.ones(16384, dtype=int)
        self.assertIsNone(proposed._promote(a, candidate, 1e-10))
        candidate.exponents = None
        del report.adjacent
        self.assertIsNone(proposed._promote(a, candidate, 1e-10))

    def test_adjacent_request_scoped_to_trial(self):
        from dyadic_solver import _request_adjacent

        for enabled in (True, False):
            def decline(*args, **kwargs):
                self.assertIs(_request_adjacent.get(), enabled)
                raise ArithmeticError("interrupted solve")

            with patch("certified_roots.split.solve", side_effect=decline):
                with self.assertRaisesRegex(ArithmeticError, "interrupted solve"):
                    proposed.solve(np.ones(4097), adjacent=enabled)
            self.assertFalse(_request_adjacent.get())

    def test_small(self):
        for a in (
            np.array([1.0]),
            np.array([0.0, 0.0, 1.0]),
            polynomial("real", 64, 70),
            polynomial("complex", 96, 629),
        ):
            r = proposed.solve(a)
            self.assertTrue(0 <= r.uniform <= 1e-10)
            self.assertEqual(len(r.roots), len(a) - 1)
            if a.size > 4:
                reconstruct(a, r, True)

    def test_integer_schedule(self):
        for a in (np.array([0.0, -1.0, 0.0, 1.0]), np.array([1.0, -2.0, 1.0])):
            r = proposed._terminal(a, 1e-10)
            self.assertEqual(len(r.roots), len(a) - 1)
            self.assertTrue(0 <= r.uniform <= 1e-10)
            reconstruct(a, r, True)

    @unittest.skipUnless(BUILT, "build the paired and short-sweep libraries")
    def test_two_limbs(self):
        c = polynomial("real", 4096, 361982)
        r = proposed.solve(c)
        self.assertEqual(r.proof, "disks")
        self.assertEqual(r.uniform, r.envelope)
        self.assertEqual(r.detail, "roots-paired")
        self.assertLess(r.uniform, 1e-10)
        self.assertGreater(r.relative, 0.0)
        reconstruct(c, r, True)
        with patch.object(proposed, "_promote", return_value=None):
            info = {}
            r = proposed.solve(c, info=info)
            self.assertEqual(info["route"], "uniform")
            self.assertLessEqual(r.uniform, 1e-10)

    @unittest.skipUnless(_library() is not None, "build solver_rows")
    def test_dynamic(self):
        for seed in (12, 14):
            c = polynomial("dynamic", 4096, seed)
            r = proposed.solve(c)
            self.assertLessEqual(r.uniform, 1e-10)
            reconstruct(c, r, True)

    def test_gap_and_corruption(self):
        a = polynomial("hybrid-5", 1024, 7)
        result = proposed.solve(a)
        self.assertEqual(result.detail, "roots-block")
        reconstruct(a, result, True)
        a[500] = 0.01
        self.assertIsNone(proposed._gap(a, 1e-10))

    def test_degree_dispatch(self):
        c = np.ones(1027)
        with patch.object(proposed, "_LIMIT", 1024), patch.object(proposed, "solve_select") as old:
            proposed.solve(c)
            self.assertTrue(old.call_args.kwargs["uniform"])
        with patch.object(proposed, "_NATIVE_LIMIT", 1024), patch.object(proposed, "_terminal") as last:
            proposed.solve(c)
            last.assert_called_once()

    def test_invalid(self):
        for a in ([], [0], [1, 0], [np.nan, 1]):
            with self.assertRaises(ValueError):
                proposed.solve(a)
        with self.assertRaises(ValueError):
            proposed.solve([1, 1], workers=0)


if __name__ == "__main__":
    unittest.main()
