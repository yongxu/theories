#!/usr/bin/env python3
"""Negative tamper & verification-contract tests for `StructuralBasis` (`-B -O`-safe, zero bare `assert`)."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_structural_basis as checker  # noqa: E402


class StructuralBasisTamperTests(unittest.TestCase):
    def setUp(self) -> None:
        self.min_gen_src = (HERE / "StructuralBasis" / "MinimalGenerators.lean").read_text(encoding="utf-8")
        self.erlangen_src = (HERE / "StructuralBasis" / "ErlangenInvariance.lean").read_text(encoding="utf-8")
        self.fiber_src = (HERE / "StructuralBasis" / "FiberPolysemy.lean").read_text(encoding="utf-8")
        self.three_tier_src = (HERE / "StructuralBasis" / "ThreeTierBoundary.lean").read_text(encoding="utf-8")

    def test_01_rejects_sorry(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperSorry.lean"
            p.write_text(self.min_gen_src + "\ntheorem t_sorry : True := sorry\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_02_rejects_custom_axiom(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperAxiom.lean"
            p.write_text(self.three_tier_src + "\naxiom cheat_ax : False\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_mathlib_import(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperMathlib.lean"
            p.write_text("import Mathlib.Data.Nat.Basic\n" + self.erlangen_src, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_rejects_operational_space_import(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperOpSpace.lean"
            p.write_text("import OperationalSpace\n" + self.fiber_src, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_05_rejects_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "TamperNativeDecide.lean"
            p.write_text(
                self.min_gen_src + "\ntheorem t_nd : (1 : Nat) = 1 := by native_decide\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_06_rejects_implemented_by_and_unsafe(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperImpl.lean"
            p1.write_text(
                self.three_tier_src + "\n@[implemented_by id] def badImpl (x : Nat) : Nat := x\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "TamperUnsafe.lean"
            p2.write_text(
                self.three_tier_src + "\nunsafe def badUnsafe (x : Nat) : Nat := x\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_07_rejects_unclosed_block_comment_and_eval(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperComment.lean"
            p1.write_text(self.fiber_src + "\n/- unclosed block comment\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "TamperEval.lean"
            p2.write_text(self.fiber_src + "\n#eval 1 + 1\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_08_compiler_helper_classification_rejects_source_ranged_theorem(self) -> None:
        self.assertFalse(
            checker.is_compiler_helper("StructuralBasis.ErlangenInvariance.MyType.mk.injEq", "theorem", True, True)
        )
        self.assertFalse(
            checker.is_compiler_helper("StructuralBasis.MinimalGenerators.core_not_independent", "theorem", False, False)
        )
        self.assertTrue(
            checker.is_compiler_helper("StructuralBasis.ThreeTierBoundary.Tier.mk", "ctor", True, True)
        )
        self.assertTrue(
            checker.is_compiler_helper("StructuralBasis.ThreeTierBoundary.Tier.rec", "recursor", False, True)
        )
        self.assertTrue(
            checker.is_compiler_helper("StructuralBasis.ErlangenInvariance.ErlangenFrame.mk.injEq", "theorem", False, True)
        )


if __name__ == "__main__":
    unittest.main()
