#!/usr/bin/env python3
"""Negative tamper tests for `check_affective_attractors.py` (`-O`-safe, zero bare `assert`)."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_affective_attractors as checker  # noqa: E402


class TestAffectiveAttractorsTampers(unittest.TestCase):
    def test_1_rejects_sorry_token(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadSorry.lean"
            p.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_2_rejects_private_axiom_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadAxiom.lean"
            p1.write_text("private axiom cheat : False\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadNative.lean"
            p2.write_text("theorem t : 1 + 1 = 2 := by native_decide\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_3_rejects_line_comment_masking_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadCommentMask.lean"
            p.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_4_rejects_forbidden_core_mathlib_import(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadImport.lean"
            p.write_text("import\n  Mathlib.Data.Real.Basic\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_5_rejects_propext_in_zero_axiom_core(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "PropextLeak.lean"
            p.write_text(
                "theorem leak : (True ∧ True) = True := propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.compile_and_audit_module(
                    p,
                    "PropextLeak",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"leak"}),
                )

    def test_6_rejects_missing_expected_theorem(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "missingTheorem"}),
                )

    def test_7_rejects_unclosed_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Unclosed.lean"
            p.write_text("/- unclosed comment\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)


if __name__ == "__main__":
    unittest.main()
