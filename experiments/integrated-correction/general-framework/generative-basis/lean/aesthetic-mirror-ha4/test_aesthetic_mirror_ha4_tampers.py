#!/usr/bin/env python3
"""Negative tamper tests for `check_aesthetic_mirror_ha4.py` (`-O`-safe, zero bare `assert`)."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_aesthetic_mirror_ha4 as checker  # noqa: E402


class TestAestheticMirrorHA4Tampers(unittest.TestCase):
    def test_01_rejects_sorry_and_axiom(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadSorry.lean"
            p1.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadAxiom.lean"
            p2.write_text("axiom cheat : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_02_rejects_escape_tokens(self) -> None:
        cases = [
            ("theorem t : 1 + 1 = 2 := by native_decide\n", r"native_decide"),
            ("unsafe def f : Nat := 0\n", r"unsafe"),
            ("opaque x : Nat := 0\n", r"opaque"),
            ("partial def loop (n : Nat) : Nat := loop n\n", r"partial"),
            ("lemma bad_lem : True := trivial\n", r"lemma"),
            ("private def bad_priv : Nat := 0\n", r"private"),
            ("class BadClass where\n  x : Nat\n", r"class"),
            ("instance : Inhabited Nat := ⟨0⟩\n", r"instance"),
            ("#eval 1 + 1\n", r"#eval"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_comment_masking(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadMask.lean"
            p.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_rejects_forbidden_imports(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadL1.lean"
            p1.write_text("import\n  Mathlib.Data.Real.Basic\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadL2.lean"
            p2.write_text("import QuantumOperatorLayer\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer'"):
                checker.scan_source(p2, checker.PHASE_FORBIDDEN_IMPORTS)

            p3 = Path(td) / "BadUniv.lean"
            p3.write_text("import UniversalKernel\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'UniversalKernel'"):
                checker.scan_source(p3, checker.PHASE_FORBIDDEN_IMPORTS)


if __name__ == "__main__":
    unittest.main()
