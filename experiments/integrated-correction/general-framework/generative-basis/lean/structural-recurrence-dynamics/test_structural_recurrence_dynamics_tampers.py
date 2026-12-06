#!/usr/bin/env python3
"""Negative tamper & anti-drift tests for `StructuralRecurrenceDynamics` (`-O`-safe, zero bare `assert`)."""
from __future__ import annotations

import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[4]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import check_structural_recurrence_dynamics as checker  # noqa: E402
from tools.research.tests import test_anti_drift_gates as gates  # noqa: E402


def _static_only() -> bool:
    return os.environ.get("SR3_L2_STATIC_ONLY") == "1"


def _extra_libs() -> list[Path]:
    raw = os.environ.get("SR3_L2_EXTRA_LIBS", "")
    extra = [Path(p) for p in raw.split(os.pathsep) if p]
    return checker.discover_lean_paths(extra)


class TestStructuralRecurrenceDynamicsStaticAndTampers(unittest.TestCase):
    def test_01_live_sources_pass_anti_drift_gates_and_static_scan(self) -> None:
        files: list[tuple[str, str]] = []
        for spec in checker.MODULE_SPECS:
            p = LEAN_ROOT / spec["rel"]
            self.assertTrue(p.is_file(), f"Missing {p}")
            checker.scan_source(
                p,
                forbidden_imports=checker.FORBIDDEN_IMPORTS,
                expected_theorems=spec["expected"],
                expect_import_only=(spec["mod"] == checker.PACKAGE),
            )
            files.append((spec["rel"], p.read_text(encoding="utf-8")))

        theorems = gates.scan_theorems(files)
        decls = gates.scan_declarations(files)
        self.assertEqual(gates.find_underscore_premises(theorems), set())
        self.assertEqual(gates.find_empty_firewall2(theorems), [])
        self.assertEqual(gates.find_tuple_conjunctions(theorems), set())
        self.assertEqual(gates.find_new_firewall_boilerplate(decls), set())

    def test_02_rejects_stale_operational_space_donsker_varadhan_import(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "StaleDV.lean"
            p.write_text(
                "-- AI-written tamper\nimport OperationalSpace.DonskerVaradhan\ntheorem t : True := trivial\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'OperationalSpace\.DonskerVaradhan'"):
                checker.scan_source(p)

    def test_03_rejects_sorry_admit_axiom_and_escapes(self) -> None:
        cases = [
            ("-- AI-written\ntheorem t : True := by sorry\n", r"Forbidden token.*sorry"),
            ("-- AI-written\ntheorem t : True := by admit\n", r"Forbidden token.*admit"),
            ("-- AI-written\naxiom cheat : False\n", r"Forbidden token.*axiom"),
            ("-- AI-written\ntheorem t : 1 + 1 = 2 := by native_decide\n", r"Forbidden token.*native_decide"),
            ("-- AI-written\nunsafe def f : Nat := 0\n", r"Forbidden token.*unsafe"),
            ("-- AI-written\nopaque x : Nat := 0\n", r"Forbidden token.*opaque"),
            ("-- AI-written\npartial def f (n : Nat) : Nat := f n\n", r"Forbidden token.*partial"),
            ("-- AI-written\n@[extern \"c_fn\"] def f : Nat := 0\n", r"Forbidden token.*extern"),
            ("-- AI-written\n@[implemented_by f] def g : Nat := 0\n", r"Forbidden token.*implemented_by"),
            ("-- AI-written\ndef bad := skipKernelTC\n", r"Forbidden token.*skipKernelTC"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p)

    def test_04_rejects_comment_masked_tamper_and_unclosed_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "Masked.lean"
            p1.write_text("-- AI-written\n-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1)

            p2 = Path(td) / "Unclosed.lean"
            p2.write_text("-- AI-written\n/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p2)

    def test_05_rejects_market_words_path_leaks_and_missing_ai_header(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "Market.lean"
            p1.write_text("-- AI-written\ntheorem budget_ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden market words"):
                checker.scan_source(p1)

            p2 = Path(td) / "PathLeak.lean"
            p2.write_text(f"-- AI-written\n-- {checker.PATH_LEAK}secret\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"absolute home-directory path leak"):
                checker.scan_source(p2)

            p3 = Path(td) / "NoHeader.lean"
            p3.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"missing AI-written provenance header"):
                checker.scan_source(p3)

    def test_06_rejects_nonempty_root_barrel_and_missing_expected_theorem(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "Barrel.lean"
            p1.write_text("-- AI-written\nimport StructuralRecurrenceDynamics.ReservePhaseTransition\ndef extra : Nat := 0\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"must contain imports only"):
                checker.scan_source(p1, expect_import_only=True)

            p2 = Path(td) / "MissingThm.lean"
            p2.write_text("-- AI-written\ntheorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing"):
                checker.scan_source(p2, expected_theorems=frozenset({"onlyOne", "bilateral_draw_renewal_phase_transition"}))

    def test_07_compiler_helper_classification(self) -> None:
        self.assertFalse(checker.is_compiler_helper("StructuralRecurrenceDynamics.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("StructuralRecurrenceDynamics.Rec.mk.injEq", "theorem", True, True))
        self.assertTrue(checker.is_compiler_helper("StructuralRecurrenceDynamics.Rec.mk.injEq", "theorem", False, True))

    def test_08_lean_kernel_rejects_custom_axiom_and_missing_theorem_when_cleared(self) -> None:
        if _static_only():
            self.skipTest("EXACT_LEAN=0 static-only mode; skipping Lean kernel tamper checks")
        lean_bin = checker.find_lean_binary()
        lean_paths = _extra_libs()
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "CustomAx.lean"
            p1.write_text("-- AI-written\naxiom bogusAx : False\ntheorem bogus : False := bogusAx\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden axiom declaration bogusAx"):
                checker.compile_and_audit_module(
                    p1,
                    "CustomAx",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"bogus"}),
                    lean_bin=lean_bin,
                    extra_lean_paths=lean_paths,
                )

            p2 = Path(td) / "MissingCompiledThm.lean"
            p2.write_text("-- AI-written\ntheorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing from environment"):
                checker.compile_and_audit_module(
                    p2,
                    "MissingCompiledThm",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "riskSensitive_margin_chain"}),
                    lean_bin=lean_bin,
                    extra_lean_paths=lean_paths,
                )


if __name__ == "__main__":
    unittest.main()
