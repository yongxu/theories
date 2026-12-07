#!/usr/bin/env python3
"""Negative tamper tests for `check_finite_sample_nonlinear_discovery.py` (`-O`-safe, zero bare `assert`).

Supports both `--static-only` / `EXACT_LEAN=0` (Phase 1 offline controls) and full live
Lean kernel tamper controls (Phase 2 Heavy Slot 19).
"""
from __future__ import annotations

import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_finite_sample_nonlinear_discovery as checker  # noqa: E402


class TestFiniteSampleNonlinearDiscoveryTampers(unittest.TestCase):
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
            ("@[extern \"c_fn\"] def f : Nat := 0\n", r"extern"),
            ("@[implemented_by f] def g : Nat := 0\n", r"implemented_by"),
            ("opaque x : Nat := 0\n", r"opaque"),
            ("partial def loop (n : Nat) : Nat := loop n\n", r"partial"),
            ("def bad := skipKernelTC\n", r"skipKernelTC"),
            ("lemma bad_lem : True := trivial\n", r"lemma"),
            ("private def bad_priv : Nat := 0\n", r"private"),
            ("class BadClass where\n  x : Nat\n", r"class"),
            ("instance : Inhabited Nat := ⟨0⟩\n", r"instance"),
            ("#eval 1 + 1\n", r"#eval"),
            ("#reduce 1 + 1\n", r"#reduce"),
            ("#exit\n", r"#exit"),
            ("set_option warningAsError false\n", r"set_option"),
            ("theorem badHave : True := by\n  have _ := trivial\n  exact trivial\n", r"have"),
            ("run_cmd IO.println \"hi\"\n", r"run_cmd"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_comment_masking_and_unclosed(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadMask.lean"
            p.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "Unclosed.lean"
            p2.write_text("/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

            p3 = Path(td) / "UnclosedStr.lean"
            p3.write_text("def s : String := \"unclosed\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed string literal"):
                checker.scan_source(p3, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_char_literal_positive_control(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "CharLitOk.lean"
            p.write_text(
                "def qChar : Char := '\"'\n"
                "theorem afterChar : True := trivial\n",
                encoding="utf-8",
            )
            checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_05_rejects_forbidden_imports(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadL1Mathlib.lean"
            p1.write_text("import\n  Mathlib.Data.Real.Basic\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p1u = Path(td) / "BadL1Univ.lean"
            p1u.write_text("import UniversalKernel.Base\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'UniversalKernel\.Base'"):
                checker.scan_source(p1u, checker.CORE_FORBIDDEN_IMPORTS)

            p1q = Path(td) / "BadL1Qol.lean"
            p1q.write_text("import QuantumOperatorLayer\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer'"):
                checker.scan_source(p1q, checker.CORE_FORBIDDEN_IMPORTS)

            p2u = Path(td) / "BadL2Univ.lean"
            p2u.write_text("import UniversalKernel\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'UniversalKernel'"):
                checker.scan_source(p2u, checker.PHASE_FORBIDDEN_IMPORTS)

            p2q = Path(td) / "BadL2Qol.lean"
            p2q.write_text("import QuantumOperatorLayer.Core\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer\.Core'"):
                checker.scan_source(p2q, checker.PHASE_FORBIDDEN_IMPORTS)

    def test_06_rejects_gate3c_firewall_and_market_words_and_path_leak(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p_fw = Path(td) / "BadFirewall.lean"
            p_fw.write_text("theorem bad_Firewall_thm : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 3c 'firewall'"):
                checker.scan_source(p_fw, checker.CORE_FORBIDDEN_IMPORTS)

            p_mkt = Path(td) / "BadMarket.lean"
            p_mkt.write_text("def probeCostBound : Nat := 1\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"MARKET_WORDS"):
                checker.scan_source(p_mkt, checker.CORE_FORBIDDEN_IMPORTS)

            p_mkt2 = Path(td) / "BadBudget.lean"
            p_mkt2.write_text("structure ReserveBudgetConfig : Type where\n  n : Nat\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"MARKET_WORDS"):
                checker.scan_source(p_mkt2, checker.CORE_FORBIDDEN_IMPORTS)

            p_leak = Path(td) / "BadPath.lean"
            leak_str = "/" + "Users" + "/alice/secret\n"
            p_leak.write_text(f"-- {leak_str}theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Absolute home path leak"):
                checker.scan_source(p_leak, checker.CORE_FORBIDDEN_IMPORTS)

    def test_07_rejects_gate2_underscore_premise(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadGate2.lean"
            p.write_text("theorem bad_unused (_hUnused : True) : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 2 underscore premise"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_08_compiler_helper_classification_and_gate4_scope(self) -> None:
        self.assertFalse(checker.is_compiler_helper("FiniteSampleNonlinearDiscovery.sneaky", "theorem", False, False))
        self.assertFalse(
            checker.is_compiler_helper(
                "FiniteSampleNonlinearDiscovery.FourWayPhaseParams.mk.injEq", "theorem", True, True
            )
        )
        self.assertFalse(
            checker.is_compiler_helper("FiniteSampleNonlinearDiscovery.foo._proof_1", "theorem", True, False)
        )
        self.assertTrue(
            checker.is_compiler_helper(
                "FiniteSampleNonlinearDiscovery.FourWayPhaseParams.mk.injEq", "theorem", False, True
            )
        )
        self.assertGreaterEqual(len(checker.SCOPE), 80)
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", checker.SCOPE)

    def test_09_rejects_admit_and_linter_set_option(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadAdmit.lean"
            p1.write_text("theorem t : False := by admit\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*admit"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadLinter.lean"
            p2.write_text("set_option linter.unusedVariables false\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*set_option"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_10_rejects_propext_leak_in_l1(self) -> None:
        if os.environ.get("EXACT_LEAN") == "0":
            self.skipTest("Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2")
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "PropextLeak.lean"
            p.write_text(
                "theorem leak : (True ∧ True) = True := propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms \['propext'\] on authored theorem leak"):
                checker.compile_and_audit_module(
                    p,
                    "PropextLeak",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"leak"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_11_rejects_custom_axiom_in_l2(self) -> None:
        if os.environ.get("EXACT_LEAN") == "0":
            self.skipTest("Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2")
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "CustomAx.lean"
            p.write_text(
                "axiom bogusAx : False\ntheorem bogus : False := bogusAx\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.compile_and_audit_module(
                    p,
                    "CustomAx",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"bogus"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_12_rejects_missing_expected_theorem(self) -> None:
        if os.environ.get("EXACT_LEAN") == "0":
            self.skipTest("Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2")
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*finite_sample_discovery_master_synthesis"):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "finite_sample_discovery_master_synthesis"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_13_rejects_unused_prop_premise_in_kernel(self) -> None:
        if os.environ.get("EXACT_LEAN") == "0":
            self.skipTest("Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2")
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "UnusedPremise.lean"
            p.write_text(
                "theorem sneakyUnused (_unusedPrem : True) : True := trivial\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"unused theorem premise"):
                checker.compile_and_audit_module(
                    p,
                    "UnusedPremise",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"sneakyUnused"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_14_rejects_warning_under_warning_as_error(self) -> None:
        if os.environ.get("EXACT_LEAN") == "0":
            self.skipTest("Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2")
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "WarnUnused.lean"
            p.write_text(
                "theorem warnUnused (x : Nat) : True := trivial\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Compile failed"):
                checker.compile_and_audit_module(
                    p,
                    "WarnUnused",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"warnUnused"}),
                )


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(add_help=False)
    ap.add_argument("--static-only", action="store_true")
    known, rest = ap.parse_known_args()
    if known.static_only:
        os.environ["EXACT_LEAN"] = "0"
    unittest.main(argv=[sys.argv[0], *rest])
