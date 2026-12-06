#!/usr/bin/env python3
"""Negative tamper tests for `check_reflexive_epistemic_game.py` (`-B -O`-safe, zero bare `assert`).

Verifies 12 distinct negative controls (both static lexical/anti-drift scanners and live Lean
kernel environment audits) with 0 skipped tests under normal execution.
"""
from __future__ import annotations

import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_reflexive_epistemic_game as checker  # noqa: E402


class TestReflexiveEpistemicGameTampers(unittest.TestCase):
    def test_01_rejects_sorry_and_admit_tokens(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadSorry.lean"
            p1.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadAdmit.lean"
            p2.write_text("theorem t : True := by admit\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*admit"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_02_rejects_escape_tokens_and_classical(self) -> None:
        cases = [
            ("axiom cheat : False\n", r"axiom"),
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
            ("theorem bad_funext : True := by funext\n", r"funext"),
            ("theorem bad_cases : True := by by_cases h : True\n", r"by_cases"),
            ("theorem bad_classical : True := Classical.em True |>.elim (fun _ => trivial) (fun _ => trivial)\n", r"Classical"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_comment_masking_and_unclosed(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadMask.lean"
            p1.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "Unclosed.lean"
            p2.write_text("/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

            p3 = Path(td) / "UnclosedStr.lean"
            p3.write_text('def s : String := "unclosed\n', encoding="utf-8")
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

    def test_05_rejects_forbidden_imports_in_l1(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadMathlib.lean"
            p1.write_text("import\n  Mathlib.Data.Real.Basic\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadUniversal.lean"
            p2.write_text("import UniversalKernel.Base\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'UniversalKernel\.Base'"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

            p3 = Path(td) / "BadQuantum.lean"
            p3.write_text("import QuantumOperatorLayer\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer'"):
                checker.scan_source(p3, checker.CORE_FORBIDDEN_IMPORTS)

    def test_06_rejects_gate3c_firewall_market_words_and_path_leak(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p_fw = Path(td) / "BadFirewall.lean"
            p_fw.write_text("theorem bad_Firewall_thm : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 3c 'firewall'"):
                checker.scan_source(p_fw, checker.CORE_FORBIDDEN_IMPORTS)

            p_mkt = Path(td) / "BadMarket.lean"
            p_mkt.write_text("def probeCostBound : Nat := 1\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"MARKET_WORDS"):
                checker.scan_source(p_mkt, checker.CORE_FORBIDDEN_IMPORTS)

            p_leak = Path(td) / "BadPath.lean"
            leak_str = "/" + "Users" + "/alice/secret\n"
            p_leak.write_text(f"-- {leak_str}theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Absolute home path leak"):
                checker.scan_source(p_leak, checker.CORE_FORBIDDEN_IMPORTS)

    def test_07_rejects_gate2_gate3a_and_gate3b_violations(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p_g2 = Path(td) / "BadGate2.lean"
            p_g2.write_text("theorem bad_unused (_hUnused : True) : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 2 underscore premise"):
                checker.scan_source(p_g2, checker.CORE_FORBIDDEN_IMPORTS)

        bad_fw_bp = [("bad/Bad.lean", "def foo_firewall_helper : Nat := 0\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3c"):
            checker.check_anti_drift_on_package(bad_fw_bp)

        bad_unused = [("bad/Bad.lean", "theorem foo (_hUnused : Nat) : True := trivial\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 2"):
            checker.check_anti_drift_on_package(bad_unused)

        bad_fw2 = [("bad/BadFW2.lean", "theorem empty_not_entails (n : Nat) : n = n := rfl\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3a"):
            checker.check_anti_drift_on_package(bad_fw2)

        bad_tuple = [
            ("bad/BadTuple.lean", "theorem bloated : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n")
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3b"):
            checker.check_anti_drift_on_package(bad_tuple)

    def test_08_compiler_helper_classification_and_gate4_scope(self) -> None:
        self.assertFalse(checker.is_compiler_helper("ReflexiveEpistemicGame.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("ReflexiveEpistemicGame.HMState.mk.injEq", "theorem", True, True))
        self.assertFalse(checker.is_compiler_helper("ReflexiveEpistemicGame.foo._proof_1", "theorem", True, False))
        self.assertTrue(checker.is_compiler_helper("ReflexiveEpistemicGame.HMState.mk.injEq", "theorem", False, True))
        self.assertGreaterEqual(len(checker.SCOPE), 80)
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", checker.SCOPE)

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_09_rejects_propext_leak_in_l1(self) -> None:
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
    def test_10_rejects_quot_sound_leak_in_l1(self) -> None:
        if os.environ.get("EXACT_LEAN") == "0":
            self.skipTest("Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2")
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "QuotLeak.lean"
            p.write_text(
                "def trivRel : Nat → Nat → Prop := fun _ _ => True\n"
                "theorem qleak : Quot.mk trivRel 0 = Quot.mk trivRel 1 := Quot.sound trivial\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms \['Quot\.sound'\] on authored theorem qleak"):
                checker.compile_and_audit_module(
                    p,
                    "QuotLeak",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"qleak"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_11_rejects_missing_expected_theorem(self) -> None:
        if os.environ.get("EXACT_LEAN") == "0":
            self.skipTest("Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2")
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(
                RuntimeError,
                r"Expected theorems missing.*reflexive_epistemic_game_master_synthesis",
            ):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "reflexive_epistemic_game_master_synthesis"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_12_rejects_unused_prop_premise_in_kernel(self) -> None:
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


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(add_help=False)
    ap.add_argument("--static-only", action="store_true")
    known, rest = ap.parse_known_args()
    if known.static_only:
        os.environ["EXACT_LEAN"] = "0"
    unittest.main(argv=[sys.argv[0], *rest])
