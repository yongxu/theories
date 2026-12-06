#!/usr/bin/env python3
"""Negative tamper tests for `check_intersubjective_scope_widening.py` (`-B -O`-safe, zero bare `assert`)."""
from __future__ import annotations

import ast
import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_intersubjective_scope_widening as checker  # noqa: E402


class TestIntersubjectiveScopeWideningTampers(unittest.TestCase):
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

    def test_02_rejects_axiom_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadAxiom.lean"
            p1.write_text("axiom cheat : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadNative.lean"
            p2.write_text("theorem t : 1 + 1 = 2 := by native_decide\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*native_decide"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_classical_funext_by_cases_private_and_lemma_in_l1(self) -> None:
        cases = [
            ("theorem bad_funext : True := by funext\n", r"funext"),
            ("theorem bad_cases : True := by by_cases h : True\n", r"by_cases"),
            ("theorem bad_classical : True := Classical.em True |>.elim (fun _ => trivial) (fun _ => trivial)\n", r"Classical"),
            ("lemma bad_lemma : True := trivial\n", r"lemma"),
            ("private theorem bad_private : True := trivial\n", r"private"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"L1Disallowed{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_rejects_mathlib_universal_and_quantum_imports_in_l1(self) -> None:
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

    def test_05_rejects_line_comment_masking_block_comment_and_unclosed(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadMask.lean"
            p1.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "Unclosed.lean"
            p2.write_text("/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_06_rejects_bare_assert_in_python_hygiene(self) -> None:
        bad_py = "def f(x: int) -> None:\n    assert x > 0\n"
        tree = ast.parse(bad_py)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(asserts), 1)
        with self.assertRaisesRegex(RuntimeError, r"Bare assert"):
            checker.require(not asserts, "Bare assert found in synthetic tamper")

    def test_07_rejects_home_path_and_gate2_unused_underscore_premise(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "HomePath.lean"
            needle = "/" + "Users" + "/someone/secret\n"
            p.write_text(f"-- {needle}theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Absolute home path"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

        bad_unused = [("bad/Bad.lean", "theorem foo (_hUnused : Nat) : True := trivial\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 2"):
            checker.check_anti_drift_on_package(bad_unused)

    def test_08_rejects_gate3a_empty_firewall(self) -> None:
        bad_fw_empty = [
            ("bad/BadFw.lean", "theorem sneaky_never_entails_bad : True := trivial\n")
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3a"):
            checker.check_anti_drift_on_package(bad_fw_empty)

        bad_fw_prim = [
            ("bad/BadFwPrim.lean", "theorem bad_not_entails_prim (n : Nat) : n = n := rfl\n")
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3a"):
            checker.check_anti_drift_on_package(bad_fw_prim)

    def test_09_rejects_gate3b_four_conjunct_tuple_theorem(self) -> None:
        bad_tuple = [
            ("bad/BadTuple.lean", "theorem bloated : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n")
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3b"):
            checker.check_anti_drift_on_package(bad_tuple)

    def test_10_rejects_gate3c_firewall_boilerplate_decl(self) -> None:
        bad_fw_bp = [("bad/Bad.lean", "def foo_firewall_helper : Nat := 0\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3c"):
            checker.check_anti_drift_on_package(bad_fw_bp)

    def test_11_compiler_helper_classification(self) -> None:
        self.assertFalse(checker.is_compiler_helper("IntersubjectiveScopeWidening.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("IntersubjectiveScopeWidening.Party.mk.injEq", "theorem", True, True))
        self.assertFalse(checker.is_compiler_helper("IntersubjectiveScopeWidening.foo._proof_1", "theorem", True, False))
        self.assertTrue(checker.is_compiler_helper("IntersubjectiveScopeWidening.Party.mk.injEq", "theorem", False, True))

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_12_rejects_propext_leak_in_l1(self) -> None:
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
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_13_rejects_quot_sound_leak_and_missing_expected_theorem(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "QuotLeak.lean"
            p1.write_text(
                "def trivRel : Nat → Nat → Prop := fun _ _ => True\n"
                "theorem qleak : Quot.mk trivRel 0 = Quot.mk trivRel 1 := Quot.sound trivial\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms \['Quot\.sound'\] on authored theorem qleak"):
                checker.compile_and_audit_module(
                    p1,
                    "QuotLeak",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"qleak"}),
                )

            p2 = Path(td) / "MissingThm.lean"
            p2.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*intersubjective_coformation_never_entails_unrestricted"):
                checker.compile_and_audit_module(
                    p2,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "intersubjective_coformation_never_entails_unrestricted"}),
                )

    def test_14_rejects_unified_coscope_bridge_broken_or_unregistered_axiom(self) -> None:
        bridge = checker.LEAN_ROOT / "intersubjective-scope-widening/IntersubjectiveScopeWidening/UnifiedCoScopeBridge.lean"
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            mutated = Path(td) / "UnifiedCoScopeBridgeTamper.lean"
            mutated.write_text(
                bridge.read_text(encoding="utf-8") + "\naxiom wm5_tamper_cheat : False\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(mutated, checker.CORE_FORBIDDEN_IMPORTS)


if __name__ == "__main__":
    unittest.main()
