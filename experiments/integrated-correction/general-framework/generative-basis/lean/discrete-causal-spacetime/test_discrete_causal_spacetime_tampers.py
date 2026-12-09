#!/usr/bin/env python3
"""Negative tamper tests for `check_discrete_causal_spacetime.py` (`-B -O`-safe, zero bare `assert`)."""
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

import check_discrete_causal_spacetime as checker  # noqa: E402


class TestDiscreteCausalSpacetimeTampers(unittest.TestCase):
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

    def test_03_rejects_classical_funext_by_cases_and_lemma_in_l1(self) -> None:
        cases = [
            ("theorem bad_funext : True := by funext\n", r"funext"),
            ("theorem bad_cases : True := by by_cases h : True\n", r"by_cases"),
            ("theorem bad_classical : True := Classical.em True |>.elim (fun _ => trivial) (fun _ => trivial)\n", r"Classical"),
            ("lemma bad_lemma : True := trivial\n", r"lemma"),
            ("private def bad_priv : Nat := 0\n", r"private"),
            ("class BadClass (α : Type) where val : α\n", r"class"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"L1Disallowed{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_rejects_mathlib_and_forbidden_imports_in_l1(self) -> None:
        cases = [
            ("import\n  Mathlib.Data.Real.Basic\n", r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"),
            ("import UniversalKernel.Base\n", r"Forbidden import 'UniversalKernel\.Base'"),
            ("import QuantumOperatorLayer.Core\n", r"Forbidden import 'QuantumOperatorLayer\.Core'"),
            ("import CausalMetricEquivalence.Core\n", r"Forbidden import 'CausalMetricEquivalence\.Core'"),
            ("import CausalContinuumPreGeometry.Core\n", r"Forbidden import 'CausalContinuumPreGeometry\.Core'"),
            ("import DiscreteLorentzianSplitting.Core\n", r"Forbidden import 'DiscreteLorentzianSplitting\.Core'"),
            ("import GravityAttractionBridge\n", r"Forbidden import 'GravityAttractionBridge'"),
            ("import LorentzianContinuumEmergence\n", r"Forbidden import 'LorentzianContinuumEmergence'"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"BadImport{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_05_rejects_duplicate_primitive_redefinition(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for name, src in (
                ("FiberSplit", "structure FiberSplit : Prop where dummy : True\n"),
                ("ParamIndep", "def ParamIndep : Prop := True\n"),
                ("FinitePrefix", "def FinitePrefixWall : Prop := True\n"),
            ):
                p = Path(td) / f"Bad{name}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, rf"duplicate primitive redefinition '{name}'"):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_06_rejects_line_comment_masking_block_comment_and_unclosed(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadMask.lean"
            p1.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "Unclosed.lean"
            p2.write_text("/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_07_rejects_home_path_and_anti_drift_gate_tampers(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "HomePath.lean"
            needle = "/" + "Users" + "/someone/secret\n"
            p.write_text(f"-- {needle}theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Absolute home path"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

        bad_fw_bp = [("bad/Bad.lean", "def foo_firewall_helper : Nat := 0\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3c"):
            checker.check_anti_drift_on_package(bad_fw_bp, check_expected=False)

        bad_unused = [("bad/Bad.lean", "theorem foo (_hUnused : Nat) : True := trivial\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 2"):
            checker.check_anti_drift_on_package(bad_unused, check_expected=False)

        bad_fw2 = [("bad/Bad.lean", "theorem bad_not_entails : ∀ x : Nat, x = x := fun _ => rfl\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3a"):
            checker.check_anti_drift_on_package(bad_fw2, check_expected=False)

    def test_08_rejects_gate3b_four_conjunct_tuple_theorem(self) -> None:
        bad_tuple = [
            ("bad/BadTuple.lean", "theorem bloated : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n")
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3b"):
            checker.check_anti_drift_on_package(bad_tuple, check_expected=False)

    def test_09_compiler_helper_classification(self) -> None:
        self.assertFalse(checker.is_compiler_helper("DiscreteCausalSpacetime.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("DiscreteCausalSpacetime.State.mk.injEq", "theorem", True, True))
        self.assertFalse(checker.is_compiler_helper("DiscreteCausalSpacetime.foo._proof_1", "theorem", True, False))
        self.assertTrue(checker.is_compiler_helper("DiscreteCausalSpacetime.State.mk.injEq", "theorem", False, True))

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_10_rejects_propext_leak_in_l1(self) -> None:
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
    def test_11_rejects_quot_sound_leak_in_l1(self) -> None:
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
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_12_rejects_missing_expected_theorem(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*discreteCausalSpacetimeLaw_holds"):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "discreteCausalSpacetimeLaw_holds"}),
                )

    def test_13_nonabelian_edge_phase_module_registered_and_scanned(self) -> None:
        specs = {spec["mod"]: spec for spec in checker.MODULE_SPECS}
        mod_name = "DiscreteCausalSpacetime.NonAbelianEdgeAndPhaseCancellation"
        self.assertIn(mod_name, specs)
        src_path = checker.LEAN_ROOT / specs[mod_name]["rel"]
        self.assertTrue(src_path.is_file())
        checker.scan_source(src_path, checker.CORE_FORBIDDEN_IMPORTS)
        self.assertIn(
            "DiscreteCausalSpacetime.nonabelian_edge_center_fiber_split",
            specs[mod_name]["expected"],
        )
        self.assertIn(
            "DiscreteCausalSpacetime.discreteCausalSpacetime_edge_phase_law_holds",
            specs["DiscreteCausalSpacetime"]["expected"],
        )


if __name__ == "__main__":
    unittest.main()
