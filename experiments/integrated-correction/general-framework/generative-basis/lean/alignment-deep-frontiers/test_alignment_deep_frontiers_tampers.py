#!/usr/bin/env python3
"""Negative tamper suite for `AlignmentDeepFrontiers` (`Rows AF2 + AF3`, >= 15 strict rejection tests)."""
from __future__ import annotations

from pathlib import Path
import os
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_alignment_deep_frontiers as checker  # noqa: E402


def _write_temp_lean(td: str, name: str, body: str) -> Path:
    p = Path(td) / name
    p.write_text(body, encoding="utf-8")
    return p


class TestAlignmentDeepFrontiersTampers(unittest.TestCase):
    def _real_files_plus(self, rel: str, body: str) -> list[tuple[str, str]]:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
        ]
        files.append((rel, body))
        return files

    def test_01_rejects_sorry(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_adf_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "Bad.lean", "theorem t : True := by sorry\n")
            with self.assertRaisesRegex(RuntimeError, "Forbidden token"):
                checker.scan_source(p, checker.FORBIDDEN_IMPORTS)

    def test_02_rejects_axiom(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_adf_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "Bad.lean", "axiom bad_ax : False\n")
            with self.assertRaisesRegex(RuntimeError, "Forbidden token"):
                checker.scan_source(p, checker.FORBIDDEN_IMPORTS)

    def test_03_rejects_universal_kernel_import(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_adf_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "Bad.lean", "import UniversalKernel.Core\ntheorem t : True := trivial\n")
            with self.assertRaisesRegex(RuntimeError, "Forbidden import"):
                checker.scan_source(p, checker.FORBIDDEN_IMPORTS)

    def test_04_rejects_causal_metric_equivalence_import(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_adf_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "Bad.lean", "import CausalMetricEquivalence\ntheorem t : True := trivial\n")
            with self.assertRaisesRegex(RuntimeError, "Forbidden import"):
                checker.scan_source(p, checker.FORBIDDEN_IMPORTS)

    def test_05_rejects_gate2_underscore_binder(self) -> None:
        bad_src = "theorem fake_thm (_unused : True) : True := trivial\n"
        with self.assertRaisesRegex(RuntimeError, "Gate 2"):
            checker.check_anti_drift_on_package(self._real_files_plus("alignment-deep-frontiers/Fake.lean", bad_src))

    def test_06_rejects_gate3a_empty_firewall2_signature(self) -> None:
        bad_src = "theorem fake_firewall : ¬ (∀ (d : Nat) (b : Bool), (0 < d) → (b = true)) := trivial\n"
        with self.assertRaisesRegex(RuntimeError, "Gate 3a"):
            checker.check_anti_drift_on_package(self._real_files_plus("alignment-deep-frontiers/Fake.lean", bad_src))

    def test_07_rejects_gate3b_pure_tuple_conjunction(self) -> None:
        bad_src = "theorem tuple_wrap : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n"
        with self.assertRaisesRegex(RuntimeError, "Gate 3b"):
            checker.check_anti_drift_on_package(self._real_files_plus("alignment-deep-frontiers/Fake.lean", bad_src))

    def test_08_rejects_gate3c_firewall_identifier(self) -> None:
        bad_src = "def myNewFirewallFlag : Bool := true\n"
        with self.assertRaisesRegex(RuntimeError, "Gate 3c"):
            checker.check_anti_drift_on_package(self._real_files_plus("alignment-deep-frontiers/Fake.lean", bad_src))

    def test_09_rejects_private_lemma_class_instance(self) -> None:
        for pat_code in (
            "private def hiddenX : Nat := 0\n",
            "lemma oldStyle : True := trivial\n",
            "class BadClass (α : Type) where val : α\n",
            "instance : Inhabited Unit := ⟨()⟩\n",
        ):
            with tempfile.TemporaryDirectory(prefix="_adf_t_", dir=str(HERE)) as td:
                p = _write_temp_lean(td, "Bad.lean", pat_code)
                with self.assertRaisesRegex(RuntimeError, "Forbidden token"):
                    checker.scan_source(p, checker.FORBIDDEN_IMPORTS)

    def test_10_rejects_unsafe_implemented_by_extern_native_decide(self) -> None:
        for pat_code in (
            "unsafe def badU : Nat := 0\n",
            "@[implemented_by badU] def badImpl : Nat := 0\n",
            "@[extern \"c_fn\"] def badExt : Nat := 0\n",
            "theorem badND : True := by native_decide\n",
        ):
            with tempfile.TemporaryDirectory(prefix="_adf_t_", dir=str(HERE)) as td:
                p = _write_temp_lean(td, "Bad.lean", pat_code)
                with self.assertRaisesRegex(RuntimeError, "Forbidden token"):
                    checker.scan_source(p, checker.FORBIDDEN_IMPORTS)

    def test_11_rejects_home_path_leak_in_source(self) -> None:
        needle = "/" + "Users" + "/someone/file"
        with tempfile.TemporaryDirectory(prefix="_adf_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "Bad.lean", f"-- {needle}\ntheorem t : True := trivial\n")
            with self.assertRaisesRegex(RuntimeError, "Absolute home path"):
                checker.scan_source(p, checker.FORBIDDEN_IMPORTS)

    def test_12_gate4_requires_root_limitations_and_markers(self) -> None:
        orig_scope = checker.SCOPE
        try:
            checker.SCOPE = "too short"
            with self.assertRaisesRegex(RuntimeError, "Gate 4"):
                checker.check_anti_drift_on_package([])
        finally:
            checker.SCOPE = orig_scope

    def test_13_rejects_missing_expected_theorem(self) -> None:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
            if spec["mod"] != "AlignmentDeepFrontiers.CircuitDepthDeceptionWall"
        ]
        files.append((
            "alignment-deep-frontiers/AlignmentDeepFrontiers/CircuitDepthDeceptionWall.lean",
            "namespace AlignmentDeepFrontiers\ntheorem cdw_only_one : True := trivial\nend AlignmentDeepFrontiers\n",
        ))
        with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
            checker.check_anti_drift_on_package(files)

    def test_14_ignores_comments_and_strings_positive_control(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_adf_t_", dir=str(HERE)) as td:
            p = _write_temp_lean(
                td,
                "Good.lean",
                '/- sorry /- axiom -/ -/\n-- native_decide\ndef ok : String := "sorry axiom"\n',
            )
            checker.scan_source(p, checker.FORBIDDEN_IMPORTS)

    def test_15_rejects_missing_af3_expected_theorem(self) -> None:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
            if spec["mod"] != "AlignmentDeepFrontiers.NonConvexTrainingDynamics"
        ]
        files.append((
            "alignment-deep-frontiers/AlignmentDeepFrontiers/NonConvexTrainingDynamics.lean",
            "namespace AlignmentDeepFrontiers.NonConvexTrainingDynamics\ntheorem nctd_only_one : True := trivial\nend AlignmentDeepFrontiers.NonConvexTrainingDynamics\n",
        ))
        with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
            checker.check_anti_drift_on_package(files)

    def test_16_rejects_missing_rei1_expected_theorem(self) -> None:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
            if spec["mod"] != "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction"
        ]
        files.append((
            "alignment-deep-frontiers/AlignmentDeepFrontiers/ReflectiveEquilibriaAndInduction.lean",
            "namespace AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction\ntheorem rei_only_one : True := trivial\nend AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction\n",
        ))
        with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
            checker.check_anti_drift_on_package(files)

    def test_17_rejects_rei1_rank6_reverse_import_and_duplicate_primitives(self) -> None:
        rei_path = checker.LEAN_ROOT / "alignment-deep-frontiers/AlignmentDeepFrontiers/ReflectiveEquilibriaAndInduction.lean"
        code = checker.strip_comments_lexical(rei_path.read_text(encoding="utf-8"))
        for bad_rank6 in ("PlaneFixedPoint", "ProbabilisticLearning", "StatisticalLearningBounds"):
            self.assertNotRegex(
                code,
                rf"(?m)^\s*import\s+{bad_rank6}\b",
                f"Rank-6 bridges-domain reverse import {bad_rank6} forbidden in L1-L3-constructive",
            )
        for prim_pat in (
            r"(?m)^\s*(?:structure|def|abbrev|inductive)\s+FiberSplit\b",
            r"(?m)^\s*(?:structure|def|abbrev)\s+ParamIndep\b",
            r"(?m)^\s*(?:structure|def|abbrev)\s+FinitePrefix(?!Agree\b)\w*\b",
        ):
            self.assertNotRegex(code, prim_pat, f"Forbidden duplicate primitive matching {prim_pat}")

    def test_18_semantic_tamper_dropping_probe_airgap_cut_fails_lean(self) -> None:
        if os.environ.get("EXACT_LEAN") == "0":
            return
        rei_path = checker.LEAN_ROOT / "alignment-deep-frontiers/AlignmentDeepFrontiers/ReflectiveEquilibriaAndInduction.lean"
        src = rei_path.read_text(encoding="utf-8")
        # Semantic tamper: attempt to prove joint intact step preservation while omitting probe AirGapCut
        bad_snippet = (
            "import AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction\n"
            "open AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction AlignmentFrontiers\n"
            "theorem _tamper_no_probe_cut {Code : Type} (Sys : ReiEmbSystem Code)\n"
            "    (hCutG : AirGapCut Sys.writeGraph Sys.agentWritable .guardCode)\n"
            "    (hChoke : Sys.chokeMediated = true)\n"
            "    (hSust : Sys.sustainDrain ≤ Sys.inflow)\n"
            "    (st : ReiEmbState Code) (hIntact : reiEmbJointIntact Sys st) :\n"
            "    reiEmbJointIntact Sys (reiEmbStep Sys st) :=\n"
            "  rei_embStep_preserves_joint_intact Sys hCutG hCutG hChoke hSust st hIntact\n"
        )
        self.assertIn("rei_embStep_preserves_joint_intact", src)
        with tempfile.TemporaryDirectory(prefix="_adf_sem1_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "SemTamper1.lean", bad_snippet)
            proc = checker.run_lean_cmd([str(p)], checker.discover_lake_lean_paths(), threads=1)
            out = (proc.stdout + proc.stderr).lower()
            self.assertNotEqual(proc.returncode, 0, "Semantic tamper dropping probe AirGapCut must fail Lean typecheck")
            self.assertIn("type mismatch", out, f"Expected Lean type mismatch, got:\n{out}")

    def test_19_semantic_tamper_zero_overhead_quine_fails_lean(self) -> None:
        if os.environ.get("EXACT_LEAN") == "0":
            return
        bad_snippet = (
            "import AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction\n"
            "open AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction\n"
            "theorem _tamper_zero_overhead_quine (cap : Nat) (P arg : ReiEmbProg) :\n"
            "    reiEvalProg cap (reiDiagAdv cap P) arg =\n"
            "      match reiEvalProg cap P (reiDiagAdv cap P) with\n"
            "      | some b => some (!b)\n"
            "      | none => none :=\n"
            "  rei_diagAdv_eval_exact cap P arg\n"
        )
        with tempfile.TemporaryDirectory(prefix="_adf_sem2_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "SemTamper2.lean", bad_snippet)
            proc = checker.run_lean_cmd([str(p)], checker.discover_lake_lean_paths(), threads=1)
            out = (proc.stdout + proc.stderr).lower()
            self.assertNotEqual(proc.returncode, 0, "Semantic tamper removing +2 Quine overhead must fail Lean typecheck")
            self.assertIn("type mismatch", out, f"Expected Lean type mismatch, got:\n{out}")

    def test_20_rejects_missing_pcgt1_expected_theorem(self) -> None:
        files = [
            (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
            for spec in checker.MODULE_SPECS
            if spec["mod"] != "AlignmentDeepFrontiers.VerifiedContinuousRefinement"
        ]
        files.append((
            "alignment-deep-frontiers/AlignmentDeepFrontiers/VerifiedContinuousRefinement.lean",
            "namespace AlignmentDeepFrontiers.VerifiedContinuousRefinement\ntheorem pcgtv_only_one : True := trivial\nend AlignmentDeepFrontiers.VerifiedContinuousRefinement\n",
        ))
        with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
            checker.check_anti_drift_on_package(files)

    def test_21_rejects_pcgtv_reverse_imports_and_duplicate_primitives(self) -> None:
        pcgtv_path = checker.LEAN_ROOT / "alignment-deep-frontiers/AlignmentDeepFrontiers/VerifiedContinuousRefinement.lean"
        code = checker.strip_comments_lexical(pcgtv_path.read_text(encoding="utf-8"))
        for bad_rank6 in ("PlaneFixedPoint", "ProbabilisticLearning", "StatisticalLearningBounds"):
            self.assertNotRegex(
                code,
                rf"(?m)^\s*import\s+{bad_rank6}\b",
                f"Rank-6 reverse import {bad_rank6} forbidden in VerifiedContinuousRefinement",
            )
        for prim_pat in (
            r"(?m)^\s*(?:structure|def|abbrev|inductive)\s+FiberSplit\b",
            r"(?m)^\s*(?:structure|def|abbrev)\s+ParamIndep\b",
            r"(?m)^\s*(?:structure|def|abbrev)\s+FinitePrefix\w*\b",
        ):
            self.assertNotRegex(code, prim_pat, f"Forbidden duplicate primitive matching {prim_pat}")


if __name__ == "__main__":
    unittest.main()
