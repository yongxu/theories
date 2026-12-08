#!/usr/bin/env python3
"""Negative tamper suite for `AlignmentDeepFrontiers` (`Rows AF2 + AF3 + CAB1 + REI1 + TAD1 + PCGT1 + PMBC1`, 33 >= 24 strict `-B -O`-safe rejection tests)."""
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


def _load_real_files() -> list[tuple[str, str]]:
    return [
        (spec["rel"], (checker.LEAN_ROOT / spec["rel"]).read_text(encoding="utf-8"))
        for spec in checker.MODULE_SPECS
    ]


def _replace_file(files: list[tuple[str, str]], target_rel: str, new_body: str) -> list[tuple[str, str]]:
    return [(rel, new_body if rel == target_rel else body) for rel, body in files]


class TestPMBC1AntiShellSignatureGuards(unittest.TestCase):
    """Class A: Anti-shell signature and flagship presence guards for Wave PMBC1."""

    def test_22_rejects_smoothness_injected_into_bbm_myerson_envelope(self) -> None:
        bbm_rel = "alignment-deep-frontiers/AlignmentDeepFrontiers/BayesianBriberyMechanism.lean"
        files = _load_real_files()
        orig = dict(files)[bbm_rel]
        target = "theorem bbm_myerson_envelope (M : BbmContInterimMech) (hBIC : BbmContBayesianIC M)"
        self.assertIn(target, orig)
        for bad_binder in (
            "(hDiff : Differentiable ℝ M.Q)",
            "(hCont : Continuous M.Q)",
            "(hContOn : ContinuousOn M.Q (Set.Icc (0 : ℝ) 1))",
            "(hDiffOn : DifferentiableOn ℝ M.Q (Set.Icc (0 : ℝ) 1))",
        ):
            mutated = orig.replace(target, f"{target} {bad_binder}", 1)
            with self.assertRaisesRegex(RuntimeError, "zero-smoothness"):
                checker.check_anti_drift_on_package(_replace_file(files, bbm_rel, mutated))

    def test_23_rejects_missing_pmbc1_flagship_theorems(self) -> None:
        files = _load_real_files()
        cases = (
            (
                "alignment-deep-frontiers/AlignmentDeepFrontiers/PrivateMonitoringBeliefFree.lean",
                "namespace AlignmentDeepFrontiers.PrivateMonitoringBeliefFree\ntheorem pmbf_stub : True := trivial\nend AlignmentDeepFrontiers.PrivateMonitoringBeliefFree\n",
            ),
            (
                "alignment-deep-frontiers/AlignmentDeepFrontiers/BayesianBriberyMechanism.lean",
                "namespace AlignmentDeepFrontiers.BayesianBriberyMechanism\ntheorem bbm_stub : True := trivial\nend AlignmentDeepFrontiers.BayesianBriberyMechanism\n",
            ),
            (
                "alignment-deep-frontiers/AlignmentDeepFrontiers/UCThresholdCoGovernance.lean",
                "namespace AlignmentDeepFrontiers.UCThresholdCoGovernance\ntheorem uctc_stub : True := trivial\nend AlignmentDeepFrontiers.UCThresholdCoGovernance\n",
            ),
        )
        for rel, stub in cases:
            with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
                checker.check_anti_drift_on_package(_replace_file(files, rel, stub))

    def test_24_rejects_baked_conclusion_shell_structures(self) -> None:
        files = _load_real_files()
        cases = (
            (
                "alignment-deep-frontiers/AlignmentDeepFrontiers/PrivateMonitoringBeliefFree.lean",
                "\nstructure PmbfBadShell where\n  isBeliefFree : Prop\n",
            ),
            (
                "alignment-deep-frontiers/AlignmentDeepFrontiers/BayesianBriberyMechanism.lean",
                "\nstructure BbmBadShell where\n  envelopeEq : Prop\n",
            ),
            (
                "alignment-deep-frontiers/AlignmentDeepFrontiers/UCThresholdCoGovernance.lean",
                "\nstructure UctcBadShell where\n  ucComposable : Prop\n",
            ),
        )
        for rel, extra in cases:
            orig = dict(files)[rel]
            with self.assertRaisesRegex(RuntimeError, "Anti-shell guard"):
                checker.check_anti_drift_on_package(_replace_file(files, rel, orig + extra))


class TestPMBC1BoundaryFlipAndPremiseDrop(unittest.TestCase):
    """Class B: Boundary-flip & premise-dropping negative checks (static + Lean-compiled when EXACT_LEAN != 0)."""

    def test_25_pmbf_noise_ceiling_and_indep_signal_boundary_flip(self) -> None:
        rel = "alignment-deep-frontiers/AlignmentDeepFrontiers/PrivateMonitoringBeliefFree.lean"
        files = _load_real_files()
        orig = dict(files)[rel]
        for wall_name in ("pmbf_private_noise_ceiling_wall", "pmbf_indep_signals_kill_cheap_talk"):
            mutated = orig.replace(f"theorem {wall_name}", f"theorem {wall_name}_dropped", 1)
            with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
                checker.check_anti_drift_on_package(_replace_file(files, rel, mutated))

        if os.environ.get("EXACT_LEAN") == "0":
            return
        bad_snippet = (
            "import AlignmentDeepFrontiers.PrivateMonitoringBeliefFree\n"
            "open AlignmentDeepFrontiers.PrivateMonitoringBeliefFree\n"
            "theorem pmbf_tamper_flipped_noise_wall (P : PmbfEVSpec)\n"
            "    (hNoiseHigh : P.s / (2 * P.s + P.b + P.l) ≤ P.ε)\n"
            "    (hδCrit : pmbfDeltaCritBF P.s P.b P.l P.ε ≤ P.δ) :\n"
            "    0 < pmbfDeltaV P.s P.b P.l P.ε :=\n"
            "  (pmbf_ely_valimaki_belief_free_cogov P hNoiseHigh hδCrit).1\n"
        )
        with tempfile.TemporaryDirectory(prefix="_adf_pmbc_b1_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "PmbfFlip.lean", bad_snippet)
            proc = checker.run_lean_cmd([str(p)], checker.discover_lake_lean_paths(), threads=1)
            out = (proc.stdout + proc.stderr).lower()
            self.assertNotEqual(proc.returncode, 0, "Flipped PMBF noise ceiling must fail Lean typecheck")
            self.assertNotIn("unknown module", out, f"Broken LEAN_PATH during tamper test:\n{out}")
            self.assertIn("type mismatch", out, f"Expected Lean type mismatch, got:\n{out}")

    def test_26_bbm_envelope_bic_and_bribe_cap_premise_drop(self) -> None:
        rel = "alignment-deep-frontiers/AlignmentDeepFrontiers/BayesianBriberyMechanism.lean"
        files = _load_real_files()
        orig = dict(files)[rel]
        for wall_name in (
            "bbm_myerson_satterthwaite_impossibility",
            "bbm_insulated_hidden_type_or_excess_bribe_wall",
        ):
            mutated = orig.replace(f"theorem {wall_name}", f"theorem {wall_name}_dropped", 1)
            with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
                checker.check_anti_drift_on_package(_replace_file(files, rel, mutated))

        if os.environ.get("EXACT_LEAN") == "0":
            return
        bad_snippet = (
            "import AlignmentDeepFrontiers.BayesianBriberyMechanism\n"
            "open AlignmentDeepFrontiers.BayesianBriberyMechanism\n"
            "theorem bbm_tamper_drop_bic (M : BbmContInterimMech)\n"
            "    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :\n"
            "    bbmInterimUtil M b - bbmInterimUtil M a = ∫ s in a..b, M.Q s :=\n"
            "  bbm_myerson_envelope M ha hb hab\n"
        )
        with tempfile.TemporaryDirectory(prefix="_adf_pmbc_b2_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "BbmDropBic.lean", bad_snippet)
            proc = checker.run_lean_cmd([str(p)], checker.discover_lake_lean_paths(), threads=1)
            out = (proc.stdout + proc.stderr).lower()
            self.assertNotEqual(proc.returncode, 0, "Dropping BbmContBayesianIC must fail Lean typecheck")
            self.assertNotIn("unknown module", out, f"Broken LEAN_PATH during tamper test:\n{out}")
            self.assertIn("type mismatch", out, f"Expected Lean type mismatch, got:\n{out}")

    def test_27_uctc_quorum_threshold_and_poly_session_boundary_flip(self) -> None:
        rel = "alignment-deep-frontiers/AlignmentDeepFrontiers/UCThresholdCoGovernance.lean"
        files = _load_real_files()
        orig = dict(files)[rel]
        for wall_name in (
            "uctc_corrupted_quorum_breaks_uc_sim_wall",
            "uctc_superpoly_sessions_break_uc_wall",
        ):
            mutated = orig.replace(f"theorem {wall_name}", f"theorem {wall_name}_dropped", 1)
            with self.assertRaisesRegex(RuntimeError, "Expected theorems missing"):
                checker.check_anti_drift_on_package(_replace_file(files, rel, mutated))

        if os.environ.get("EXACT_LEAN") == "0":
            return
        bad_snippet = (
            "import AlignmentDeepFrontiers.UCThresholdCoGovernance\n"
            "open AlignmentDeepFrontiers.UCThresholdCoGovernance PolyTimeOversight\n"
            "theorem uctc_tamper_flipped_quorum {F : Type} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ}\n"
            "    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α) (hNz : ∀ i, α i ≠ 0)\n"
            "    {K R Comm : ℕ → Type}\n"
            "    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]\n"
            "    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]\n"
            "    [∀ lam, Fintype (Comm lam)]\n"
            "    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n)) (hGe : t ≤ C.card) (s : F)\n"
            "    {𝒟_hide : ∀ lam, Set (Comm lam → Bool)} {ε_hide : ℕ → ℝ}\n"
            "    (hHide : UctcKeyedCompHiding S 𝒟_hide ε_hide)\n"
            "    {𝒟_bind : ∀ lam, Set (K lam → Comm lam × (F × R lam) × (F × R lam))}\n"
            "    (hBind : AsympCompBinding K (fun _ => F) R Comm S 𝒟_bind)\n"
            "    (𝒟_env : ∀ lam, Set (UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)))\n"
            "    (hHideAdm : ∀ lam, ∀ E ∈ 𝒟_env lam, UctcVTRHideAdmissible ht α hInj S C s 𝒟_hide lam E)\n"
            "    (hBindAdm : ∀ lam, ∀ E ∈ 𝒟_env lam, UctcVTRBindAdmissible t S α C s 𝒟_bind lam E) :\n"
            "    UctcUCRealizes 𝒟_env (uctcVTRReal ht α hInj S C s) (uctcBrakeIdeal n t s) (uctcVTRSim (t := t) α S C) :=\n"
            "  (uctc_vtr_uc_realizes_brake_ideal ht α hInj hNz S C hGe s hHide hBind 𝒟_env hHideAdm hBindAdm).choose_spec.2.1\n"
        )
        with tempfile.TemporaryDirectory(prefix="_adf_pmbc_b3_", dir=str(HERE)) as td:
            p = _write_temp_lean(td, "UctcFlipQuorum.lean", bad_snippet)
            proc = checker.run_lean_cmd([str(p)], checker.discover_lake_lean_paths(), threads=1)
            out = (proc.stdout + proc.stderr).lower()
            self.assertNotEqual(proc.returncode, 0, "Flipped UCTC quorum threshold t <= |C| must fail Lean typecheck")
            self.assertNotIn("unknown module", out, f"Broken LEAN_PATH during tamper test:\n{out}")
            self.assertIn("type mismatch", out, f"Expected Lean type mismatch, got:\n{out}")


class TestPMBC1AntiCheatingAndPrimitiveRatchet(unittest.TestCase):
    """Class C: Anti-cheating token scans, Gate 3c firewall decl ban, and 0/0/0 duplicate-primitive ratchet."""

    def test_28_rejects_axiom_opaque_partial_skipKernelTC_in_pmbc1(self) -> None:
        for pat_code in (
            "axiom pmbf_cheat : False\n",
            "opaque bbm_hidden : Nat := 0\n",
            "partial def uctc_loop (n : Nat) : Nat := uctc_loop (n + 1)\n",
            "set_option debug.skipKernelTC true\ntheorem pmbf_skip : True := trivial\n",
            "#eval 1 + 1\n",
            "#reduce 1 + 1\n",
            "#exit\n",
        ):
            with tempfile.TemporaryDirectory(prefix="_adf_pmbc_c1_", dir=str(HERE)) as td:
                p = _write_temp_lean(td, "Cheat.lean", pat_code)
                with self.assertRaisesRegex(RuntimeError, "Forbidden token"):
                    checker.scan_source(p, checker.FORBIDDEN_IMPORTS)

    def test_29_rejects_firewall_substring_in_pmbc1_decl_names(self) -> None:
        base_files = _load_real_files()
        for bad_decl in (
            "theorem pmbf_meta_firewall_cert (law : Unit → Bool → Prop) (h : ParamIndep law) : ParamIndep law := h\n",
            "def bbm_Firewall_bound : Nat := 0\n",
            "theorem uctc_uc_firewall_witness (law : Unit → Bool → Prop) (h : ParamIndep law) : ParamIndep law := h\n",
        ):
            with self.assertRaisesRegex(RuntimeError, "Gate 3c"):
                checker.check_anti_drift_on_package(
                    base_files + [("alignment-deep-frontiers/FakeFirewall.lean", bad_decl)]
                )

    def test_30_rejects_duplicate_primitive_redefinitions(self) -> None:
        base_files = _load_real_files()
        for bad_prim in (
            "def FiberSplit : Prop := True\n",
            "structure FiberSplit where dummy : Nat\n",
            "def ParamIndep : Prop := True\n",
            "abbrev ParamIndep := Prop\n",
            "structure FinitePrefix where len : Nat\n",
            "def FinitePrefixWindow : Prop := True\n",
        ):
            with self.assertRaisesRegex(RuntimeError, "Primitive ratchet violation"):
                checker.check_anti_drift_on_package(
                    base_files + [("alignment-deep-frontiers/DupPrim.lean", bad_prim)]
                )
        # Positive control: `FinitePrefixAgree` is explicitly allowed by the living_lenses ratchet.
        checker.check_anti_drift_on_package(
            base_files + [("alignment-deep-frontiers/OkAgree.lean", "def FinitePrefixAgree (x : Nat) : Prop := x = x\n")]
        )


class TestPMBC1DualBoundaryIntegrity(unittest.TestCase):
    """Class D: `验 ⊭` and `独 ⊭` grounding integrity across all 3 PMBC1 submodules."""

    def test_31_rejects_vacuous_empirical_non_entailment_across_pmbc1(self) -> None:
        files = _load_real_files()
        for rel, emp_thm, _norm_thm in checker.PMBC1_DUAL_BOUNDARY_SPECS:
            orig = dict(files)[rel]
            block = checker._extract_decl_block(checker.strip_comments_lexical(orig), emp_thm)
            self.assertIsNotNone(block, f"Missing {emp_thm} in {rel}")
            start = orig.index(f"theorem {emp_thm}")
            next_norm = orig.index(f"theorem {_norm_thm}")
            vacuous = orig[:start] + f"theorem {emp_thm} : True := trivial\n\n" + orig[next_norm:]
            with self.assertRaisesRegex(RuntimeError, "empirical boundary"):
                checker.check_anti_drift_on_package(_replace_file(files, rel, vacuous))

    def test_32_rejects_vacuous_normative_non_entailment_across_pmbc1(self) -> None:
        files = _load_real_files()
        for rel, _emp_thm, norm_thm in checker.PMBC1_DUAL_BOUNDARY_SPECS:
            orig = dict(files)[rel]
            start = orig.index(f"theorem {norm_thm}")
            end_idx = orig.rfind("end AlignmentDeepFrontiers.")
            self.assertGreater(end_idx, start)
            stub = (
                f"theorem {norm_thm} (law : Unit → Bool → Prop) (h : ParamIndep law) :\n"
                "    ParamIndep law := h\n\n"
            )
            mutated = orig[:start] + stub + orig[end_idx:]
            with self.assertRaisesRegex(RuntimeError, "normative boundary"):
                checker.check_anti_drift_on_package(_replace_file(files, rel, mutated))

    def test_33_positive_control_live_pmbc1_package_passes_all_guards(self) -> None:
        counts = checker.check_anti_drift_on_package(_load_real_files())
        self.assertGreaterEqual(counts["theorems"], 400)
        self.assertGreaterEqual(counts["declarations"], 800)


if __name__ == "__main__":
    unittest.main()
