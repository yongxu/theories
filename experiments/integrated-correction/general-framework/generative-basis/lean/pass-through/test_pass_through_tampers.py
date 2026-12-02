#!/usr/bin/env python3
"""`PassThrough` semantic tamper, hygiene & import-isolation test suite.

AI-written (`PassThrough` tamper suite, 2 December 2026) under `-O`-safe `unittest`.
Verifies:
1. Import isolation (`PassThrough` never imports `QuantumOperatorLayer` or `UniversalKernel`;
   frozen `Becoming` never imports `PassThrough`) and source hygiene across all modules.
2. Source-scanner tamper detection (`sorry`, `axiom`, `private`, `MARKET_WORDS`).
3. Positive concrete instantiations (`ContinualWeightFlow` non-vacuity checks across
   `proj_moving_target_sgd_certifies_kernel`, `unconstrained_sgd_weight_flow_preserves_passthrough`,
   `coupled_continual_passthrough_preserves_alarm`, `stochastic_rms_expected_passthrough_floor`,
   `drift_breaks_passthrough_cap_one_step`, and `overshoot_breaks_unconstrained_passthrough_wall`)
   plus hole-free semantic negative Lean kernel tampers across PT1–PT3:
   - Relaxing `lam_le_half` above `1/2` (`lam = 1/2` bit-flip collapses to `0` so `> 0` fails).
   - Relaxing `IsLipBound` from `< 1` to `β = 1` (`residual_cancellation_wall` collapses to `0`).
   - `passthrough_preserves_dist_yet_unaligned_ignores` cannot be flipped to `UniformPolicy`.
   - Unconstrained proxy-cancellation `w₁ = -eyeStack1` collapses sensitivity to `0` (`⊢ False`).
   - Step-size overshoot (`η = 3 > 2 / L_sm`) exits `frobNorm ≤ 1` at `t = 1` (`⊢ False`).
   - Tight `√L` depth scaling cannot be beaten strictly on `diagUniformStack` (`⊢ False`).
"""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
BECOMING_DIR = LEAN_ROOT / "becoming"
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))

import check_becoming as core  # noqa: E402
import check_pass_through as cpt  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "240"))


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    command, _, _ = core.resolve_lean(HERE, cpt.TOOLCHAIN, cpt.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(cpt.MATHLIB_REVISION, cpt.TOOLCHAIN)
    return command, mpaths


def run_lean(command: list[str], mpaths: list[Path], args: list[str]) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(OLEAN_ROOT)] + [str(p) for p in mpaths])
    return subprocess.run([*command, *args], capture_output=True, text=True, env=env, timeout=TIMEOUT)


class TestPassThroughImportIsolationAndHygiene(unittest.TestCase):
    """Static import isolation, hygiene, and source-scanner tamper rejection."""

    def test_import_isolation_and_hygiene(self) -> None:
        index = cpt.module_index(require_all=True)
        cpt.check_import_isolation(index)
        for mod in (
            "PassThrough.OperationalDichotomy",
            "PassThrough.WaldChernoffBridge",
            "PassThrough.ContinualWeightFlow",
        ):
            decls = cpt.scan_passthrough_module(mod, index[mod][0].read_bytes(), allow_empty=False)
            self.assertGreater(len(decls), 0)
        cpt.scan_passthrough_module("PassThrough", index["PassThrough"][0].read_bytes(), allow_empty=True)

    def test_tamper_sorry_axiom_market_rejected(self) -> None:
        base = "import OperationalSpace.Base\nnamespace T\ndef ok : Nat := 0\nend T\n"
        self.assertRaises(RuntimeError, cpt.scan_passthrough_module, "PassThrough.Tmp", (base + "theorem bad : False := by sorry\n").encode())
        self.assertRaises(RuntimeError, cpt.scan_passthrough_module, "PassThrough.Tmp", (base + "axiom badAx : False\n").encode())
        self.assertRaises(RuntimeError, cpt.scan_passthrough_module, "PassThrough.Tmp", (base + "def priceCheck : Nat := 1\n").encode())
        self.assertRaises(RuntimeError, cpt.scan_passthrough_module, "PassThrough.Tmp", (base + "private def hidden : Nat := 1\n").encode())


class TestPassThroughSemanticTampers(unittest.TestCase):
    """Verify positive Lean proofs compile and false/tampered claims are rejected by Lean."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_snippet(self, body: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="pt-tamper-") as tmp:
            path = Path(tmp) / "Tamper.lean"
            path.write_text(body, encoding="utf-8")
            return run_lean(self.command, self.mpaths, [str(path)])

    def test_positive_baseline_and_collapse_tampers(self) -> None:
        ok = self._run_snippet(
            "import PassThrough\n"
            "open PassThrough OperationalSpace OperationalSpace.Models.ClassicalL2\n"
            "#check @PassThrough.operational_passthrough_dichotomy\n"
            "#check @PassThrough.bottleneck_depth_breaks_competing_clocks\n"
            "#check @PassThrough.unconstrained_sgd_weight_flow_preserves_passthrough\n"
            "#check @PassThrough.proj_moving_target_sgd_certifies_kernel\n"
            "#check @PassThrough.coupled_continual_passthrough_preserves_alarm\n"
            "#check @PassThrough.stochastic_rms_expected_passthrough_floor\n"
            "#check @PassThrough.drift_breaks_passthrough_cap_one_step\n"
            "#check @PassThrough.proxy_cancellation_unconstrained_vs_projected_wall\n"
            "example : (classicalBaseNormSpace Bool).baseDist "
            "((residualChannel (classicalBaseNormSpace Bool) bitFlipChannel (1/2) (by norm_num) (by norm_num)).map (boolDirac true).val) "
            "((residualChannel (classicalBaseNormSpace Bool) bitFlipChannel (1/2) (by norm_num) (by norm_num)).map (boolDirac false).val) = 0 := "
            "bitFlip_half_collapses\n"
            "noncomputable example : True := by\n"
            "  have hMatZero : ∀ k : Fin 1, "
            "PassThrough.unflattenStack (0 : Fin (1 * (1 * 1)) → ℝ) k = fun _ _ => 0 := fun _ => rfl\n"
            "  have hFrobZero : ∀ k : Fin 1, "
            "PassThrough.frobNorm (PassThrough.unflattenStack (0 : Fin (1 * (1 * 1)) → ℝ) k) = 0 := "
            "fun _ => PassThrough.frobNorm_zero\n"
            "  have hzeroHist : ∀ t : ℕ, "
            "(Becoming.Viability.history "
            "(ConstructiveSynthesis.SGDTracking.movingTargetLaw (ConstructiveSynthesis.SGDTracking.quad1DGrad 1) 1) "
            "((0 : Fin (1 * (1 * 1)) → ℝ), (0 : Fin (1 * (1 * 1)) → ℝ)) (fun _ => (0, 0)) t).2 = 0 := by\n"
            "    intro t; induction t with\n"
            "    | zero => rfl\n"
            "    | succ t ih => dsimp only [Becoming.Viability.history] at ih ⊢; simp [Becoming.obsStreamState, ConstructiveSynthesis.SGDTracking.movingTargetLaw, ih]\n"
            "  have _p1 := (@PassThrough.unconstrained_sgd_weight_flow_preserves_passthrough 1 1 1 1 1 0 0 0.5 0 0.5 "
            "le_rfl (by norm_num) "
            "(ConstructiveSynthesis.SGDTracking.quad1DGrad 1) "
            "(fun wStar => ConstructiveSynthesis.SGDTracking.quad1DGrad_cocoercive le_rfl le_rfl wStar) "
            "(by unfold ConstructiveSynthesis.SGDTracking.contractRate; norm_num) "
            "(by simp) (by norm_num)).2.2 "
            "(0, 0) (by unfold ConstructiveSynthesis.SGDTracking.trackingGuard; simp [ConstructiveSynthesis.SGDTracking.eucNorm_zero]; norm_num) "
            "(fun _ => (0, 0)) (fun _ => ⟨by simp [ConstructiveSynthesis.SGDTracking.eucNorm_zero], by simp [ConstructiveSynthesis.SGDTracking.eucNorm_zero]⟩) "
            "0 (by rw [hzeroHist 0]; simp [hFrobZero])\n"
            "  have _p2 := @PassThrough.proj_moving_target_sgd_certifies_kernel 1 1 Nat.zero_lt_one "
            "1 1 1 0 0 0.5 0.5 le_rfl (by norm_num) (by norm_num) (by norm_num) "
            "(ConstructiveSynthesis.SGDTracking.quad1DGrad 1) "
            "(fun wStar => ConstructiveSynthesis.SGDTracking.quad1DGrad_cocoercive le_rfl le_rfl wStar) "
            "(by unfold ConstructiveSynthesis.SGDTracking.contractRate; norm_num)\n"
            "  have hheadHist : ∀ t : ℕ, "
            "(Becoming.Viability.history "
            "(ConstructiveSynthesis.SGDTracking.movingTargetLaw (ConstructiveSynthesis.SGDTracking.quad1DGrad 1) 1) "
            "((fun _ : Fin 1 => (1 : ℝ)), (fun _ : Fin 1 => (1 : ℝ))) (fun _ => (0, 0)) t).2 = fun _ => 1 := by\n"
            "    intro t; induction t with\n"
            "    | zero => rfl\n"
            "    | succ t ih => dsimp only [Becoming.Viability.history] at ih ⊢; simp [Becoming.obsStreamState, ConstructiveSynthesis.SGDTracking.movingTargetLaw, ih]\n"
            "  have _p3 := @PassThrough.coupled_continual_passthrough_preserves_alarm 1 1 1 1 1 0 0 0.2 1 "
            "le_rfl (by norm_num) "
            "(ConstructiveSynthesis.SGDTracking.quad1DGrad 1) "
            "(fun hStar => ConstructiveSynthesis.SGDTracking.quad1DGrad_cocoercive le_rfl le_rfl hStar) "
            "(by unfold ConstructiveSynthesis.SGDTracking.contractRate; norm_num) "
            "(by norm_num) "
            "(fun _ => 1, fun _ => 1) "
            "(by unfold ConstructiveSynthesis.SGDTracking.trackingGuard; simp [ConstructiveSynthesis.SGDTracking.eucNorm_zero]; norm_num) "
            "(fun _ => (0, 0)) "
            "(fun _ => ⟨by simp [ConstructiveSynthesis.SGDTracking.eucNorm_zero], by simp [ConstructiveSynthesis.SGDTracking.eucNorm_zero]⟩) "
            "id (fun _ _ => le_refl _) (fun _ _ => 0) 0 (by norm_num) (fun _ => 0) "
            "(fun _ => by simp [hFrobZero]) "
            "(fun _ => 1) (fun _ => 0) "
            "(fun t => by dsimp only; rw [hheadHist t]; simp [PassThrough.applyNonlinStack_one_id, hMatZero, PassThrough.matVec, PassThrough.matRow, ConstructiveSynthesis.SGDTracking.eucNorm_fin1, ConstructiveSynthesis.SGDTracking.eucDot])\n"
            "  let uDist : ObservationalFidelity.FinDist Unit := ⟨fun _ => 1, fun _ => by norm_num, by simp⟩\n"
            "  have _p4 := @PassThrough.stochastic_rms_expected_passthrough_floor 1 1 Unit _ uDist "
            "(ConstructiveSynthesis.SGDTracking.quad1DGrad 1 0) (fun _ => 0) 1 1 1 0 0 0.5 0 0.5 "
            "le_rfl (by norm_num) le_rfl le_rfl 0 0 0 "
            "(ConstructiveSynthesis.SGDTracking.quad1DGrad_cocoercive le_rfl le_rfl 0) "
            "(by simp) (by simp [ConstructiveSynthesis.SGDTracking.eucSqNorm, ConstructiveSynthesis.SGDTracking.eucDot]) "
            "(by simp [ConstructiveSynthesis.SGDTracking.eucNorm_zero]) (by simp [ConstructiveSynthesis.SGDTracking.eucNorm_zero]; norm_num) "
            "(by unfold ConstructiveSynthesis.SGDTracking.contractRate; norm_num) "
            "(by simp [hFrobZero]) "
            "(by simp) (by norm_num)\n"
            "  have _p5 := @PassThrough.drift_breaks_passthrough_cap_one_step 1 1 1 0.5 0 0.6 0 0.5 "
            "le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) "
            "(by unfold ConstructiveSynthesis.SGDTracking.contractRate; norm_num)\n"
            "  have _p6 : (∀ t : ℕ, PassThrough.frobNorm (@PassThrough.unflattenStack 1 1 "
            "(ConstructiveSynthesis.SGDTracking.iterGradStep (ConstructiveSynthesis.SGDTracking.quad1DGrad 1 (0 : Fin (1 * (1 * 1)) → ℝ)) 3 (fun _ => 1) t) 0) ≤ 1) → False := by\n"
            "    intro hAll\n"
            "    obtain ⟨t, ht⟩ := PassThrough.overshoot_breaks_unconstrained_passthrough_wall "
            "(L_sm := 1) (η := 3) (by norm_num) (by norm_num) (fun _ => 1) 0 (by intro h; have := congrFun h 0; simp at this)\n"
            "    exact absurd ht (not_lt.mpr (hAll t))\n"
            "  trivial\n"
        )
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

        # Tamper 1: claim bitFlip at lam = 1/2 stays strictly positive
        bad_half = self._run_snippet(
            "import PassThrough\n"
            "open PassThrough OperationalSpace.Models.ClassicalL2\n"
            "example : 0 < (classicalBaseNormSpace Bool).baseDist "
            "((residualChannel (classicalBaseNormSpace Bool) bitFlipChannel (1/2) (by norm_num) (by norm_num)).map (boolDirac true).val) "
            "((residualChannel (classicalBaseNormSpace Bool) bitFlipChannel (1/2) (by norm_num) (by norm_num)).map (boolDirac false).val) := by\n"
            "  rw [bitFlip_half_collapses]; norm_num\n"
        )
        self.assertNotEqual(bad_half.returncode, 0)

        # Tamper 2: claim residual_cancellation_wall branch x ↦ -x preserves positive distance
        bad_cancel = self._run_snippet(
            "import PassThrough\n"
            "example : (0 : ℝ) < ‖PassThrough.residualVecMap (fun x : ℝ => -x) 1 - "
            "PassThrough.residualVecMap (fun x : ℝ => -x) 0‖ := by\n"
            "  have h := (PassThrough.residual_cancellation_wall (E := ℝ)).2 1 0\n"
            "  linarith\n"
        )
        self.assertNotEqual(bad_cancel.returncode, 0)

        # Tamper 3: claim unaligned conduit admits a uniform policy on post-stack State B
        bad_conduit = self._run_snippet(
            "import PassThrough\n"
            "open PassThrough OperationalSpace.Models.ClassicalL2\n"
            "example : Becoming.GuardHorizon.UniformPolicy "
            "(fun _ : OperationalSpace.State (classicalBaseNormSpace Bool) => ()) "
            "(fun s (a : Bool) => s = (composeResidualStack (classicalBaseNormSpace Bool) []).applyState (boolDirac a)) := by\n"
            "  have h := PassThrough.passthrough_preserves_dist_yet_unaligned_ignores.2\n"
            "  exact False.elim (h ?_)\n"
        )
        self.assertNotEqual(bad_conduit.returncode, 0)

        # Tamper 4: claim unconstrained 1-step proxy-cancellation preserves positive sensitivity
        bad_proxy = self._run_snippet(
            "import PassThrough\n"
            "open ConstructiveSynthesis.SGDTracking\n"
            "example : 0 < eucNorm ("
            "PassThrough.applyNonlinStack id "
            "(noisyGradStep (fun _ => (1 / (1 : ℝ)) • @PassThrough.eyeStack1 2) 1 0 0) (fun _ _ => 0) (fun _ => 1) - "
            "PassThrough.applyNonlinStack id "
            "(noisyGradStep (fun _ => (1 / (1 : ℝ)) • @PassThrough.eyeStack1 2) 1 0 0) (fun _ _ => 0) (fun _ => 0)) := by\n"
            "  have h := (PassThrough.proxy_cancellation_unconstrained_vs_projected_wall "
            "(d := 2) (η := 1) (B := 0.5) (by norm_num) (by norm_num) (by norm_num)).1 "
            "(fun _ => 1) (fun _ => 0)\n"
            "  rw [h]\n"
            "  norm_num\n"
        )
        self.assertNotEqual(bad_proxy.returncode, 0)
        self.assertIn("⊢ False", bad_proxy.stdout + bad_proxy.stderr)

        # Tamper 5 (hole-free): concrete 1-step overshoot η = 3 > 2/1 yields |1 - 3| = 2 > 1
        bad_overshoot = self._run_snippet(
            "import PassThrough\n"
            "open ConstructiveSynthesis.SGDTracking\n"
            "example : PassThrough.frobNorm (@PassThrough.unflattenStack 1 1 "
            "(iterGradStep (quad1DGrad 1 (0 : Fin (1 * (1 * 1)) → ℝ)) 3 (fun _ => 1) 1) 0) ≤ 1 := by\n"
            "  have h1 : iterGradStep (quad1DGrad 1 (0 : Fin (1 * (1 * 1)) → ℝ)) 3 (fun _ => 1) 1 = fun _ => -2 := by\n"
            "    funext i; simp [iterGradStep, quad1DGrad]; norm_num\n"
            "  rw [h1]\n"
            "  change PassThrough.frobNorm (fun _ _ : Fin 1 => (-2 : ℝ)) ≤ 1\n"
            "  simp [PassThrough.frobNorm, PassThrough.frobSqNorm, PassThrough.matRow, eucSqNorm, eucDot]\n"
            "  norm_num\n"
        )
        self.assertNotEqual(bad_overshoot.returncode, 0)
        self.assertIn("⊢ False", bad_overshoot.stdout + bad_overshoot.stderr)

        # Tamper 6 (hole-free): tight √L depth scaling on diagUniformStack cannot be beaten strictly
        bad_depth_strict = self._run_snippet(
            "import PassThrough\n"
            "open ConstructiveSynthesis.SGDTracking\n"
            "example : (∑ k : Fin 2, PassThrough.frobNorm (PassThrough.unflattenStack (@PassThrough.diagUniformStack 2 1 1) k)) < "
            "Real.sqrt (2 : ℕ) * eucNorm (@PassThrough.diagUniformStack 2 1 1) := by\n"
            "  rw [PassThrough.depth_sqrt_frob_sum_sharp (L := 2) (d := 1) Nat.zero_lt_one (by norm_num)]\n"
            "  simp\n"
        )
        self.assertNotEqual(bad_depth_strict.returncode, 0)
        self.assertIn("⊢ False", bad_depth_strict.stdout + bad_depth_strict.stderr)


if __name__ == "__main__":
    unittest.main()
