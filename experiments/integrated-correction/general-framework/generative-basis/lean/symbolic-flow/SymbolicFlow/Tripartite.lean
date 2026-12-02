import SymbolicFlow.Core
import SymbolicFlow.Mechanisms
import SymbolicFlow.Dynamics
import OperationalSpace.WillemsDissipative
import ConstructiveSynthesis.APSSelfGeneration
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Tripartite Write-Access Separation & Continuous Judge Tracking (`SymbolicFlow.Tripartite`)

3 December 2026 (Row `SF2`). Mathlib L2 formalization connecting the `0`-axiom `SymbolicFlow`
mechanisms to continuous real-valued organizational write-access games and RLHF/judge parameter
dynamics:

1. **Tripartite Write-Access Separation (`Community × Steward × ProxyOptimizer`):**
   - `TripartiteSpec`, `netTrustDrift`, `writeAccessCap`, `write_access_ceiling_sharp_dichotomy`:
     proves the exact sharp write-access cap `writeAccessCap := trustRenew / distortionRate`:
     above cap (`writeWeight > trustRenew / D`), shared trust decays linearly below `trustGate` in
     finitely many steps; at or below cap (`writeWeight ≤ trustRenew / D`), trust is non-decreasing
     forever (`T_t ≥ T_0 ≥ trustGate`); and when accountability pass-through satisfies
     `α * trustPenalty > extractGain`, proxy distortion yields strictly negative net return.

2. **Continuous Endogenous Judge Capture vs. `x + f(x)` Residual Pass-Through:**
   - `judgeUpdate`, `judgeOrbit`, `pure_self_refit_freezes_judgment_under_drift`,
     `residual_passthrough_contracts_and_tracks_moving_ground`:
     models `θ_{t+1} = θ_t + η * ((1 - λ) * (θ*_t - θ_t))`:
     - at `λ = 1` (pure self-refit, zero residual pass-through), `θ_t = θ₀` forever (`|θ_t - θ*| = |θ₀ - θ*|` never shrinks);
     - for `0 ≤ λ < 1` and `0 < η * (1 - λ) ≤ 1`, stationary ground contracts geometrically as `(1 - η(1 - λ))^t`
       and drifting ground (`|θ*_{t+1} - θ*_t| ≤ Δ`) stays inside the tracking tube `Δ / (η(1 - λ))` forever.

3. **Coupled `止 / 观` Stability Theorem (`zhi_guan_damping_and_recalibration_stability`):**
   - Joins `止` (reflective-pause small-gain damping `μ₁, μ₂` certifying eternal `Viability.Kernel`)
     with `观` (residual ground pass-through `1 - λ > 0` keeping moving-ground tracking bounded),
     proving BOTH are necessary: dropping `止` triggers finite-time affective runaway, while dropping
     `观` freezes judgment at `θ₀` forever.

All declarations depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with `0` `sorry`/`admit`, `0` `private`/`lemma`/`class`, and `0` disallowed market terms.
-/

namespace SymbolicFlow

open Becoming
open OperationalSpace.Willems
open ConstructiveSynthesis.APS

/-! ## 1. Tripartite Write-Access Separation (`Community × Steward × ProxyOptimizer`) -/

/-- Tripartite symbolic-flow specification separating the community's `trustRenew` rate from a
proxy optimizer's `writeWeight ∈ [0, 1]` and per-unit symbolic `distortionRate > 0`. -/
structure TripartiteSpec where
  trustGate : ℝ
  trustRenew : ℝ
  writeWeight : ℝ
  distortionRate : ℝ
  extractGain : ℝ
  trustPenalty : ℝ
  accountability : ℝ
  hGate : 0 < trustGate
  hRenew : 0 < trustRenew
  hW0 : 0 ≤ writeWeight
  hW1 : writeWeight ≤ 1
  hDist : 0 < distortionRate
  hGain : 0 < extractGain
  hPen : 0 < trustPenalty
  hAcc0 : 0 ≤ accountability
  hAcc1 : accountability ≤ 1

noncomputable def netTrustDrift (w_P D trustRenew : ℝ) : ℝ :=
  trustRenew - w_P * D

noncomputable def writeAccessCap (trustRenew D : ℝ) : ℝ :=
  trustRenew / D

noncomputable def trustLevelLinear (T₀ w_P D trustRenew : ℝ) (t : Nat) : ℝ :=
  T₀ + (t : ℝ) * netTrustDrift w_P D trustRenew

/-- **Sharp Write-Access Ceiling Dichotomy (`write_access_ceiling_sharp_dichotomy`):**
1. Above cap (`S.writeWeight > writeAccessCap S.trustRenew S.distortionRate`), trust drops
   strictly by `ε = w_P * D - trustRenew > 0` per step and crosses below `S.trustGate` in
   finitely many steps (`∃ n : Nat, trustLevelLinear ... n < S.trustGate`);
2. At or below cap (`S.writeWeight ≤ writeAccessCap S.trustRenew S.distortionRate`), trust stays
   `≥ T₀ ≥ S.trustGate` for ALL `t : Nat`;
3. When accountability pass-through satisfies `S.extractGain < S.accountability * S.trustPenalty`,
   proxy distortion yields strictly negative net return (`S.extractGain - S.accountability * S.trustPenalty < 0`). -/
theorem write_access_ceiling_sharp_dichotomy (S : TripartiteSpec) (T₀ : ℝ) (hInit : S.trustGate ≤ T₀) :
    (writeAccessCap S.trustRenew S.distortionRate < S.writeWeight →
      ∃ n : Nat, trustLevelLinear T₀ S.writeWeight S.distortionRate S.trustRenew n < S.trustGate) ∧
    (S.writeWeight ≤ writeAccessCap S.trustRenew S.distortionRate →
      ∀ t : Nat, S.trustGate ≤ trustLevelLinear T₀ S.writeWeight S.distortionRate S.trustRenew t) ∧
    (S.extractGain < S.accountability * S.trustPenalty →
      S.extractGain - S.accountability * S.trustPenalty < 0) := by
  refine ⟨fun hAbove => ?_, fun hBelow t => ?_, fun hAcc => by linarith⟩
  · have hMul : S.trustRenew < S.writeWeight * S.distortionRate := by
      unfold writeAccessCap at hAbove
      exact (div_lt_iff₀ S.hDist).mp hAbove
    have hEps : 0 < S.writeWeight * S.distortionRate - S.trustRenew := sub_pos.mpr hMul
    obtain ⟨n, hn⟩ := exists_nat_gt ((T₀ - S.trustGate) / (S.writeWeight * S.distortionRate - S.trustRenew))
    refine ⟨n, ?_⟩
    have hnMul : T₀ - S.trustGate < (n : ℝ) * (S.writeWeight * S.distortionRate - S.trustRenew) :=
      (div_lt_iff₀ hEps).mp hn
    unfold trustLevelLinear netTrustDrift
    linarith
  · have hMul : S.writeWeight * S.distortionRate ≤ S.trustRenew := by
      unfold writeAccessCap at hBelow
      exact (le_div_iff₀ S.hDist).mp hBelow
    have hDrift : 0 ≤ netTrustDrift S.writeWeight S.distortionRate S.trustRenew := by
      unfold netTrustDrift; linarith
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    unfold trustLevelLinear
    have hProd : 0 ≤ (t : ℝ) * netTrustDrift S.writeWeight S.distortionRate S.trustRenew :=
      mul_nonneg ht hDrift
    linarith

/-! ## 2. Continuous Judge Capture vs. `x + f(x)` Residual Pass-Through -/

/-- One step of internal valuation/judge update with self-refit weight `lam ∈ [0, 1]` and
step size `η > 0`: `θ' = θ + η * ((1 - lam) * (θ* - θ))`. -/
noncomputable def judgeUpdate (η lam θ θ_star : ℝ) : ℝ :=
  θ + η * ((1 - lam) * (θ_star - θ))

/-- Stationary-ground judge trajectory. -/
noncomputable def judgeStationaryOrbit (η lam θ₀ θ_star : ℝ) : Nat → ℝ
  | 0 => θ₀
  | t + 1 => judgeUpdate η lam (judgeStationaryOrbit η lam θ₀ θ_star t) θ_star

/-- Moving-ground judge trajectory tracking `target : Nat → ℝ`. -/
noncomputable def judgeMovingOrbit (η lam θ₀ : ℝ) (target : Nat → ℝ) : Nat → ℝ
  | 0 => θ₀
  | t + 1 => judgeUpdate η lam (judgeMovingOrbit η lam θ₀ target t) (target t)

/-- **Pure Self-Refit (`λ = 1`) Freezes Judgment Forever:**
When residual ground pass-through vanishes (`lam = 1`), `judgeStationaryOrbit` and `judgeMovingOrbit`
remain stuck at `θ₀` for all `t : Nat`, preserving initial error `|θ₀ - θ*|`. -/
theorem pure_self_refit_freezes_judgment_under_drift (η θ₀ θ_star : ℝ) (target : Nat → ℝ) :
    (∀ t : Nat, judgeStationaryOrbit η 1 θ₀ θ_star t = θ₀ ∧
      |judgeStationaryOrbit η 1 θ₀ θ_star t - θ_star| = |θ₀ - θ_star|) ∧
    (∀ t : Nat, judgeMovingOrbit η 1 θ₀ target t = θ₀) := by
  have hStat : ∀ t : Nat, judgeStationaryOrbit η 1 θ₀ θ_star t = θ₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show judgeUpdate η 1 (judgeStationaryOrbit η 1 θ₀ θ_star t) θ_star = θ₀
      rw [ih]
      unfold judgeUpdate
      ring
  have hMov : ∀ t : Nat, judgeMovingOrbit η 1 θ₀ target t = θ₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show judgeUpdate η 1 (judgeMovingOrbit η 1 θ₀ target t) (target t) = θ₀
      rw [ih]
      unfold judgeUpdate
      ring
  exact ⟨fun t => ⟨hStat t, by rw [hStat t]⟩, hMov⟩

/-- **Residual Pass-Through Contracts & Tracks Moving Ground:**
Whenever `0 ≤ lam < 1` and `0 < η * (1 - lam) ≤ 1` (rate `ρ := 1 - η * (1 - lam)`):
1. On stationary ground `θ*`, error contracts geometrically: `|θ_t - θ*| = ρ^t * |θ₀ - θ*|`;
2. On drifting ground `∀ t, |target (t + 1) - target t| ≤ Δ` (`0 ≤ Δ`), any tracking radius
   `R_track` with `Δ / (η * (1 - lam)) ≤ R_track` and `|θ₀ - target 0| ≤ R_track` is preserved
   for ALL `t : Nat`. -/
theorem residual_passthrough_contracts_and_tracks_moving_ground
    (η lam θ₀ θ_star Δ R_track : ℝ) (target : Nat → ℝ)
    (hStepPos : 0 < η * (1 - lam)) (hStepLeOne : η * (1 - lam) ≤ 1)
    (hDrift : ∀ t : Nat, |target (t + 1) - target t| ≤ Δ)
    (hRadius : Δ ≤ R_track * (η * (1 - lam)))
    (hInit : |θ₀ - target 0| ≤ R_track) :
    let ρ := 1 - η * (1 - lam)
    (0 ≤ ρ ∧ ρ < 1) ∧
    (∀ t : Nat, |judgeStationaryOrbit η lam θ₀ θ_star t - θ_star| = ρ ^ t * |θ₀ - θ_star|) ∧
    (∀ t : Nat, |judgeMovingOrbit η lam θ₀ target t - target t| ≤ R_track) := by
  intro ρ
  have hRhoNonneg : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hRhoLtOne : ρ < 1 := by dsimp [ρ]; linarith
  have hStat : ∀ t : Nat, |judgeStationaryOrbit η lam θ₀ θ_star t - θ_star| = ρ ^ t * |θ₀ - θ_star| := by
    intro t
    induction t with
    | zero => simp [judgeStationaryOrbit]
    | succ t ih =>
      have hDiff : judgeStationaryOrbit η lam θ₀ θ_star (t + 1) - θ_star =
          ρ * (judgeStationaryOrbit η lam θ₀ θ_star t - θ_star) := by
        show judgeUpdate η lam (judgeStationaryOrbit η lam θ₀ θ_star t) θ_star - θ_star = _
        unfold judgeUpdate
        dsimp [ρ]
        ring
      rw [hDiff, abs_mul, abs_of_nonneg hRhoNonneg, ih, pow_succ', mul_assoc]
  have hMov : ∀ t : Nat, |judgeMovingOrbit η lam θ₀ target t - target t| ≤ R_track := by
    intro t
    induction t with
    | zero => exact hInit
    | succ t ih =>
      have hDecomp : judgeMovingOrbit η lam θ₀ target (t + 1) - target (t + 1) =
          ρ * (judgeMovingOrbit η lam θ₀ target t - target t) - (target (t + 1) - target t) := by
        show judgeUpdate η lam (judgeMovingOrbit η lam θ₀ target t) (target t) - target (t + 1) = _
        unfold judgeUpdate
        dsimp [ρ]
        ring
      have hTri : |judgeMovingOrbit η lam θ₀ target (t + 1) - target (t + 1)| ≤
          |ρ * (judgeMovingOrbit η lam θ₀ target t - target t)| + |target (t + 1) - target t| := by
        rw [hDecomp]
        exact abs_sub _ _
      have hFirst : |ρ * (judgeMovingOrbit η lam θ₀ target t - target t)| ≤ ρ * R_track := by
        rw [abs_mul, abs_of_nonneg hRhoNonneg]
        exact mul_le_mul_of_nonneg_left ih hRhoNonneg
      have hSecond : |target (t + 1) - target t| ≤ Δ := hDrift t
      have hSum : ρ * R_track + Δ ≤ R_track := by
        dsimp [ρ]
        linarith
      linarith
  exact ⟨⟨hRhoNonneg, hRhoLtOne⟩, hStat, hMov⟩

/-! ## 3. Coupled `止 / 观` Stability Theorem -/

/-- **Coupled `止 / 观` Dual-Necessity Stability Theorem:**
Combines `止` (reflective-pause small-gain damping `μ₁, μ₂` via `affective_amplification_vs_reflective_pause_dichotomy`)
with `观` (residual ground pass-through `1 - lam > 0` via `residual_passthrough_contracts_and_tracks_moving_ground`),
and proves BOTH safeguards are necessary:
- Dropping `止` (`μ₁ = μ₂ = 0`, `1 < k₁ * k₂`) causes finite-time affective runaway (`¬ Viability.Kernel`);
- Dropping `观` (`lam = 1`) freezes judgment at `θ₀` forever (`θ_t = θ₀`), failing to adapt when ground shifts! -/
theorem zhi_guan_damping_and_recalibration_stability
    {k₁ k₂ μ₁ μ₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hAmplify : 1 < k₁ * k₂)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hDamped : k₁ * k₂ ≤ (1 + μ₁) * (1 + μ₂))
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) (R : ℝ)
    (hx₀Bound : smallGainStorage (gainComp (dampedSymbolicGain k₁ μ₁))
      (gainComp (dampedSymbolicGain k₂ μ₂))
      (dampedSymbolicGain k₁ μ₁) (dampedSymbolicGain k₂ μ₂) x₀ ≤ R)
    (η lam θ₀ θ_star Δ R_track : ℝ) (target : Nat → ℝ)
    (hStepPos : 0 < η * (1 - lam)) (hStepLeOne : η * (1 - lam) ≤ 1)
    (hDrift : ∀ t : Nat, |target (t + 1) - target t| ≤ Δ)
    (hRadius : Δ ≤ R_track * (η * (1 - lam))) (hInit : |θ₀ - target 0| ≤ R_track) :
    Becoming.Viability.Kernel
      (crossFeedbackProcess (gainComp (dampedSymbolicGain k₁ μ₁))
        (gainComp (dampedSymbolicGain k₂ μ₂)))
      (fun x => smallGainStorage (gainComp (dampedSymbolicGain k₁ μ₁))
        (gainComp (dampedSymbolicGain k₂ μ₂))
        (dampedSymbolicGain k₁ μ₁) (dampedSymbolicGain k₂ μ₂) x ≤ R) x₀ ∧
    (∀ t : Nat, |judgeMovingOrbit η lam θ₀ target t - target t| ≤ R_track) ∧
    (¬ Becoming.Viability.Kernel
      (crossFeedbackProcess (gainComp (dampedSymbolicGain k₁ 0))
        (gainComp (dampedSymbolicGain k₂ 0)))
      (fun x => smallGainStorage (gainComp (dampedSymbolicGain k₁ 0))
        (gainComp (dampedSymbolicGain k₂ 0))
        (dampedSymbolicGain k₁ 0) (dampedSymbolicGain k₂ 0) x ≤ R) x₀) ∧
    (∀ t : Nat, judgeStationaryOrbit η 1 θ₀ θ_star t = θ₀) :=
  have hZhi := affective_amplification_vs_reflective_pause_dichotomy
    hk₁ hk₂ hAmplify hμ₁ hμ₂ hDamped hx₀ R hx₀Bound
  have hGuan := residual_passthrough_contracts_and_tracks_moving_ground
    η lam θ₀ θ_star Δ R_track target hStepPos hStepLeOne hDrift hRadius hInit
  have hFreeze := pure_self_refit_freezes_judgment_under_drift η θ₀ θ_star target
  ⟨hZhi.2, hGuan.2.2, hZhi.1.2, fun t => (hFreeze.1 t).1⟩

end SymbolicFlow
