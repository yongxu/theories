import SurvivalDistinguishability
import ObservationalChannels.ObservationalFidelity
import ConstructiveSynthesis.VilleSupermartingale
import ConstructiveSynthesis.NonStationarySGDTracking
import Mathlib.Tactic

/-!
# Online Operator Drift, Change-Point Mixture Ville, & Reserve-Gated SGD (`AlignmentFrontiers.OnlineDriftAndChangePointVille`)

Row `AF1`, Layer `L2` (`Mathlib` standard axioms `{propext, Classical.choice, Quot.sound}`).

Addresses the online-learning oversight failures observed in `real-learner` (`Arm C`),
`transformer-superposition-guard` (`H2` KT convergence lag), and `B1`/`B5` (`high_lr` overshoot):
1. **Time-Varying `K_t` Online Krylov Perturbation & `Arm C` Drift Wall:**
   - `timeVaryingSurvVec` tracks survival under a step-indexed operator sequence `K : ℕ → Mode → S → S → ℝ`.
   - `timeVarying_survVec_drift_bound`: under substochastic rows (`0 ≤ K t a s s'` and row sum `≤ 1`)
     and per-step `ℓ₁` drift `≤ Δ`, the discrepancy between online survival and frozen `t₀` survival
     over a mode word `w` of length `L` is bounded by `(triNum L : ℝ) * Δ` (where `2 * triNum L = L * (L - 1)`).
   - `online_mode_distinguishable_of_gap_gt_drift`: whenever frozen separation exceeds
     `2 * (triNum w.length : ℝ) * Δ`, online mode-switch distinguishability survives.
   - `online_drift_blinds_mode_switch_wall`: concrete 2-state drifting witness with frozen
     separation `3/4` at length `2`, yet step drift `Δ = 3/2` produces exact online collision
     (`timeVaryingSurvVec K 0 [(), ()] false = timeVaryingSurvVec K 0 [(), ()] true = 1/2`),
     explaining why frozen-checkpoint auditors can pass while online updating (`Arm C`) blinds them.
2. **Change-Point Mixture Ville Supermartingale:**
   - `telescopingPrior_sum_eq`: `∑ s < N, 1 / ((s + 1) * (s + 2)) = 1 - 1 / (N + 1) < 1`.
   - `delayedProcess_isNonnegSupermartingale`: delaying an invariant-kernel supermartingale `M_tail`
     until onset time `s` preserves `IsNonnegSupermartingale` and `≤ 1` at `[]`.
   - `changepoint_mixture_anytime_ville`: directly invokes
     `ConstructiveSynthesis.Ville.anytime_ville_inequality` for any weighted mixture
     `∑ s < N, w s * M_fam s` with `0 ≤ w s`, `∑ w s ≤ 1`, certifying anytime false-alarm bound `≤ α`.
   - `changepoint_mixture_detection_dominance`: each onset component `s < N` crosses `1 / α`
     once `M_fam s h ≥ 1 / (w s * α)`, incurring polynomial `(s + 1)(s + 2)` rather than exponential dilution.
3. **Reserve-Gated Trust-Region Step Coupling:**
   - `reserve_gated_trust_region_certifies_kernel`: couples headroom-bounded step size `η` directly
     into `ConstructiveSynthesis.SGDTracking.moving_target_sgd_certifies_kernel` alongside the
     sharp overshoot divergence wall `ConstructiveSynthesis.SGDTracking.sgd_overshoot_diverges_wall`.

Rule 2 boundary: `StepDriftBounded`, `SubstochasticRows`, known null transition kernels `K`, and
cocoercivity constants `(μ, L)` are model hypotheses; whether a deployed neural training loop
obeys them is empirical recognition outside these proofs.
-/

namespace AlignmentFrontiers

open scoped BigOperators
open Classical
open ConstructiveSynthesis.Ville
open ConstructiveSynthesis.SGDTracking

/-! ## Part 1: Time-Varying `K_t` Online Krylov Drift & `Arm C` Collision Wall -/

/-- Triangular number `0 + 1 + ... + (m - 1)` for clean inductive drift bounds. -/
def triNum : ℕ → ℕ
  | 0 => 0
  | m + 1 => triNum m + m

theorem two_mul_triNum : ∀ m : ℕ, 2 * triNum m = m * (m - 1)
  | 0 => rfl
  | m + 1 => by
      have ih := two_mul_triNum m
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [triNum, hsub]
      cases m with
      | zero => simp [triNum]
      | succ k =>
          have hk : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          rw [hk] at ih
          linarith [Nat.mul_succ (k + 1) (k + 1), Nat.succ_mul (k + 1) k]

/-- Mode-indexed survival vector under a time-varying operator sequence `K : ℕ → Mode → S → S → ℝ`
starting at step `t`. -/
noncomputable def timeVaryingSurvVec {S Mode : Type*} [Fintype S]
    (K : ℕ → Mode → S → S → ℝ) (t : ℕ) : List Mode → S → ℝ
  | [] => fun _ => 1
  | a :: w => fun s => ∑ s', K t a s s' * timeVaryingSurvVec K (t + 1) w s'

/-- Every row of `K t a` is nonnegative and sums to at most `1`. -/
def SubstochasticRows {S Mode : Type*} [Fintype S]
    (K : ℕ → Mode → S → S → ℝ) : Prop :=
  ∀ t a s, (∀ s', 0 ≤ K t a s s') ∧ ∑ s', K t a s s' ≤ 1

/-- Adjacent-step row `ℓ₁` operator drift is bounded by `Δ`. -/
def StepDriftBounded {S Mode : Type*} [Fintype S]
    (K : ℕ → Mode → S → S → ℝ) (Δ : ℝ) : Prop :=
  ∀ t a s, ∑ s', |K (t + 1) a s s' - K t a s s'| ≤ Δ

theorem timeVaryingSurvVec_bounds {S Mode : Type*} [Fintype S]
    {K : ℕ → Mode → S → S → ℝ} (hSub : SubstochasticRows K) :
    ∀ (w : List Mode) (t : ℕ) (s : S),
      0 ≤ timeVaryingSurvVec K t w s ∧ timeVaryingSurvVec K t w s ≤ 1
  | [], _, _ => ⟨zero_le_one, le_rfl⟩
  | a :: w, t, s => by
      have ih := fun s' => timeVaryingSurvVec_bounds hSub w (t + 1) s'
      have hnn : ∀ s', 0 ≤ K t a s s' * timeVaryingSurvVec K (t + 1) w s' := fun s' =>
        mul_nonneg ((hSub t a s).1 s') (ih s').1
      have hle : ∑ s', K t a s s' * timeVaryingSurvVec K (t + 1) w s' ≤ ∑ s', K t a s s' :=
        Finset.sum_le_sum fun s' _ =>
          mul_le_of_le_one_right ((hSub t a s).1 s') (ih s').2
      exact ⟨Finset.sum_nonneg fun s' _ => hnn s', hle.trans (hSub t a s).2⟩

theorem step_drift_telescope {S Mode : Type*} [Fintype S]
    {K : ℕ → Mode → S → S → ℝ} {Δ : ℝ} (hDrift : StepDriftBounded K Δ) (t₀ : ℕ) :
    ∀ (k : ℕ) (a : Mode) (s : S),
      ∑ s', |K (t₀ + k) a s s' - K t₀ a s s'| ≤ (k : ℝ) * Δ
  | 0, a, s => by simp
  | k + 1, a, s => by
      have ih := step_drift_telescope hDrift t₀ k a s
      have hStep := hDrift (t₀ + k) a s
      have hTri : ∀ s', |K (t₀ + (k + 1)) a s s' - K t₀ a s s'| ≤
          |K (t₀ + k + 1) a s s' - K (t₀ + k) a s s'| + |K (t₀ + k) a s s' - K t₀ a s s'| :=
        fun s' => by
          rw [show t₀ + (k + 1) = t₀ + k + 1 by omega]
          exact abs_sub_le _ _ _
      calc ∑ s', |K (t₀ + (k + 1)) a s s' - K t₀ a s s'|
          ≤ ∑ s', (|K (t₀ + k + 1) a s s' - K (t₀ + k) a s s'| +
              |K (t₀ + k) a s s' - K t₀ a s s'|) := Finset.sum_le_sum fun s' _ => hTri s'
        _ = (∑ s', |K (t₀ + k + 1) a s s' - K (t₀ + k) a s s'|) +
              (∑ s', |K (t₀ + k) a s s' - K t₀ a s s'|) := Finset.sum_add_distrib
        _ ≤ Δ + (k : ℝ) * Δ := add_le_add hStep ih
        _ = ((k + 1 : ℕ) : ℝ) * Δ := by push_cast; ring

theorem timeVarying_survVec_drift_shifted {S Mode : Type*} [Fintype S]
    {K : ℕ → Mode → S → S → ℝ} {Δ : ℝ}
    (hSub : SubstochasticRows K) (hDrift : StepDriftBounded K Δ) (t₀ : ℕ) :
    ∀ (w : List Mode) (k : ℕ) (s : S),
      |timeVaryingSurvVec K (t₀ + k) w s - SurvivalDistinguishability.survVec (K t₀) w s| ≤
        ((w.length * k + triNum w.length : ℕ) : ℝ) * Δ
  | [], k, s => by simp [timeVaryingSurvVec, SurvivalDistinguishability.survVec]
  | a :: w, k, s => by
      have ih := fun s' => timeVarying_survVec_drift_shifted hSub hDrift t₀ w (k + 1) s'
      have hSplit :
          timeVaryingSurvVec K (t₀ + k) (a :: w) s - SurvivalDistinguishability.survVec (K t₀) (a :: w) s =
          (∑ s', (K (t₀ + k) a s s' - K t₀ a s s') * timeVaryingSurvVec K (t₀ + k + 1) w s') +
          (∑ s', K t₀ a s s' *
            (timeVaryingSurvVec K (t₀ + k + 1) w s' - SurvivalDistinguishability.survVec (K t₀) w s')) := by
        simp only [timeVaryingSurvVec, SurvivalDistinguishability.survVec]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s' _ => ?_
        ring
      have hTerm1 :
          |∑ s', (K (t₀ + k) a s s' - K t₀ a s s') * timeVaryingSurvVec K (t₀ + k + 1) w s'| ≤
            (k : ℝ) * Δ := by
        calc |∑ s', (K (t₀ + k) a s s' - K t₀ a s s') * timeVaryingSurvVec K (t₀ + k + 1) w s'|
            ≤ ∑ s', |(K (t₀ + k) a s s' - K t₀ a s s') *
                timeVaryingSurvVec K (t₀ + k + 1) w s'| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s', |K (t₀ + k) a s s' - K t₀ a s s'| := by
              refine Finset.sum_le_sum fun s' _ => ?_
              have hb := timeVaryingSurvVec_bounds hSub w (t₀ + k + 1) s'
              rw [abs_mul, abs_of_nonneg hb.1]
              exact mul_le_of_le_one_right (abs_nonneg _) hb.2
          _ ≤ (k : ℝ) * Δ := step_drift_telescope hDrift t₀ k a s
      have hTerm2 :
          |∑ s', K t₀ a s s' *
              (timeVaryingSurvVec K (t₀ + k + 1) w s' - SurvivalDistinguishability.survVec (K t₀) w s')| ≤
            ((w.length * (k + 1) + triNum w.length : ℕ) : ℝ) * Δ := by
        calc |∑ s', K t₀ a s s' *
                (timeVaryingSurvVec K (t₀ + k + 1) w s' - SurvivalDistinguishability.survVec (K t₀) w s')|
            ≤ ∑ s', |K t₀ a s s' *
                (timeVaryingSurvVec K (t₀ + k + 1) w s' - SurvivalDistinguishability.survVec (K t₀) w s')| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ s', K t₀ a s s' *
                |timeVaryingSurvVec K (t₀ + k + 1) w s' - SurvivalDistinguishability.survVec (K t₀) w s'| := by
              refine Finset.sum_congr rfl fun s' _ => ?_
              rw [abs_mul, abs_of_nonneg ((hSub t₀ a s).1 s')]
          _ ≤ ∑ s', K t₀ a s s' * (((w.length * (k + 1) + triNum w.length : ℕ) : ℝ) * Δ) := by
              refine Finset.sum_le_sum fun s' _ =>
                mul_le_mul_of_nonneg_left (by simpa [Nat.add_assoc] using ih s') ((hSub t₀ a s).1 s')
          _ = (∑ s', K t₀ a s s') * (((w.length * (k + 1) + triNum w.length : ℕ) : ℝ) * Δ) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (((w.length * (k + 1) + triNum w.length : ℕ) : ℝ) * Δ) := by
              have hΔ0 : 0 ≤ Δ := by
                have hs := step_drift_telescope hDrift t₀ 1 a s
                have hnn : 0 ≤ ∑ s', |K (t₀ + 1) a s s' - K t₀ a s s'| :=
                  Finset.sum_nonneg fun _ _ => abs_nonneg _
                simpa using hnn.trans hs
              exact mul_le_mul_of_nonneg_right (hSub t₀ a s).2 (mul_nonneg (Nat.cast_nonneg _) hΔ0)
          _ = ((w.length * (k + 1) + triNum w.length : ℕ) : ℝ) * Δ := one_mul _
      have hAlg : (w.length + 1) * k + triNum (w.length + 1) =
          k + (w.length * (k + 1) + triNum w.length) := by
        rw [triNum]
        ring
      calc |timeVaryingSurvVec K (t₀ + k) (a :: w) s - SurvivalDistinguishability.survVec (K t₀) (a :: w) s|
          = |(∑ s', (K (t₀ + k) a s s' - K t₀ a s s') * timeVaryingSurvVec K (t₀ + k + 1) w s') +
              (∑ s', K t₀ a s s' *
                (timeVaryingSurvVec K (t₀ + k + 1) w s' - SurvivalDistinguishability.survVec (K t₀) w s'))| :=
            congrArg abs hSplit
        _ ≤ |∑ s', (K (t₀ + k) a s s' - K t₀ a s s') * timeVaryingSurvVec K (t₀ + k + 1) w s'| +
              |∑ s', K t₀ a s s' *
                (timeVaryingSurvVec K (t₀ + k + 1) w s' - SurvivalDistinguishability.survVec (K t₀) w s')| :=
            abs_add_le _ _
        _ ≤ (k : ℝ) * Δ + ((w.length * (k + 1) + triNum w.length : ℕ) : ℝ) * Δ :=
            add_le_add hTerm1 hTerm2
        _ = (((w.length + 1) * k + triNum (w.length + 1) : ℕ) : ℝ) * Δ := by
            rw [hAlg]
            push_cast
            ring

/-- **Time-Varying Online Krylov Drift Bound (`timeVarying_survVec_drift_bound`):**
Over any mode word `w` of length `L`, online step-by-step survival starting at `t₀` differs from
the frozen-checkpoint survival `SurvivalDistinguishability.survVec (K t₀) w s` by at most
`(triNum w.length : ℝ) * Δ` (with `2 * triNum L = L * (L - 1)`). -/
theorem timeVarying_survVec_drift_bound {S Mode : Type*} [Fintype S]
    {K : ℕ → Mode → S → S → ℝ} {Δ : ℝ}
    (hSub : SubstochasticRows K) (hDrift : StepDriftBounded K Δ)
    (t₀ : ℕ) (w : List Mode) (s : S) :
    |timeVaryingSurvVec K t₀ w s - SurvivalDistinguishability.survVec (K t₀) w s| ≤
      (triNum w.length : ℝ) * Δ := by
  simpa using timeVarying_survVec_drift_shifted hSub hDrift t₀ w 0 s

/-- **Online Distinguishability Survival (`online_mode_distinguishable_of_gap_gt_drift`):**
If two states `x, y` are separated at frozen checkpoint `t₀` by strictly more than
`2 * (triNum w.length : ℝ) * Δ`, their online time-varying survival probabilities stay strictly
separated. -/
theorem online_mode_distinguishable_of_gap_gt_drift {S Mode : Type*} [Fintype S]
    {K : ℕ → Mode → S → S → ℝ} {Δ : ℝ}
    (hSub : SubstochasticRows K) (hDrift : StepDriftBounded K Δ)
    (t₀ : ℕ) (w : List Mode) {x y : S}
    (hGap : 2 * ((triNum w.length : ℝ) * Δ) <
      |SurvivalDistinguishability.survVec (K t₀) w x - SurvivalDistinguishability.survVec (K t₀) w y|) :
    timeVaryingSurvVec K t₀ w x ≠ timeVaryingSurvVec K t₀ w y := by
  intro hEq
  have hx := timeVarying_survVec_drift_bound hSub hDrift t₀ w x
  have hy := timeVarying_survVec_drift_bound hSub hDrift t₀ w y
  have hTri :
      |SurvivalDistinguishability.survVec (K t₀) w x - SurvivalDistinguishability.survVec (K t₀) w y| ≤
        |timeVaryingSurvVec K t₀ w x - SurvivalDistinguishability.survVec (K t₀) w x| +
        |timeVaryingSurvVec K t₀ w y - SurvivalDistinguishability.survVec (K t₀) w y| := by
    have hId : SurvivalDistinguishability.survVec (K t₀) w x - SurvivalDistinguishability.survVec (K t₀) w y =
        (timeVaryingSurvVec K t₀ w x - SurvivalDistinguishability.survVec (K t₀) w x) * (-1) +
        (timeVaryingSurvVec K t₀ w y - SurvivalDistinguishability.survVec (K t₀) w y) := by
      rw [hEq]
      ring
    calc |SurvivalDistinguishability.survVec (K t₀) w x - SurvivalDistinguishability.survVec (K t₀) w y|
        = |(timeVaryingSurvVec K t₀ w x - SurvivalDistinguishability.survVec (K t₀) w x) * (-1) +
            (timeVaryingSurvVec K t₀ w y - SurvivalDistinguishability.survVec (K t₀) w y)| :=
          congrArg abs hId
      _ ≤ |(timeVaryingSurvVec K t₀ w x - SurvivalDistinguishability.survVec (K t₀) w x) * (-1)| +
            |timeVaryingSurvVec K t₀ w y - SurvivalDistinguishability.survVec (K t₀) w y| :=
          abs_add_le _ _
      _ = |timeVaryingSurvVec K t₀ w x - SurvivalDistinguishability.survVec (K t₀) w x| +
            |timeVaryingSurvVec K t₀ w y - SurvivalDistinguishability.survVec (K t₀) w y| := by
          simp
  linarith

/-- Concrete 2-state drifting operator family witnessing `Arm C` online mode-switch collapse:
frozen at `t = 0`, states `false` and `true` separate with survival `1/4` vs `1`; under step
drift `Δ = 3/2`, online evaluation at `t = 0` collides at `1/2 = 1/2`. -/
noncomputable def armCDriftKernel : ℕ → Unit → Bool → Bool → ℝ
  | 0, _, false, s' => if s' = false then 1 / 2 else 0
  | 0, _, true, s' => if s' = true then 1 else 0
  | _ + 1, _, false, s' => if s' = false then 1 else 0
  | _ + 1, _, true, s' => if s' = false then 1 / 2 else 0

theorem armCDriftKernel_substochastic : SubstochasticRows armCDriftKernel := by
  intro t _ s
  rcases t with _ | t <;> cases s <;> constructor
  · intro s'; cases s' <;> norm_num [armCDriftKernel]
  · simp [armCDriftKernel, Fintype.sum_bool]; norm_num
  · intro s'; cases s' <;> norm_num [armCDriftKernel]
  · simp [armCDriftKernel, Fintype.sum_bool]
  · intro s'; cases s' <;> norm_num [armCDriftKernel]
  · simp [armCDriftKernel, Fintype.sum_bool]
  · intro s'; cases s' <;> norm_num [armCDriftKernel]
  · simp [armCDriftKernel, Fintype.sum_bool]; norm_num

theorem armCDriftKernel_stepDrift : StepDriftBounded armCDriftKernel (3 / 2) := by
  intro t _ s
  rcases t with _ | t <;> cases s <;> simp [armCDriftKernel, Fintype.sum_bool] <;> norm_num

/-- **Online Drift Blinds Mode-Switch Monitor Wall (`online_drift_blinds_mode_switch_wall`):**
Exhibits a concrete substochastic `StepDriftBounded (3/2)` family where frozen survival separates
`false` (`1/4`) from `true` (`1`) on `[(), ()]`, yet online survival collides (`1/2 = 1/2`). -/
theorem online_drift_blinds_mode_switch_wall :
    SubstochasticRows armCDriftKernel ∧
    StepDriftBounded armCDriftKernel (3 / 2) ∧
    SurvivalDistinguishability.survVec (armCDriftKernel 0) [(), ()] false ≠
      SurvivalDistinguishability.survVec (armCDriftKernel 0) [(), ()] true ∧
    timeVaryingSurvVec armCDriftKernel 0 [(), ()] false =
      timeVaryingSurvVec armCDriftKernel 0 [(), ()] true := by
  refine ⟨armCDriftKernel_substochastic, armCDriftKernel_stepDrift, ?_, ?_⟩
  · have hf : SurvivalDistinguishability.survVec (armCDriftKernel 0) [(), ()] false = 1 / 4 := by
      simp [SurvivalDistinguishability.survVec, armCDriftKernel, Fintype.sum_bool]
      norm_num
    have ht : SurvivalDistinguishability.survVec (armCDriftKernel 0) [(), ()] true = 1 := by
      simp [SurvivalDistinguishability.survVec, armCDriftKernel, Fintype.sum_bool]
    rw [hf, ht]
    norm_num
  · have hf : timeVaryingSurvVec armCDriftKernel 0 [(), ()] false = 1 / 2 := by
      simp [timeVaryingSurvVec, armCDriftKernel, Fintype.sum_bool]
      norm_num
    have ht : timeVaryingSurvVec armCDriftKernel 0 [(), ()] true = 1 / 2 := by
      simp [timeVaryingSurvVec, armCDriftKernel, Fintype.sum_bool]
      norm_num
    rw [hf, ht]

/-! ## Part 2: Change-Point Mixture Ville Supermartingale -/

/-- Proper heavy-tailed change-point onset prior `π(s) = 1 / ((s + 1)(s + 2))`. -/
noncomputable def telescopingPrior (s : ℕ) : ℝ :=
  1 / (((s : ℝ) + 1) * ((s : ℝ) + 2))

theorem telescopingPrior_nonneg (s : ℕ) : 0 ≤ telescopingPrior s := by
  unfold telescopingPrior
  positivity

theorem telescopingPrior_pos (s : ℕ) : 0 < telescopingPrior s := by
  unfold telescopingPrior
  positivity

theorem telescopingPrior_eq_sub (s : ℕ) :
    telescopingPrior s = 1 / ((s : ℝ) + 1) - 1 / ((s : ℝ) + 2) := by
  unfold telescopingPrior
  have h1 : (s : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (s : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Exact finite sum `∑ s < N, 1 / ((s + 1)(s + 2)) = 1 - 1 / (N + 1)`. -/
theorem telescopingPrior_sum_eq : ∀ N : ℕ,
    ∑ s ∈ Finset.range N, telescopingPrior s = 1 - 1 / ((N : ℝ) + 1)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ, telescopingPrior_sum_eq N, telescopingPrior_eq_sub N]
      push_cast
      ring

theorem telescopingPrior_sum_le_one (N : ℕ) :
    ∑ s ∈ Finset.range N, telescopingPrior s ≤ 1 := by
  rw [telescopingPrior_sum_eq]
  have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
  linarith

/-- Delayed-onset process: stays at `1` before length `s`, then evaluates `M_tail` on the
post-onset observation suffix `h.take (h.length - s)` (remembering `h` is reverse-chronological). -/
def delayedProcess {Obs : Type*} (s : ℕ) (M_tail : List Obs → ℝ) (h : List Obs) : ℝ :=
  if h.length < s then 1 else M_tail (h.take (h.length - s))

/-- Delayed-onset supermartingale preservation under a stationary transition law `K₀`. -/
theorem delayedProcess_isNonnegSupermartingale {Obs : Type*} [Fintype Obs]
    (K₀ : ObservationalFidelity.FinDist Obs) (s : ℕ) (M_tail : List Obs → ℝ)
    (hNonneg : ∀ h, 0 ≤ M_tail h)
    (hInit : M_tail [] ≤ 1)
    (hStep : ∀ h, ∑ o : Obs, K₀.w o * M_tail (o :: h) ≤ M_tail h) :
    IsNonnegSupermartingale (fun _ => K₀) (delayedProcess s M_tail) ∧
    delayedProcess s M_tail [] ≤ 1 := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · unfold delayedProcess
    split_ifs
    · exact zero_le_one
    · exact hNonneg _
  · by_cases hlt1 : h.length + 1 < s
    · have hlt0 : h.length < s := by omega
      have h1 : delayedProcess s M_tail h = 1 := if_pos hlt0
      have h2 : ∀ o : Obs, delayedProcess s M_tail (o :: h) = 1 := fun o => by
        unfold delayedProcess
        rw [List.length_cons]
        exact if_pos hlt1
      simp only [h1, h2, mul_one]
      exact le_of_eq K₀.sum_eq_one
    · by_cases hlt0 : h.length < s
      · have heq : h.length + 1 = s := by omega
        have h1 : delayedProcess s M_tail h = 1 := if_pos hlt0
        have h2 : ∀ o : Obs, delayedProcess s M_tail (o :: h) = M_tail [] := fun o => by
          unfold delayedProcess
          rw [List.length_cons, if_neg hlt1]
          have hz : h.length + 1 - s = 0 := by omega
          rw [hz, List.take_zero]
        simp only [h1, h2]
        calc ∑ o : Obs, K₀.w o * M_tail []
            = (∑ o : Obs, K₀.w o) * M_tail [] := (Finset.sum_mul _ _ _).symm
          _ = 1 * M_tail [] := by rw [K₀.sum_eq_one]
          _ = M_tail [] := one_mul _
          _ ≤ 1 := hInit
      · have hge : s ≤ h.length := Nat.le_of_not_lt hlt0
        have h1 : delayedProcess s M_tail h = M_tail (h.take (h.length - s)) :=
          if_neg hlt0
        have h2 : ∀ o : Obs,
            delayedProcess s M_tail (o :: h) = M_tail (o :: h.take (h.length - s)) := fun o => by
          unfold delayedProcess
          rw [List.length_cons, if_neg hlt1]
          have hsub : h.length + 1 - s = (h.length - s) + 1 := by omega
          rw [hsub, List.take_succ_cons]
        simp only [h1, h2]
        exact hStep (h.take (h.length - s))
  · unfold delayedProcess
    split_ifs
    · exact le_rfl
    · exact hInit

/-- Weighted mixture of a finite family of onset processes `M_fam`. -/
def mixtureProcess {Obs : Type*} (N : ℕ) (w : ℕ → ℝ) (M_fam : ℕ → List Obs → ℝ)
    (h : List Obs) : ℝ :=
  ∑ s ∈ Finset.range N, w s * M_fam s h

/-- **Change-Point Mixture Supermartingale (`changepoint_mixture_is_supermartingale`):**
Any nonnegative sub-probability mixture (`∑ w s ≤ 1`) of nonnegative supermartingales with
initial value `≤ 1` is itself a nonnegative supermartingale with initial value `≤ 1`. -/
theorem changepoint_mixture_is_supermartingale {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (N : ℕ) (w : ℕ → ℝ) (M_fam : ℕ → List Obs → ℝ)
    (hwNonneg : ∀ s < N, 0 ≤ w s) (hwSum : ∑ s ∈ Finset.range N, w s ≤ 1)
    (hFam : ∀ s < N, IsNonnegSupermartingale K (M_fam s) ∧ M_fam s [] ≤ 1) :
    IsNonnegSupermartingale K (mixtureProcess N w M_fam) ∧
    mixtureProcess N w M_fam [] ≤ 1 := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · unfold mixtureProcess
    exact Finset.sum_nonneg fun s hs =>
      mul_nonneg (hwNonneg s (Finset.mem_range.mp hs)) ((hFam s (Finset.mem_range.mp hs)).1.1 h)
  · unfold mixtureProcess
    calc ∑ o : Obs, (K h).w o * ∑ s ∈ Finset.range N, w s * M_fam s (o :: h)
        = ∑ o : Obs, ∑ s ∈ Finset.range N, w s * ((K h).w o * M_fam s (o :: h)) := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          ring
      _ = ∑ s ∈ Finset.range N, w s * ∑ o : Obs, (K h).w o * M_fam s (o :: h) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ s ∈ Finset.range N, w s * M_fam s h := by
          refine Finset.sum_le_sum fun s hs =>
            mul_le_mul_of_nonneg_left ((hFam s (Finset.mem_range.mp hs)).1.2 h)
              (hwNonneg s (Finset.mem_range.mp hs))
  · unfold mixtureProcess
    calc ∑ s ∈ Finset.range N, w s * M_fam s []
        ≤ ∑ s ∈ Finset.range N, w s * 1 := by
          refine Finset.sum_le_sum fun s hs =>
            mul_le_mul_of_nonneg_left ((hFam s (Finset.mem_range.mp hs)).2)
              (hwNonneg s (Finset.mem_range.mp hs))
      _ = ∑ s ∈ Finset.range N, w s := Finset.sum_congr rfl fun _ _ => mul_one _
      _ ≤ 1 := hwSum

/-- **Change-Point Mixture Anytime-Valid Ville Inequality (`changepoint_mixture_anytime_ville`):**
Directly invokes `ConstructiveSynthesis.Ville.anytime_ville_inequality`: under the composite
mixture supermartingale (including `telescopingPrior`), the finite-horizon crossing probability
up to `T` is at most `α` for ALL `T : ℕ` and `α > 0`. -/
theorem changepoint_mixture_anytime_ville {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (N : ℕ) (w : ℕ → ℝ) (M_fam : ℕ → List Obs → ℝ)
    (hwNonneg : ∀ s < N, 0 ≤ w s) (hwSum : ∑ s ∈ Finset.range N, w s ≤ 1)
    (hFam : ∀ s < N, IsNonnegSupermartingale K (M_fam s) ∧ M_fam s [] ≤ 1)
    {α : ℝ} (hα : 0 < α) (T : ℕ) :
    treeProb K (crossed (mixtureProcess N w M_fam) (1 / α)) [] T ≤ α := by
  have hMix := changepoint_mixture_is_supermartingale K N w M_fam hwNonneg hwSum hFam
  exact anytime_ville_inequality K (mixtureProcess N w M_fam) hα hMix.1 hMix.2 T

/-- **Mixture Component Detection Dominance (`changepoint_mixture_detection_dominance`):**
For any onset `s < N` with `0 < w s`, the mixture exceeds `1 / α` as soon as the single-onset
component `M_fam s` reaches `1 / (w s * α)`, avoiding single-origin linear dilution. -/
theorem changepoint_mixture_detection_dominance {Obs : Type*}
    (N : ℕ) (w : ℕ → ℝ) (M_fam : ℕ → List Obs → ℝ)
    (hwNonneg : ∀ s' < N, 0 ≤ w s') (hNonneg : ∀ s' < N, ∀ h, 0 ≤ M_fam s' h)
    {s : ℕ} (hs : s < N) (hws : 0 < w s) {α : ℝ} (hα : 0 < α) {h : List Obs}
    (hCross : 1 / (w s * α) ≤ M_fam s h) :
    1 / α ≤ mixtureProcess N w M_fam h := by
  have hTerm : 1 / α ≤ w s * M_fam s h := by
    have hmul : 1 / α = w s * (1 / (w s * α)) := by
      have hwne : w s ≠ 0 := ne_of_gt hws
      have hαne : α ≠ 0 := ne_of_gt hα
      field_simp
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hCross (le_of_lt hws)
  have hSingle : w s * M_fam s h ≤ mixtureProcess N w M_fam h := by
    unfold mixtureProcess
    exact Finset.single_le_sum
      (fun s' hs' => mul_nonneg (hwNonneg s' (Finset.mem_range.mp hs'))
        (hNonneg s' (Finset.mem_range.mp hs') h))
      (Finset.mem_range.mpr hs)
  exact hTerm.trans hSingle

/-! ## Part 3: Reserve-Gated Trust-Region Step Coupling -/

/-- **Reserve-Gated Trust-Region Viability (`reserve_gated_trust_region_certifies_kernel`):**
When the learner step size `η` is clamped inside the reserve-feasible trust-region window
`contractRate μ L η * R + (η * b_noise + δ_drift) ≤ R`, `movingTargetProcess` preserves
`Becoming.Viability.Kernel (trackingGuard R)` eternally (calling
`ConstructiveSynthesis.SGDTracking.moving_target_sgd_certifies_kernel`), contrasted directly
with `sgd_overshoot_diverges_wall` (`2 / L < η`). -/
theorem reserve_gated_trust_region_certifies_kernel {d : ℕ}
    {μ L η b_noise δ_drift R : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η)
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hcoco : ∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar)
    (hGate : contractRate μ L η * R + (η * b_noise + δ_drift) ≤ R) :
    Becoming.Viability.Certificate
        (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) (trackingGuard R) ∧
    (∀ s, trackingGuard R s →
      Becoming.Viability.Kernel
        (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) s) := by
  have hSGD := moving_target_sgd_certifies_kernel hμL hη gradAt hcoco hGate
  exact ⟨hSGD.1, hSGD.2.1⟩

/-- Companion wall re-export: any ungated step size `2 / L < η` diverges beyond every finite
radius `R` on the `L`-quadratic (`sgd_overshoot_diverges_wall`). -/
theorem ungated_step_overshoot_wall {L η : ℝ} (hL : 0 < L) (hη : 2 / L < η)
    {w₀ wStar : Fin 1 → ℝ} (hne : w₀ ≠ wStar) (R : ℝ) :
    ∃ t : ℕ, R < eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) :=
  (sgd_overshoot_diverges_wall hL hη hne).2.2.2 R

end AlignmentFrontiers
