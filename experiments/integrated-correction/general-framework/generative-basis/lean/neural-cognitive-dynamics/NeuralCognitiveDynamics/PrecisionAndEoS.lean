import ProbabilityCore.DonskerVaradhan
import ConstructiveSynthesis.NonStationarySGDTrackingTheory
import Becoming.Viability
import Mathlib.Tactic

/-!
# Primitives 3 & 4: Precision-Weighted Hierarchical Inference & EoS / Adaptive-Lag Tracking (`NeuralCognitiveDynamics.PrecisionAndEoS`)

Continuous (`Mathlib`, standard 3 axioms `{propext, Classical.choice, Quot.sound}`) formalization
closing `FREE-ENERGY-PRINCIPLE.md` §5 and extending `ConstructiveSynthesis.SGDTracking`:
1. **Primitive 3 — Precision-Weighted Hierarchical Predictive Coding:**
   - `calibrated_precision_tracking_tube`: `L`-layer bottom-up pass-through predictive coding
     with calibrated precisions `0 < ρ_min ≤ η * Π ℓ ≤ ρ_max ≤ 1` certifies
     `Becoming.Viability.Certificate` and eternal `Becoming.Viability.Kernel` under drifting
     sensory world `y_t` via geometric layer weights `δ ^ ℓ.val` (`δ = ρ_min / (2 * ρ_max)`).
   - `over_precision_delusion_lock_wall`: when prior precision dominates sensory precision so
     effective sensory gain vanishes, internal beliefs freeze at the prior while world error grows
     unboundedly (`¬ Becoming.Viability.Kernel`).
   - `zero_precision_blindness_wall`: when all layer precisions vanish (`Π ℓ = 0`), sensory drift
     never passes through any layer (`¬ Becoming.Viability.Kernel`).
   - `precision_donsker_varadhan_bridge`: bridges precision/inverse-temperature `Π > 0` directly
     to `ProbabilityCore.DonskerVaradhan` (`riskSensitiveValue`, `dvObjective`, `tiltedLaw`),
     proving monotonicity in `Π`, exact KL gap `(1 / Π) * klDiv`, and the two endpoint limits
     `Π → 0⁺` (prior expectation) and `Π → +∞` (worst-case supremum).
2. **Primitive 4 — Edge-of-Stability (EoS) & Stateful Momentum / Adaptive-Lag Tracking:**
   - `eos_local_overshoot_near_origin`: non-convex saturating gradient `eosGrad` satisfies
     `η * L₀ > 2` near equilibrium so small perturbations strictly amplify (`‖e'‖ > ‖e‖`).
   - `eos_bounded_oscillation_tube`: despite `η > 2 / L₀` (where `sgd_overshoot_diverges_wall`
     diverges on a global quadratic), whenever `(η * L₀)^2 ≤ 4 * c * R^2`, the ball
     `eucNorm (w - w*) ≤ R` certifies eternal `Becoming.Viability.Kernel`.
   - `adaptive_ema_lag_delays_alarm`: stateful EMA/momentum memory `v_{t+1} = β * v_t + (1 - β) * S`
     stays strictly below threshold `θ` whenever `(1 - β^t) * S < θ`.
   - `momentum_tracking_viability_tube`: stateful heavy-ball momentum `(w, m, w*)` coupled to
     `IsMuLCocoercive μ L (gradAt w*) w*` (via `cocoercive_implies_grad_step_contraction`)
     certifies `Becoming.Viability.Certificate` and eternal `Becoming.Viability.Kernel`.
-/

namespace NeuralCognitiveDynamics.PrecisionEoS

open scoped BigOperators
open Becoming
open ProbabilityCore.DonskerVaradhan
open ConstructiveSynthesis.SGDTracking

/-! ## §1. Primitive 3: Continuous Precision-Weighted Hierarchical Predictive Coding -/

/-- `L`-layer hierarchical predictive coding state `(μ, y_world)` where `μ 0` tracks `y_world`
and `μ (k + 1)` tracks `μ k`. -/
abbrev HierPCState (L : ℕ) := (Fin L → ℝ) × ℝ

/-- Precision-weighted bottom-up pass-through predictive coding update with step size `η`,
layer precisions `Π : Fin L → ℝ`, and world drift `Δy : ℝ`. -/
def hierPCStep {L : ℕ} (η : ℝ) (Pi : Fin L → ℝ) (s : HierPCState L) (Δy : ℝ) :
    HierPCState L :=
  (fun ℓ =>
    if h : ℓ.val = 0 then
      s.1 ℓ - η * Pi ℓ * (s.1 ℓ - s.2)
    else
      s.1 ℓ - η * Pi ℓ * (s.1 ℓ - s.1 ⟨ℓ.val - 1, by omega⟩),
   s.2 + Δy)

/-- Layer-weighted hierarchical prediction error `∑ ℓ, δ ^ ℓ.val * |μ ℓ - y_world|`. -/
noncomputable def hierPCError {L : ℕ} (δ : ℝ) (s : HierPCState L) : ℝ :=
  ∑ ℓ : Fin L, δ ^ ℓ.val * |s.1 ℓ - s.2|

private theorem hierPC_one_step_contract {L : ℕ} (hL : 0 < L)
    {η ρ_min ρ_max : ℝ} (hρ_pos : 0 < ρ_min) (hρ_le : ρ_min ≤ ρ_max) (hρ_one : ρ_max ≤ 1)
    (Pi : Fin L → ℝ)
    (hCalib : ∀ ℓ : Fin L, ρ_min ≤ η * Pi ℓ ∧ η * Pi ℓ ≤ ρ_max)
    (s : HierPCState L) (Δy : ℝ) :
    let δ : ℝ := ρ_min / (2 * ρ_max)
    let q : ℝ := 1 - ρ_min / 2
    hierPCError δ (hierPCStep η Pi s Δy) ≤
      q * hierPCError δ s + (∑ ℓ : Fin L, δ ^ ℓ.val) * |Δy| := by
  intro δ q
  have hρ_max_pos : 0 < ρ_max := lt_of_lt_of_le hρ_pos hρ_le
  have hδ_pos : 0 < δ := div_pos hρ_pos (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hLayer : ∀ ℓ : Fin L,
      δ ^ ℓ.val * |(hierPCStep η Pi s Δy).1 ℓ - (hierPCStep η Pi s Δy).2| ≤
        if h : ℓ.val = 0 then
          δ ^ 0 * (1 - η * Pi ℓ) * |s.1 ℓ - s.2| + δ ^ ℓ.val * |Δy|
        else
          δ ^ ℓ.val * (1 - η * Pi ℓ) * |s.1 ℓ - s.2| +
            δ ^ ℓ.val * (η * Pi ℓ) * |s.1 ⟨ℓ.val - 1, by omega⟩ - s.2| + δ ^ ℓ.val * |Δy| := by
    intro ℓ
    have h0le : 0 ≤ η * Pi ℓ := le_trans hρ_pos.le (hCalib ℓ).1
    have h1ge : 0 ≤ 1 - η * Pi ℓ := by
      have h2 := (hCalib ℓ).2
      linarith
    have hδp : 0 ≤ δ ^ ℓ.val := pow_nonneg hδ_pos.le _
    by_cases h0 : ℓ.val = 0
    · simp only [h0, ↓reduceDIte, hierPCStep, pow_zero]
      have hEq : (s.1 ℓ - η * Pi ℓ * (s.1 ℓ - s.2)) - (s.2 + Δy) =
          (1 - η * Pi ℓ) * (s.1 ℓ - s.2) + (-Δy) := by ring
      rw [hEq]
      have hAbs : |(1 - η * Pi ℓ) * (s.1 ℓ - s.2) + (-Δy)| ≤
          (1 - η * Pi ℓ) * |s.1 ℓ - s.2| + |Δy| := by
        have h1 := abs_add_le ((1 - η * Pi ℓ) * (s.1 ℓ - s.2)) (-Δy)
        rw [abs_mul, abs_of_nonneg h1ge, abs_neg] at h1
        exact h1
      have hMul := mul_le_mul_of_nonneg_left hAbs (pow_nonneg hδ_pos.le ℓ.val)
      rw [h0, pow_zero] at hMul
      linarith
    · simp only [h0, ↓reduceDIte, hierPCStep]
      have hEq : (s.1 ℓ - η * Pi ℓ * (s.1 ℓ - s.1 ⟨ℓ.val - 1, by omega⟩)) - (s.2 + Δy) =
          (1 - η * Pi ℓ) * (s.1 ℓ - s.2) +
            (η * Pi ℓ) * (s.1 ⟨ℓ.val - 1, by omega⟩ - s.2) + (-Δy) := by ring
      rw [hEq]
      have hAbs :
          |(1 - η * Pi ℓ) * (s.1 ℓ - s.2) +
            (η * Pi ℓ) * (s.1 ⟨ℓ.val - 1, by omega⟩ - s.2) + (-Δy)| ≤
          (1 - η * Pi ℓ) * |s.1 ℓ - s.2| +
            (η * Pi ℓ) * |s.1 ⟨ℓ.val - 1, by omega⟩ - s.2| + |Δy| := by
        have h1 := abs_add_le
          ((1 - η * Pi ℓ) * (s.1 ℓ - s.2) + (η * Pi ℓ) * (s.1 ⟨ℓ.val - 1, by omega⟩ - s.2)) (-Δy)
        have h2 := abs_add_le
          ((1 - η * Pi ℓ) * (s.1 ℓ - s.2)) ((η * Pi ℓ) * (s.1 ⟨ℓ.val - 1, by omega⟩ - s.2))
        rw [abs_mul, abs_of_nonneg h1ge, abs_mul, abs_of_nonneg h0le] at h2
        rw [abs_neg] at h1
        linarith
      have hMul := mul_le_mul_of_nonneg_left hAbs hδp
      linarith
  have hSumLayer :
      hierPCError δ (hierPCStep η Pi s Δy) ≤
        (∑ ℓ : Fin L, δ ^ ℓ.val * (1 - η * Pi ℓ) * |s.1 ℓ - s.2|) +
        (∑ ℓ : Fin L, if h : ℓ.val = 0 then 0 else
          δ ^ ℓ.val * (η * Pi ℓ) * |s.1 ⟨ℓ.val - 1, by omega⟩ - s.2|) +
        (∑ ℓ : Fin L, δ ^ ℓ.val) * |Δy| := by
    unfold hierPCError
    have hEach : ∀ ℓ : Fin L,
        δ ^ ℓ.val * |(hierPCStep η Pi s Δy).1 ℓ - (hierPCStep η Pi s Δy).2| ≤
          (δ ^ ℓ.val * (1 - η * Pi ℓ) * |s.1 ℓ - s.2|) +
          (if h : ℓ.val = 0 then (0 : ℝ) else
            δ ^ ℓ.val * (η * Pi ℓ) * |s.1 ⟨ℓ.val - 1, by omega⟩ - s.2|) +
          δ ^ ℓ.val * |Δy| := by
      intro ℓ
      have hl := hLayer ℓ
      by_cases h0 : ℓ.val = 0
      · simp only [h0, ↓reduceDIte, pow_zero] at hl ⊢
        linarith
      · simp only [h0, ↓reduceDIte] at hl ⊢
        exact hl
    have hS := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => hEach ℓ
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hS
    exact hS
  -- Re-index the shifted sum `ℓ.val ≠ 0` by `k = ℓ.val - 1`.
  have hShift :
      (∑ ℓ : Fin L, if h : ℓ.val = 0 then (0 : ℝ) else
        δ ^ ℓ.val * (η * Pi ℓ) * |s.1 ⟨ℓ.val - 1, by omega⟩ - s.2|) ≤
      ∑ k : Fin L, if hk : k.val + 1 < L then
        δ ^ (k.val + 1) * ρ_max * |s.1 k - s.2| else 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    subst hm
    have hLhs :
        (∑ ℓ : Fin (m + 1), if h : ℓ.val = 0 then (0 : ℝ) else
          δ ^ ℓ.val * (η * Pi ℓ) * |s.1 ⟨ℓ.val - 1, by omega⟩ - s.2|) =
        ∑ k : Fin m, δ ^ (k.val + 1) * (η * Pi k.succ) * |s.1 k.castSucc - s.2| := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_sub_cancel, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hEqIdx : (⟨k.val, by omega⟩ : Fin (m + 1)) = k.castSucc := Fin.ext rfl
      rw [hEqIdx]
    have hRhs :
        (∑ k : Fin (m + 1), if hk : k.val + 1 < m + 1 then
          δ ^ (k.val + 1) * ρ_max * |s.1 k - s.2| else 0) =
        ∑ k : Fin m, δ ^ (k.val + 1) * ρ_max * |s.1 k.castSucc - s.2| := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, Fin.val_castSucc]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.val + 1 < m + 1 := Nat.add_lt_add_right k.isLt 1
      simp only [hk, ↓reduceDIte]
    rw [hLhs, hRhs]
    refine Finset.sum_le_sum fun k _ => ?_
    have hkPi : η * Pi k.succ ≤ ρ_max := (hCalib k.succ).2
    have hNN : 0 ≤ δ ^ (k.val + 1) * |s.1 k.castSucc - s.2| :=
      mul_nonneg (pow_nonneg hδ_pos.le _) (abs_nonneg _)
    nlinarith
  have hDiag :
      (∑ ℓ : Fin L, δ ^ ℓ.val * (1 - η * Pi ℓ) * |s.1 ℓ - s.2|) +
      (∑ k : Fin L, if hk : k.val + 1 < L then
        δ ^ (k.val + 1) * ρ_max * |s.1 k - s.2| else 0) ≤
      q * hierPCError δ s := by
    unfold hierPCError
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hkMin : ρ_min ≤ η * Pi k := (hCalib k).1
    have hPowNN : 0 ≤ δ ^ k.val := pow_nonneg hδ_pos.le _
    have hErrNN : 0 ≤ |s.1 k - s.2| := abs_nonneg _
    by_cases hk : k.val + 1 < L
    · simp only [hk, ↓reduceDIte]
      have hδρ : δ * ρ_max = ρ_min / 2 := by
        dsimp only [δ]
        field_simp [hρ_max_pos.ne']
      have hCoeff : δ ^ k.val * (1 - η * Pi k) + δ ^ (k.val + 1) * ρ_max ≤
          q * δ ^ k.val := by
        rw [pow_succ]
        have h1 : 1 - η * Pi k ≤ 1 - ρ_min := by linarith
        have hEq : δ ^ k.val * δ * ρ_max = δ ^ k.val * (δ * ρ_max) := by ring
        rw [hEq, hδρ]
        have h2 : δ ^ k.val * (1 - η * Pi k) ≤ δ ^ k.val * (1 - ρ_min) :=
          mul_le_mul_of_nonneg_left h1 hPowNN
        have h3 : q * δ ^ k.val = δ ^ k.val * (1 - ρ_min) + δ ^ k.val * (ρ_min / 2) := by
          dsimp only [q]; ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hCoeff hErrNN]
    · simp only [hk, ↓reduceDIte, add_zero]
      have hCoeff : δ ^ k.val * (1 - η * Pi k) ≤ q * δ ^ k.val := by
        have h1 : 1 - η * Pi k ≤ 1 - ρ_min := by linarith
        have h2 : 1 - ρ_min ≤ q := by dsimp only [q]; linarith
        have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) hPowNN
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hCoeff hErrNN]
  linarith

/-- **Calibrated Precision Hierarchical Tracking Tube (`calibrated_precision_tracking_tube`):**
Closes `FREE-ENERGY-PRINCIPLE.md` §5 for arbitrary depth `L > 0`: whenever precision weights
stay in `[ρ_min / η, ρ_max / η]` with `0 < ρ_min ≤ ρ_max ≤ 1` and world drift `|Δy| ≤ Δ`,
every sublevel `hierPCError δ s ≤ R` above the asymptotic radius certifies
`Becoming.Viability.Certificate` and eternal `Becoming.Viability.Kernel`. -/
theorem calibrated_precision_tracking_tube {L : ℕ} (hL : 0 < L)
    {η ρ_min ρ_max Δ R : ℝ}
    (hρ_pos : 0 < ρ_min) (hρ_le : ρ_min ≤ ρ_max) (hρ_one : ρ_max ≤ 1)
    (Pi : Fin L → ℝ)
    (hCalib : ∀ ℓ : Fin L, ρ_min ≤ η * Pi ℓ ∧ η * Pi ℓ ≤ ρ_max)
    (hR : ((∑ ℓ : Fin L, (ρ_min / (2 * ρ_max)) ^ ℓ.val) * Δ) / (ρ_min / 2) ≤ R) :
    let δ : ℝ := ρ_min / (2 * ρ_max)
    let proc := Becoming.Viability.disturbed (hierPCStep η Pi) (fun Δy : ℝ => |Δy| ≤ Δ)
    let guard := fun s : HierPCState L => hierPCError δ s ≤ R
    Becoming.Viability.Certificate proc guard guard ∧
    (∀ s, guard s → Becoming.Viability.Kernel proc guard s) := by
  intro δ proc guard
  have hq0 : 0 ≤ 1 - ρ_min / 2 := by linarith
  have hgap : 0 < ρ_min / 2 := by linarith
  have hBall : (1 - ρ_min / 2) * R + (∑ ℓ : Fin L, δ ^ ℓ.val) * Δ ≤ R := by
    have hmul := (div_le_iff₀ hgap).mp hR
    linarith
  have hCert : Becoming.Viability.Certificate proc guard guard := by
    rw [Becoming.Viability.certificate_disturbed_iff]
    refine ⟨fun _ hs => hs, fun s Δy hadm hs => ?_⟩
    have hStep := hierPC_one_step_contract hL hρ_pos hρ_le hρ_one Pi hCalib s Δy
    have hSumNN : 0 ≤ ∑ ℓ : Fin L, δ ^ ℓ.val :=
      Finset.sum_nonneg fun ℓ _ => pow_nonneg (div_nonneg hρ_pos.le (by linarith)) _
    have hΔ : (∑ ℓ : Fin L, δ ^ ℓ.val) * |Δy| ≤ (∑ ℓ : Fin L, δ ^ ℓ.val) * Δ :=
      mul_le_mul_of_nonneg_left hadm hSumNN
    have hqE : (1 - ρ_min / 2) * hierPCError δ s ≤ (1 - ρ_min / 2) * R :=
      mul_le_mul_of_nonneg_left hs hq0
    dsimp only [guard]
    linarith
  exact ⟨hCert, fun _ hs => hCert.kernel hs⟩

/-- **Over-Precision Delusion Lock Wall (`over_precision_delusion_lock_wall`):**
When prior precision overwhelms sensory precision so effective sensory gain `η * Π_sens = 0`
while prior precision pulls toward a fixed prior `μ_prior`, the internal belief converges/locks
to `μ_prior` (`|μ_t - μ_prior| ≤ |μ₀ - μ_prior|`) and fails to track any positive world drift
`Δ > 0`, escaping every finite error radius `R` (`¬ Becoming.Viability.Kernel`). -/
theorem over_precision_delusion_lock_wall
    (μ_prior α_prior Δ : ℝ) (hα0 : 0 ≤ α_prior) (hα1 : α_prior ≤ 1) (hΔ : 0 < Δ)
    (s₀ : ℝ × ℝ) (R : ℝ) :
    let step : (ℝ × ℝ) → ℝ → (ℝ × ℝ) :=
      fun s Δy => (s.1 - α_prior * (s.1 - μ_prior), s.2 + Δy)
    let proc := Becoming.Viability.disturbed step (fun Δy : ℝ => |Δy| ≤ Δ)
    (∀ t : ℕ,
      |(Becoming.Viability.history step s₀ (fun _ => Δ) t).1 - μ_prior| ≤ |s₀.1 - μ_prior|) ∧
    (∃ t : ℕ,
      R < |(Becoming.Viability.history step s₀ (fun _ => Δ) t).1 -
           (Becoming.Viability.history step s₀ (fun _ => Δ) t).2|) ∧
    ¬ Becoming.Viability.Kernel proc (fun s => |s.1 - s.2| ≤ R) s₀ := by
  intro step proc
  have hLocked : ∀ t : ℕ,
      |(Becoming.Viability.history step s₀ (fun _ => Δ) t).1 - μ_prior| ≤ |s₀.1 - μ_prior| := by
    intro t
    induction t with
    | zero => simp [Becoming.Viability.history, Becoming.obsStreamState]
    | succ k ih =>
      change |(Becoming.Viability.history step s₀ (fun _ => Δ) k).1 -
          α_prior * ((Becoming.Viability.history step s₀ (fun _ => Δ) k).1 - μ_prior) - μ_prior| ≤
        |s₀.1 - μ_prior|
      have hEq : (Becoming.Viability.history step s₀ (fun _ => Δ) k).1 -
          α_prior * ((Becoming.Viability.history step s₀ (fun _ => Δ) k).1 - μ_prior) - μ_prior =
          (1 - α_prior) * ((Becoming.Viability.history step s₀ (fun _ => Δ) k).1 - μ_prior) := by
        ring
      rw [hEq, abs_mul, abs_of_nonneg (by linarith)]
      have hle : (1 - α_prior) *
          |(Becoming.Viability.history step s₀ (fun _ => Δ) k).1 - μ_prior| ≤
          1 * |(Becoming.Viability.history step s₀ (fun _ => Δ) k).1 - μ_prior| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith
  have hTar : ∀ t : ℕ,
      (Becoming.Viability.history step s₀ (fun _ => Δ) t).2 = s₀.2 + (t : ℝ) * Δ := by
    intro t
    induction t with
    | zero => simp [Becoming.Viability.history, Becoming.obsStreamState]
    | succ k ih =>
      change (Becoming.Viability.history step s₀ (fun _ => Δ) k).2 + Δ = s₀.2 + ((k + 1 : ℕ) : ℝ) * Δ
      rw [ih]
      push_cast
      ring
  obtain ⟨t, ht⟩ := exists_nat_gt ((R + |μ_prior - s₀.2| + |s₀.1 - μ_prior|) / Δ)
  have htMul : R + |μ_prior - s₀.2| + |s₀.1 - μ_prior| < (t : ℝ) * Δ := (div_lt_iff₀ hΔ).mp ht
  have hEsc :
      R < |(Becoming.Viability.history step s₀ (fun _ => Δ) t).1 -
           (Becoming.Viability.history step s₀ (fun _ => Δ) t).2| := by
    set μ_t := (Becoming.Viability.history step s₀ (fun _ => Δ) t).1
    have hTri1 : |(μ_prior - s₀.2) - (t : ℝ) * Δ| ≤
        |μ_t - (s₀.2 + (t : ℝ) * Δ)| + |μ_t - μ_prior| := by
      have hEq : (μ_prior - s₀.2) - (t : ℝ) * Δ =
          (μ_t - (s₀.2 + (t : ℝ) * Δ)) - (μ_t - μ_prior) := by ring
      rw [hEq]
      exact abs_sub _ _
    have hTri2 : (t : ℝ) * Δ - |μ_prior - s₀.2| ≤ |(μ_prior - s₀.2) - (t : ℝ) * Δ| := by
      have h1 := abs_sub (μ_prior - s₀.2) ((μ_prior - s₀.2) - (t : ℝ) * Δ)
      have h2 : (μ_prior - s₀.2) - ((μ_prior - s₀.2) - (t : ℝ) * Δ) = (t : ℝ) * Δ := by ring
      rw [h2, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) hΔ.le)] at h1
      linarith
    rw [hTar t]
    have hLt := hLocked t
    linarith
  refine ⟨hLocked, ⟨t, hEsc⟩, fun hKern => ?_⟩
  have hAdm : ∀ n : ℕ, |Δ| ≤ Δ := fun _ => by rw [abs_of_pos hΔ]
  have hReach := Becoming.Viability.history_reach
    (f := step) (adm := fun Δy : ℝ => |Δy| ≤ Δ) (s := s₀) (d := fun _ => Δ) hAdm t
  linarith [hKern _ hReach]

/-- **Zero-Precision Blindness Wall (`zero_precision_blindness_wall`):**
When all layer precisions vanish (`Π = 0`), `hierPCStep η 0` freezes every layer `ℓ` at `s₀.1 ℓ`,
so any world drift `Δ > 0` drives `|(μ_t ℓ) - y_t|` past every finite bound `R`. -/
theorem zero_precision_blindness_wall {L : ℕ} (hL : 0 < L) (η Δ : ℝ) (hΔ : 0 < Δ)
    (s₀ : HierPCState L) (R : ℝ) :
    let proc := Becoming.Viability.disturbed (hierPCStep η 0) (fun Δy : ℝ => |Δy| ≤ Δ)
    let ℓ₀ : Fin L := ⟨0, hL⟩
    (∀ t : ℕ, ∀ ℓ : Fin L,
      (Becoming.Viability.history (hierPCStep η 0) s₀ (fun _ => Δ) t).1 ℓ = s₀.1 ℓ) ∧
    ¬ Becoming.Viability.Kernel proc (fun s => |s.1 ℓ₀ - s.2| ≤ R) s₀ := by
  intro proc ℓ₀
  have hFreeze : ∀ t : ℕ, ∀ ℓ : Fin L,
      (Becoming.Viability.history (hierPCStep η 0) s₀ (fun _ => Δ) t).1 ℓ = s₀.1 ℓ := by
    intro t
    induction t with
    | zero => intro ℓ; rfl
    | succ k ih =>
      intro ℓ
      change (if h : ℓ.val = 0 then
          (Becoming.Viability.history (hierPCStep η 0) s₀ (fun _ => Δ) k).1 ℓ - η * 0 * _
        else
          (Becoming.Viability.history (hierPCStep η 0) s₀ (fun _ => Δ) k).1 ℓ - η * 0 * _) = s₀.1 ℓ
      by_cases h0 : ℓ.val = 0 <;> simp [h0, ih ℓ]
  have hTar : ∀ t : ℕ,
      (Becoming.Viability.history (hierPCStep η 0) s₀ (fun _ => Δ) t).2 = s₀.2 + (t : ℝ) * Δ := by
    intro t
    induction t with
    | zero => simp [Becoming.Viability.history, Becoming.obsStreamState]
    | succ k ih =>
      change (Becoming.Viability.history (hierPCStep η 0) s₀ (fun _ => Δ) k).2 + Δ =
        s₀.2 + ((k + 1 : ℕ) : ℝ) * Δ
      rw [ih]
      push_cast
      ring
  refine ⟨hFreeze, fun hKern => ?_⟩
  obtain ⟨t, ht⟩ := exists_nat_gt ((R + |s₀.1 ℓ₀ - s₀.2|) / Δ)
  have htMul : R + |s₀.1 ℓ₀ - s₀.2| < (t : ℝ) * Δ := (div_lt_iff₀ hΔ).mp ht
  have hAdm : ∀ n : ℕ, |Δ| ≤ Δ := fun _ => by rw [abs_of_pos hΔ]
  have hReach := Becoming.Viability.history_reach
    (f := hierPCStep η 0) (adm := fun Δy : ℝ => |Δy| ≤ Δ) (s := s₀) (d := fun _ => Δ) hAdm t
  have hBound := hKern _ hReach
  dsimp only at hBound
  rw [hFreeze t ℓ₀, hTar t] at hBound
  have hTri : (t : ℝ) * Δ - |s₀.1 ℓ₀ - s₀.2| ≤ |s₀.1 ℓ₀ - (s₀.2 + (t : ℝ) * Δ)| := by
    have h1 := abs_sub (s₀.1 ℓ₀ - s₀.2) (s₀.1 ℓ₀ - (s₀.2 + (t : ℝ) * Δ))
    have h2 : (s₀.1 ℓ₀ - s₀.2) - (s₀.1 ℓ₀ - (s₀.2 + (t : ℝ) * Δ)) = (t : ℝ) * Δ := by ring
    rw [h2, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) hΔ.le)] at h1
    linarith
  linarith

/-- **Precision ↔ Donsker–Varadhan `θ`-Tilting Bridge (`precision_donsker_varadhan_bridge`):**
Unifies precision `Π > 0` with `ProbabilityCore.DonskerVaradhan`'s `θ`-tilted variational
objective: (1) exact KL gap `(1 / Π) * klDiv S q (tiltedLaw S π ℓ Π)`, (2) monotonicity in
precision `Π₁ ≤ Π₂`, (3) `Π → 0⁺` collapse to prior expectation (zero sensory sensitivity),
and (4) `Π → +∞` concentration on worst-case loss `S.sup' hNe ℓ`. -/
theorem precision_donsker_varadhan_bridge {U : Type*} (S : Finset U) (π ℓ q : U → ℝ)
    (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hple : p₁ ≤ p₂) :
    let hNe : S.Nonempty := nonempty_of_isFullSupportPrior hπ
    (riskSensitiveValue S π ℓ p₁ - dvObjective S π ℓ p₁ q =
      (1 / p₁) * ProbabilityCore.klDiv S q (tiltedLaw S π ℓ p₁)) ∧
    (riskSensitiveValue S π ℓ p₁ ≤ riskSensitiveValue S π ℓ p₂) ∧
    Filter.Tendsto (fun p => riskSensitiveValue S π ℓ p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ u ∈ S, π u * ℓ u)) ∧
    Filter.Tendsto (fun p => riskSensitiveValue S π ℓ p)
      Filter.atTop (nhds (S.sup' hNe ℓ)) :=
  ⟨dv_gap_eq_kl S π ℓ q hπ hq hp₁,
   riskSensitiveValue_mono_theta S π ℓ hπ hp₁ hple,
   tendsto_riskSensitiveValue_zero_right S π ℓ hπ,
   tendsto_riskSensitiveValue_atTop S (nonempty_of_isFullSupportPrior hπ) π ℓ hπ⟩

/-! ## §2. Primitive 4: Edge-of-Stability (EoS) Tube & Stateful Momentum / Adaptive Lag -/

/-- Saturating non-convex Edge-of-Stability gradient `L₀ / (1 + c * ‖w - w*‖₂²) • (w - w*)`.
Near `w*`, local Lipschitz curvature is `L₀`, while far from `w*`, curvature softens at rate
`1 / (1 + c * r²)`. -/
noncomputable def eosGrad {d : ℕ} (L₀ c : ℝ) (wStar w : Fin d → ℝ) : Fin d → ℝ :=
  (L₀ / (1 + c * eucSqNorm (w - wStar))) • (w - wStar)

theorem eos_step_norm_eq {d : ℕ} {L₀ c η : ℝ}
    (wStar w : Fin d → ℝ) :
    eucNorm ((w - η • eosGrad L₀ c wStar w) - wStar) =
      |1 - η * L₀ / (1 + c * eucSqNorm (w - wStar))| * eucNorm (w - wStar) := by
  have hDecomp : (w - η • eosGrad L₀ c wStar w) - wStar =
      (1 - η * L₀ / (1 + c * eucSqNorm (w - wStar))) • (w - wStar) := by
    funext i
    simp only [eosGrad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hDecomp, eucNorm_smul]

/-- **Local Edge-of-Stability Overshoot Near Equilibrium (`eos_local_overshoot_near_origin`):**
Whenever `η * L₀ > 2` (violating `sgd_overshoot_diverges_wall`'s quadratic threshold) and
`c * ‖w - w*‖₂² < η * L₀ / 2 - 1`, a nonzero perturbation strictly amplifies in 1 step. -/
theorem eos_local_overshoot_near_origin {d : ℕ} {L₀ c η : ℝ}
    (hc : 0 ≤ c) (wStar w : Fin d → ℝ) (hw : w ≠ wStar)
    (hSharp : c * eucSqNorm (w - wStar) < η * L₀ / 2 - 1) :
    eucNorm (w - wStar) < eucNorm ((w - η • eosGrad L₀ c wStar w) - wStar) := by
  rw [eos_step_norm_eq wStar w]
  have hDenPos : 0 < 1 + c * eucSqNorm (w - wStar) := by
    have hnn := mul_nonneg hc (eucSqNorm_nonneg (w - wStar))
    linarith
  have hGt2 : 2 < η * L₀ / (1 + c * eucSqNorm (w - wStar)) := by
    rw [lt_div_iff₀ hDenPos]
    linarith
  have hAbsGt1 : 1 < |1 - η * L₀ / (1 + c * eucSqNorm (w - wStar))| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hNormPos : 0 < eucNorm (w - wStar) := eucNorm_pos_of_ne_zero (sub_ne_zero.mpr hw)
  nlinarith

/-- **Global Edge-of-Stability Bounded Oscillation Tube (`eos_bounded_oscillation_tube`):**
Even when `η * L₀ > 2` (local sharpness overshoot), if `(η * L₀)² ≤ 4 * c * R²` with `c > 0`,
`R > 0`, `η ≥ 0`, `L₀ ≥ 0`, the ball `eucNorm (w - w*) ≤ R` is invariant under `eosGrad` and
certifies eternal `Becoming.Viability.Kernel`. -/
theorem eos_bounded_oscillation_tube {d : ℕ} {L₀ c η R : ℝ}
    (hL₀ : 0 ≤ L₀) (hη : 0 ≤ η) (hc : 0 < c) (hR : 0 < R)
    (hStab : (η * L₀) ^ 2 ≤ 4 * c * R ^ 2) (wStar : Fin d → ℝ) :
    let proc := Becoming.Viability.disturbed
      (fun (w : Fin d → ℝ) (_ : Unit) => w - η • eosGrad L₀ c wStar w) (fun _ => True)
    let guard := fun w : Fin d → ℝ => eucNorm (w - wStar) ≤ R
    Becoming.Viability.Certificate proc guard guard ∧
    (∀ w, guard w → Becoming.Viability.Kernel proc guard w) := by
  intro proc guard
  have hCert : Becoming.Viability.Certificate proc guard guard := by
    rw [Becoming.Viability.certificate_disturbed_iff]
    refine ⟨fun _ hw => hw, fun w _ _ hw => ?_⟩
    dsimp only [guard] at hw ⊢
    rw [eos_step_norm_eq wStar w]
    set r : ℝ := eucNorm (w - wStar)
    have hr0 : 0 ≤ r := eucNorm_nonneg _
    have hDenPos : 0 < 1 + c * eucSqNorm (w - wStar) := by
      have hnn := mul_nonneg hc.le (eucSqNorm_nonneg (w - wStar))
      linarith
    have hSq : eucSqNorm (w - wStar) = r ^ 2 := (eucNorm_sq (w - wStar)).symm
    have hDenPosR : 0 < 1 + c * r ^ 2 := by rw [← hSq]; exact hDenPos
    have hQuad : 0 ≤ 4 * c * R * (R * (1 + c * r ^ 2) - η * L₀ * r) := by
      have hEq : 4 * c * R * (R * (1 + c * r ^ 2) - η * L₀ * r) =
          (2 * c * R * r - η * L₀) ^ 2 + (4 * c * R ^ 2 - (η * L₀) ^ 2) := by ring
      rw [hEq]
      exact add_nonneg (sq_nonneg _) (by linarith)
    have h4cR : 0 < 4 * c * R := by positivity
    have hQuadPos : 0 ≤ R * (1 + c * r ^ 2) - η * L₀ * r := by
      by_contra hNeg
      push Not at hNeg
      have hContra : 4 * c * R * (R * (1 + c * r ^ 2) - η * L₀ * r) < 0 :=
        mul_neg_of_pos_of_neg h4cR hNeg
      linarith
    have hαr : (η * L₀ / (1 + c * eucSqNorm (w - wStar))) * r ≤ R := by
      rw [hSq, div_mul_eq_mul_div, div_le_iff₀ hDenPosR]
      linarith
    have hαnn : 0 ≤ η * L₀ / (1 + c * eucSqNorm (w - wStar)) :=
      div_nonneg (mul_nonneg hη hL₀) hDenPos.le
    rcases le_or_gt (η * L₀ / (1 + c * eucSqNorm (w - wStar))) 1 with hLe1 | hGt1
    · rw [abs_of_nonneg (by linarith)]
      have h1 : (1 - η * L₀ / (1 + c * eucSqNorm (w - wStar))) * r ≤ 1 * r :=
        mul_le_mul_of_nonneg_right (by linarith) hr0
      linarith
    · rw [abs_of_neg (by linarith)]
      have h1 : -(1 - η * L₀ / (1 + c * eucSqNorm (w - wStar))) * r ≤
          (η * L₀ / (1 + c * eucSqNorm (w - wStar))) * r := by
        nlinarith
      linarith
  exact ⟨hCert, fun _ hw => hCert.kernel hw⟩

/-- EMA / momentum step `v_{t+1} = β * v_t + (1 - β) * signal`. -/
def emaStep (β signal v : ℝ) : ℝ :=
  β * v + (1 - β) * signal

theorem ema_closed_form (β S : ℝ) :
    ∀ t : ℕ, Becoming.Viability.iterMap (emaStep β S) t 0 =
      (1 - β ^ t) * S := by
  intro t
  induction t with
  | zero => simp [Becoming.Viability.iterMap, Becoming.Kernel.Enriched.iterMap]
  | succ k ih =>
    rw [Becoming.Viability.iterMap_succ_apply, ih]
    unfold emaStep
    rw [pow_succ']
    ring

/-- **Adaptive/EMA State Lag Delays Detection (`adaptive_ema_lag_delays_alarm`):**
Starting from `v₀ = 0`, an EMA state with decay `0 < β < 1` driven by step jump `S > 0`
remains strictly below alarm threshold `θ` for every `t ≤ k` whenever `1 - β ^ k < θ / S`. -/
theorem adaptive_ema_lag_delays_alarm {β S θ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hS : 0 < S) {k : ℕ}
    (hLag : (1 - β ^ k) * S < θ) :
    ∀ t : ℕ, t ≤ k →
      Becoming.Viability.iterMap (emaStep β S) t 0 < θ := by
  intro t ht
  rw [ema_closed_form β S t]
  have hPow : β ^ k ≤ β ^ t := pow_le_pow_of_le_one hβ0 hβ1 ht
  nlinarith

/-- Heavy-ball / EMA momentum SGD state `(w, m, wStar)`. -/
abbrev MomentumState (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)

/-- Heavy-ball / EMA momentum step:
`m' = β * m + (1 - β) * gradAt w* w`, `w' = w - η • m'`, `w*' = w* + drift`. -/
def momentumStep {d : ℕ}
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (η β : ℝ)
    (s : MomentumState d) (drift : Fin d → ℝ) : MomentumState d :=
  let m' := β • s.2.1 + (1 - β) • gradAt s.2.2 s.1
  (s.1 - η • m', m', s.2.2 + drift)

theorem cocoercive_grad_norm_le {d : ℕ} {μ L : ℝ} (hμL : μ ≤ L) (hμnn : 0 ≤ μ)
    {grad : (Fin d → ℝ) → (Fin d → ℝ)} {wStar : Fin d → ℝ}
    (hcoco : IsMuLCocoercive μ L grad wStar) (w : Fin d → ℝ) :
    eucNorm (grad w) ≤ L * eucNorm (w - wStar) := by
  let e : Fin d → ℝ := w - wStar
  have hEq : grad w = (grad w - ((L + μ) / 2) • e) + ((L + μ) / 2) • e := by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hTri : eucNorm (grad w) ≤
      eucNorm (grad w - ((L + μ) / 2) • e) + eucNorm (((L + μ) / 2) • e) := by
    conv_lhs => rw [hEq]
    exact eucNorm_add_le _ _
  rw [eucNorm_smul, abs_of_nonneg (by linarith)] at hTri
  have hBound := hcoco w
  linarith

/-- **Stateful Momentum Moving-Target Viability Tube (`momentum_tracking_viability_tube`):**
Extends `ConstructiveSynthesis.SGDTracking` to stateful heavy-ball / EMA momentum `(w, m, w*)`:
under `IsMuLCocoercive μ L (gradAt w*) w*`, effective contraction `q₁ := contractRate μ L (η * (1 - β))`,
weight `α > 0`, and coupled Lyapunov conditions `q₁ + α * (1 - β) * L ≤ q` and
`η * β + α * β ≤ q * α` (`0 ≤ q < 1`), the coupled energy
`eucNorm (w - w*) + α * eucNorm m ≤ R` certifies `Becoming.Viability.Certificate` and eternal
`Becoming.Viability.Kernel` under target drift `eucNorm drift ≤ δ_drift`. -/
theorem momentum_tracking_viability_tube {d : ℕ}
    {μ L η β α q δ_drift R : ℝ}
    (hμnn : 0 ≤ μ) (hμL : μ ≤ L) (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hα : 0 < α) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcW : contractRate μ L (η * (1 - β)) + α * (1 - β) * L ≤ q)
    (hcM : η * β + α * β ≤ q * α)
    (hR : δ_drift / (1 - q) ≤ R)
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hcoco : ∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar) :
    let proc := Becoming.Viability.disturbed (momentumStep gradAt η β)
      (fun drift : Fin d → ℝ => eucNorm drift ≤ δ_drift)
    let guard := fun s : MomentumState d => eucNorm (s.1 - s.2.2) + α * eucNorm s.2.1 ≤ R
    Becoming.Viability.Certificate proc guard guard ∧
    (∀ s, guard s → Becoming.Viability.Kernel proc guard s) := by
  intro proc guard
  have hgap : 0 < 1 - q := sub_pos.mpr hq1
  have hBall : q * R + δ_drift ≤ R := by
    have hmul := (div_le_iff₀ hgap).mp hR
    linarith
  have hCert : Becoming.Viability.Certificate proc guard guard := by
    rw [Becoming.Viability.certificate_disturbed_iff]
    refine ⟨fun _ hs => hs, fun s drift hadm hs => ?_⟩
    dsimp only [guard, momentumStep] at hs ⊢
    set m' : Fin d → ℝ := β • s.2.1 + (1 - β) • gradAt s.2.2 s.1
    have hGrad : eucNorm (gradAt s.2.2 s.1) ≤ L * eucNorm (s.1 - s.2.2) :=
      cocoercive_grad_norm_le hμL hμnn (hcoco s.2.2) s.1
    have hm' : eucNorm m' ≤ β * eucNorm s.2.1 + (1 - β) * L * eucNorm (s.1 - s.2.2) := by
      have hTri := eucNorm_add_le (β • s.2.1) ((1 - β) • gradAt s.2.2 s.1)
      rw [eucNorm_smul, eucNorm_smul, abs_of_nonneg hβ0, abs_of_nonneg (by linarith)] at hTri
      have hMul : (1 - β) * eucNorm (gradAt s.2.2 s.1) ≤ (1 - β) * (L * eucNorm (s.1 - s.2.2)) :=
        mul_le_mul_of_nonneg_left hGrad (by linarith)
      linarith
    have hWDecomp : (s.1 - η • m') - (s.2.2 + drift) =
        ((s.1 - (η * (1 - β)) • gradAt s.2.2 s.1) - s.2.2) +
          ((-(η * β)) • s.2.1 + (-drift)) := by
      funext i
      simp only [m', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    have hDet := cocoercive_implies_grad_step_contraction (η := η * (1 - β)) hμL (hcoco s.2.2) s.1
    have hW : eucNorm ((s.1 - η • m') - (s.2.2 + drift)) ≤
        contractRate μ L (η * (1 - β)) * eucNorm (s.1 - s.2.2) +
          (η * β) * eucNorm s.2.1 + δ_drift := by
      rw [hWDecomp]
      have h1 := eucNorm_add_le
        ((s.1 - (η * (1 - β)) • gradAt s.2.2 s.1) - s.2.2)
        ((-(η * β)) • s.2.1 + (-drift))
      have h2 := eucNorm_add_le ((-(η * β)) • s.2.1) (-drift)
      rw [eucNorm_smul, abs_neg, abs_of_nonneg (mul_nonneg hη hβ0), eucNorm_neg] at h2
      linarith
    have hmScaled : α * eucNorm m' ≤
        α * (β * eucNorm s.2.1 + (1 - β) * L * eucNorm (s.1 - s.2.2)) :=
      mul_le_mul_of_nonneg_left hm' hα.le
    have hTermW : (contractRate μ L (η * (1 - β)) + α * (1 - β) * L) * eucNorm (s.1 - s.2.2) ≤
        q * eucNorm (s.1 - s.2.2) :=
      mul_le_mul_of_nonneg_right hcW (eucNorm_nonneg _)
    have hTermM : (η * β + α * β) * eucNorm s.2.1 ≤ (q * α) * eucNorm s.2.1 :=
      mul_le_mul_of_nonneg_right hcM (eucNorm_nonneg _)
    have hqE : q * (eucNorm (s.1 - s.2.2) + α * eucNorm s.2.1) ≤ q * R :=
      mul_le_mul_of_nonneg_left hs hq0
    linarith
  exact ⟨hCert, fun _ hs => hCert.kernel hs⟩

end NeuralCognitiveDynamics.PrecisionEoS
