import OpenConcern.ReplicatorThresholds
import OperationalSpace.WillemsDissipative
import OverlappingBoundaries.StoppingConflictDynamics
import ConstructiveSynthesis.APSSelfGeneration
import ConstructiveSynthesis.WaldChernoffDetection
import ConstructiveSynthesis.VilleSupermartingale
import RealDynamics.OperationalDichotomy
import ConstructiveSynthesis.PassThroughWaldBridge
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Affective and Behavioral Attractors — Quantitative Phase Transitions (`AffectiveAttractorsPhaseTransitions`)

3 December 2026 (Row `EA1`). Mathlib L2 quantitative dynamical phase-transition proofs (standard
Lean axioms `{propext, Classical.choice, Quot.sound}`, `0` custom axioms, `0` `sorry`) joining
`OpenConcern.ReplicatorThresholds`, `OperationalSpace.Willems`, `OverlappingBoundaries.StoppingConflictDynamics`,
`ConstructiveSynthesis.{APSSelfGeneration,WaldChernoffDetection,VilleSupermartingale}`, and
`PassThrough`:

1. **Bistable Trust / Trauma Hysteresis (`affective_bistable_trust_hysteresis`,
   `concrete_trust_hysteresis_witness`):**
   - Starting from `x_init`, a transient hostile shock pushes relational trust below `x*_benign`,
     and even after the external environment returns 100% to benign parameters, the system stays
     trapped in the distrust basin (`Viability.Kernel`) and collapses to `0`; symmetrically,
     starting from `x_init`, a finite benign window lifts trust above `x*_shock` so it survives a
     subsequent return to harsher parameters.
2. **Dyadic Anger Escalation vs. Inhibitory Damping (`止`), Saturated `止戈`, & Forgiving
   Reconciliation Bifurcation (`affective_escalation_vs_damped_zhige_dichotomy`,
   `forgiving_reconciliation_ppe_bifurcation`):**
   - Undamped reciprocal reactivity `k₁ * k₂ > 1` escapes every finite positive-weight sublevel in
     `2k` steps; inhibitory damping `(1 - μ₁) * k₁ * ((1 - μ₂) * k₂) ≤ 1` restores eternal
     `Viability.Kernel` (`quadratic_small_gain_certifies_kernel`), and saturated deadband `zhigePush`
     keeps `[-cap₁, cap₁] × [-cap₂, cap₂]` invariant, stays zero inside the deadband, and deters
     intrusions beyond `τ` even when raw `k₁ * k₂ > 1`.
   - In repeated interaction (`GuardedCommons2Spec`), once horizon `δ ≥ g / (1 - γ)`, both full
     cooperation `(1, 1)` and 1-step forgiving reconciliation `zhigeHoldVec = (δ, δ)` are guardian-free
     PPEs, while `(0, 0)` permanent defection ALSO coexists (`coexistence_preserves_not_entails`).
3. **Trauma / Dogma Rigidity (`λ = 1`) vs. Residual Pass-Through Recalibration (`1 - λ > 0`)
   (`rigid_affect_freezes_under_context_drift`, `residual_affect_tracks_moving_context`,
   `affective_recalibration_sharp_dichotomy`):**
   - Exact closed-form real tracking theorem: at `λ = 1` (zero external residual), affective
     appraisal freezes permanently at `θ₀` and diverges linearly `|θ_t - w_t| = t * Δ`; for any
     live residual `λ < 1` with `0 < η` and `η * (1 - λ) ≤ 1`, letting `ρ = 1 - η * (1 - λ) ∈ [0, 1)`,
     tracking error satisfies `|θ_t - w_t| ≤ ρ^t * |θ₀ - w₀| + Δ / (η * (1 - λ))` for all `t`,
     keeping the tracking tube invariant whenever `Δ / (η * (1 - λ)) ≤ R_track`.
   - Directly conjoined with `PassThrough.passthrough_preserves_dist_yet_unaligned_ignores` (pass-through
     preserves full base-norm distinguishability `= 1`, yet remains insufficient if the upper selector
     ignores it).
4. **Play & Curiosity as Active Probing + Anytime Conditional-Null Control (`play_curiosity_probing_vs_passive_blindness`,
   `anytime_affective_alarm_false_positive_bound`):**
   - Concrete channel witness where passive avoidance yields `maxActionKL = 0` and `α + β = 1` across
     every test and horizon, whereas 1-step active probing yields strictly positive KL separation and
     `α₁ = β₁ = 1/4`, while a single-origin Jeffreys/KT Ville e-process bounds conditional-null
     crossing probability `≤ α` uniformly across all finite horizons `T`.
5. **Unified Phase-Diagram Master Theorem (`affective_phase_transitions_master_synthesis`).**
-/

namespace AffectiveAttractorsDynamics

open Becoming
open OpenConcern.ReplicatorThresholds
open OperationalSpace.Willems
open OverlappingBoundaries
open ConstructiveSynthesis.APS
open ConstructiveSynthesis.WaldChernoff
open ConstructiveSynthesis.Ville
open PassThrough

/-! ## §1. Bistable Trust / Trauma Hysteresis -/

/-- Benign relational synergy regime: tipping point `x* = (1 - 0) / 3 = 1/3`. -/
noncomputable def benignTrustRegime : BistableSynergyParams where
  w₀ := 2
  b₀ := 0
  s := 3
  c := 1
  hb₀ := by norm_num
  hs := by norm_num
  hw₀ := by norm_num
  hcw := by norm_num
  hSubCrit := by norm_num
  hSuperCrit := by norm_num

/-- Shocked / harsh relational synergy regime: tipping point `x* = (2 - 0) / 3 = 2/3`. -/
noncomputable def shockedTrustRegime : BistableSynergyParams where
  w₀ := 3
  b₀ := 0
  s := 3
  c := 2
  hb₀ := by norm_num
  hs := by norm_num
  hw₀ := by norm_num
  hcw := by norm_num
  hSubCrit := by norm_num
  hSuperCrit := by norm_num

/-- **Theorem 1.1 (`affective_bistable_trust_hysteresis`):**
General affective trust/trauma hysteresis theorem joining
`OpenConcern.ReplicatorThresholds.bistable_hysteresis_basin_kept_after_parameter_return`:
for any benign/shocked bistable pair with `x*_benign < x_init < x*_shock`, a finite transient shock
traps trust in the distrust basin even after returning to benign parameters, while a finite repair
window lifts trust into the resilient basin even after returning to shocked parameters. -/
theorem affective_bistable_trust_hysteresis
    (S_benign S_shock : BistableSynergyParams)
    {x_init : ℝ} (hLow : tippingPoint S_benign < x_init) (hHigh : x_init < tippingPoint S_shock) :
    (∃ T_shock : ℕ,
      let x_mid := synergyOrbit S_shock x_init T_shock
      0 < x_mid ∧ x_mid < tippingPoint S_benign ∧
      Becoming.Viability.Kernel (OperationalSpace.detProcess (synergyStep S_benign))
        (fun x => 0 < x ∧ x ≤ x_mid) x_mid ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → synergyOrbit S_benign x_mid n < ε) ∧
    (∃ T_repair : ℕ,
      let x_mid := synergyOrbit S_benign x_init T_repair
      tippingPoint S_shock < x_mid ∧ x_mid < 1 ∧
      Becoming.Viability.Kernel (OperationalSpace.detProcess (synergyStep S_shock))
        (fun x => x_mid ≤ x ∧ x < 1) x_mid ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < synergyOrbit S_shock x_mid n) :=
  bistable_hysteresis_basin_kept_after_parameter_return S_benign S_shock hLow hHigh

/-- **Theorem 1.2 (`concrete_trust_hysteresis_witness`):**
Explicit witness at `x_init = 1/2` between `tippingPoint benignTrustRegime = 1/3` and
`tippingPoint shockedTrustRegime = 2/3`. -/
theorem concrete_trust_hysteresis_witness :
    tippingPoint benignTrustRegime = (1 : ℝ) / 3 ∧
    tippingPoint shockedTrustRegime = (2 : ℝ) / 3 ∧
    (∃ T_shock : ℕ,
      let x_mid := synergyOrbit shockedTrustRegime ((1 : ℝ) / 2) T_shock
      0 < x_mid ∧ x_mid < (1 : ℝ) / 3 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → synergyOrbit benignTrustRegime x_mid n < ε) ∧
    (∃ T_repair : ℕ,
      let x_mid := synergyOrbit benignTrustRegime ((1 : ℝ) / 2) T_repair
      (2 : ℝ) / 3 < x_mid ∧ x_mid < 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < synergyOrbit shockedTrustRegime x_mid n) := by
  have hTp1 : tippingPoint benignTrustRegime = (1 : ℝ) / 3 := by
    unfold tippingPoint benignTrustRegime; norm_num
  have hTp2 : tippingPoint shockedTrustRegime = (2 : ℝ) / 3 := by
    unfold tippingPoint shockedTrustRegime; norm_num
  have hHys := affective_bistable_trust_hysteresis benignTrustRegime shockedTrustRegime
    (x_init := (1 : ℝ) / 2) (by rw [hTp1]; norm_num) (by rw [hTp2]; norm_num)
  obtain ⟨⟨Ts, h1, h2, _, h4⟩, ⟨Tr, g1, g2, _, g4⟩⟩ := hHys
  rw [hTp1] at h2
  rw [hTp2] at g1
  exact ⟨hTp1, hTp2, ⟨Ts, h1, h2, h4⟩, ⟨Tr, g1, g2, g4⟩⟩

/-! ## §2. Dyadic Anger Escalation vs. Inhibitory Damping (`止`) & Forgiving Reopening (`止戈`) -/

/-- **Theorem 2.1 (`affective_escalation_vs_damped_zhige_dichotomy`):**
Sharp dyadic anger/reactivity phase dichotomy:
1. Undamped linear affective reactivity `k₁ * k₂ > 1` escapes every finite positive-weight sublevel
   `R` in `2k` steps (`small_gain_gt_one_escapes_parametric`).
2. Adding inhibitory damping `μ₁, μ₂ ∈ [0, 1]` compressing effective gains `γᵢ = (1 - μᵢ) * kᵢ`
   to `γ₁ * γ₂ ≤ 1` restores eternal `Viability.Kernel` (`quadratic_small_gain_certifies_kernel`).
3. Even when raw `k₁ * k₂ > 1`, saturated deadband `zhigePush` keeps `|p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂`
   eternally invariant while still deterring intrusions beyond deadband `τ`
   (`saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop`). -/
theorem affective_escalation_vs_damped_zhige_dichotomy
    {k₁ k₂ μ₁ μ₂ cap₁ cap₂ τ₁ τ₂ R : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hEsc : 1 < k₁ * k₂)
    (hμ₁ : μ₁ ≤ 1) (hμ₂ : μ₂ ≤ 1)
    (hDamped : ((1 - μ₁) * k₁) * ((1 - μ₂) * k₂) ≤ 1)
    (hcap₁ : 0 ≤ cap₁) (hcap₂ : 0 ≤ cap₂)
    {p₀ : ℝ × ℝ} (hp₀Ne : p₀ ≠ (0, 0))
    (hp₀Box : |p₀.1| ≤ cap₁ ∧ |p₀.2| ≤ cap₂)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hp₀Sub : smallGainStorage (gainComp ((1 - μ₁) * k₁)) (gainComp ((1 - μ₂) * k₂))
        ((1 - μ₁) * k₁) ((1 - μ₂) * k₂) p₀ ≤ R) :
    ((∃ k : ℕ,
        Becoming.Reach (crossFeedbackProcess (gainComp k₁) (gainComp k₂)) p₀
          ((gainLoopRun k₁ k₂ p₀).state (2 * k)) ∧
        R < w₁ * (gainComp k₁).storage ((gainLoopRun k₁ k₂ p₀).state (2 * k)).1 +
            w₂ * (gainComp k₂).storage ((gainLoopRun k₁ k₂ p₀).state (2 * k)).2) ∧
     ¬ Becoming.Viability.Kernel (crossFeedbackProcess (gainComp k₁) (gainComp k₂))
         (fun x => w₁ * (gainComp k₁).storage x.1 + w₂ * (gainComp k₂).storage x.2 ≤ R) p₀) ∧
    Becoming.Viability.Kernel
      (crossFeedbackProcess (gainComp ((1 - μ₁) * k₁)) (gainComp ((1 - μ₂) * k₂)))
      (fun x => smallGainStorage (gainComp ((1 - μ₁) * k₁)) (gainComp ((1 - μ₂) * k₂))
        ((1 - μ₁) * k₁) ((1 - μ₂) * k₂) x ≤ R) p₀ ∧
    Becoming.Viability.Kernel (zhigeCoupledProcess cap₁ τ₁ k₁ cap₂ τ₂ k₂)
      (fun p => |p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂) p₀ ∧
    (∀ p : ℝ × ℝ, |p.2| ≤ τ₁ → |p.1| ≤ τ₂ →
      (zhigePush cap₁ τ₁ k₁ p.2, zhigePush cap₂ τ₂ k₂ p.1) = (0, 0)) ∧
    (∀ x deter : ℝ, τ₁ < |x| → deter ≤ k₁ * |x| → deter ≤ cap₁ →
      deter ≤ |zhigePush cap₁ τ₁ k₁ x|) := by
  have hUn := small_gain_gt_one_escapes_parametric hk₁ hk₂ hEsc hp₀Ne hw₁ hw₂ R
  have hγ₁ : 0 ≤ (1 - μ₁) * k₁ := mul_nonneg (sub_nonneg.mpr hμ₁) hk₁.le
  have hγ₂ : 0 ≤ (1 - μ₂) * k₂ := mul_nonneg (sub_nonneg.mpr hμ₂) hk₂.le
  have hK := quadratic_small_gain_certifies_kernel
    (gainComp ((1 - μ₁) * k₁)) (gainComp ((1 - μ₂) * k₂))
    ((1 - μ₁) * k₁) ((1 - μ₂) * k₂) R hγ₁ hγ₂ hDamped
    (fun u y => le_rfl) (fun u y => le_rfl) (fun _ h => h) hp₀Sub
  have hZh := saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop
    (τ₁ := τ₁) (τ₂ := τ₂) hcap₁ hcap₂ hk₁ hk₂ hEsc hp₀Box hp₀Ne R
  exact ⟨hUn, hK, hZh.1, hZh.2.1, hZh.2.2.1⟩

/-- **Theorem 2.2 (`forgiving_reconciliation_ppe_bifurcation`):**
In repeated social coexistence (`GuardedCommons2Spec`), once patience/horizon satisfies
`P.g ≤ P.δ * (1 - P.γ)`, BOTH cooperative trust `gc2CoopVec P` and 1-step forgiving reconciliation
`zhigeHoldVec P = (δ, δ)` are guardian-free PPEs (`SelfGenSet 1`), while permanent mutual
defection `gc2DefectVec P = (0, 0)` ALSO remains in `SelfGenSet 1` (social cognition opens a
bifurcation, never forcing automatic virtue). -/
theorem forgiving_reconciliation_ppe_bifurcation (P : GuardedCommons2Spec)
    (hReopen : P.g ≤ P.δ * (1 - P.γ)) :
    gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ∧
    zhigeHoldVec P ∈ SelfGenSet (gc2Game P) 1 ∧
    gc2DefectVec P ∈ SelfGenSet (gc2Game P) 1 ∧
    (∃ σH VH, VH [] = zhigeHoldVec P ∧ IsPublicPerfectEq (gc2Game P) σH VH) := by
  have hF := forgiving_zhige_reopening_in_selfGenSet P hReopen
  have hDef : gc2DefectVec P ∈ SelfGenSet (gc2Game P) 1 := always_defect_in_selfGenSet P
  exact ⟨hF.2.1, hF.2.2.1, hDef, hF.2.2.2.2.1⟩

/-! ## §3. Trauma / Dogma Rigidity (`λ = 1`) vs. Residual Pass-Through Recalibration (`1 - λ > 0`) -/

/-- One-step affective appraisal update with internal-prior inertia `λ` and learning gain `η`:
when `λ = 1`, external reality residual `1 - λ` vanishes; when `0 ≤ λ < 1`, reality passes through. -/
noncomputable def appraisalStep (lam eta theta w : ℝ) : ℝ :=
  theta + eta * (1 - lam) * (w - theta)

/-- Multi-step affective appraisal trajectory driven by moving world context `w : ℕ → ℝ`. -/
noncomputable def appraisalOrbit (lam eta : ℝ) (w : ℕ → ℝ) (theta₀ : ℝ) : ℕ → ℝ
  | 0 => theta₀
  | t + 1 => appraisalStep lam eta (appraisalOrbit lam eta w theta₀ t) (w t)

/-- **Theorem 3.1 (`rigid_affect_freezes_under_context_drift`):**
When internal prior inertia reaches `λ = 1` (severed external residual), affective appraisal freezes
permanently at `θ₀` for every step `t`; under a linearly shifting world `w t = θ₀ + t * Δ` (`0 < Δ`),
misalignment error grows linearly `|θ_t - w t| = t * Δ` without bound. -/
theorem rigid_affect_freezes_under_context_drift (eta theta₀ : ℝ) (w : ℕ → ℝ) :
    (∀ t : ℕ, appraisalOrbit 1 eta w theta₀ t = theta₀) ∧
    (∀ Δ : ℝ, 0 ≤ Δ → ∀ t : ℕ,
      |appraisalOrbit 1 eta (fun n => theta₀ + (n : ℝ) * Δ) theta₀ t -
        (theta₀ + (t : ℝ) * Δ)| = (t : ℝ) * Δ) := by
  have hFreeze : ∀ (w' : ℕ → ℝ) (t : ℕ), appraisalOrbit 1 eta w' theta₀ t = theta₀ := by
    intro w' t
    induction t with
    | zero => rfl
    | succ k ih =>
      simp only [appraisalOrbit, appraisalStep, ih]
      ring
  refine ⟨hFreeze w, ?_⟩
  intro Δ hΔ t
  rw [hFreeze (fun n => theta₀ + (n : ℝ) * Δ) t]
  have hEq : theta₀ - (theta₀ + (t : ℝ) * Δ) = -((t : ℝ) * Δ) := by ring
  rw [hEq, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) hΔ)]

/-- **Theorem 3.2 (`residual_affect_tracks_moving_context`):**
Whenever external reality pass-through `1 - λ > 0` is kept alive (`lam < 1`, `0 < η`,
`η * (1 - λ) ≤ 1`) and world context drifts by at most `|w (t + 1) - w t| ≤ Δ` (`0 ≤ Δ`):
1. Letting `ρ = 1 - η * (1 - λ) ∈ [0, 1)`, tracking error satisfies for ALL `t : ℕ`:
   `|θ_t - w_t| ≤ ρ^t * |θ₀ - w₀| + Δ / (η * (1 - λ))`;
2. Any initial appraisal inside the tracking tube `|θ₀ - w₀| ≤ R_track` with
   `Δ / (η * (1 - λ)) ≤ R_track` stays inside `|θ_t - w_t| ≤ R_track` for ALL `t : ℕ`. -/
theorem residual_affect_tracks_moving_context
    {lam eta Δ R_track : ℝ}
    (hLamLt : lam < 1) (hEtaPos : 0 < eta) (hStepLe : eta * (1 - lam) ≤ 1)
    (hΔ : 0 ≤ Δ)
    (w : ℕ → ℝ) (hDrift : ∀ t : ℕ, |w (t + 1) - w t| ≤ Δ)
    (theta₀ : ℝ) :
    let α := eta * (1 - lam)
    let ρ := 1 - α
    (0 < α ∧ 0 ≤ ρ ∧ ρ < 1) ∧
    (∀ t : ℕ, |appraisalOrbit lam eta w theta₀ t - w t| ≤
      ρ ^ t * |theta₀ - w 0| + Δ / α) ∧
    (Δ / α ≤ R_track → |theta₀ - w 0| ≤ R_track →
      ∀ t : ℕ, |appraisalOrbit lam eta w theta₀ t - w t| ≤ R_track) := by
  intro α ρ
  have h1mLam : 0 < 1 - lam := sub_pos.mpr hLamLt
  have hαPos : 0 < α := mul_pos hEtaPos h1mLam
  have hρNonneg : 0 ≤ ρ := sub_nonneg.mpr hStepLe
  have hρLt1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hOneStep : ∀ t : ℕ,
      |appraisalOrbit lam eta w theta₀ (t + 1) - w (t + 1)| ≤
        ρ * |appraisalOrbit lam eta w theta₀ t - w t| + Δ := by
    intro t
    have hId : appraisalOrbit lam eta w theta₀ (t + 1) - w (t + 1) =
        ρ * (appraisalOrbit lam eta w theta₀ t - w t) - (w (t + 1) - w t) := by
      dsimp only [appraisalOrbit, appraisalStep, ρ, α]
      ring
    rw [hId]
    calc
      |ρ * (appraisalOrbit lam eta w theta₀ t - w t) - (w (t + 1) - w t)|
          ≤ |ρ * (appraisalOrbit lam eta w theta₀ t - w t)| + |w (t + 1) - w t| :=
        abs_sub _ _
      _ = ρ * |appraisalOrbit lam eta w theta₀ t - w t| + |w (t + 1) - w t| := by
        rw [abs_mul, abs_of_nonneg hρNonneg]
      _ ≤ ρ * |appraisalOrbit lam eta w theta₀ t - w t| + Δ := by
        linarith [hDrift t]
  have hGeom : ∀ t : ℕ,
      |appraisalOrbit lam eta w theta₀ t - w t| ≤
        ρ ^ t * |theta₀ - w 0| + (1 - ρ ^ t) * (Δ / α) := by
    intro t
    induction t with
    | zero =>
      simp only [appraisalOrbit, pow_zero, one_mul, sub_self, zero_mul, add_zero]
      exact le_rfl
    | succ k ih =>
      have hStep := hOneStep k
      have hMul : ρ * |appraisalOrbit lam eta w theta₀ k - w k| ≤
          ρ * (ρ ^ k * |theta₀ - w 0| + (1 - ρ ^ k) * (Δ / α)) :=
        mul_le_mul_of_nonneg_left ih hρNonneg
      have hAlg : ρ * (ρ ^ k * |theta₀ - w 0| + (1 - ρ ^ k) * (Δ / α)) + Δ =
          ρ ^ (k + 1) * |theta₀ - w 0| + (1 - ρ ^ (k + 1)) * (Δ / α) := by
        have h1mρ : 1 - ρ = α := by dsimp only [ρ]; ring
        have hΔEq : Δ = (1 - ρ) * (Δ / α) := by
          rw [h1mρ]
          field_simp [hαPos.ne']
        rw [pow_succ']
        calc
          ρ * (ρ ^ k * |theta₀ - w 0| + (1 - ρ ^ k) * (Δ / α)) + Δ
              = ρ * (ρ ^ k * |theta₀ - w 0| + (1 - ρ ^ k) * (Δ / α)) + (1 - ρ) * (Δ / α) := by
                rw [← hΔEq]
          _ = ρ * ρ ^ k * |theta₀ - w 0| + (1 - ρ * ρ ^ k) * (Δ / α) := by ring
      linarith
  have hBound : ∀ t : ℕ,
      |appraisalOrbit lam eta w theta₀ t - w t| ≤ ρ ^ t * |theta₀ - w 0| + Δ / α := by
    intro t
    have hPowNonneg : 0 ≤ ρ ^ t := pow_nonneg hρNonneg t
    have hDivNonneg : 0 ≤ Δ / α := div_nonneg hΔ hαPos.le
    have hSub : (1 - ρ ^ t) * (Δ / α) ≤ Δ / α := by nlinarith
    linarith [hGeom t]
  refine ⟨⟨hαPos, hρNonneg, hρLt1⟩, hBound, ?_⟩
  intro hTube hInit t
  have hPowNonneg : 0 ≤ ρ ^ t := pow_nonneg hρNonneg t
  have hPowLe1 : ρ ^ t ≤ 1 := pow_le_one₀ hρNonneg hρLt1.le
  have hConvex : ρ ^ t * |theta₀ - w 0| + (1 - ρ ^ t) * (Δ / α) ≤ R_track := by
    nlinarith
  exact le_trans (hGeom t) hConvex

/-- **Theorem 3.3 (`affective_recalibration_sharp_dichotomy`):**
Combines rigid trauma freeze (`λ = 1`) vs. residual recalibration tracking (`1 - λ > 0`) directly
with `PassThrough.passthrough_preserves_dist_yet_unaligned_ignores` (proving pass-through preserves
full base-norm distinguishability `= 1`, yet remains insufficient if the upper selector ignores it). -/
theorem affective_recalibration_sharp_dichotomy
    {lam eta Δ : ℝ} (hLamLt : lam < 1) (hEtaPos : 0 < eta) (hStepLe : eta * (1 - lam) ≤ 1)
    (hΔ : 0 < Δ) (theta₀ : ℝ) :
    (∀ t : ℕ,
      |appraisalOrbit 1 eta (fun n => theta₀ + (n : ℝ) * Δ) theta₀ t -
        (theta₀ + (t : ℝ) * Δ)| = (t : ℝ) * Δ) ∧
    (∀ t : ℕ,
      |appraisalOrbit lam eta (fun n => theta₀ + (n : ℝ) * Δ) theta₀ t -
        (theta₀ + (t : ℝ) * Δ)| ≤ Δ / (eta * (1 - lam))) ∧
    (let B := OperationalSpace.SimplexBase.classicalBaseNormSpace Bool
     let idStack := composeResidualStack B []
     let ρ₁ := idStack.applyState (PassThrough.boolDirac true)
     let ρ₀ := idStack.applyState (PassThrough.boolDirac false)
     B.baseDist ρ₁.val ρ₀.val = 1 ∧
     ¬ Becoming.GuardHorizon.UniformPolicy (fun _ : OperationalSpace.State B => ())
         (fun s (a : Bool) => s = idStack.applyState (PassThrough.boolDirac a))) := by
  have hRigid := (rigid_affect_freezes_under_context_drift eta theta₀
    (fun n => theta₀ + (n : ℝ) * Δ)).2 Δ hΔ.le
  have hDrift : ∀ t : ℕ,
      |(theta₀ + ((t + 1 : ℕ) : ℝ) * Δ) - (theta₀ + (t : ℝ) * Δ)| ≤ Δ := by
    intro t
    have hEq : (theta₀ + ((t + 1 : ℕ) : ℝ) * Δ) - (theta₀ + (t : ℝ) * Δ) = Δ := by
      push_cast; ring
    rw [hEq, abs_of_pos hΔ]
  have hRes := residual_affect_tracks_moving_context
    (R_track := Δ / (eta * (1 - lam))) hLamLt hEtaPos hStepLe hΔ.le
    (fun n => theta₀ + (n : ℝ) * Δ) hDrift theta₀
  refine ⟨hRigid, ?_, passthrough_preserves_dist_yet_unaligned_ignores⟩
  intro t
  have hB := hRes.2.1 t
  have hZero : |theta₀ - (theta₀ + ((0 : ℕ) : ℝ) * Δ)| = 0 := by simp
  rw [hZero, mul_zero, zero_add] at hB
  exact hB

/-! ## §4. Play & Curiosity as Budgeted Active Probing + Anytime False-Alarm Control -/

/-- **Theorem 4.1 (`play_curiosity_probing_vs_passive_blindness`):**
Direct join to `ConstructiveSynthesis.WaldChernoff.passive_blindness_vs_active_probe_separation`:
passive avoidance has `maxActionKL = 0` and `α + β = 1` across every sequential test and horizon,
whereas 1-step active playful/curious probing attains strictly positive KL separation and
`α₁ = β₁ = 1/4` with `expectedStop = 1`. -/
theorem play_curiosity_probing_vs_passive_blindness :
    (maxActionKL passiveChannel1 passiveChannel0 = 0 ∧
      ∀ (test : SeqTest Unit Bool) (T : ℕ),
        alarmProb passiveChannel0 test [] T = alarmProb passiveChannel1 test [] T ∧
        alarmProb passiveChannel0 test [] T + (1 - alarmProb passiveChannel1 test [] T) = 1) ∧
    (0 < actionKL activeChannel1 activeChannel0 true ∧
      alarmProb activeChannel0 oneStepProbeTest [] 1 = 1 / 4 ∧
      1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 ∧
      expectedStop activeChannel1 oneStepProbeTest [] 1 = 1 ∧
      binaryKL (1 - 1 / 4) (1 / 4) / maxActionKL activeChannel1 activeChannel0 =
        expectedStop activeChannel1 oneStepProbeTest [] 1) :=
  passive_blindness_vs_active_probe_separation

/-- **Theorem 4.2 (`anytime_affective_alarm_false_positive_bound`):**
Direct join to `ConstructiveSynthesis.Ville.kt_jeffreys_eprocess_anytime_valid`:
calibrating an organism's anxiety/alarm monitor via a Jeffreys/KT e-process on binary threat cues
bounds anytime false-alarm probability uniformly `≤ α` across every finite horizon `T`. -/
theorem anytime_affective_alarm_false_positive_bound
    (K : List Bool → ObservationalFidelity.FinDist Bool)
    {p₀ α : ℝ} (hα : 0 < α) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hnull : ∀ h, (K h).w true ≤ p₀) (T : ℕ) :
    treeProb K
      (crossed (bernoulliEProcess p₀
        (ktForecast p₀ (1 / 2) 1 (max p₀ (1 - (1 : ℝ) / 10 ^ 9)))) (1 / α))
      [] T ≤ α :=
  kt_jeffreys_eprocess_anytime_valid K hα hp₀0 hp₀1 hnull T

/-! ## §5. Unified Affective Phase-Diagram Master Synthesis -/

/-- **Theorem 5.1 (`affective_phase_transitions_master_synthesis`):**
Selected quantitative L2 synthesis collecting concrete witnesses from all four sections:
(1) bistable trust/trauma tipping points `1/3` and `2/3`,
(2) damped small-gain stability (`μ = 1/2`, `R = 4`) and saturated `zhigePush` box containment
    (`[-2, 2]²`),
(3) rigid freeze (`λ = 1`) vs. bounded residual tracking (`λ = 1/2, η = 1, Δ = 1`), and
(4) passive avoidance `maxActionKL = 0` vs. strictly positive active probing KL. -/
theorem affective_phase_transitions_master_synthesis :
    (tippingPoint benignTrustRegime = (1 : ℝ) / 3 ∧
     tippingPoint shockedTrustRegime = (2 : ℝ) / 3) ∧
    (Becoming.Viability.Kernel
        (crossFeedbackProcess (gainComp ((1 - (1 : ℝ) / 2) * 2))
          (gainComp ((1 - (1 : ℝ) / 2) * 2)))
        (fun x => smallGainStorage
          (gainComp ((1 - (1 : ℝ) / 2) * 2)) (gainComp ((1 - (1 : ℝ) / 2) * 2))
          ((1 - (1 : ℝ) / 2) * 2) ((1 - (1 : ℝ) / 2) * 2) x ≤ 4) (1, 1) ∧
     Becoming.Viability.Kernel (zhigeCoupledProcess 2 (1 / 2) 2 2 (1 / 2) 2)
        (fun p => |p.1| ≤ 2 ∧ |p.2| ≤ 2) (1, 1)) ∧
    (∀ t : ℕ,
      |appraisalOrbit 1 1 (fun n => (n : ℝ)) 0 t - (t : ℝ)| = (t : ℝ) ∧
      |appraisalOrbit ((1 : ℝ) / 2) 1 (fun n => (n : ℝ)) 0 t - (t : ℝ)| ≤ 2) ∧
    (maxActionKL passiveChannel1 passiveChannel0 = 0 ∧
     0 < actionKL activeChannel1 activeChannel0 true) := by
  have hH := concrete_trust_hysteresis_witness
  have hSub : smallGainStorage
      (gainComp ((1 - (1 : ℝ) / 2) * 2)) (gainComp ((1 - (1 : ℝ) / 2) * 2))
      ((1 - (1 : ℝ) / 2) * 2) ((1 - (1 : ℝ) / 2) * 2) (1, 1) ≤ 4 := by
    unfold smallGainStorage smallGainWeight₂ gainComp RelDissipative.ofDet
    norm_num
  have hD := affective_escalation_vs_damped_zhige_dichotomy
    (k₁ := 2) (k₂ := 2) (μ₁ := 1 / 2) (μ₂ := 1 / 2)
    (cap₁ := 2) (cap₂ := 2) (τ₁ := 1 / 2) (τ₂ := 1 / 2) (R := 4)
    (p₀ := (1, 1)) (w₁ := 1) (w₂ := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by intro h; injection h with h1 _; norm_num at h1)
    (by norm_num) (by norm_num) (by norm_num) hSub
  have hRec := affective_recalibration_sharp_dichotomy
    (lam := 1 / 2) (eta := 1) (Δ := 1) (theta₀ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hPlay := play_curiosity_probing_vs_passive_blindness
  refine ⟨⟨hH.1, hH.2.1⟩, ⟨hD.2.1, hD.2.2.1⟩, ?_, ⟨hPlay.1.1, hPlay.2.1⟩⟩
  intro t
  have h1 := hRec.1 t
  have h2 := hRec.2.1 t
  simp only [zero_add, mul_one] at h1 h2
  have hDiv : (1 : ℝ) / (1 * (1 - 1 / 2)) = 2 := by norm_num
  rw [hDiv] at h2
  exact ⟨h1, h2⟩

end AffectiveAttractorsDynamics
