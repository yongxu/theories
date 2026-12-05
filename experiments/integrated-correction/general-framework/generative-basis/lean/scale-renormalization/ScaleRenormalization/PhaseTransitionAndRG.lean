import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import OperationalSpace.Base
import OperationalSpace.WillemsDissipative
import OperationalSpace.RealScale
import ProbabilityCore.DonskerVaradhan
import ScaleRenormalization.RenormalizationCore
import ScaleRenormalization.AxisRotationAndDuality

/-!
# ScaleRenormalization — L2 Quantitative RG Phase Transitions & Continuous Bridges (`ScaleRenormalization.PhaseTransitionAndRG`)

Mathlib-backed `L2` module (axioms `⊆ {Classical.choice, Quot.sound, propext}`, zero `UniversalKernel`
imports) proving the quantitative RG boundary between irrelevant (self-similar), marginal (critical),
and relevant (phase-breaking) perturbations:
1. **Quantitative RG Perturbation Trichotomy (`rg_subcritical_irrelevant_tendsto_zero`, `rg_critical_marginal_fixed_line`, `rg_supercritical_relevant_escapes`):**
   `0 ≤ α < 1` contracts exponentially to `0`, `α = 1` stays marginal, and `α > 1` amplifies past
   every macro ceiling.
2. **Willems Small-Gain vs. Supercritical Escape (`rg_willems_small_gain_vs_escape_trichotomy`):**
   Directly joins `OperationalSpace.Willems.quadratic_small_gain_certifies_kernel` (`γ₁ * γ₂ ≤ 1`)
   against `OperationalSpace.Willems.small_gain_gt_one_escapes_parametric` (`1 < γ₁ * γ₂`).
3. **Donsker–Varadhan Averaging-to-Minimax Axis (`rg_dv_averaging_to_minimax_axis`):**
   Directly joins `ProbabilityCore.DonskerVaradhan.{dv_gap_eq_kl, riskSensitiveValue_mono_theta,
   tendsto_riskSensitiveValue_zero_right, tendsto_riskSensitiveValue_atTop}` across `θ ∈ (0, ∞)`.
4. **L2 Fast–Slow Manifold Condensation (`l2_fast_residual_decays_to_slow_manifold`, `l2_slow_macro_dynamics`):**
   Proves exponential decay `|y_n - x| = ρ^n |y_0 - x| → 0` onto the slow manifold for `0 ≤ ρ < 1`
   while the slow block state advances linearly by `m * ε`.
-/

namespace ScaleRenormalization.PhaseTransitionAndRG

open Filter Topology
open OperationalSpace
open OperationalSpace.Willems
open ProbabilityCore.DonskerVaradhan
open ScaleRenormalization.RenormalizationCore

universe u

/-! ## 1. Quantitative RG Relevant vs. Irrelevant Perturbation Trichotomy -/

/-- Perturbation amplitude after `n` RG steps at linear amplification factor `α`. -/
def rgPerturbFlow (α : ℝ) (n : Nat) (δ : ℝ) : ℝ :=
  α ^ n * δ

/-- **Subcritical (RG-Irrelevant) Perturbation:** for `0 ≤ α < 1`, micro-perturbations decay to `0`. -/
theorem rg_subcritical_irrelevant_tendsto_zero {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (δ : ℝ) :
    Tendsto (fun n => rgPerturbFlow α n δ) atTop (𝓝 0) := by
  have hPow : Tendsto (fun n : Nat => α ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
  simpa [rgPerturbFlow] using hPow.mul_const δ

/-- **Critical (RG-Marginal) Fixed Line:** at `α = 1`, perturbation magnitude is scale-invariant. -/
theorem rg_critical_marginal_fixed_line (δ : ℝ) (n : Nat) :
    rgPerturbFlow 1 n δ = δ := by
  simp [rgPerturbFlow]

/-- **Supercritical (RG-Relevant) Escape:** for `1 < α` and `0 < δ`, arbitrarily small initial
perturbations exceed every finite macro bound `M` in finitely many RG steps. -/
theorem rg_supercritical_relevant_escapes {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) (M : ℝ) :
    ∃ n : Nat, M < rgPerturbFlow α n δ := by
  set ε : ℝ := α - 1
  have hε : 0 < ε := sub_pos.mpr hα
  obtain ⟨n, hn⟩ := exists_nat_gt ((M / δ) / ε)
  have hBern : 1 + (n : ℝ) * ε ≤ α ^ n := by
    have h := one_add_mul_le_pow_real hε.le n
    have h1 : 1 + ε = α := by ring
    rwa [h1] at h
  have hDiv : M / δ < (n : ℝ) * ε := by
    have h1 := (div_lt_iff₀ hε).mp hn
    linarith
  have hPow : M / δ < α ^ n := by linarith
  have hMul : M < α ^ n * δ := (div_lt_iff₀ hδ).mp hPow
  exact ⟨n, hMul⟩

/-! ## 2. Willems Small-Gain Self-Similarity vs. Supercritical Escape -/

/-- **Willems Cross-Scale Small-Gain Trichotomy (`rg_willems_small_gain_vs_escape_trichotomy`):**
1. For `0 ≤ γ₁, γ₂` with `γ₁ * γ₂ ≤ 1`, cyclic coupling certifies eternal `Becoming.Viability.Kernel`
   via `OperationalSpace.Willems.quadratic_small_gain_certifies_kernel`;
2. For `0 < γ₁, γ₂` with `1 < γ₁ * γ₂`, every nonzero state escapes every positive-weighted
   sublevel in finitely many steps via `OperationalSpace.Willems.small_gain_gt_one_escapes_parametric`. -/
theorem rg_willems_small_gain_vs_escape_trichotomy :
    (∀ {X₁ X₂ : Type u} (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
      (γ₁ γ₂ R : ℝ), 0 ≤ γ₁ → 0 ≤ γ₂ → γ₁ * γ₂ ≤ 1 →
      (∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2) →
      (∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2) →
      ∀ {guard : X₁ × X₂ → Prop},
      (∀ x, smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R → guard x) →
      ∀ {x : X₁ × X₂}, smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R →
      Becoming.Viability.Kernel (crossFeedbackProcess C₁ C₂) guard x) ∧
    (∀ {γ₁ γ₂ : ℝ}, 0 < γ₁ → 0 < γ₂ → 1 < γ₁ * γ₂ →
      ∀ {x₀ : ℝ × ℝ}, x₀ ≠ (0, 0) →
      ∀ {w₁ w₂ : ℝ}, 0 < w₁ → 0 < w₂ → ∀ R : ℝ,
      ¬ Becoming.Viability.Kernel (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂))
          (fun x => w₁ * (gainComp γ₁).storage x.1 + w₂ * (gainComp γ₂).storage x.2 ≤ R) x₀) := by
  refine ⟨?_, ?_⟩
  · intro X₁ X₂ C₁ C₂ γ₁ γ₂ R hγ₁ hγ₂ hProd hSup₁ hSup₂ guard hGuard x hx
    exact quadratic_small_gain_certifies_kernel C₁ C₂ γ₁ γ₂ R hγ₁ hγ₂ hProd hSup₁ hSup₂ hGuard hx
  · intro γ₁ γ₂ hγ₁ hγ₂ hProd x₀ hx₀ w₁ w₂ hw₁ hw₂ R
    exact (small_gain_gt_one_escapes_parametric hγ₁ hγ₂ hProd hx₀ hw₁ hw₂ R).2

/-! ## 3. Donsker–Varadhan Continuous Averaging-to-Minimax Axis (`θ ∈ (0, ∞)`) -/

/-- **Continuous Risk-Sensitivity Axis (`rg_dv_averaging_to_minimax_axis`):**
For any full-support prior `π` on nonempty finite `S` and observable `ℓ`, `riskSensitiveValue`
interpolates monotonically along `θ ∈ (0, ∞)` with exact KL gap `dv_gap_eq_kl`, converging to
prior expectation `E_π[ℓ]` as `θ → 0⁺` and to worst-case `S.sup' hNe ℓ` as `θ → +∞`. -/
theorem rg_dv_averaging_to_minimax_axis {U : Type*} (S : Finset U) (hNe : S.Nonempty)
    (π ℓ : U → ℝ) (hπ : IsFullSupportPrior S π) :
    (∀ {θ₁ θ₂ : ℝ}, 0 < θ₁ → θ₁ ≤ θ₂ →
      riskSensitiveValue S π ℓ θ₁ ≤ riskSensitiveValue S π ℓ θ₂) ∧
    (∀ (q : U → ℝ), IsSimplexDist S q → ∀ (θ : ℝ), 0 < θ →
      riskSensitiveValue S π ℓ θ - dvObjective S π ℓ θ q =
        (1 / θ) * ProbabilityCore.klDiv S q (tiltedLaw S π ℓ θ)) ∧
    Tendsto (fun θ => riskSensitiveValue S π ℓ θ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ u ∈ S, π u * ℓ u)) ∧
    Tendsto (fun θ => riskSensitiveValue S π ℓ θ) atTop (nhds (S.sup' hNe ℓ)) :=
  ⟨fun hθ₁ hle => riskSensitiveValue_mono_theta S π ℓ hπ hθ₁ hle,
   fun q hq _ hθ => dv_gap_eq_kl S π ℓ q hπ hq hθ,
   tendsto_riskSensitiveValue_zero_right S π ℓ hπ,
   tendsto_riskSensitiveValue_atTop S hNe π ℓ hπ⟩

/-! ## 4. L2 Continuous Fast–Slow Manifold Condensation (Quantitative Axis Rotation) -/

/-- Intra-block linear fast-mode relaxation toward slow manifold coordinate `x`. -/
def fastRelaxStep (ρ x y : ℝ) : ℝ :=
  ρ * y + (1 - ρ) * x

/-- `n`-step iterate of fast-mode relaxation toward fixed slow coordinate `x`. -/
def fastRelaxIter (ρ x : ℝ) (n : Nat) (y₀ : ℝ) : ℝ :=
  Nat.iterate (fastRelaxStep ρ x) n y₀

theorem fastRelaxIter_sub_eq (ρ x y₀ : ℝ) :
    ∀ n : Nat, fastRelaxIter ρ x n y₀ - x = ρ ^ n * (y₀ - x)
  | 0 => by simp [fastRelaxIter]
  | n + 1 => by
    rw [fastRelaxIter, Function.iterate_succ_apply']
    change fastRelaxStep ρ x (fastRelaxIter ρ x n y₀) - x = ρ ^ (n + 1) * (y₀ - x)
    have ih := fastRelaxIter_sub_eq ρ x y₀ n
    have h1 : fastRelaxStep ρ x (fastRelaxIter ρ x n y₀) - x =
        ρ * (fastRelaxIter ρ x n y₀ - x) := by
      unfold fastRelaxStep
      ring
    rw [h1, ih, pow_succ']
    ring

/-- **L2 Fast–Slow Manifold Condensation (`l2_fast_residual_decays_to_slow_manifold`):**
For `0 ≤ ρ < 1`, fast-coordinate deviation `|y_n - x|` decays exponentially as `ρ^n |y_0 - x| → 0`. -/
theorem l2_fast_residual_decays_to_slow_manifold {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (x y₀ : ℝ) :
    Tendsto (fun n => |fastRelaxIter ρ x n y₀ - x|) atTop (𝓝 0) := by
  have hEq : (fun n : Nat => |fastRelaxIter ρ x n y₀ - x|) =
      fun n : Nat => ρ ^ n * |y₀ - x| := by
    funext n
    rw [fastRelaxIter_sub_eq, abs_mul, abs_of_nonneg (pow_nonneg hρ0 n)]
  rw [hEq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const |y₀ - x|

/-- Slow-coordinate macro drift across `m` coarse-grained blocks. -/
def slowBlockStep (ε x : ℝ) : ℝ :=
  x + ε

theorem l2_slow_macro_dynamics (ε x₀ : ℝ) :
    ∀ m : Nat, Nat.iterate (slowBlockStep ε) m x₀ = x₀ + (m : ℝ) * ε
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', l2_slow_macro_dynamics ε x₀ m]
    unfold slowBlockStep
    push_cast
    ring

end ScaleRenormalization.PhaseTransitionAndRG
