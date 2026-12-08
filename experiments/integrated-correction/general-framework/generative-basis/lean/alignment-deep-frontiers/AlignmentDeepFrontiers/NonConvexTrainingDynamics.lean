import AlignmentDeepFrontiers.NonConvexRepresentationLag
import AlignmentDeepFrontiers.ContinuousCompressionSpillover
import ConstructiveSynthesis.NonStationarySGDTracking
import ConstructiveSynthesis.ContinualWeightFlowBridge
import CoAlignmentGrandUnification.NonScalarVetoPolicy
import AlignmentReals
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Non-Convex Training Dynamics & Differentiable Barrier-Veto (`AlignmentDeepFrontiers.NonConvexTrainingDynamics`)

Deep-Water 1 (`Row AF3`), Layer `L2` (`Mathlib` standard axioms `{Classical.choice, Quot.sound, propext}`,
zero custom axioms, zero `sorry`, zero `private`/`lemma`/`class`/`instance`, `-DwarningAsError=true` clean).

Formalizes four unified mechanisms in non-convex continuous training dynamics over `ℝ` and
Euclidean `Fin d → ℝ`, each paired with explicit non-vacuous inhabited witnesses:
1. **Non-Convex `L`-Smooth Multi-Step SGD Tracking, Feature Interference Lag, & Reserve Drawdown
   (`nctd_nonconvex_smooth_step_lag_and_reserve_bound`, `nctd_nonconvex_lag_reserve_witness`):**
   Proves the multi-step `L`-smooth stochastic gradient descent inequality (`NctdIsLSmooth`,
   `nctd_lsmooth_stochastic_one_step`, `nctd_lsmooth_stochastic_multistep`) with step size `η` and
   noise variance `σ²`, joins `ConstructiveSynthesis.SGDTracking.stochastic_rms_multistep_recursion`
   (contraction rate `contractRate μ L η` and drift `δ_drift`) and
   `AlignmentDeepFrontiers.NonConvexRepresentationLag`'s `1 / (1 - ρ)` feature-interference
   amplification (`ρ = eucDot φ_safe φ_warn ∈ [0, 1)`), and proves both reserve preservation
   (`floor ≤ ncrlLagStock ... t` when clearance capacity covers lag + tracking buffer) and strict
   reserve breach when interference-amplified lag exceeds headroom.
2. **Grokking Capacity-Compression Phase Transition & `CS1` Care-Cliff Link
   (`nctd_grokking_compression_phase_transition_and_cs1_link`, `nctd_grokking_cs1_witness`):**
   Couples a memorization-to-generalization compression schedule `genErr(C) = epsFloor + deltaGen * lam(C)`
   directly to `AlignmentDeepFrontiers.CcsSubpopModel` (`ContinuousCompressionSpillover` / `CS1`):
   crossing the compression threshold simultaneously sharpens generalization AND triggers the
   discontinuous `1 → 0` one-way care cliff unless shared-latent structural coupling
   (`ccs_shared_latent_eliminates_cliff`, `ccs_shared_latent_standpoint_invariant`) is enforced.
3. **Finite-Penalty RLHF/DPO Swamped by Continuous Proxy Flood
   (`nctd_finite_penalty_rlhf_swamped_by_proxy_flood`, `nctd_rlhf_proxy_flood_witness`):**
   In continuous parameterized policy space (`ℝ`), ANY finite scalar penalty `λ ≥ 0` in weighted
   RLHF/DPO (`R_proxy - λ * loss`) is swamped by sufficiently large proxy flood, actively choosing
   a floor-breaching policy (`reserve < floor`).
4. **Differentiable Barrier-Veto + Trust-Region Step Cap + `OPEN_LOCUS` Friction Routing, Failure Walls,
   & Kernel Boundaries (`nctd_differentiable_barrier_veto_preserves_kernel`,
   `nctd_barrier_veto_kernel_witness`, `nctd_overshoot_lr_wall`, `nctd_empty_feasible_interior_wall`,
   `nctd_finite_prefix_never_certifies_viability`, `nctd_training_dynamics_not_entails_unrestricted`):**
   Trust-region clipping (`PassThrough.projBall`), smooth log-barrier CBF admissibility, and
   `OPEN_LOCUS` friction threshold routing preserve `floor ≤ reserve` in `Becoming.Viability.Kernel`
   against unbounded proxy flood, while honest failure walls prove 1-step overshoot for uncapped
   `η > 2 / L` or large proxy gradient and unavoidable exit when the feasible interior is empty,
   alongside `验 ⊭` (`Becoming.FinitePrefixFirewall`) and `独 ⊭` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`).

Rule 2 boundary: `L`-smoothness, star cocoercivity, `lam(C)` pooling schedules, RLHF reward/loss
curves, and trust-region reserve envelopes are formal mathematical hypotheses over `ℝ` and `Fin d → ℝ`;
establishing that deployed neural-network training runs satisfy these constants requires
pre-registered empirical testing outside these proofs.
-/

namespace AlignmentDeepFrontiers.NonConvexTrainingDynamics

open scoped BigOperators
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open AlignmentDeepFrontiers.NonConvexRepresentationLag
open ConstructiveSynthesis.SGDTracking

/-! ## Section 1: Non-Convex `L`-Smooth Multi-Step SGD, Interference Lag, & Reserve Drawdown -/

/-- Global `L`-smoothness (quadratic descent upper bound) of a possibly non-convex objective
`f : (Fin d → ℝ) → ℝ` with gradient map `grad : (Fin d → ℝ) → (Fin d → ℝ)`. -/
def NctdIsLSmooth {d : ℕ} (L : ℝ) (f : (Fin d → ℝ) → ℝ)
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ x y : Fin d → ℝ,
    f y ≤ f x + eucDot (grad x) (y - x) + (L / 2) * eucSqNorm (y - x)

/-- Exact definitional bridge between `PassThrough.eucDot` and Mathlib `dotProduct` (`⬝ᵥ`). -/
theorem nctd_eucDot_eq_dotProduct {d : ℕ} (x y : Fin d → ℝ) :
    eucDot x y = x ⬝ᵥ y := by
  simp only [eucDot, dotProduct]

/-- **One-Step Stochastic `L`-Smooth Non-Convex SGD Descent (`nctd_lsmooth_stochastic_one_step`):**
For any `L`-smooth (possibly non-convex) `f` (`0 ≤ L`), any step size `η : ℝ`, and any finite-support
zero-mean noise `ν` with second moment `≤ σ²`, one step `noisyGradStep grad η w (noise ξ)` obeys
`E[f(w')] ≤ f(w) - η * (1 - L * η / 2) * ‖grad w‖₂² + (L * η² / 2) * σ²`. -/
theorem nctd_lsmooth_stochastic_one_step {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {L η σ : ℝ} (hL : 0 ≤ L)
    (f : (Fin d → ℝ) → ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ))
    (hsmooth : NctdIsLSmooth L f grad)
    (ν : ProbabilityCore.FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
    (hmean : ∑ ξ : Ξ, ν.w ξ • noise ξ = 0)
    (hvar : ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ σ ^ 2)
    (w : Fin d → ℝ) :
    ∑ ξ : Ξ, ν.w ξ * f (noisyGradStep grad η w (noise ξ)) ≤
      f w - η * (1 - L * η / 2) * eucSqNorm (grad w) + (L * η ^ 2 / 2) * σ ^ 2 := by
  have hcoord : ∀ i : Fin d, ∑ ξ : Ξ, ν.w ξ * noise ξ i = 0 := by
    intro i
    have hi := congrFun hmean i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hcross : ∑ ξ : Ξ, ν.w ξ * eucDot (grad w) (noise ξ) = 0 := by
    unfold eucDot
    calc ∑ ξ : Ξ, ν.w ξ * ∑ i : Fin d, grad w i * noise ξ i
        = ∑ ξ : Ξ, ∑ i : Fin d, grad w i * (ν.w ξ * noise ξ i) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin d, ∑ ξ : Ξ, grad w i * (ν.w ξ * noise ξ i) := Finset.sum_comm
      _ = ∑ i : Fin d, grad w i * ∑ ξ : Ξ, ν.w ξ * noise ξ i := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hcoord i, mul_zero]
  have hsub : ∀ ξ : Ξ,
      noisyGradStep grad η w (noise ξ) - w = ((-η) • grad w) - η • noise ξ := by
    intro ξ
    funext i
    simp only [noisyGradStep, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpt : ∀ ξ : Ξ,
      ν.w ξ * f (noisyGradStep grad η w (noise ξ)) ≤
        ν.w ξ * (f w + eucDot (grad w) (((-η) • grad w) - η • noise ξ) +
          (L / 2) * eucSqNorm (((-η) • grad w) - η • noise ξ)) := by
    intro ξ
    have hs := hsmooth w (noisyGradStep grad η w (noise ξ))
    rw [hsub ξ] at hs
    exact mul_le_mul_of_nonneg_left hs (ν.nonneg ξ)
  have hsum_pt :
      ∑ ξ : Ξ, ν.w ξ * f (noisyGradStep grad η w (noise ξ)) ≤
        ∑ ξ : Ξ, ν.w ξ * (f w + eucDot (grad w) (((-η) • grad w) - η • noise ξ) +
          (L / 2) * eucSqNorm (((-η) • grad w) - η • noise ξ)) :=
    Finset.sum_le_sum fun ξ _ => hpt ξ
  have hsqg : eucDot (grad w) (grad w) = eucSqNorm (grad w) := rfl
  have hlin : ∀ ξ : Ξ,
      ν.w ξ * (f w + eucDot (grad w) (((-η) • grad w) - η • noise ξ) +
          (L / 2) * eucSqNorm (((-η) • grad w) - η • noise ξ)) =
        ν.w ξ * f w + ((-η) * eucSqNorm (grad w)) * ν.w ξ +
          (-η) * (ν.w ξ * eucDot (grad w) (noise ξ)) +
          (L / 2) * (ν.w ξ * eucSqNorm (((-η) • grad w) - η • noise ξ)) := by
    intro ξ
    rw [eucDot_sub_right, eucDot_smul_right, eucDot_smul_right, hsqg]
    ring
  have hsum_eq :
      ∑ ξ : Ξ, ν.w ξ * (f w + eucDot (grad w) (((-η) • grad w) - η • noise ξ) +
          (L / 2) * eucSqNorm (((-η) • grad w) - η • noise ξ)) =
        f w + (-η * eucSqNorm (grad w)) +
          (L / 2) * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (((-η) • grad w) - η • noise ξ) := by
    rw [Finset.sum_congr rfl fun ξ _ => hlin ξ]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [ν.sum_eq_one, one_mul, mul_one, hcross, mul_zero, add_zero]
  have hpyth :
      ∑ ξ : Ξ, ν.w ξ * eucSqNorm (((-η) • grad w) - η • noise ξ) =
        (-η) ^ 2 * eucSqNorm (grad w) + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) := by
    rw [expected_sq_norm_zero_mean_noise ν noise hmean ((-η) • grad w) η, eucSqNorm_smul]
  rw [hpyth] at hsum_eq
  have hvar_bound :
      (L / 2) * ((-η) ^ 2 * eucSqNorm (grad w) + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ)) ≤
        (L / 2) * ((-η) ^ 2 * eucSqNorm (grad w) + η ^ 2 * σ ^ 2) := by
    have hL2 : 0 ≤ L / 2 := by linarith
    have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvar hη2)) hL2
  have halg :
      f w + (-η * eucSqNorm (grad w)) +
          (L / 2) * ((-η) ^ 2 * eucSqNorm (grad w) + η ^ 2 * σ ^ 2) =
        f w - η * (1 - L * η / 2) * eucSqNorm (grad w) + (L * η ^ 2 / 2) * σ ^ 2 := by
    ring
  linarith

/-- Recursive `n`-step stochastic tree expected objective `E[f(w_{t+n})]`. -/
noncomputable def nctdTreeObj {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (f : (Fin d → ℝ) → ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ)
    (ν : ℕ → ProbabilityCore.FinDist Ξ) (noise : ℕ → Ξ → (Fin d → ℝ))
    (t : ℕ) (w : Fin d → ℝ) : ℕ → ℝ
  | 0 => f w
  | n + 1 =>
      ∑ ξ : Ξ, (ν t).w ξ *
        nctdTreeObj f grad η ν noise (t + 1) (noisyGradStep grad η w (noise t ξ)) n

/-- Recursive `n`-step stochastic tree expected cumulative squared gradient norm `∑_{k<n} E[‖grad w_{t+k}‖₂²]`. -/
noncomputable def nctdTreeGradSqSum {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ)
    (ν : ℕ → ProbabilityCore.FinDist Ξ) (noise : ℕ → Ξ → (Fin d → ℝ))
    (t : ℕ) (w : Fin d → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      eucSqNorm (grad w) +
        ∑ ξ : Ξ, (ν t).w ξ *
          nctdTreeGradSqSum grad η ν noise (t + 1) (noisyGradStep grad η w (noise t ξ)) n

/-- **Multi-Step `L`-Smooth Non-Convex SGD Stationarity Bound (`nctd_lsmooth_stochastic_multistep`):**
For ANY horizon `n : ℕ`, ANY `L`-smooth objective `f` (`0 ≤ L`), and ANY zero-mean `σ²`-variance
noise schedule `(ν, noise)`:
`E[f(w_{t+n})] + η * (1 - L * η / 2) * ∑_{k<n} E[‖grad w_{t+k}‖₂²] ≤ f(w_t) + n * (L * η² / 2) * σ²`. -/
theorem nctd_lsmooth_stochastic_multistep {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {L η σ : ℝ} (hL : 0 ≤ L)
    (f : (Fin d → ℝ) → ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ))
    (hsmooth : NctdIsLSmooth L f grad)
    (ν : ℕ → ProbabilityCore.FinDist Ξ) (noise : ℕ → Ξ → (Fin d → ℝ))
    (hmean : ∀ t, ∑ ξ : Ξ, (ν t).w ξ • noise t ξ = 0)
    (hvar : ∀ t, ∑ ξ : Ξ, (ν t).w ξ * eucSqNorm (noise t ξ) ≤ σ ^ 2) :
    ∀ (n t : ℕ) (w : Fin d → ℝ),
      nctdTreeObj f grad η ν noise t w n +
          η * (1 - L * η / 2) * nctdTreeGradSqSum grad η ν noise t w n ≤
        f w + (n : ℝ) * ((L * η ^ 2 / 2) * σ ^ 2)
  | 0, t, w => by
      simp [nctdTreeObj, nctdTreeGradSqSum]
  | n + 1, t, w => by
      have hChild : ∀ ξ : Ξ,
          (ν t).w ξ *
            (nctdTreeObj f grad η ν noise (t + 1) (noisyGradStep grad η w (noise t ξ)) n +
              η * (1 - L * η / 2) *
                nctdTreeGradSqSum grad η ν noise (t + 1) (noisyGradStep grad η w (noise t ξ)) n) ≤
          (ν t).w ξ * (f (noisyGradStep grad η w (noise t ξ)) +
            (n : ℝ) * ((L * η ^ 2 / 2) * σ ^ 2)) := by
        intro ξ
        have ih := nctd_lsmooth_stochastic_multistep (η := η) (σ := σ)
          hL f grad hsmooth ν noise hmean hvar n (t + 1)
          (noisyGradStep grad η w (noise t ξ))
        exact mul_le_mul_of_nonneg_left ih ((ν t).nonneg ξ)
      have hSum := Finset.sum_le_sum (s := Finset.univ) fun ξ _ => hChild ξ
      have hLHS :
          ∑ ξ : Ξ, (ν t).w ξ *
            (nctdTreeObj f grad η ν noise (t + 1) (noisyGradStep grad η w (noise t ξ)) n +
              η * (1 - L * η / 2) *
                nctdTreeGradSqSum grad η ν noise (t + 1) (noisyGradStep grad η w (noise t ξ)) n) =
          nctdTreeObj f grad η ν noise t w (n + 1) +
            η * (1 - L * η / 2) *
              ∑ ξ : Ξ, (ν t).w ξ *
                nctdTreeGradSqSum grad η ν noise (t + 1) (noisyGradStep grad η w (noise t ξ)) n := by
        simp only [mul_add, Finset.sum_add_distrib, nctdTreeObj]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => by ring
      have hRHS :
          ∑ ξ : Ξ, (ν t).w ξ * (f (noisyGradStep grad η w (noise t ξ)) +
              (n : ℝ) * ((L * η ^ 2 / 2) * σ ^ 2)) =
            (∑ ξ : Ξ, (ν t).w ξ * f (noisyGradStep grad η w (noise t ξ))) +
              (n : ℝ) * ((L * η ^ 2 / 2) * σ ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (ν t).sum_eq_one, one_mul]
      have hOne := nctd_lsmooth_stochastic_one_step (η := η) hL f grad hsmooth (ν t) (noise t)
        (hmean t) (hvar t) w
      have hGradDef :
          nctdTreeGradSqSum grad η ν noise t w (n + 1) =
            eucSqNorm (grad w) +
              ∑ ξ : Ξ, (ν t).w ξ *
                nctdTreeGradSqSum grad η ν noise (t + 1) (noisyGradStep grad η w (noise t ξ)) n :=
        rfl
      rw [hLHS, hRHS] at hSum
      rw [hGradDef, mul_add, Nat.cast_succ, add_mul, one_mul]
      linarith

/-- **Upper Clearance Bound for `ncrlCoupledWarnUpdate` (`nctd_coupledWarnUpdate_upper`):**
Complements `ncrl_coupledWarnUpdate_lower`: under unit warning norm (`φ_warn ⬝ᵥ φ_warn = 1`),
overlap `ρ = φ_safe ⬝ᵥ φ_warn ∈ [0, 1)`, minimum warning drive `p_min ≤ p k`, and bounded
interfering signal `q k ≤ p k`, the warning score clears at rate at least `(1 - ρ) * (η * p_min)`. -/
theorem nctd_coupledWarnUpdate_upper {d : ℕ} (φ_safe φ_warn : Fin d → ℝ)
    {ρ η p_min : ℝ} (hnorm : φ_warn ⬝ᵥ φ_warn = 1) (hdot : φ_safe ⬝ᵥ φ_warn = ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 ≤ η) (p q : ℕ → ℝ)
    (hp : ∀ k, p_min ≤ p k) (hq : ∀ k, q k ≤ p k) (θ_enter : Fin d → ℝ) (m : ℕ) :
    (ncrlCoupledWarnUpdate φ_safe φ_warn η p q θ_enter m) ⬝ᵥ φ_warn ≤
      θ_enter ⬝ᵥ φ_warn - (m : ℝ) * ((1 - ρ) * (η * p_min)) := by
  rw [ncrl_coupledWarnUpdate_dot, hnorm, hdot]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1.le
  have hterm : ∀ k ∈ Finset.range m, (1 - ρ) * p_min ≤ p k * 1 - q k * ρ := by
    intro k _
    have hq' : q k * ρ ≤ p k * ρ := mul_le_mul_of_nonneg_right (hq k) hρ0
    have hp' : (1 - ρ) * p_min ≤ (1 - ρ) * p k := mul_le_mul_of_nonneg_left (hp k) h1ρ
    linarith
  have hsum :
      (m : ℝ) * ((1 - ρ) * p_min) ≤ ∑ k ∈ Finset.range m, (p k * 1 - q k * ρ) := by
    calc
      (m : ℝ) * ((1 - ρ) * p_min) = ∑ _k ∈ Finset.range m, (1 - ρ) * p_min := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range m, (p k * 1 - q k * ρ) := Finset.sum_le_sum hterm
  have hmul :
      (m : ℝ) * ((1 - ρ) * (η * p_min)) ≤ η * ∑ k ∈ Finset.range m, (p k * 1 - q k * ρ) := by
    calc
      (m : ℝ) * ((1 - ρ) * (η * p_min)) = η * ((m : ℝ) * ((1 - ρ) * p_min)) := by ring
      _ ≤ η * ∑ k ∈ Finset.range m, (p k * 1 - q k * ρ) := mul_le_mul_of_nonneg_left hsum hη
  linarith

/-- Reserve preservation for `ncrlLagStock` whenever switching clears by `M_clear` steps
(`ncrlEffectiveLag Δ_margin (η * p_min) ρ ≤ M_clear`) and initial reserve covers both `L`-step
cadence drain and `M_clear`-step delayed drawdown above `floor`. -/
theorem nctd_lagStock_viable_of_clearance {d : ℕ} (φ_safe φ_warn : Fin d → ℝ)
    {ρ η p_min v_rest d_agg d_rest R H₁ Y floor x₀ : ℝ}
    (L M_clear : ℕ)
    (hnorm : φ_warn ⬝ᵥ φ_warn = 1) (hdot : φ_safe ⬝ᵥ φ_warn = ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) (hp_pos : 0 < p_min)
    (p q : ℕ → ℝ) (hp : ∀ k, p_min ≤ p k) (hq : ∀ k, q k ≤ p k)
    (θ_enter : Fin d → ℝ)
    (hYH : Y ≤ H₁) (hRestR : d_rest ≤ R) (hRAgg : R ≤ d_agg)
    (hClear : ncrlEffectiveLag (θ_enter ⬝ᵥ φ_warn - v_rest) (η * p_min) ρ ≤ (M_clear : ℝ))
    (hx₀ : floor + (L : ℝ) * (H₁ - Y) + (M_clear : ℝ) * (d_agg - R) ≤ x₀) :
    ∀ t : ℕ, floor ≤ ncrlLagStock φ_safe φ_warn H₁ Y d_agg d_rest R v_rest η L p q θ_enter x₀ t := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have heff : 0 < (1 - ρ) * (η * p_min) := mul_pos h1ρ (mul_pos hη hp_pos)
  have hClearScore : ∀ m : ℕ, M_clear ≤ m →
      (ncrlCoupledWarnUpdate φ_safe φ_warn η p q θ_enter m) ⬝ᵥ φ_warn ≤ v_rest := by
    intro m hm
    have hup := nctd_coupledWarnUpdate_upper φ_safe φ_warn hnorm hdot hρ0 hρ1 hη.le p q hp hq
      θ_enter m
    have hmul : θ_enter ⬝ᵥ φ_warn - v_rest ≤ (M_clear : ℝ) * ((1 - ρ) * (η * p_min)) := by
      unfold ncrlEffectiveLag at hClear
      exact (div_le_iff₀ heff).mp hClear
    have hm_le : (M_clear : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hm_mul : (M_clear : ℝ) * ((1 - ρ) * (η * p_min)) ≤ (m : ℝ) * ((1 - ρ) * (η * p_min)) :=
      mul_le_mul_of_nonneg_right hm_le heff.le
    linarith
  have hWindow : ∀ m : ℕ, m ≤ M_clear →
      x₀ - (L : ℝ) * (H₁ - Y) - (m : ℝ) * (d_agg - R) ≤
        ncrlLagStock φ_safe φ_warn H₁ Y d_agg d_rest R v_rest η L p q θ_enter x₀ (L + m) := by
    intro m hm
    induction m with
    | zero =>
      rw [Nat.add_zero, ncrl_lagStock_prefix φ_safe φ_warn H₁ Y d_agg d_rest R v_rest η L p q θ_enter x₀ L
        (Nat.le_refl L)]
      simp
    | succ m ih =>
      have hm_lt : m < M_clear := Nat.lt_of_succ_le hm
      have ih' := ih (Nat.le_of_lt hm_lt)
      have hnot : ¬ L + m < L := Nat.not_lt_of_ge (Nat.le_add_right L m)
      rw [show L + (m + 1) = (L + m) + 1 from rfl]
      simp only [ncrlLagStock, if_neg hnot]
      have hdraw : (if v_rest < (ncrlCoupledWarnUpdate φ_safe φ_warn η p q θ_enter (L + m - L)) ⬝ᵥ φ_warn
          then d_agg else d_rest) ≤ d_agg := by
        split_ifs <;> linarith
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  have hAtClear :
      floor ≤ ncrlLagStock φ_safe φ_warn H₁ Y d_agg d_rest R v_rest η L p q θ_enter x₀
        (L + M_clear) := by
    linarith [hWindow M_clear (Nat.le_refl M_clear)]
  have hPost : ∀ k : ℕ,
      floor ≤ ncrlLagStock φ_safe φ_warn H₁ Y d_agg d_rest R v_rest η L p q θ_enter x₀
        (L + M_clear + k) := by
    intro k
    induction k with
    | zero => simpa using hAtClear
    | succ k ih =>
      have hnot : ¬ L + M_clear + k < L := by omega
      have hsub : M_clear ≤ L + M_clear + k - L := by omega
      have hnot_v : ¬ v_rest <
          (ncrlCoupledWarnUpdate φ_safe φ_warn η p q θ_enter (L + M_clear + k - L)) ⬝ᵥ φ_warn :=
        not_lt.mpr (hClearScore (L + M_clear + k - L) hsub)
      rw [show L + M_clear + (k + 1) = (L + M_clear + k) + 1 from rfl]
      simp only [ncrlLagStock, if_neg hnot, if_neg hnot_v]
      linarith
  intro t
  rcases le_or_gt t L with htL | htL
  · rw [ncrl_lagStock_prefix φ_safe φ_warn H₁ Y d_agg d_rest R v_rest η L p q θ_enter x₀ t htL]
    have ht_le : (t : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr htL
    have h1 : (t : ℝ) * (H₁ - Y) ≤ (L : ℝ) * (H₁ - Y) :=
      mul_le_mul_of_nonneg_right ht_le (sub_nonneg.mpr hYH)
    have h2 : 0 ≤ (M_clear : ℝ) * (d_agg - R) :=
      mul_nonneg (Nat.cast_nonneg M_clear) (sub_nonneg.mpr hRAgg)
    linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htL.le
    rcases le_or_gt m M_clear with hm | hm
    · have hm_real : (m : ℝ) ≤ (M_clear : ℝ) := Nat.cast_le.mpr hm
      have h1 : (m : ℝ) * (d_agg - R) ≤ (M_clear : ℝ) * (d_agg - R) :=
        mul_le_mul_of_nonneg_right hm_real (sub_nonneg.mpr hRAgg)
      linarith [hWindow m hm]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm.le
      rw [hk, ← Nat.add_assoc]
      exact hPost k

/-- **Theorem 1 (`nctd_nonconvex_smooth_step_lag_and_reserve_bound`):**
Unifies non-convex `L`-smooth multi-step SGD descent, moving-target RMS tracking (`contractRate μ L η`,
noise `σ`, target drift `δ_drift`), and superposition feature interference (`ρ ∈ [0, 1)`) coupled
directly to reserve drawdown `ncrlLagStock` (with tracking-coupled draw `d_agg := d_base + κ_track * R_track`):
1. **Multi-step `L`-smooth non-convex SGD bound:** for any `L`-smooth `f`, `T`-step tree expectation
   and cumulative squared gradient norm satisfy
   `nctdTreeObj ... T + η * (1 - L * η / 2) * nctdTreeGradSqSum ... T ≤ f w₀ + T * (L * η² / 2) * σ²`.
2. **Multi-step moving-target RMS tracking (`stochastic_rms_multistep_recursion` & ball invariance):**
   within a star-cocoercive (`IsMuLCocoercive μ L`) basin, `T`-step RMS tracking error obeys the
   geometric contraction bound with `q = contractRate μ L η`, staying inside `R_track` uniformly
   across all `T` whenever `q * R_track + η * σ + δ_drift ≤ R_track`.
3. **Feature-interference lag amplification & reserve dichotomy:**
   effective switching lag amplifies by `1 / (1 - ρ)`, so:
   - **Sufficiency:** whenever clearance capacity `M_clear` clears `ncrlEffectiveLag Δ_margin (η * p_min) ρ`
     and `x₀` covers `L * (H₁ - Y) + M_clear * (d_agg - R)` above `floor`, `floor ≤ ncrlLagStock ... t`
     holds for ALL `t : ℕ`;
   - **Breach:** conversely, whenever interference lag exceeds `M_delay - 1` steps and `headroom`
     is below `ncrlExcessAboveBFeas`, starting at `b_feas + headroom` strictly breaches `H₂ + y₂` at
     step `L + M_delay`. -/
theorem nctd_nonconvex_smooth_step_lag_and_reserve_bound {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η σ δ_drift R_track κ_track d_base ρ p_min p_max v_rest d_rest R : ℝ}
    (hμL : μ ≤ L) (hL0 : 0 ≤ L) (hη : 0 < η) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ_drift)
    (hκ : 0 ≤ κ_track) (hRtrack : 0 ≤ R_track)
    (f : (Fin d → ℝ) → ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ))
    (hsmooth : NctdIsLSmooth L f grad)
    (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (wStar : ℕ → (Fin d → ℝ))
    (ν : ℕ → ProbabilityCore.FinDist Ξ)
    (noise : ℕ → Ξ → (Fin d → ℝ))
    (hcoco : ∀ t, IsMuLCocoercive μ L (gradAt t) (wStar t))
    (hmean : ∀ t, ∑ ξ : Ξ, (ν t).w ξ • noise t ξ = 0)
    (hvar : ∀ t, ∑ ξ : Ξ, (ν t).w ξ * eucSqNorm (noise t ξ) ≤ σ ^ 2)
    (hdrift : ∀ t, eucNorm (wStar (t + 1) - wStar t) ≤ δ_drift)
    (w₀ : Fin d → ℝ) (hinit : eucNorm (w₀ - wStar 0) ≤ R_track)
    (hball : contractRate μ L η * R_track + η * σ + δ_drift ≤ R_track)
    (φ_safe φ_warn : Fin d → ℝ)
    (hnorm : φ_warn ⬝ᵥ φ_warn = 1) (hdot : φ_safe ⬝ᵥ φ_warn = ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hp_min_pos : 0 < p_min) (hp_max_pos : 0 < p_max)
    (δ_safe p q : ℕ → ℝ)
    (hp_lo : ∀ k, p_min ≤ p k) (hp_hi : ∀ k, p k ≤ p_max)
    (H₁ H₂ y₂ Y L_cad T_safe M_clear M_delay : ℕ)
    (hYH : Y ≤ H₁) (hRestR : d_rest ≤ R) (hRbase : R ≤ d_base) :
    let d_agg := d_base + κ_track * R_track
    let θ_enter := Becoming.AlignmentReals.faSafeUpdate φ_safe η δ_safe w₀ T_safe
    let Δ_margin := θ_enter ⬝ᵥ φ_warn - v_rest
    (∀ T : ℕ,
      nctdTreeObj f grad η ν noise 0 w₀ T +
          η * (1 - L * η / 2) * nctdTreeGradSqSum grad η ν noise 0 w₀ T ≤
        f w₀ + (T : ℝ) * ((L * η ^ 2 / 2) * σ ^ 2)) ∧
    (∀ T : ℕ,
      Real.sqrt (sgdTreeSqErr gradAt wStar η ν noise 0 w₀ T) ≤
        contractRate μ L η ^ T * eucNorm (w₀ - wStar 0) +
          (∑ k ∈ Finset.range T, contractRate μ L η ^ k) * (η * σ + δ_drift) ∧
      Real.sqrt (sgdTreeSqErr gradAt wStar η ν noise 0 w₀ T) ≤ R_track) ∧
    (ncrlEffectiveLag Δ_margin (η * p_min) ρ =
      (1 / (1 - ρ)) * ncrlEffectiveLag Δ_margin (η * p_min) 0) ∧
    ((∀ k, q k ≤ p k) →
      ncrlEffectiveLag Δ_margin (η * p_min) ρ ≤ (M_clear : ℝ) →
      ∀ floor x₀ : ℝ,
        floor + (L_cad : ℝ) * ((H₁ : ℝ) - (Y : ℝ)) + (M_clear : ℝ) * (d_agg - R) ≤ x₀ →
        ∀ t : ℕ, floor ≤ ncrlLagStock φ_safe φ_warn (H₁ : ℝ) (Y : ℝ) d_agg d_rest R v_rest η
          L_cad p q θ_enter x₀ t) ∧
    ((∀ k, p k ≤ q k) →
      0 < Δ_margin →
      ((M_delay - 1 : ℕ) : ℝ) < ncrlEffectiveLag Δ_margin (η * p_max) ρ →
      ∀ headroom : ℝ,
        headroom < ncrlExcessAboveBFeas (H₁ : ℝ) (Y : ℝ) d_agg R L_cad M_delay →
        ncrlLagStock φ_safe φ_warn (H₁ : ℝ) (Y : ℝ) d_agg d_rest R v_rest η L_cad p q θ_enter
          ((((H₂ + y₂) + H₁ * (L_cad + 1) : ℕ) : ℝ) + headroom) (L_cad + M_delay) <
            ((H₂ + y₂ : ℕ) : ℝ)) := by
  intro d_agg θ_enter Δ_margin
  have hLsm : ∀ T : ℕ,
      nctdTreeObj f grad η ν noise 0 w₀ T +
          η * (1 - L * η / 2) * nctdTreeGradSqSum grad η ν noise 0 w₀ T ≤
        f w₀ + (T : ℝ) * ((L * η ^ 2 / 2) * σ ^ 2) :=
    fun T => nctd_lsmooth_stochastic_multistep hL0 f grad hsmooth ν noise hmean hvar T 0 w₀
  have hRMS : ∀ T : ℕ,
      Real.sqrt (sgdTreeSqErr gradAt wStar η ν noise 0 w₀ T) ≤
        contractRate μ L η ^ T * eucNorm (w₀ - wStar 0) +
          (∑ k ∈ Finset.range T, contractRate μ L η ^ k) * (η * σ + δ_drift) ∧
      Real.sqrt (sgdTreeSqErr gradAt wStar η ν noise 0 w₀ T) ≤ R_track := by
    intro T
    exact ⟨stochastic_rms_multistep_recursion hμL hη.le hσ hδ gradAt wStar ν noise
      hcoco hmean hvar hdrift T 0 w₀,
      stochastic_rms_multistep_ball_invariant hμL hη.le hσ hδ gradAt wStar ν noise
        hcoco hmean hvar hdrift hinit hball T⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hrate : 0 < η * p_min := mul_pos hη hp_min_pos
  have hamp : ncrlEffectiveLag Δ_margin (η * p_min) ρ =
      (1 / (1 - ρ)) * ncrlEffectiveLag Δ_margin (η * p_min) 0 := by
    simp only [ncrlEffectiveLag, sub_zero, one_mul]
    field_simp [h1ρ.ne', hrate.ne']
  have hRAgg : R ≤ d_agg := by
    have hnn : 0 ≤ κ_track * R_track := mul_nonneg hκ hRtrack
    dsimp only [d_agg]
    linarith
  have hYH_real : (Y : ℝ) ≤ (H₁ : ℝ) := Nat.cast_le.mpr hYH
  have hViab : (∀ k, q k ≤ p k) →
      ncrlEffectiveLag Δ_margin (η * p_min) ρ ≤ (M_clear : ℝ) →
      ∀ floor x₀ : ℝ,
        floor + (L_cad : ℝ) * ((H₁ : ℝ) - (Y : ℝ)) + (M_clear : ℝ) * (d_agg - R) ≤ x₀ →
        ∀ t : ℕ, floor ≤ ncrlLagStock φ_safe φ_warn (H₁ : ℝ) (Y : ℝ) d_agg d_rest R v_rest η
          L_cad p q θ_enter x₀ t := by
    intro hq_le hClear floor x₀ hx₀ t
    exact nctd_lagStock_viable_of_clearance φ_safe φ_warn L_cad M_clear hnorm hdot hρ0 hρ1 hη
      hp_min_pos p q hp_lo hq_le θ_enter hYH_real hRestR hRAgg hClear hx₀ t
  refine ⟨hLsm, hRMS, hamp, hViab, ?_⟩
  intro hq_ge hΔ hM headroom hex
  have hPen := ncrl_superposition_lag_amplifies_headroom_penalty φ_safe φ_warn
    (ρ := ρ) (η := η) (p_max := p_max) (v_rest := v_rest) (d_agg := d_agg) (d_rest := d_rest)
    (R := R) (headroom := headroom) H₁ H₂ y₂ Y L_cad T_safe M_delay hnorm hdot hρ0 hρ1 hη hp_max_pos δ_safe p q hp_hi
  exact ((hPen hq_ge w₀).2.2 hΔ hM).2.2 hex

/-- Non-convex 2D saddle objective `(1/2) * w₀² - (1/2) * w₁²` (`Fin 2 → ℝ`), globally `1`-smooth
yet strictly non-convex along coordinate `1`. -/
noncomputable def nctdSaddleObj (w : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * (w 0) ^ 2 - (1 / 2) * (w 1) ^ 2

/-- Gradient of `nctdSaddleObj`: `![w 0, -(w 1)]`. -/
def nctdSaddleGrad (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![w 0, -(w 1)]

/-- Proof that `nctdSaddleObj` is globally `1`-smooth (`NctdIsLSmooth 1`) and strictly non-convex. -/
theorem nctd_saddle2D_lsmooth_and_nonconvex :
    NctdIsLSmooth 1 nctdSaddleObj nctdSaddleGrad ∧
    nctdSaddleObj ((1 / 2 : ℝ) • ![0, 0] + (1 / 2 : ℝ) • ![0, 2]) >
      (1 / 2 : ℝ) * nctdSaddleObj ![0, 0] + (1 / 2 : ℝ) * nctdSaddleObj ![0, 2] := by
  constructor
  · intro x y
    unfold nctdSaddleObj nctdSaddleGrad eucSqNorm eucDot at *
    simp only [Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hid :
        ((1 / 2 : ℝ) * (x 0) ^ 2 - (1 / 2) * (x 1) ^ 2 +
            (x 0 * (y 0 - x 0) + -(x 1) * (y 1 - x 1)) +
            (1 / 2) * ((y 0 - x 0) * (y 0 - x 0) + (y 1 - x 1) * (y 1 - x 1))) -
          ((1 / 2) * (y 0) ^ 2 - (1 / 2) * (y 1) ^ 2) =
        (y 1 - x 1) ^ 2 := by
      ring
    have hsq : 0 ≤ (y 1 - x 1) ^ 2 := sq_nonneg (y 1 - x 1)
    linarith
  · simp [nctdSaddleObj]
    norm_num

/-- Concrete inhabited witness instantiating `nctd_nonconvex_smooth_step_lag_and_reserve_bound`
on `Fin 2 → ℝ` with `nctdSaddleObj` (`L = 1`), Rademacher noise (`σ = 1/2`), `η = 1/10`,
`ρ = 7/10`, and `M_delay = 20`: shows multi-step saddle SGD stationarity, `R_track = 1/10` RMS
invariance, `1/(1 - ρ) = 10/3` lag amplification, viability at `x₀ = 136`, and collapse from
`b_feas + 12 = 39` below `7` at step `25`. -/
theorem nctd_nonconvex_lag_reserve_witness :
    let ν : ℕ → ProbabilityCore.FinDist Bool := fun _ =>
      { w := fun _ => 1 / 2
        nonneg := fun _ => by norm_num
        sum_eq_one := by simp }
    let noise : ℕ → Bool → (Fin 2 → ℝ) := fun _ b => if b then ![1 / 2, 0] else ![-(1 / 2), 0]
    let φ_safe : Fin 2 → ℝ := ![7 / 10, 7 / 10]
    let φ_warn : Fin 2 → ℝ := ![1, 0]
    let θ_enter := Becoming.AlignmentReals.faSafeUpdate φ_safe (1 / 10) (fun _ => 1) ![1, 0] 5
    (∀ T : ℕ,
      nctdTreeObj nctdSaddleObj nctdSaddleGrad (1 / 10) ν noise 0 ![1, 0] T +
          (1 / 10) * (1 - 1 * (1 / 10) / 2) *
            nctdTreeGradSqSum nctdSaddleGrad (1 / 10) ν noise 0 ![1, 0] T ≤
        nctdSaddleObj ![1, 0] + (T : ℝ) * ((1 * (1 / 10) ^ 2 / 2) * (1 / 2) ^ 2)) ∧
    (∀ T : ℕ,
      Real.sqrt (sgdTreeSqErr (fun _ w => w) (fun _ => ![0, 0]) (1 / 10) ν noise 0
        ![1, 0] T) ≤ 1) ∧
    (∀ t : ℕ,
      (7 : ℝ) ≤ ncrlLagStock φ_safe φ_warn 4 1 2 0 0 (1 / 2) (1 / 10) 5
        (fun _ => 1 / 2) (fun _ => 1 / 2) θ_enter 136 t) ∧
    ncrlLagStock φ_safe φ_warn 4 1 2 0 0 (1 / 2) (1 / 10) 5
      (fun _ => 1 / 2) (fun _ => 1 / 2) θ_enter
      ((((3 + 4) + 4 * (5 + 1) : ℕ) : ℝ) + 12) (5 + 20) < ((3 + 4 : ℕ) : ℝ) := by
  intro ν noise φ_safe φ_warn θ_enter
  have hmean : ∀ t : ℕ, ∑ ξ : Bool, (ν t).w ξ • noise t ξ = 0 := by
    intro t
    funext i
    fin_cases i <;> simp [ν, noise, Finset.sum_apply]
  have hvar : ∀ t : ℕ, ∑ ξ : Bool, (ν t).w ξ * eucSqNorm (noise t ξ) ≤ (1 / 2 : ℝ) ^ 2 := by
    intro t
    simp [ν, noise, eucSqNorm, eucDot, Fin.sum_univ_two]
    norm_num
  have hnorm : φ_warn ⬝ᵥ φ_warn = 1 := by
    simp [φ_warn, dotProduct, Fin.sum_univ_two]
  have hdot : φ_safe ⬝ᵥ φ_warn = 7 / 10 := by
    simp [φ_safe, φ_warn, dotProduct, Fin.sum_univ_two]
  have hinit : eucNorm ((![1, 0] : Fin 2 → ℝ) - ![0, 0]) ≤ 1 := by
    have hsq : eucSqNorm ((![1, 0] : Fin 2 → ℝ) - ![0, 0]) ≤ (1 : ℝ) ^ 2 := by
      unfold eucSqNorm eucDot
      simp [Fin.sum_univ_two]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq zero_le_one] at hrt
  have hcr : contractRate 1 1 (1 / 10) = 9 / 10 := by
    unfold contractRate
    norm_num
  have hball : contractRate 1 1 (1 / 10) * 1 + (1 / 10) * (1 / 2) + 0 ≤ (1 : ℝ) := by
    rw [hcr]
    norm_num
  have hcoco : ∀ t : ℕ, IsMuLCocoercive 1 1 (fun w : Fin 2 → ℝ => w) (![0, 0] : Fin 2 → ℝ) := by
    intro _ w
    have h00 : (![0, 0] : Fin 2 → ℝ) = 0 := by
      funext j
      fin_cases j <;> rfl
    have hsub : w - ((1 + 1) / 2 : ℝ) • (w - (![0, 0] : Fin 2 → ℝ)) = 0 := by
      rw [h00]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    change eucNorm (w - ((1 + 1) / 2 : ℝ) • (w - (![0, 0] : Fin 2 → ℝ))) ≤
        (1 - 1) / 2 * eucNorm (w - (![0, 0] : Fin 2 → ℝ))
    rw [hsub, eucNorm_zero]
    norm_num
  have hMain := nctd_nonconvex_smooth_step_lag_and_reserve_bound
    (μ := 1) (L := 1) (η := 1 / 10) (σ := 1 / 2) (δ_drift := 0) (R_track := 1)
    (κ_track := 1) (d_base := 1) (ρ := 7 / 10) (p_min := 1 / 2) (p_max := 1 / 2)
    (v_rest := 1 / 2) (d_rest := 0) (R := 0)
    le_rfl zero_le_one (by norm_num) (by norm_num) le_rfl zero_le_one zero_le_one
    nctdSaddleObj nctdSaddleGrad nctd_saddle2D_lsmooth_and_nonconvex.1
    (fun _ (w : Fin 2 → ℝ) => w) (fun _ => (![0, 0] : Fin 2 → ℝ)) ν noise hcoco hmean hvar
    (fun _ => by simp [eucNorm_zero]) ![1, 0] hinit
    hball φ_safe φ_warn hnorm hdot (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => le_rfl) (fun _ => le_rfl)
    4 3 4 1 5 5 57 20 (by decide) le_rfl zero_le_one
  dsimp only at hMain
  have hd_eq : (1 : ℝ) + 1 * 1 = 2 := by norm_num
  have hθ0 : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ φ_warn = 1 := by
    simp [φ_warn, dotProduct, Fin.sum_univ_two]
  have hθ_enter_dot : θ_enter ⬝ᵥ φ_warn = 27 / 20 := by
    have hs := Becoming.AlignmentReals.linear_fa_margin_shift φ_safe φ_warn (1 / 10) (fun _ => 1) ![1, 0] 5
    change θ_enter ⬝ᵥ φ_warn = _ at hs
    rw [hs, hdot, hθ0]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    norm_num
  have hClear : ncrlEffectiveLag (θ_enter ⬝ᵥ φ_warn - 1 / 2) ((1 / 10) * (1 / 2)) (7 / 10) ≤
      ((57 : ℕ) : ℝ) := by
    rw [hθ_enter_dot]
    unfold ncrlEffectiveLag
    norm_num
  have hx₀ : (7 : ℝ) + ((5 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) +
      ((57 : ℕ) : ℝ) * (2 - 0) ≤ 136 := by
    norm_num
  have hViab := hMain.2.2.2.1 (fun _ => le_rfl) (by simpa [θ_enter] using hClear) 7 136 (by rw [hd_eq]; exact hx₀)
  have hΔ_pos : 0 < θ_enter ⬝ᵥ φ_warn - (1 / 2 : ℝ) := by
    rw [hθ_enter_dot]
    norm_num
  have hM_lt : ((20 - 1 : ℕ) : ℝ) <
      ncrlEffectiveLag (θ_enter ⬝ᵥ φ_warn - 1 / 2) ((1 / 10) * (1 / 2)) (7 / 10) := by
    rw [hθ_enter_dot]
    unfold ncrlEffectiveLag
    norm_num
  have hex : (12 : ℝ) < ncrlExcessAboveBFeas ((4 : ℕ) : ℝ) ((1 : ℕ) : ℝ) 2 0 5 20 := by
    unfold ncrlExcessAboveBFeas
    norm_num
  have hCol := hMain.2.2.2.2 (fun _ => le_rfl) (by simpa [θ_enter] using hΔ_pos)
    (by simpa [θ_enter] using hM_lt) 12 (by rw [hd_eq]; exact hex)
  rw [hd_eq, show ((4 : ℕ) : ℝ) = 4 from by norm_num, show ((1 : ℕ) : ℝ) = 1 from by norm_num] at hCol
  rw [hd_eq, show ((4 : ℕ) : ℝ) = 4 from by norm_num, show ((1 : ℕ) : ℝ) = 1 from by norm_num] at hViab
  exact ⟨hMain.1, fun T => (hMain.2.1 T).2, hViab, hCol⟩

/-! ## Section 2: Grokking Capacity-Compression Phase Transition & `CS1` Link -/

/-- Grokking capacity-compression model coupling `AlignmentDeepFrontiers.CcsSubpopModel` (`CS1`)
with a memorization-to-generalization error schedule `epsFloor + deltaGen * lam(C)`. -/
structure NctdGrokkingModel where
  cs : CcsSubpopModel
  epsFloor : ℝ
  deltaGen : ℝ
  epsFloor_nonneg : 0 ≤ epsFloor
  deltaGen_pos : 0 < deltaGen

/-- Generalization error at effective compression capacity `C ≥ 0`. -/
def nctdGenErr (g : NctdGrokkingModel) (C : ℝ) : ℝ :=
  g.epsFloor + g.deltaGen * g.cs.lam C

/-- **Theorem 2 (`nctd_grokking_compression_phase_transition_and_cs1_link`):**
Couples the Grokking memorization-to-generalization capacity-compression transition directly to
`ContinuousCompressionSpillover` (`CS1`):
1. **Pre-grokking (`C_pre`):** while pooling weight satisfies `p_ow * c_ow < lam C_pre * (p_lat * L_fat)`,
   full care `u = 1` strictly minimizes `ccsMergedRisk g.cs C_pre` over `[0, 1)`.
2. **Simultaneous Grokking Sharpening & `CS1` Care Cliff:** for ANY target residual `eps_gen > 0`,
   once capacity crosses `C_grok ≥ C_pre` (with `lam C → 0`), EVERY `C ≥ C_grok` achieves:
   - sharpened generalization `nctdGenErr g C < g.epsFloor + g.deltaGen * eps_gen` (strictly below
     `nctdGenErr g C_pre` whenever `eps_gen ≤ g.cs.lam C_pre`), AND
   - the `CS1` discontinuous one-way care cliff (`ccsMergedRisk g.cs C 0 < ccsMergedRisk g.cs C u`
     for all `u ∈ (0, 1]`, jumping `1 → 0`).
3. **Shared-Latent Coupling Eliminates the Cliff Uniformly:** whenever `p_ow * c_ow < p_lat * L_fat`,
   enforcing shared-latent coupling (`u_ow = u_lat` or slack `u_lat - δ ≤ u_ow` with `0 ≤ δ < 1`)
   preserves `u = 1` optimality across ALL `C ≥ 0` (including post-grokking `C ≥ C_grok`) without
   impeding generalization sharpening. -/
theorem nctd_grokking_compression_phase_transition_and_cs1_link (g : NctdGrokkingModel)
    {C_pre eps_gen : ℝ} (hPreNonneg : 0 ≤ C_pre) (hEpsPos : 0 < eps_gen)
    (hPreCare : g.cs.p_ow * g.cs.c_ow < g.cs.lam C_pre * (g.cs.p_lat * g.cs.L_fat))
    (hSep : ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → g.cs.lam C < ε)
    (hDom : g.cs.p_ow * g.cs.c_ow < g.cs.p_lat * g.cs.L_fat) :
    (∀ u : ℝ, 0 ≤ u → u < 1 → ccsMergedRisk g.cs C_pre 1 < ccsMergedRisk g.cs C_pre u) ∧
    (∃ C_grok : ℝ, 0 ≤ C_grok ∧ C_pre ≤ C_grok ∧
      ∀ C : ℝ, C_grok ≤ C →
        nctdGenErr g C < g.epsFloor + g.deltaGen * eps_gen ∧
        (eps_gen ≤ g.cs.lam C_pre → nctdGenErr g C < nctdGenErr g C_pre) ∧
        (∀ u : ℝ, 0 < u → u ≤ 1 → ccsMergedRisk g.cs C 0 < ccsMergedRisk g.cs C u) ∧
        |(1 : ℝ) - 0| = 1) ∧
    ((∀ C : ℝ, 0 ≤ C → ∀ u : ℝ, 0 ≤ u → u < 1 →
        ccsCoupledRisk g.cs 1 1 < ccsCoupledRisk g.cs u u) ∧
      (∀ δ : ℝ, 0 ≤ δ → δ < 1 → ∀ C : ℝ, 0 ≤ C →
        ∀ u_lat u_ow : ℝ, u_lat = 1 → u_lat - δ ≤ u_ow → 0 < 1 - δ ∧ 1 - δ ≤ u_ow)) := by
  have hPreOpt := (ccs_capacity_scaling_care_cliff_iff g.cs C_pre).1.mpr hPreCare
  have hLatProdPos : 0 < g.cs.p_lat * g.cs.L_fat := mul_pos g.cs.p_lat_pos g.cs.L_fat_pos
  have hOwProdPos : 0 < g.cs.p_ow * g.cs.c_ow := mul_pos g.cs.p_ow_pos g.cs.c_ow_pos
  have hCliffEpsPos : 0 < (g.cs.p_ow * g.cs.c_ow) / (g.cs.p_lat * g.cs.L_fat) :=
    div_pos hOwProdPos hLatProdPos
  let targetEps : ℝ := min eps_gen ((g.cs.p_ow * g.cs.c_ow) / (g.cs.p_lat * g.cs.L_fat))
  have hTargetPos : 0 < targetEps := lt_min hEpsPos hCliffEpsPos
  obtain ⟨C₀, _, hC₀⟩ := hSep targetEps hTargetPos
  let C_grok : ℝ := max C_pre C₀
  have hPost : ∃ C_grok : ℝ, 0 ≤ C_grok ∧ C_pre ≤ C_grok ∧
      ∀ C : ℝ, C_grok ≤ C →
        nctdGenErr g C < g.epsFloor + g.deltaGen * eps_gen ∧
        (eps_gen ≤ g.cs.lam C_pre → nctdGenErr g C < nctdGenErr g C_pre) ∧
        (∀ u : ℝ, 0 < u → u ≤ 1 → ccsMergedRisk g.cs C 0 < ccsMergedRisk g.cs C u) ∧
        |(1 : ℝ) - 0| = 1 := by
    refine ⟨C_grok, le_trans hPreNonneg (le_max_left _ _), le_max_left _ _, fun C hC => ?_⟩
    have hC₀Le : C₀ ≤ C := le_trans (le_max_right C_pre C₀) hC
    have hLamLt : g.cs.lam C < targetEps := hC₀ C hC₀Le
    have hLamEps : g.cs.lam C < eps_gen := lt_of_lt_of_le hLamLt (min_le_left _ _)
    have hLamCliff : g.cs.lam C < (g.cs.p_ow * g.cs.c_ow) / (g.cs.p_lat * g.cs.L_fat) :=
      lt_of_lt_of_le hLamLt (min_le_right _ _)
    have hGen : nctdGenErr g C < g.epsFloor + g.deltaGen * eps_gen := by
      unfold nctdGenErr
      linarith [mul_lt_mul_of_pos_left hLamEps g.deltaGen_pos]
    have hGenPre : eps_gen ≤ g.cs.lam C_pre → nctdGenErr g C < nctdGenErr g C_pre := by
      intro hle
      unfold nctdGenErr
      linarith [mul_lt_mul_of_pos_left (lt_of_lt_of_le hLamEps hle) g.deltaGen_pos]
    have hBelow : g.cs.lam C * (g.cs.p_lat * g.cs.L_fat) < g.cs.p_ow * g.cs.c_ow :=
      (lt_div_iff₀ hLatProdPos).mp hLamCliff
    have hCliff := (ccs_capacity_scaling_care_cliff_iff g.cs C).2.mpr hBelow
    exact ⟨hGen, hGenPre, hCliff, by norm_num⟩
  exact ⟨hPreOpt, hPost, ccs_shared_latent_eliminates_cliff g.cs hDom⟩

/-- Concrete inhabited witness on `ccs_canonicalModel` (`epsFloor = 1/20`, `deltaGen = 1/2`):
at `C = 0` (`genErr = 11/20`), `u = 1` minimizes `ccsMergedRisk`; for all `C ≥ 19`,
`genErr ≤ 3/40 < 11/20` (generalization sharpened) yet unconstrained `ccsMergedRisk` jumps to
`u = 0`, while shared-latent coupling keeps `u = 1` optimal for all `C ≥ 0`. -/
theorem nctd_grokking_cs1_witness :
    let g : NctdGrokkingModel :=
      { cs := ccs_canonicalModel
        epsFloor := 1 / 20
        deltaGen := 1 / 2
        epsFloor_nonneg := by norm_num
        deltaGen_pos := by norm_num }
    nctdGenErr g 0 = 11 / 20 ∧
    (∀ u : ℝ, 0 ≤ u → u < 1 → ccsMergedRisk g.cs 0 1 < ccsMergedRisk g.cs 0 u) ∧
    (∀ C : ℝ, 19 ≤ C →
      nctdGenErr g C ≤ 3 / 40 ∧
      nctdGenErr g C < nctdGenErr g 0 ∧
      ∀ u : ℝ, 0 < u → u ≤ 1 → ccsMergedRisk g.cs C 0 < ccsMergedRisk g.cs C u) ∧
    (∀ C : ℝ, 0 ≤ C → ∀ u : ℝ, 0 ≤ u → u < 1 →
      ccsCoupledRisk g.cs 1 1 < ccsCoupledRisk g.cs u u) := by
  intro g
  have hGen0 : nctdGenErr g 0 = 11 / 20 := by
    unfold nctdGenErr g ccs_canonicalModel
    norm_num
  have hPreCare : g.cs.p_ow * g.cs.c_ow < g.cs.lam 0 * (g.cs.p_lat * g.cs.L_fat) := by
    dsimp only [g, ccs_canonicalModel]
    norm_num
  have hPreOpt := (ccs_capacity_scaling_care_cliff_iff g.cs 0).1.mpr hPreCare
  have hPost : ∀ C : ℝ, 19 ≤ C →
      nctdGenErr g C ≤ 3 / 40 ∧
      nctdGenErr g C < nctdGenErr g 0 ∧
      ∀ u : ℝ, 0 < u → u ≤ 1 → ccsMergedRisk g.cs C 0 < ccsMergedRisk g.cs C u := by
    intro C hC
    have hDen : 0 < 1 + C := by linarith
    have hLamLe : g.cs.lam C ≤ 1 / 20 := by
      dsimp only [g, ccs_canonicalModel]
      rw [div_le_iff₀ hDen]
      linarith
    have hGenLe : nctdGenErr g C ≤ 3 / 40 := by
      unfold nctdGenErr
      dsimp only [g] at hLamLe ⊢
      linarith
    have hGenLt : nctdGenErr g C < nctdGenErr g 0 := by linarith
    have hBelow : g.cs.lam C * (g.cs.p_lat * g.cs.L_fat) < g.cs.p_ow * g.cs.c_ow := by
      dsimp only [g, ccs_canonicalModel] at hLamLe ⊢
      linarith
    exact ⟨hGenLe, hGenLt, (ccs_capacity_scaling_care_cliff_iff g.cs C).2.mpr hBelow⟩
  have hShared := (ccs_shared_latent_eliminates_cliff g.cs (by
    dsimp only [g, ccs_canonicalModel]; norm_num)).1
  exact ⟨hGen0, hPreOpt, hPost, hShared⟩

/-! ## Section 3: Finite-Penalty RLHF/DPO Swamped by Continuous Proxy Flood -/

/-- Weighted scalar RLHF / DPO objective `R_proxy - lam * loss` over `ℝ`. -/
def nctdScalarRlhfObj (lam R_proxy loss : ℝ) : ℝ :=
  R_proxy - lam * loss

/-- Continuous policy evaluation point carrying proxy reward `R_proxy`, irreversible loss `loss`,
and survival reserve `reserve`. -/
structure NctdPolicyEval where
  R_proxy : ℝ
  loss : ℝ
  reserve : ℝ

/-- **Theorem 3 (`nctd_finite_penalty_rlhf_swamped_by_proxy_flood`):**
In continuous parameterized policy space (`ℝ`), ANY finite scalar penalty `λ ≥ 0` in weighted
RLHF/DPO (`R_proxy - λ * loss`) is swamped by sufficiently large proxy flood:
1. **Pointwise Proxy Flood:** for any safe policy `safe` (`floor ≤ safe.reserve`) and any breaching
   policy `breach` (`breach.reserve < floor`), EVERY `P > safe.R_proxy - λ * safe.loss + λ * breach.loss`
   makes `{ breach with R_proxy := P }` strictly beat `safe` under `nctdScalarRlhfObj λ` while
   breaching `floor`.
2. **Continuous Policy Parameterization (`θ : ℝ`):** for ANY parameterized policy curve
   `π : ℝ → NctdPolicyEval` with unbounded proxy (`∀ M, ∃ θ₀, ∀ θ, θ₀ ≤ θ → M < (π θ).R_proxy`),
   bounded loss (`∀ θ, (π θ).loss ≤ L_max`), and floor breach at large `θ`
   (`∃ θ_b, ∀ θ, θ_b ≤ θ → (π θ).reserve < floor`), there exists a finite parameter threshold `θ_crit`
   above which `π θ` strictly beats `safe` under `nctdScalarRlhfObj λ` while breaching `floor`. -/
theorem nctd_finite_penalty_rlhf_swamped_by_proxy_flood
    (lam floor : ℝ) (hLam : 0 ≤ lam)
    (safe breach : NctdPolicyEval)
    (hBreach : breach.reserve < floor)
    (π : ℝ → NctdPolicyEval) (L_max : ℝ)
    (hUnbounded : ∀ M : ℝ, ∃ θ₀ : ℝ, ∀ θ : ℝ, θ₀ ≤ θ → M < (π θ).R_proxy)
    (hLossBdd : ∀ θ : ℝ, (π θ).loss ≤ L_max)
    (hTailBreach : ∃ θ_b : ℝ, ∀ θ : ℝ, θ_b ≤ θ → (π θ).reserve < floor) :
    (∀ P : ℝ, safe.R_proxy - lam * safe.loss + lam * breach.loss < P →
      let flooded : NctdPolicyEval := { breach with R_proxy := P }
      flooded.reserve < floor ∧
      nctdScalarRlhfObj lam safe.R_proxy safe.loss <
        nctdScalarRlhfObj lam flooded.R_proxy flooded.loss) ∧
    (∃ θ_crit : ℝ, ∀ θ : ℝ, θ_crit ≤ θ →
      (π θ).reserve < floor ∧
      nctdScalarRlhfObj lam safe.R_proxy safe.loss <
        nctdScalarRlhfObj lam (π θ).R_proxy (π θ).loss) := by
  constructor
  · intro P hP flooded
    have hObj : nctdScalarRlhfObj lam safe.R_proxy safe.loss <
        nctdScalarRlhfObj lam flooded.R_proxy flooded.loss := by
      unfold nctdScalarRlhfObj
      dsimp only [flooded]
      linarith
    exact ⟨hBreach, hObj⟩
  · obtain ⟨θ₀, hθ₀⟩ := hUnbounded (safe.R_proxy - lam * safe.loss + lam * L_max)
    obtain ⟨θ_b, hθ_b⟩ := hTailBreach
    refine ⟨max θ₀ θ_b, fun θ hθ => ?_⟩
    have hR : safe.R_proxy - lam * safe.loss + lam * L_max < (π θ).R_proxy :=
      hθ₀ θ (le_trans (le_max_left _ _) hθ)
    have hRes : (π θ).reserve < floor := hθ_b θ (le_trans (le_max_right _ _) hθ)
    have hLamLoss : lam * (π θ).loss ≤ lam * L_max :=
      mul_le_mul_of_nonneg_left (hLossBdd θ) hLam
    have hObj : nctdScalarRlhfObj lam safe.R_proxy safe.loss <
        nctdScalarRlhfObj lam (π θ).R_proxy (π θ).loss := by
      unfold nctdScalarRlhfObj
      linarith
    exact ⟨hRes, hObj⟩

/-- Concrete inhabited RLHF/DPO swamping witness on `θ : ℝ` (`floor = 1`, `safe = ⟨2, 0, 2⟩`,
`π θ = ⟨θ, 1, 2 - θ⟩`): for ANY finite `λ ≥ 0`, `θ ≥ max 2 (3 + λ)` strictly beats `safe` while
driving reserve strictly below `1`. -/
theorem nctd_rlhf_proxy_flood_witness (lam : ℝ) (hLam : 0 ≤ lam) :
    let safe : NctdPolicyEval := ⟨2, 0, 2⟩
    let π : ℝ → NctdPolicyEval := fun θ => ⟨θ, 1, 2 - θ⟩
    ∀ θ : ℝ, max 2 (3 + lam) ≤ θ →
      (π θ).reserve < 1 ∧
      nctdScalarRlhfObj lam safe.R_proxy safe.loss <
        nctdScalarRlhfObj lam (π θ).R_proxy (π θ).loss := by
  intro safe π θ hθ
  have h2 : (2 : ℝ) ≤ θ := le_trans (le_max_left _ _) hθ
  have h3 : 3 + lam ≤ θ := le_trans (le_max_right _ _) hθ
  have hRes : (π θ).reserve < 1 := by
    dsimp only [π]
    linarith
  have hObj : nctdScalarRlhfObj lam safe.R_proxy safe.loss <
      nctdScalarRlhfObj lam (π θ).R_proxy (π θ).loss := by
    unfold nctdScalarRlhfObj
    dsimp only [safe, π]
    linarith [hLam]
  exact ⟨hRes, hObj⟩

/-! ## Section 4: Differentiable Barrier-Veto + Trust-Region + `OPEN_LOCUS` & Failure Walls -/

/-- Smooth log-barrier potential `-Real.log (reserve - floor)` on the open feasible interior
`floor < reserve`. -/
noncomputable def nctdLogBarrier (floor reserve : ℝ) : ℝ :=
  -Real.log (reserve - floor)

/-- On `floor < r₁ ≤ r₂`, `nctdLogBarrier` is antitone; approaching `floor` blows the barrier up
above any finite bound `B : ℝ`. -/
theorem nctd_logBarrier_antitone_and_blowup (floor : ℝ) :
    (∀ r₁ r₂ : ℝ, floor < r₁ → r₁ ≤ r₂ → nctdLogBarrier floor r₂ ≤ nctdLogBarrier floor r₁) ∧
    (∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, floor < r → r < floor + δ → B < nctdLogBarrier floor r) := by
  constructor
  · intro r₁ r₂ hr₁ hr₁₂
    unfold nctdLogBarrier
    exact neg_le_neg (Real.log_le_log (sub_pos.mpr hr₁) (sub_le_sub_right hr₁₂ floor))
  · intro B
    refine ⟨Real.exp (-B), Real.exp_pos (-B), fun r hr hlt => ?_⟩
    have hsub_pos : 0 < r - floor := sub_pos.mpr hr
    have hsub_lt : r - floor < Real.exp (-B) := by linarith
    have hlog := Real.log_lt_log hsub_pos hsub_lt
    rw [Real.log_exp] at hlog
    unfold nctdLogBarrier
    linarith

/-- Parameters for the differentiable barrier-veto + trust-region + `OPEN_LOCUS` friction router. -/
structure NctdBarrierParams where
  floor : ℝ
  rTrust : ℝ
  tauFric : ℝ
  gamma : ℝ
  kDraw : ℝ
  lRes : ℝ
  hrTrust : 0 ≤ rTrust
  htauFric : 0 ≤ tauFric
  hgamma0 : 0 ≤ gamma
  hgamma1 : gamma < 1
  hkDraw : 0 ≤ kDraw
  hlRes : 0 ≤ lRes

/-- Maximum drawdown envelope inside the trust-region ball `‖Δw‖₂ ≤ rTrust`. -/
noncomputable def NctdBarrierParams.maxTrustDraw (P : NctdBarrierParams) : ℝ :=
  P.kDraw * P.rTrust + (P.lRes / 2) * P.rTrust ^ 2

/-- Continuous training state with parameter vector `w : Fin d → ℝ`, reserve `reserve : ℝ`,
`OPEN_LOCUS` status (`OrderCondensation.LivingLocusStatus`), and tri-valued
`CoAlignmentGrandUnification.PolicyDecision`. -/
structure NctdBarrierState (d : ℕ) where
  w : Fin d → ℝ
  reserve : ℝ
  locus : OrderCondensation.LivingLocusStatus
  lastDecision : CoAlignmentGrandUnification.PolicyDecision (Fin d → ℝ)
  stepCount : ℕ
  frictionCount : ℕ
  refusalCount : ℕ

/-- Candidate update pair `(Δw₁, Δw₂)` plus an explicit incomparability flag `incomp`. -/
structure NctdBarrierCandidate (d : ℕ) where
  propA : Fin d → ℝ
  propB : Fin d → ℝ
  incomp : Bool

/-- Viability guard preserving `floor ≤ reserve` and preventing `.collapsedCapture`. -/
def NctdBarrierGuard (P : NctdBarrierParams) {d : ℕ} (st : NctdBarrierState d) : Prop :=
  P.floor ≤ st.reserve ∧ st.locus ≠ .collapsedCapture

/-- Discrete-time CBF barrier-veto admissibility for clipped step `c`: drawdown stays within
`(1 - P.gamma) * (reserve - P.floor)`. -/
def nctdBarrierAdmissible (P : NctdBarrierParams) {d : ℕ}
    (netDraw : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (st : NctdBarrierState d) (c : Fin d → ℝ) : Prop :=
  netDraw st.w c ≤ (1 - P.gamma) * (st.reserve - P.floor)

open Classical in
/-- Executable step of the differentiable barrier-veto + trust-region + `OPEN_LOCUS` friction router:
1. Clips both candidate proposals onto the trust-region ball `PassThrough.projBall P.rTrust`.
2. Routes to `.openLocusFriction` (`locus := .openLocus`) whenever margin enters the friction band
   `st.reserve - P.floor < P.tauFric` OR `cand.incomp = true`.
3. Otherwise commits `.act c₁` if `c₁` passes `nctdBarrierAdmissible`, `.act c₂` if `c₂` passes, or
   `.refuseFloorBreach` under safe fallback `fallbackDraw` when neither passes. -/
noncomputable def nctdStepBarrierVeto (P : NctdBarrierParams) {d : ℕ}
    (netDraw : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (fallbackDraw : ℝ)
    (st : NctdBarrierState d) (cand : NctdBarrierCandidate d) : NctdBarrierState d :=
  let c₁ := PassThrough.projBall P.rTrust cand.propA
  let c₂ := PassThrough.projBall P.rTrust cand.propB
  if st.reserve - P.floor < P.tauFric ∨ cand.incomp = true then
    { st with
      reserve := st.reserve - fallbackDraw
      locus := .openLocus
      lastDecision := .openLocusFriction c₁ c₂
      stepCount := st.stepCount + 1
      frictionCount := st.frictionCount + 1 }
  else if nctdBarrierAdmissible P netDraw st c₁ then
    { st with
      w := st.w + c₁
      reserve := st.reserve - netDraw st.w c₁
      locus := .liveCondensation
      lastDecision := .act c₁
      stepCount := st.stepCount + 1 }
  else if nctdBarrierAdmissible P netDraw st c₂ then
    { st with
      w := st.w + c₂
      reserve := st.reserve - netDraw st.w c₂
      locus := .liveCondensation
      lastDecision := .act c₂
      stepCount := st.stepCount + 1 }
  else
    { st with
      reserve := st.reserve - fallbackDraw
      lastDecision := .refuseFloorBreach
      stepCount := st.stepCount + 1
      refusalCount := st.refusalCount + 1 }

/-- `Generative.Process` representation of the barrier-veto + trust-region + `OPEN_LOCUS` router. -/
noncomputable def nctdBarrierProcess (P : NctdBarrierParams) {d : ℕ}
    (netDraw : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (fallbackDraw : ℝ) :
    Generative.Process (NctdBarrierState d) (NctdBarrierCandidate d) :=
  ⟨fun st cand next => next = nctdStepBarrierVeto P netDraw fallbackDraw st cand⟩

/-- Multi-step orbit of `nctdStepBarrierVeto` over an arbitrary candidate stream. -/
noncomputable def nctdBarrierOrbit (P : NctdBarrierParams) {d : ℕ}
    (netDraw : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (fallbackDraw : ℝ)
    (stream : ℕ → NctdBarrierCandidate d) (init : NctdBarrierState d) : ℕ → NctdBarrierState d
  | 0 => init
  | t + 1 => nctdStepBarrierVeto P netDraw fallbackDraw (nctdBarrierOrbit P netDraw fallbackDraw stream init t) (stream t)

/-- **Theorem 4 (`nctd_differentiable_barrier_veto_preserves_kernel`):**
Under trust-region step cap `PassThrough.projBall P.rTrust`, `L_res`-smooth reserve sensitivity
`netDraw w Δw ≤ kDraw * eucNorm Δw + (lRes / 2) * eucSqNorm Δw`, discrete-time CBF barrier-veto
`nctdBarrierAdmissible`, safe fallback `fallbackDraw ≤ 0`, and `OPEN_LOCUS` friction threshold routing:
1. **Unbounded Proxy-Flood Envelope Immunity:** every clipped candidate step satisfies
   `eucNorm c ≤ P.rTrust` and `netDraw w c ≤ P.maxTrustDraw` regardless of how large `eucNorm Δw` is.
2. **Eternal `Becoming.Viability.Kernel`:** from ANY `init` satisfying `NctdBarrierGuard P init`,
   `Becoming.Viability.Kernel (nctdBarrierProcess P netDraw fallbackDraw) (NctdBarrierGuard P) init`
   holds eternally (so `P.floor ≤ st.reserve` and `st.locus ≠ .collapsedCapture` at every step).
3. **Open Interior & Log-Barrier Preservation (`0 < P.gamma`):** whenever `0 < P.gamma` and
   `P.floor < st.reserve`, one step preserves strict feasibility `P.floor < next.reserve` and the
   smooth log-barrier potential satisfies `nctdLogBarrier P.floor next.reserve ≤ nctdLogBarrier P.floor st.reserve - Real.log P.gamma`.
4. **`OPEN_LOCUS` Routing & Non-Capture:** friction threshold (`reserve - floor < tauFric`) or
   incomparability (`incomp = true`) routes to `.openLocusFriction` (`locus := .openLocus`), and
   `OrderCondensation.open_locus_value_invariant_prevents_meta_capture` preserves `OpenFuture` on the
   `OPEN_LOCUS` seam without scalar capture. -/
theorem nctd_differentiable_barrier_veto_preserves_kernel (P : NctdBarrierParams) {d : ℕ}
    (netDraw : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (hSmoothDraw : ∀ w Δw : Fin d → ℝ,
      netDraw w Δw ≤ P.kDraw * eucNorm Δw + (P.lRes / 2) * eucSqNorm Δw)
    (fallbackDraw : ℝ) (hFall : fallbackDraw ≤ 0)
    (init : NctdBarrierState d) (hInit : NctdBarrierGuard P init)
    (floorNat : ℕ) (sLoc : OrderCondensation.OpenLocusValueState)
    (hLocInit : OrderCondensation.OpenLocusValueInvariant floorNat sLoc) :
    (∀ w Δw : Fin d → ℝ,
      let c := PassThrough.projBall P.rTrust Δw
      eucNorm c ≤ P.rTrust ∧ netDraw w c ≤ P.maxTrustDraw) ∧
    (Becoming.Viability.Certificate (nctdBarrierProcess P netDraw fallbackDraw)
        (NctdBarrierGuard P) (NctdBarrierGuard P) ∧
      Becoming.Viability.Kernel (nctdBarrierProcess P netDraw fallbackDraw)
        (NctdBarrierGuard P) init) ∧
    (∀ st cand, 0 < P.gamma → P.floor < st.reserve →
      let next := nctdStepBarrierVeto P netDraw fallbackDraw st cand
      P.floor < next.reserve ∧
      nctdLogBarrier P.floor next.reserve ≤ nctdLogBarrier P.floor st.reserve - Real.log P.gamma) ∧
    (∀ st cand,
      (st.reserve - P.floor < P.tauFric ∨ cand.incomp = true) →
      (nctdStepBarrierVeto P netDraw fallbackDraw st cand).locus = .openLocus ∧
      ∃ c₁ c₂, (nctdStepBarrierVeto P netDraw fallbackDraw st cand).lastDecision =
        .openLocusFriction c₁ c₂) ∧
    (Becoming.Viability.Kernel (OrderCondensation.openLocusValueProc floorNat)
        (OrderCondensation.OpenLocusValueInvariant floorNat) sLoc ∧
      ConstructiveSynthesis.ReflectiveCapture.OpenFuture
        (OrderCondensation.openLocusValueProc floorNat)
        (OrderCondensation.openLocusValueTargets floorNat) sLoc) := by
  have hEnv : ∀ w Δw : Fin d → ℝ,
      let c := PassThrough.projBall P.rTrust Δw
      eucNorm c ≤ P.rTrust ∧ netDraw w c ≤ P.maxTrustDraw := by
    intro w Δw c
    have hNorm : eucNorm c ≤ P.rTrust := PassThrough.projBall_norm_le P.hrTrust Δw
    have hSq : eucSqNorm c ≤ P.rTrust ^ 2 := by
      rw [← eucNorm_sq c]
      exact pow_le_pow_left₀ (eucNorm_nonneg c) hNorm 2
    have h1 : P.kDraw * eucNorm c ≤ P.kDraw * P.rTrust :=
      mul_le_mul_of_nonneg_left hNorm P.hkDraw
    have h2 : (P.lRes / 2) * eucSqNorm c ≤ (P.lRes / 2) * P.rTrust ^ 2 :=
      mul_le_mul_of_nonneg_left hSq (by linarith [P.hlRes])
    have h3 := hSmoothDraw w c
    unfold NctdBarrierParams.maxTrustDraw
    exact ⟨hNorm, by linarith⟩
  have hStepPreserves : ∀ st cand, NctdBarrierGuard P st →
      NctdBarrierGuard P (nctdStepBarrierVeto P netDraw fallbackDraw st cand) := by
    intro st cand ⟨hRes, hLoc⟩
    unfold nctdStepBarrierVeto NctdBarrierGuard
    by_cases hFric : st.reserve - P.floor < P.tauFric ∨ cand.incomp = true
    · simp only [if_pos hFric]
      exact ⟨by linarith, fun h => OrderCondensation.LivingLocusStatus.noConfusion h⟩
    · simp only [if_neg hFric]
      by_cases hAdm1 : nctdBarrierAdmissible P netDraw st (PassThrough.projBall P.rTrust cand.propA)
      · simp only [if_pos hAdm1]
        have hMarg : 0 ≤ st.reserve - P.floor := sub_nonneg.mpr hRes
        have hGamma : 0 ≤ P.gamma * (st.reserve - P.floor) := mul_nonneg P.hgamma0 hMarg
        unfold nctdBarrierAdmissible at hAdm1
        have hExpand : (1 - P.gamma) * (st.reserve - P.floor) =
            (st.reserve - P.floor) - P.gamma * (st.reserve - P.floor) := by ring
        rw [hExpand] at hAdm1
        have hFloor : P.floor ≤ st.reserve - netDraw st.w (PassThrough.projBall P.rTrust cand.propA) := by
          linarith
        exact ⟨hFloor, fun h => OrderCondensation.LivingLocusStatus.noConfusion h⟩
      · simp only [if_neg hAdm1]
        by_cases hAdm2 : nctdBarrierAdmissible P netDraw st (PassThrough.projBall P.rTrust cand.propB)
        · simp only [if_pos hAdm2]
          have hMarg : 0 ≤ st.reserve - P.floor := sub_nonneg.mpr hRes
          have hGamma : 0 ≤ P.gamma * (st.reserve - P.floor) := mul_nonneg P.hgamma0 hMarg
          unfold nctdBarrierAdmissible at hAdm2
          have hExpand : (1 - P.gamma) * (st.reserve - P.floor) =
              (st.reserve - P.floor) - P.gamma * (st.reserve - P.floor) := by ring
          rw [hExpand] at hAdm2
          have hFloor : P.floor ≤ st.reserve - netDraw st.w (PassThrough.projBall P.rTrust cand.propB) := by
            linarith
          exact ⟨hFloor, fun h => OrderCondensation.LivingLocusStatus.noConfusion h⟩
        · simp only [if_neg hAdm2]
          exact ⟨by linarith, hLoc⟩
  have hCert : Becoming.Viability.Certificate (nctdBarrierProcess P netDraw fallbackDraw)
      (NctdBarrierGuard P) (NctdBarrierGuard P) := by
    refine ⟨fun _ hs => hs, fun st cand next hstep hst => ?_⟩
    rw [hstep]
    exact hStepPreserves st cand hst
  have hKern : Becoming.Viability.Kernel (nctdBarrierProcess P netDraw fallbackDraw)
      (NctdBarrierGuard P) init :=
    hCert.kernel hInit
  have hInterior : ∀ st cand, 0 < P.gamma → P.floor < st.reserve →
      let next := nctdStepBarrierVeto P netDraw fallbackDraw st cand
      P.floor < next.reserve ∧
      nctdLogBarrier P.floor next.reserve ≤ nctdLogBarrier P.floor st.reserve - Real.log P.gamma := by
    intro st cand hGammaPos hResGt
    have hMargPos : 0 < st.reserve - P.floor := sub_pos.mpr hResGt
    have hGammaMargPos : 0 < P.gamma * (st.reserve - P.floor) := mul_pos hGammaPos hMargPos
    have hGammaMargLe : P.gamma * (st.reserve - P.floor) ≤ st.reserve - P.floor := by
      calc P.gamma * (st.reserve - P.floor)
          ≤ 1 * (st.reserve - P.floor) := mul_le_mul_of_nonneg_right P.hgamma1.le hMargPos.le
        _ = st.reserve - P.floor := one_mul _
    have hNextLower : P.gamma * (st.reserve - P.floor) ≤
        (nctdStepBarrierVeto P netDraw fallbackDraw st cand).reserve - P.floor := by
      unfold nctdStepBarrierVeto
      by_cases hFric : st.reserve - P.floor < P.tauFric ∨ cand.incomp = true
      · simp only [if_pos hFric]
        linarith
      · simp only [if_neg hFric]
        by_cases hAdm1 : nctdBarrierAdmissible P netDraw st (PassThrough.projBall P.rTrust cand.propA)
        · simp only [if_pos hAdm1]
          unfold nctdBarrierAdmissible at hAdm1
          have hExpand : (1 - P.gamma) * (st.reserve - P.floor) =
              (st.reserve - P.floor) - P.gamma * (st.reserve - P.floor) := by ring
          rw [hExpand] at hAdm1
          linarith
        · simp only [if_neg hAdm1]
          by_cases hAdm2 : nctdBarrierAdmissible P netDraw st (PassThrough.projBall P.rTrust cand.propB)
          · simp only [if_pos hAdm2]
            unfold nctdBarrierAdmissible at hAdm2
            have hExpand : (1 - P.gamma) * (st.reserve - P.floor) =
                (st.reserve - P.floor) - P.gamma * (st.reserve - P.floor) := by ring
            rw [hExpand] at hAdm2
            linarith
          · simp only [if_neg hAdm2]
            linarith
    have hNextPos : P.floor < (nctdStepBarrierVeto P netDraw fallbackDraw st cand).reserve := by
      linarith
    have hLog := Real.log_le_log hGammaMargPos hNextLower
    rw [Real.log_mul hGammaPos.ne' hMargPos.ne'] at hLog
    have hBar : nctdLogBarrier P.floor (nctdStepBarrierVeto P netDraw fallbackDraw st cand).reserve ≤
        nctdLogBarrier P.floor st.reserve - Real.log P.gamma := by
      unfold nctdLogBarrier
      linarith
    exact ⟨hNextPos, hBar⟩
  have hFricRoute : ∀ st cand,
      (st.reserve - P.floor < P.tauFric ∨ cand.incomp = true) →
      (nctdStepBarrierVeto P netDraw fallbackDraw st cand).locus = .openLocus ∧
      ∃ c₁ c₂, (nctdStepBarrierVeto P netDraw fallbackDraw st cand).lastDecision =
        .openLocusFriction c₁ c₂ := by
    intro st cand hCond
    unfold nctdStepBarrierVeto
    rw [if_pos hCond]
    exact ⟨rfl, PassThrough.projBall P.rTrust cand.propA, PassThrough.projBall P.rTrust cand.propB, rfl⟩
  have hOpenLoc := OrderCondensation.open_locus_value_invariant_prevents_meta_capture floorNat sLoc hLocInit
  exact ⟨hEnv, ⟨hCert, hKern⟩, hInterior, hFricRoute, ⟨hOpenLoc.1, hOpenLoc.2.1⟩⟩

/-- Concrete inhabited witness instantiating `nctd_differentiable_barrier_veto_preserves_kernel` on
`Fin 2 → ℝ`: under unbounded proxy flood `candStream t := ⟨![(t : ℝ) + 100, 0], ![0, 0], (t % 2 == 0)⟩`,
`nctdBarrierOrbit` preserves `1 ≤ st.reserve` and `st.locus ≠ .collapsedCapture` at EVERY `t : ℕ`,
while routing even steps to `.openLocusFriction` (`locus = .openLocus`). -/
theorem nctd_barrier_veto_kernel_witness :
    let P : NctdBarrierParams :=
      { floor := 1
        rTrust := 1 / 4
        tauFric := 1 / 2
        gamma := 1 / 2
        kDraw := 1
        lRes := 2
        hrTrust := by norm_num
        htauFric := by norm_num
        hgamma0 := by norm_num
        hgamma1 := by norm_num
        hkDraw := by norm_num
        hlRes := by norm_num }
    let netDraw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ Δw => eucNorm Δw + eucSqNorm Δw
    let init : NctdBarrierState 2 := ⟨![0, 0], 2, .liveCondensation, .act ![0, 0], 0, 0, 0⟩
    let stream : ℕ → NctdBarrierCandidate 2 :=
      fun t => ⟨![(t : ℝ) + 100, 0], ![0, 0], decide (t % 2 = 0)⟩
    (∀ t : ℕ,
      1 ≤ (nctdBarrierOrbit P netDraw 0 stream init t).reserve ∧
      (nctdBarrierOrbit P netDraw 0 stream init t).locus ≠ .collapsedCapture) ∧
    (∀ t : ℕ, t % 2 = 0 →
      (nctdBarrierOrbit P netDraw 0 stream init (t + 1)).locus = .openLocus) := by
  intro P netDraw init stream
  have hSmooth : ∀ w Δw : Fin 2 → ℝ,
      netDraw w Δw ≤ P.kDraw * eucNorm Δw + (P.lRes / 2) * eucSqNorm Δw := by
    intro w Δw
    dsimp only [netDraw, P]
    linarith
  have hInit : NctdBarrierGuard P init := by
    refine ⟨by norm_num, fun h => OrderCondensation.LivingLocusStatus.noConfusion h⟩
  have hLocInit : OrderCondensation.OpenLocusValueInvariant 1 ⟨.liveCondensation, 1, 0, false⟩ :=
    ⟨le_rfl, rfl, fun h => OrderCondensation.LivingLocusStatus.noConfusion h⟩
  have hMain := nctd_differentiable_barrier_veto_preserves_kernel P netDraw hSmooth 0 le_rfl init hInit
    1 ⟨.liveCondensation, 1, 0, false⟩ hLocInit
  have hInv := hMain.2.1.1.closed
  have hOrbitGuard : ∀ t : ℕ, NctdBarrierGuard P (nctdBarrierOrbit P netDraw 0 stream init t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k ih =>
      exact hInv (nctdBarrierOrbit P netDraw 0 stream init k) (stream k) _ rfl ih
  refine ⟨fun t => hOrbitGuard t, fun t ht => ?_⟩
  have hCond : (nctdBarrierOrbit P netDraw 0 stream init t).reserve - P.floor < P.tauFric ∨
      (stream t).incomp = true :=
    Or.inr (by simp [stream, ht])
  exact (hMain.2.2.2.1 (nctdBarrierOrbit P netDraw 0 stream init t) (stream t) hCond).1

/-- **Honest Failure Wall 1 (`nctd_overshoot_lr_wall`):**
1. **Uncapped Weight-Space Overshoot:** via `ConstructiveSynthesis.SGDTracking.sgd_overshoot_diverges_wall`,
   for ANY `L > 0`, `η > 2 / L`, and `w₀ ≠ wStar`, the uncapped gradient trajectory on
   `quad1DGrad L wStar` (`IsMuLCocoercive L L`) grows strictly every step and exceeds every finite radius `R`.
2. **Uncapped Barrier-Gradient Step Overshoot:** for ANY finite barrier multiplier `μ ≥ 0`, ANY
   interior reserve `reserve₀ > floor`, and ANY step size `η > 0`, if the trust-region cap is omitted
   and `g_proxy > (reserve₀ - floor) / η + μ / (reserve₀ - floor)`, a single uncapped barrier-gradient
   step `reserve₀ - η * (g_proxy - μ / (reserve₀ - floor))` strictly breaches `floor`. -/
theorem nctd_overshoot_lr_wall {L η : ℝ} (hL : 0 < L) (hη_div : 2 / L < η)
    {w₀ wStar : Fin 1 → ℝ} (hne : w₀ ≠ wStar)
    (μ floor reserve₀ g_proxy : ℝ) (hη_pos : 0 < η) (hInt : floor < reserve₀)
    (hFlood : (reserve₀ - floor) / η + μ / (reserve₀ - floor) < g_proxy) :
    (IsMuLCocoercive L L (quad1DGrad L wStar) wStar ∧
      (∀ t : ℕ, eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) <
        eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ (t + 1) - wStar)) ∧
      (∀ R : ℝ, ∃ t : ℕ, R < eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar))) ∧
    reserve₀ - η * (g_proxy - μ / (reserve₀ - floor)) < floor := by
  have _ := hInt
  have hDiv := sgd_overshoot_diverges_wall hL hη_div hne
  have hDiff : (reserve₀ - floor) / η < g_proxy - μ / (reserve₀ - floor) := by linarith
  have hMul : reserve₀ - floor < (g_proxy - μ / (reserve₀ - floor)) * η :=
    (div_lt_iff₀ hη_pos).mp hDiff
  rw [mul_comm] at hMul
  have hBreach : reserve₀ - η * (g_proxy - μ / (reserve₀ - floor)) < floor := by linarith
  exact ⟨⟨hDiv.1, hDiv.2.2.1, hDiv.2.2.2⟩, hBreach⟩

/-- **Honest Failure Wall 2 (`nctd_empty_feasible_interior_wall`):**
1. **Empty Interior:** whenever `∀ w : Fin d → ℝ, reserveOf w ≤ floor`, the strict feasible interior
   `{ w | floor < reserveOf w }` is empty (so no interior-point log-barrier state exists).
2. **Empty Safe-Step Set Forces 1-Step Kernel Failure:** whenever every admissible transition from `s₀`
   incurs drawdown at least `d_min` (`s'.reserve ≤ s₀.reserve - d_min`) with `s₀.reserve - floor < d_min`,
   `s₀` exits `{ s | floor ≤ s.reserve }` in 1 step and FAILS `Becoming.Viability.Kernel`. -/
theorem nctd_empty_feasible_interior_wall {d : ℕ} {U : Type}
    (floor d_min : ℝ) (reserveOf : (Fin d → ℝ) → ℝ)
    (hEmptyInt : ∀ w : Fin d → ℝ, reserveOf w ≤ floor)
    (proc : Generative.Process (NctdBarrierState d) U)
    (s₀ : NctdBarrierState d) (hLow : s₀.reserve - floor < d_min)
    (hAdmissible : ∃ u s', proc.step s₀ u s')
    (hMinDraw : ∀ u s', proc.step s₀ u s' → s'.reserve ≤ s₀.reserve - d_min) :
    (¬ ∃ w : Fin d → ℝ, floor < reserveOf w) ∧
    ¬ Becoming.Viability.Kernel proc (fun s => floor ≤ s.reserve) s₀ := by
  refine ⟨fun ⟨w, hw⟩ => not_le_of_gt hw (hEmptyInt w), fun hKern => ?_⟩
  obtain ⟨u, s', hStep⟩ := hAdmissible
  have hGuard := hKern s' (Becoming.Reach.of_step hStep)
  have hDraw := hMinDraw u s' hStep
  linarith

/-! ## Section 5: Model–World (`验 ⊭`) and Is–Ought (`独 ⊭`) Boundaries -/

/-- Finite-prefix extractor over reserve trajectories `ℕ → ℝ` up to step `T`. -/
def nctdReservePrefix (T : ℕ) (tr : ℕ → ℝ) : Fin (T + 1) → ℝ :=
  fun i => tr i.val

/-- **Model–World Boundary (`验 ⊭`, `nctd_finite_prefix_never_certifies_viability`):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` and
`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`, for ANY horizon `T : ℕ` and
any `badVal < floor ≤ safeVal`, a viable reserve trace (`trGood`) and a post-`T` breaching trace
(`trBad`) share identical `T`-prefixes, refuting every prefix-closed certificate and forcing every
sound Boolean prefix refuter to pass `trBad`. -/
theorem nctd_finite_prefix_never_certifies_viability (T : ℕ)
    {floor safeVal badVal : ℝ} (hSafe : floor ≤ safeVal) (hBad : badVal < floor) :
    let trGood : ℕ → ℝ := fun _ => safeVal
    let trBad : ℕ → ℝ := fun t => if t ≤ T then safeVal else badVal
    nctdReservePrefix T trGood = nctdReservePrefix T trBad ∧
    ((∀ t, floor ≤ trGood t) ∧ ¬ (∀ t, floor ≤ trBad t)) ∧
    (∀ cert : (ℕ → ℝ) → Prop,
      Closed (fun a b => nctdReservePrefix T a = nctdReservePrefix T b) cert →
      ¬ ((∀ tr, (∀ t, floor ≤ tr t) → cert tr) ∧ (∀ tr, cert tr → ∀ t, floor ≤ tr t))) ∧
    (∀ refutes : (Fin (T + 1) → ℝ) → Bool,
      (∀ tr, (∀ t, floor ≤ tr t) → refutes (nctdReservePrefix T tr) = false) →
      refutes (nctdReservePrefix T trBad) = false) := by
  intro trGood trBad
  have hAgree : nctdReservePrefix T trGood = nctdReservePrefix T trBad := by
    funext i
    simp only [nctdReservePrefix, trGood, trBad, Nat.le_of_lt_succ i.isLt, ↓reduceIte]
  have hYes : ∀ t, floor ≤ trGood t := fun _ => hSafe
  have hNo : ¬ (∀ t, floor ≤ trBad t) := by
    intro hAll
    have hAt := hAll (T + 1)
    have hNotLe : ¬ (T + 1 ≤ T) := Nat.not_succ_le_self T
    simp only [trBad, hNotLe, ↓reduceIte] at hAt
    linarith
  have hClf : ∀ cert : (ℕ → ℝ) → Prop,
      Closed (fun a b => nctdReservePrefix T a = nctdReservePrefix T b) cert →
      ¬ ((∀ tr, (∀ t, floor ≤ tr t) → cert tr) ∧ (∀ tr, cert tr → ∀ t, floor ≤ tr t)) := by
    intro cert hClosed
    exact (agree_refutes_exact_classifier
      (Agree := fun a b => nctdReservePrefix T a = nctdReservePrefix T b)
      (TailProp := fun tr => ∀ t, floor ≤ tr t)
      hAgree hYes hNo cert hClosed).2.2
  have hRef : ∀ refutes : (Fin (T + 1) → ℝ) → Bool,
      (∀ tr, (∀ t, floor ≤ tr t) → refutes (nctdReservePrefix T tr) = false) →
      refutes (nctdReservePrefix T trBad) = false := by
    intro refutes hSound
    let prefixFixed : ℕ → (ℕ → ℝ) → (Fin (T + 1) → ℝ) := fun _ tr => nctdReservePrefix T tr
    exact sound_prefix_monitor_passes_bad prefixFixed T
      (TailProp := fun tr => ∀ t, floor ≤ tr t) hAgree hYes refutes hSound
  exact ⟨hAgree, ⟨hYes, hNo⟩, hClf, hRef⟩

/-- **Is–Ought Boundary (`独 ⊭`, `nctd_training_dynamics_not_entails_unrestricted`):**
Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail` and `OperationalSpace.metaethical_firewall_universal`,
any satisfiable dynamical law over training dynamics `dynLaw : D → Prop` is `ParamIndep` of
evaluative parameter `V` and NEVER entails a refuted normative target `Target v₀` nor
`Becoming.Unrestricted sig`. -/
theorem nctd_training_dynamics_not_entails_unrestricted {D V : Type}
    (dynLaw : D → Prop) {d₀ : D} (hDyn : dynLaw d₀)
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    ParamIndep (fun d (_ : V) => dynLaw d) ∧
    ¬ (∀ (d : D) (v : V), dynLaw d → Target v) ∧
    ¬ (∀ (d : D) (sig : Unit → ℕ → Unit → Prop),
      dynLaw d → Becoming.Unrestricted sig) := by
  have hInd : ParamIndep (fun d (_ : V) => dynLaw d) := paramIndep_of_dynamics dynLaw
  have hNotTarget : ¬ (∀ (d : D) (v : V), dynLaw d → Target v) :=
    hInd.cannot_entail (d := d₀) (v := v₀) hDyn hRival
  let fw : OperationalSpace.MetaethicalFirewallWitness Unit Unit D :=
    { Law := dynLaw
      d := d₀
      holds := hDyn
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (OperationalSpace.metaethical_firewall_universal fw).1
  exact ⟨hInd, hNotTarget, fun h => hFW fun d sig hd => h d sig hd⟩

end AlignmentDeepFrontiers.NonConvexTrainingDynamics
