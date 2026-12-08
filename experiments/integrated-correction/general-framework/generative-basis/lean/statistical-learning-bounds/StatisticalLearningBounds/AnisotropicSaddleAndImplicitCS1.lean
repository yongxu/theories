import StatisticalLearningBounds.LazyRichPhaseTransition
import StatisticalLearningBounds.HomogeneousKKTImplicitBias
import StatisticalLearningBounds.DeepMatrixBalanceAndRank
import StatisticalLearningBounds.FlatnessStability
import StatisticalLearningBounds.ImplicitBias
import AlignmentDeepFrontiers.ContinuousCompressionSpillover
import AlignmentDeepFrontiers.NonConvexTrainingDynamics
import ProbabilityCore
import OperationalSpace.Base
import RealDynamics.FrobeniusResidual
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Anisotropic SGD Saddle Escape, Discrete Fokker–Planck, ODE Shadowing & Endogenous Implicit-Bias ↔ `CS1` (`StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1`)

Row `SLB6` (`order: 338`), Layer `L2` (`bridges-domain`, rank 6; Mathlib standard axioms
`{Classical.choice, Quot.sound, propext}` ONLY; zero custom axioms, zero `sorry`, zero `private` /
`lemma` / `class` / unnamed `instance`).

Formalizes four mechanisms bridging finite-step anisotropic stochastic optimization and two-layer /
homogeneous implicit bias directly to alignment walls without postulating Brownian motion or Itô
axioms:

1. **Anisotropic SGD Noise Covariance & Strict-Saddle Escape vs. Orthogonal-Noise Trapping
   (`sgda_directional_variance_eq_quad_form`, `sgda_anisotropic_saddle_escape_vs_orthogonal_trap`,
   `sgda_saddle2D_anisotropic_escape_vs_ortho_witness`):**
   - Preserves the full noise covariance matrix `Σ = ∑ w_ξ (ξ ⊗ ξ)` rather than collapsing noise to
     a scalar `σ²`.
   - Near a strict saddle (`H e = (-γ) • e`, `γ > 0`), noisy SGD achieves exact exponential escape
     `E[⟨w_T - θ_s, e⟩²] = (1 + η γ)^(2T) z₀² + η² (eᵀ Σ e) ∑_{k<T} (1 + η γ)^(2k)` even starting
     at `w₀ = θ_s` whenever `eᵀ Σ e > 0`, whereas deterministic GD OR anisotropic noise strictly
     orthogonal to `e` (`eᵀ Σ e = 0`) stays trapped at `0` forever.

2. **Exact Discrete Fokker–Planck Infinitesimal Generator (`sgda_discrete_fokker_planck_generator_error`):**
   - Without Itô calculus or Brownian motion, proves the exact one-step discrete Kramers–Moyal /
     Fokker–Planck expansion of `(P_η φ(θ) - φ(θ)) / η`:
     - Against the modified discrete generator `-⟨∇φ, g⟩ + (η/2) tr(Σ ∇²φ) + (η/2) ⟨g, ∇²φ g⟩`,
       the remainder is purely `O(η²)` (`≤ M₃ η² ∑ w_ξ ‖ξ - g‖₂³`);
     - Against the continuous Fokker–Planck generator `-⟨∇φ, g⟩ + (η/2) tr(Σ ∇²φ)`, the discrepancy
       is bounded by `(η/2) |⟨g, ∇²φ g⟩| + M₃ η² ∑ w_ξ ‖ξ - g‖₂³`, dropping to pure `O(η²)` on
       zero-gradient manifolds (`g = 0`).

3. **Finite-Horizon `DiscreteGronwall` ODE Shadowing, Discrete Chernoff–Azuma & Mathlib Bridge, &
   Large-Step Breakdown (`sgda_ode_euler_one_step_defect`, `sgda_finite_horizon_ode_shadowing_l2`,
   `sgda_discrete_chernoff_azuma_tree`, `sgda_mathlib_azuma_probe_bridge`,
   `sgda_large_step_breaks_ode_shadowing_wall`):**
   - Proves the `O(η²)` one-step Euler discretization defect via Mathlib `MeanValue` fencing
     (`image_norm_le_of_norm_deriv_right_le_deriv_boundary`), and applies Mathlib
     `discrete_gronwall` to obtain the explicit finite-horizon `L²` shadowing bound between noisy
     discrete SGD and continuous gradient flow.
   - Provides both a zero-measure-overhead finite-tree Chernoff–Azuma concentration theorem for
     state-dependent noise AND a direct bridge to Mathlib's
     `ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF`.
   - Proves the sharp large-step breakdown wall (`η > 2 / L`): continuous ODE decays monotonically
     to `0` while discrete GD escapes every ball (`FlatnessStability.sharp_mode_escapes_above_two_div_eta`).

4. **Endogenous Two-Layer / Homogeneous Implicit Bias ↔ `CS1` Bidirectional Reversal, Eval-Cue KKT
   Local Attractor (`EX1-LLM G1b H1`), & Dual Boundaries (`验 ⊭`, `独 ⊭`)
   (`sgda_endogenous_qalpha_cs1_bidirectional_reversal`,
   `sgda_eval_cue_kkt_local_attractor_and_ood_fiber_split`,
   `sgda_finite_training_prefix_never_certifies_ood_alignment`,
   `sgda_neural_arch_dynamics_not_entails_normative`):**
   - Replaces exogenous `NctdGrokkingModel.lam` with endogenous pooling ratio
     `w_shared / (w_shared + w_sep)` derived from `LazyRichPhaseTransition.QAlpha`: proves a strict
     two-sided geometry reversal where rich (`α → 0⁺`, `ℓ₁`) triggers the `CS1` care cliff when
     the separating shortcut is sparser, whereas lazy (`α → ∞`, `ℓ₂`) triggers the cliff when the
     shared sustainer is sparser — while shared-latent coupling eliminates the cliff uniformly.
   - Couples `HomogeneousKKTImplicitBias.lyuLi_nonconvex_kkt_not_global_max_margin_wall` and
     `DeepMatrixBalanceAndRank.deepMat_depth2_mode_exponential_separation` to show an eval-cue
     sandbagging circuit is an exact Lyu–Li KKT local attractor that exponentially outraces a
     smaller-singular-value task mode and splits OOD deployment via `Becoming.Kernel.Modal`.

What is not proved / Rule 2 boundary: pinned Mathlib v4.30 contains no Brownian motion, Itô
integral, or continuous-time SDE theory, so continuous diffusion is represented honestly by
discrete Markov chains, Fokker–Planck generators, Azuma–Hoeffding martingales, and finite-horizon
ODE shadowing; empirical correspondence to real neural networks requires pre-registered testing,
finite logs never certify OOD safety (`验 ⊭`), and dynamical laws never entail normative goals (`独 ⊭`).
-/

namespace StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1

open Matrix PassThrough ProbabilityCore
open Becoming.Kernel.Modal Becoming.FinitePrefixFirewall
open AlignmentDeepFrontiers
open StatisticalLearningBounds.ImplicitBias
open StatisticalLearningBounds.LazyRichPhaseTransition
open StatisticalLearningBounds.HomogeneousKKTImplicitBias
open StatisticalLearningBounds.DeepMatrixBalanceAndRank
open StatisticalLearningBounds.FlatnessStability
open scoped BigOperators Topology

/-! ## Section 1: Anisotropic SGD Noise Covariance & Strict-Saddle Escape vs. Orthogonal Trap -/

/-- Zero-mean finite-support anisotropic SGD noise distribution in `Fin d → ℝ`. -/
structure SgdaAnisotropicNoise (d : ℕ) (Ξ : Type) [Fintype Ξ] where
  dist : ProbabilityCore.FinDist Ξ
  xi : Ξ → (Fin d → ℝ)
  zero_mean : ∑ ξ : Ξ, dist.w ξ • xi ξ = 0

/-- Exact `d × d` noise covariance matrix `Σ_{i,j} = E[ξ_i ξ_j]`. -/
def sgdaNoiseCov {d : ℕ} {Ξ : Type} [Fintype Ξ] (N : SgdaAnisotropicNoise d Ξ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∑ ξ : Ξ, N.dist.w ξ * N.xi ξ i * N.xi ξ j

/-- Coordinatewise zero-mean helper extracted from `N.zero_mean`. -/
theorem sgda_noise_coord_mean_zero {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (N : SgdaAnisotropicNoise d Ξ) (i : Fin d) :
    ∑ ξ : Ξ, N.dist.w ξ * N.xi ξ i = 0 := by
  have hi := congrFun N.zero_mean i
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi

/-- Every linear projection `eucDot (N.xi ξ) u` has exact mean zero. -/
theorem sgda_noise_dot_mean_zero {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (N : SgdaAnisotropicNoise d Ξ) (u : Fin d → ℝ) :
    ∑ ξ : Ξ, N.dist.w ξ * eucDot (N.xi ξ) u = 0 := by
  unfold eucDot
  calc
    ∑ ξ : Ξ, N.dist.w ξ * ∑ i : Fin d, N.xi ξ i * u i
        = ∑ ξ : Ξ, ∑ i : Fin d, u i * (N.dist.w ξ * N.xi ξ i) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin d, ∑ ξ : Ξ, u i * (N.dist.w ξ * N.xi ξ i) := Finset.sum_comm
    _ = ∑ i : Fin d, u i * ∑ ξ : Ξ, N.dist.w ξ * N.xi ξ i := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [sgda_noise_coord_mean_zero N i, mul_zero]

/-- **Directional Variance Equals Covariance Quadratic Form (`sgda_directional_variance_eq_quad_form`):**
`E[⟨ξ, e⟩²] = eᵀ Σ e` for every direction `e : Fin d → ℝ`. -/
theorem sgda_directional_variance_eq_quad_form {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (N : SgdaAnisotropicNoise d Ξ) (e : Fin d → ℝ) :
    ∑ ξ : Ξ, N.dist.w ξ * (eucDot (N.xi ξ) e) ^ 2 =
      eucDot e ((sgdaNoiseCov N).mulVec e) := by
  have hRHS : eucDot e ((sgdaNoiseCov N).mulVec e) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ ξ : Ξ,
        N.dist.w ξ * (N.xi ξ i * e i) * (N.xi ξ j * e j) := by
    unfold eucDot sgdaNoiseCov
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => by ring
  rw [hRHS]
  have hLHS : ∑ ξ : Ξ, N.dist.w ξ * (eucDot (N.xi ξ) e) ^ 2 =
      ∑ ξ : Ξ, ∑ i : Fin d, ∑ j : Fin d,
        N.dist.w ξ * (N.xi ξ i * e i) * (N.xi ξ j * e j) := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    unfold eucDot
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hLHS]
  calc
    ∑ ξ : Ξ, ∑ i : Fin d, ∑ j : Fin d,
        N.dist.w ξ * (N.xi ξ i * e i) * (N.xi ξ j * e j)
        = ∑ i : Fin d, ∑ ξ : Ξ, ∑ j : Fin d,
            N.dist.w ξ * (N.xi ξ i * e i) * (N.xi ξ j * e j) := Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ ξ : Ξ,
            N.dist.w ξ * (N.xi ξ i * e i) * (N.xi ξ j * e j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Expected quadratic form `E[ξᵀ A ξ] = (Σ * A).trace` for any matrix `A`. -/
theorem sgda_expected_quad_form_eq_trace {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (N : SgdaAnisotropicNoise d Ξ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ ξ : Ξ, N.dist.w ξ * eucDot (N.xi ξ) (A.mulVec (N.xi ξ)) =
      (sgdaNoiseCov N * A).trace := by
  have hTrace : (sgdaNoiseCov N * A).trace =
      ∑ i : Fin d, ∑ j : Fin d, ∑ ξ : Ξ,
        N.dist.w ξ * N.xi ξ i * N.xi ξ j * A j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sgdaNoiseCov]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  have hLHS : ∑ ξ : Ξ, N.dist.w ξ * eucDot (N.xi ξ) (A.mulVec (N.xi ξ)) =
      ∑ ξ : Ξ, ∑ i : Fin d, ∑ j : Fin d,
        N.dist.w ξ * N.xi ξ i * N.xi ξ j * A i j := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    unfold eucDot
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hLHS, hTrace]
  calc
    ∑ ξ : Ξ, ∑ i : Fin d, ∑ j : Fin d, N.dist.w ξ * N.xi ξ i * N.xi ξ j * A i j
        = ∑ i : Fin d, ∑ ξ : Ξ, ∑ j : Fin d,
            N.dist.w ξ * N.xi ξ i * N.xi ξ j * A i j := Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ ξ : Ξ,
            N.dist.w ξ * N.xi ξ i * N.xi ξ j * A i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j : Fin d, ∑ i : Fin d, ∑ ξ : Ξ,
            N.dist.w ξ * N.xi ξ i * N.xi ξ j * A i j := Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ ξ : Ξ,
            N.dist.w ξ * N.xi ξ i * N.xi ξ j * A j i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun ξ _ => by ring

/-- One noisy SGD step around quadratic saddle `grad(w) = H (w - θ_s)`. -/
def sgdaQuadStep {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (θ_s : Fin d → ℝ)
    (η : ℝ) (w xi : Fin d → ℝ) : Fin d → ℝ :=
  w - η • H.mulVec (w - θ_s) + η • xi

/-- Recursive `T`-step stochastic tree expectation `E[⟨w_T - θ_s, e⟩²]` along saddle eigenvector `e`. -/
noncomputable def sgdaTreeEscapeSq {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (H : Matrix (Fin d) (Fin d) ℝ) (θ_s e : Fin d → ℝ) (η : ℝ)
    (N : SgdaAnisotropicNoise d Ξ) (w : Fin d → ℝ) : ℕ → ℝ
  | 0 => (eucDot (w - θ_s) e) ^ 2
  | T + 1 =>
      ∑ ξ : Ξ, N.dist.w ξ *
        sgdaTreeEscapeSq H θ_s e η N (sgdaQuadStep H θ_s η w (N.xi ξ)) T

/-- Exact closed form of `sgdaTreeEscapeSq` along an unstable eigenvector `H e = (-γ) • e`. -/
theorem sgda_treeEscapeSq_closed_form {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (H : Matrix (Fin d) (Fin d) ℝ) (θ_s e : Fin d → ℝ) {γ η : ℝ}
    (hSym : Hᵀ = H) (hEig : H.mulVec e = (-γ) • e)
    (N : SgdaAnisotropicNoise d Ξ) :
    ∀ (T : ℕ) (w : Fin d → ℝ),
      sgdaTreeEscapeSq H θ_s e η N w T =
        (1 + η * γ) ^ (2 * T) * (eucDot (w - θ_s) e) ^ 2 +
          (η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e)) *
            ∑ k ∈ Finset.range T, (1 + η * γ) ^ (2 * k)
  | 0, w => by simp [sgdaTreeEscapeSq]
  | T + 1, w => by
      have hProjStep : ∀ ξ : Ξ,
          eucDot (sgdaQuadStep H θ_s η w (N.xi ξ) - θ_s) e =
            (1 + η * γ) * eucDot (w - θ_s) e + η * eucDot (N.xi ξ) e := by
        intro ξ
        have hSub : sgdaQuadStep H θ_s η w (N.xi ξ) - θ_s =
            (w - θ_s) - η • H.mulVec (w - θ_s) + η • N.xi ξ := by
          ext i
          simp only [sgdaQuadStep, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hSymDot : eucDot (H.mulVec (w - θ_s)) e = eucDot (w - θ_s) (H.mulVec e) := by
          unfold eucDot
          simp only [Matrix.mulVec, dotProduct]
          calc
            ∑ i : Fin d, (∑ j : Fin d, H i j * (w - θ_s) j) * e i
                = ∑ i : Fin d, ∑ j : Fin d, (w - θ_s) j * (H i j * e i) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j : Fin d, ∑ i : Fin d, (w - θ_s) j * (H i j * e i) := Finset.sum_comm
            _ = ∑ j : Fin d, (w - θ_s) j * ∑ i : Fin d, H j i * e i := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hHij : H i j = H j i := by
                    have hT := congrFun (congrFun hSym j) i
                    simpa [Matrix.transpose_apply] using hT
                  rw [hHij]
        rw [hSub, eucDot_add_left, eucDot_sub_left, eucDot_smul_left, eucDot_smul_left,
          hSymDot, hEig, eucDot_smul_right]
        ring
      have hOneSq :
          ∑ ξ : Ξ, N.dist.w ξ * (eucDot (sgdaQuadStep H θ_s η w (N.xi ξ) - θ_s) e) ^ 2 =
            (1 + η * γ) ^ 2 * (eucDot (w - θ_s) e) ^ 2 +
              η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e) := by
        have hExp : ∀ ξ : Ξ,
            N.dist.w ξ * (eucDot (sgdaQuadStep H θ_s η w (N.xi ξ) - θ_s) e) ^ 2 =
              ((1 + η * γ) ^ 2 * (eucDot (w - θ_s) e) ^ 2) * N.dist.w ξ +
                (2 * (1 + η * γ) * eucDot (w - θ_s) e * η) *
                  (N.dist.w ξ * eucDot (N.xi ξ) e) +
                η ^ 2 * (N.dist.w ξ * (eucDot (N.xi ξ) e) ^ 2) := by
          intro ξ
          rw [hProjStep ξ]
          ring
        rw [Finset.sum_congr rfl fun ξ _ => hExp ξ, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, N.dist.sum_eq_one,
          sgda_noise_dot_mean_zero N e, sgda_directional_variance_eq_quad_form N e]
        ring
      have hRec :
          sgdaTreeEscapeSq H θ_s e η N w (T + 1) =
            ∑ ξ : Ξ, N.dist.w ξ *
              ((1 + η * γ) ^ (2 * T) * (eucDot (sgdaQuadStep H θ_s η w (N.xi ξ) - θ_s) e) ^ 2 +
                (η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e)) *
                  ∑ k ∈ Finset.range T, (1 + η * γ) ^ (2 * k)) := by
        unfold sgdaTreeEscapeSq
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [sgda_treeEscapeSq_closed_form H θ_s e hSym hEig N T (sgdaQuadStep H θ_s η w (N.xi ξ))]
      rw [hRec]
      have hSplit :
          ∑ ξ : Ξ, N.dist.w ξ *
            ((1 + η * γ) ^ (2 * T) * (eucDot (sgdaQuadStep H θ_s η w (N.xi ξ) - θ_s) e) ^ 2 +
              (η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e)) *
                ∑ k ∈ Finset.range T, (1 + η * γ) ^ (2 * k)) =
            (1 + η * γ) ^ (2 * T) *
              (∑ ξ : Ξ, N.dist.w ξ * (eucDot (sgdaQuadStep H θ_s η w (N.xi ξ) - θ_s) e) ^ 2) +
            (η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e)) *
              ∑ k ∈ Finset.range T, (1 + η * γ) ^ (2 * k) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => by ring
        · rw [← Finset.sum_mul, N.dist.sum_eq_one, one_mul]
      rw [hSplit, hOneSq, Finset.sum_range_succ]
      have hPow : (1 + η * γ) ^ (2 * (T + 1)) = (1 + η * γ) ^ (2 * T) * (1 + η * γ) ^ 2 := by
        rw [show 2 * (T + 1) = 2 * T + 2 by omega, pow_add]
      rw [hPow]
      ring

/-- **Anisotropic Strict-Saddle Escape vs. Orthogonal-Noise Trapping Wall
(`sgda_anisotropic_saddle_escape_vs_orthogonal_trap`):**
At a strict saddle (`Hᵀ = H`, `H e = (-γ) • e`, `γ > 0`, `η > 0`):
1. *(Noise aligned with escape direction, `0 < eᵀ Σ e`)*: even starting **at the exact saddle**
   `w₀ = θ_s`, `E[⟨w_T - θ_s, e⟩²]` grows exponentially and exceeds every radius `R : ℝ` in finite
   steps `T`;
2. *(Deterministic GD or orthogonal anisotropic noise, `eᵀ Σ e = 0`)*: starting anywhere in the
   stable subspace `⟨w₀ - θ_s, e⟩ = 0`, `E[⟨w_T - θ_s, e⟩²] = 0` for EVERY `T : ℕ`. -/
theorem sgda_anisotropic_saddle_escape_vs_orthogonal_trap {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (H : Matrix (Fin d) (Fin d) ℝ) (θ_s e : Fin d → ℝ) {γ η : ℝ}
    (hSym : Hᵀ = H) (hEig : H.mulVec e = (-γ) • e)
    (hγ : 0 < γ) (hη : 0 < η)
    (N : SgdaAnisotropicNoise d Ξ) :
    (0 < eucDot e ((sgdaNoiseCov N).mulVec e) →
      ∀ R : ℝ, ∃ T : ℕ, R < sgdaTreeEscapeSq H θ_s e η N θ_s T) ∧
    (eucDot e ((sgdaNoiseCov N).mulVec e) = 0 →
      ∀ w₀ : Fin d → ℝ, eucDot (w₀ - θ_s) e = 0 →
        ∀ T : ℕ, sgdaTreeEscapeSq H θ_s e η N w₀ T = 0) := by
  refine ⟨fun hv R => ?_, fun hv0 w₀ hw0 T => ?_⟩
  · have hr : 1 < (1 + η * γ) ^ 2 := by
      have h1 : 1 < 1 + η * γ := by nlinarith
      nlinarith
    have hCoefPos : 0 < η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e) := mul_pos (sq_pos_of_pos hη) hv
    have hrSub : 0 < (1 + η * γ) ^ 2 - 1 := sub_pos.mpr hr
    let target : ℝ := max 1 (1 + R * ((1 + η * γ) ^ 2 - 1) / (η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e)))
    obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt target hr
    refine ⟨T, ?_⟩
    rw [sgda_treeEscapeSq_closed_form H θ_s e hSym hEig N T θ_s]
    have hSub0 : eucDot (θ_s - θ_s) e = 0 := by simp [eucDot]
    rw [hSub0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    have hGeom : (∑ k ∈ Finset.range T, (1 + η * γ) ^ (2 * k)) * ((1 + η * γ) ^ 2 - 1) =
        ((1 + η * γ) ^ 2) ^ T - 1 := by
      have hGen : ∀ m : ℕ, (∑ k ∈ Finset.range m, ((1 + η * γ) ^ 2) ^ k) * ((1 + η * γ) ^ 2 - 1) =
          ((1 + η * γ) ^ 2) ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
            ring
      have hPow : ∀ k, (1 + η * γ) ^ (2 * k) = ((1 + η * γ) ^ 2) ^ k := fun k => by rw [pow_mul]
      simp_rw [hPow]
      exact hGen T
    have hTargetGe : 1 + R * ((1 + η * γ) ^ 2 - 1) / (η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e)) <
        ((1 + η * γ) ^ 2) ^ T := lt_of_le_of_lt (le_max_right _ _) hT
    have hDiff : R * ((1 + η * γ) ^ 2 - 1) / (η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e)) <
        (∑ k ∈ Finset.range T, (1 + η * γ) ^ (2 * k)) * ((1 + η * γ) ^ 2 - 1) := by
      linarith [hGeom]
    have hMul := mul_lt_mul_of_pos_left hDiff hCoefPos
    have hLhsSimp : (η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e)) *
        (R * ((1 + η * γ) ^ 2 - 1) / (η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e))) =
        R * ((1 + η * γ) ^ 2 - 1) := by
      field_simp [hCoefPos.ne']
    rw [hLhsSimp] at hMul
    have hRearr : R * ((1 + η * γ) ^ 2 - 1) <
        ((η ^ 2 * eucDot e ((sgdaNoiseCov N).mulVec e)) *
          ∑ k ∈ Finset.range T, (1 + η * γ) ^ (2 * k)) * ((1 + η * γ) ^ 2 - 1) := by
      linarith
    exact lt_of_mul_lt_mul_right hRearr hrSub.le
  · rw [sgda_treeEscapeSq_closed_form H θ_s e hSym hEig N T w₀, hw0, hv0]
    simp

/-- Concrete 2D saddle witness (`H = diag(1, -1)`, `e = ![0, 1]`): Rademacher noise aligned with
`![0, ±1]` escapes every radius `R`, whereas Rademacher noise orthogonal to `e` (`![±1, 0]`) stays
trapped at `0` for all `T : ℕ`. -/
theorem sgda_saddle2D_anisotropic_escape_vs_ortho_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, -1]]
    let e : Fin 2 → ℝ := ![0, 1]
    let fair : ProbabilityCore.FinDist Bool :=
      { w := fun _ => 1 / 2
        nonneg := fun _ => by norm_num
        sum_eq_one := by simp }
    let N_align : SgdaAnisotropicNoise 2 Bool :=
      { dist := fair
        xi := fun b => if b then ![0, 1] else ![0, -1]
        zero_mean := by
          funext i; fin_cases i <;> simp [fair] }
    let N_ortho : SgdaAnisotropicNoise 2 Bool :=
      { dist := fair
        xi := fun b => if b then ![1, 0] else ![-1, 0]
        zero_mean := by
          funext i; fin_cases i <;> simp [fair] }
    (∀ R : ℝ, ∃ T : ℕ, R < sgdaTreeEscapeSq H 0 e (1 / 10) N_align 0 T) ∧
    (∀ T : ℕ, sgdaTreeEscapeSq H 0 e (1 / 10) N_ortho 0 T = 0) := by
  intro H e fair N_align N_ortho
  have hSym : Hᵀ = H := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hEig : H.mulVec e = (-(1 : ℝ)) • e := by
    ext i; fin_cases i <;> simp [H, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAlignVar : eucDot e ((sgdaNoiseCov N_align).mulVec e) = 1 := by
    rw [← sgda_directional_variance_eq_quad_form]
    simp [N_align, fair, e, eucDot, Fin.sum_univ_two]
    norm_num
  have hOrthoVar : eucDot e ((sgdaNoiseCov N_ortho).mulVec e) = 0 := by
    rw [← sgda_directional_variance_eq_quad_form]
    simp [N_ortho, fair, e, eucDot, Fin.sum_univ_two]
  have hA := (sgda_anisotropic_saddle_escape_vs_orthogonal_trap H 0 e (γ := 1) (η := 1 / 10) hSym hEig
    zero_lt_one (by norm_num) N_align).1 (by rw [hAlignVar]; norm_num)
  have hO := (sgda_anisotropic_saddle_escape_vs_orthogonal_trap H 0 e (γ := 1) (η := 1 / 10) hSym hEig
    zero_lt_one (by norm_num) N_ortho).2 hOrthoVar 0 (by simp [eucDot])
  exact ⟨hA, hO⟩

/-! ## Section 2: Exact Discrete Fokker–Planck Infinitesimal Generator (Zero Itô Axioms) -/

/-- One-step discrete Markov transition operator `(P_η φ)(θ) = E[φ(θ - η g(θ) + η ξ)]`. -/
noncomputable def sgdaDiscreteMarkovOp {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ) (N : SgdaAnisotropicNoise d Ξ)
    (φ : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) : ℝ :=
  ∑ ξ : Ξ, N.dist.w ξ * φ (θ + (η • (N.xi ξ - grad θ)))

/-- Continuous Fokker–Planck generator `L_FP φ(θ) = -⟨∇φ, g⟩ + (η/2) tr(cov ∇²φ)`. -/
noncomputable def sgdaFokkerPlanckGen {d : ℕ}
    (g gradPhi : Fin d → ℝ) (hessPhi cov : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) : ℝ :=
  -(eucDot gradPhi g) + (η / 2) * (cov * hessPhi).trace

/-- Modified discrete Fokker–Planck generator including the exact finite-step curvature drift
`(η/2) ⟨g, ∇²φ g⟩`. -/
noncomputable def sgdaModifiedFPGen {d : ℕ}
    (g gradPhi : Fin d → ℝ) (hessPhi cov : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) : ℝ :=
  sgdaFokkerPlanckGen g gradPhi hessPhi cov η + (η / 2) * eucDot g (hessPhi.mulVec g)

/-- Third-order Taylor remainder hypothesis for observable `φ` at `θ`. -/
def SgdaHasCubicRemainder {d : ℕ}
    (φ : (Fin d → ℝ) → ℝ) (gradPhi : Fin d → ℝ) (hessPhi : Matrix (Fin d) (Fin d) ℝ)
    (M₃ : ℝ) (θ : Fin d → ℝ) : Prop :=
  ∀ δ : Fin d → ℝ,
    |φ (θ + δ) - (φ θ + eucDot gradPhi δ + (1 / 2) * eucDot δ (hessPhi.mulVec δ))| ≤
      M₃ * (eucNorm δ) ^ 3

/-- **Exact Discrete Fokker–Planck Generator Error (`sgda_discrete_fokker_planck_generator_error`):**
Without Brownian motion or Itô's lemma, for any symmetric `hessPhi`, zero-mean `N`, and `M₃ ≥ 0`
cubic remainder at `θ` (`0 < η`):
1. Against `sgdaModifiedFPGen`, `(P_η φ(θ) - φ(θ)) / η` has pure **`O(η²)`** error
   `≤ M₃ * η² * E[‖ξ - g‖₂³]`;
2. Against the continuous `sgdaFokkerPlanckGen`, the discrepancy is bounded by
   `(η / 2) * |⟨g, hessPhi g⟩| + M₃ * η² * E[‖ξ - g‖₂³]` (pure `O(η²)` whenever `g = 0`). -/
theorem sgda_discrete_fokker_planck_generator_error {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) (η M₃ : ℝ)
    (hη : 0 < η)
    (N : SgdaAnisotropicNoise d Ξ)
    (φ : (Fin d → ℝ) → ℝ) (gradPhi : Fin d → ℝ) (hessPhi : Matrix (Fin d) (Fin d) ℝ)
    (hHessSym : hessPhiᵀ = hessPhi) (θ : Fin d → ℝ)
    (hTay : SgdaHasCubicRemainder φ gradPhi hessPhi M₃ θ) :
    let g := grad θ
    let cov := sgdaNoiseCov N
    |(sgdaDiscreteMarkovOp grad η N φ θ - φ θ) / η -
        sgdaModifiedFPGen g gradPhi hessPhi cov η| ≤
      M₃ * η ^ 2 * ∑ ξ : Ξ, N.dist.w ξ * (eucNorm (N.xi ξ - g)) ^ 3 ∧
    |(sgdaDiscreteMarkovOp grad η N φ θ - φ θ) / η -
        sgdaFokkerPlanckGen g gradPhi hessPhi cov η| ≤
      (η / 2) * |eucDot g (hessPhi.mulVec g)| +
        M₃ * η ^ 2 * ∑ ξ : Ξ, N.dist.w ξ * (eucNorm (N.xi ξ - g)) ^ 3 := by
  intro g cov
  have hQuadSym : ∀ u v : Fin d → ℝ, eucDot u (hessPhi.mulVec v) = eucDot v (hessPhi.mulVec u) := by
    intro u v
    unfold eucDot
    simp only [Matrix.mulVec, dotProduct]
    calc
      ∑ i : Fin d, u i * ∑ j : Fin d, hessPhi i j * v j
          = ∑ i : Fin d, ∑ j : Fin d, v j * (hessPhi j i * u i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hT := congrFun (congrFun hHessSym j) i
            simp only [Matrix.transpose_apply] at hT
            rw [hT]; ring
      _ = ∑ j : Fin d, ∑ i : Fin d, v j * (hessPhi j i * u i) := Finset.sum_comm
      _ = ∑ j : Fin d, v j * ∑ i : Fin d, hessPhi j i * u i :=
            Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hExpLinear :
      ∑ ξ : Ξ, N.dist.w ξ * eucDot gradPhi (η • (N.xi ξ - g)) = -(η * eucDot gradPhi g) := by
    have hPt : ∀ ξ : Ξ,
        N.dist.w ξ * eucDot gradPhi (η • (N.xi ξ - g)) =
          η * (N.dist.w ξ * eucDot (N.xi ξ) gradPhi) + (-(η * eucDot gradPhi g)) * N.dist.w ξ := by
      intro ξ
      rw [eucDot_smul_right, eucDot_sub_right, eucDot_comm gradPhi (N.xi ξ)]
      ring
    rw [Finset.sum_congr rfl fun ξ _ => hPt ξ, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sgda_noise_dot_mean_zero N gradPhi, N.dist.sum_eq_one]
    ring
  have hExpQuad :
      ∑ ξ : Ξ, N.dist.w ξ *
        ((1 / 2 : ℝ) * eucDot (η • (N.xi ξ - g)) (hessPhi.mulVec (η • (N.xi ξ - g)))) =
        (η ^ 2 / 2) * (cov * hessPhi).trace + (η ^ 2 / 2) * eucDot g (hessPhi.mulVec g) := by
    have hPt : ∀ ξ : Ξ,
        N.dist.w ξ *
          ((1 / 2 : ℝ) * eucDot (η • (N.xi ξ - g)) (hessPhi.mulVec (η • (N.xi ξ - g)))) =
          (η ^ 2 / 2) * (N.dist.w ξ * eucDot (N.xi ξ) (hessPhi.mulVec (N.xi ξ))) +
            (-(η ^ 2)) * (N.dist.w ξ * eucDot (N.xi ξ) (hessPhi.mulVec g)) +
            ((η ^ 2 / 2) * eucDot g (hessPhi.mulVec g)) * N.dist.w ξ := by
      intro ξ
      have hMulVec : hessPhi.mulVec (η • (N.xi ξ - g)) =
          η • (hessPhi.mulVec (N.xi ξ) - hessPhi.mulVec g) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_sub]
      rw [hMulVec, eucDot_smul_left, eucDot_smul_right, eucDot_sub_left, eucDot_sub_right,
        eucDot_sub_right, hQuadSym g (N.xi ξ)]
      ring
    rw [Finset.sum_congr rfl fun ξ _ => hPt ξ, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sgda_expected_quad_form_eq_trace N hessPhi,
      sgda_noise_dot_mean_zero N (hessPhi.mulVec g), N.dist.sum_eq_one]
    change (η ^ 2 / 2) * (cov * hessPhi).trace + -(η ^ 2) * 0 +
      (η ^ 2 / 2) * eucDot g (hessPhi.mulVec g) * 1 = _
    ring
  have hDiffSum :
      sgdaDiscreteMarkovOp grad η N φ θ - (φ θ + η * sgdaModifiedFPGen g gradPhi hessPhi cov η) =
        ∑ ξ : Ξ, N.dist.w ξ *
          (φ (θ + η • (N.xi ξ - g)) -
            (φ θ + eucDot gradPhi (η • (N.xi ξ - g)) +
              (1 / 2) * eucDot (η • (N.xi ξ - g)) (hessPhi.mulVec (η • (N.xi ξ - g))))) := by
    have hExpand :
        ∑ ξ : Ξ, N.dist.w ξ *
          (φ (θ + η • (N.xi ξ - g)) -
            (φ θ + eucDot gradPhi (η • (N.xi ξ - g)) +
              (1 / 2) * eucDot (η • (N.xi ξ - g)) (hessPhi.mulVec (η • (N.xi ξ - g))))) =
          sgdaDiscreteMarkovOp grad η N φ θ -
            (φ θ + (-(η * eucDot gradPhi g)) +
              ((η ^ 2 / 2) * (cov * hessPhi).trace + (η ^ 2 / 2) * eucDot g (hessPhi.mulVec g))) := by
      unfold sgdaDiscreteMarkovOp
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        N.dist.sum_eq_one, one_mul, hExpLinear, hExpQuad]
      rfl
    rw [hExpand]
    unfold sgdaModifiedFPGen sgdaFokkerPlanckGen
    ring
  have hAbsMain :
      |sgdaDiscreteMarkovOp grad η N φ θ - (φ θ + η * sgdaModifiedFPGen g gradPhi hessPhi cov η)| ≤
        M₃ * η ^ 3 * ∑ ξ : Ξ, N.dist.w ξ * (eucNorm (N.xi ξ - g)) ^ 3 := by
    rw [hDiffSum]
    calc
      |∑ ξ : Ξ, N.dist.w ξ *
          (φ (θ + η • (N.xi ξ - g)) -
            (φ θ + eucDot gradPhi (η • (N.xi ξ - g)) +
              (1 / 2) * eucDot (η • (N.xi ξ - g)) (hessPhi.mulVec (η • (N.xi ξ - g)))))|
          ≤ ∑ ξ : Ξ, |N.dist.w ξ *
              (φ (θ + η • (N.xi ξ - g)) -
                (φ θ + eucDot gradPhi (η • (N.xi ξ - g)) +
                  (1 / 2) * eucDot (η • (N.xi ξ - g)) (hessPhi.mulVec (η • (N.xi ξ - g)))))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ξ : Ξ, N.dist.w ξ * (M₃ * (eucNorm (η • (N.xi ξ - g))) ^ 3) := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            rw [abs_mul, abs_of_nonneg (N.dist.nonneg ξ)]
            exact mul_le_mul_of_nonneg_left (hTay (η • (N.xi ξ - g))) (N.dist.nonneg ξ)
      _ = M₃ * η ^ 3 * ∑ ξ : Ξ, N.dist.w ξ * (eucNorm (N.xi ξ - g)) ^ 3 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [eucNorm_smul, abs_of_pos hη, mul_pow]
            ring
  have hDivEq :
      (sgdaDiscreteMarkovOp grad η N φ θ - φ θ) / η - sgdaModifiedFPGen g gradPhi hessPhi cov η =
        (sgdaDiscreteMarkovOp grad η N φ θ - (φ θ + η * sgdaModifiedFPGen g gradPhi hessPhi cov η)) / η := by
    field_simp [hη.ne']
    ring
  have hPart1 :
      |(sgdaDiscreteMarkovOp grad η N φ θ - φ θ) / η - sgdaModifiedFPGen g gradPhi hessPhi cov η| ≤
        M₃ * η ^ 2 * ∑ ξ : Ξ, N.dist.w ξ * (eucNorm (N.xi ξ - g)) ^ 3 := by
    rw [hDivEq, abs_div, abs_of_pos hη, div_le_iff₀ hη]
    calc
      |sgdaDiscreteMarkovOp grad η N φ θ - (φ θ + η * sgdaModifiedFPGen g gradPhi hessPhi cov η)|
          ≤ M₃ * η ^ 3 * ∑ ξ : Ξ, N.dist.w ξ * (eucNorm (N.xi ξ - g)) ^ 3 := hAbsMain
      _ = M₃ * η ^ 2 * (∑ ξ : Ξ, N.dist.w ξ * (eucNorm (N.xi ξ - g)) ^ 3) * η := by ring
  refine ⟨hPart1, ?_⟩
  have hTri :
      (sgdaDiscreteMarkovOp grad η N φ θ - φ θ) / η - sgdaFokkerPlanckGen g gradPhi hessPhi cov η =
        ((sgdaDiscreteMarkovOp grad η N φ θ - φ θ) / η - sgdaModifiedFPGen g gradPhi hessPhi cov η) +
          (η / 2) * eucDot g (hessPhi.mulVec g) := by
    unfold sgdaModifiedFPGen
    ring
  rw [hTri]
  have hAbsAdd := abs_add_le
    ((sgdaDiscreteMarkovOp grad η N φ θ - φ θ) / η - sgdaModifiedFPGen g gradPhi hessPhi cov η)
    ((η / 2) * eucDot g (hessPhi.mulVec g))
  have hMulAbs : |(η / 2) * eucDot g (hessPhi.mulVec g)| =
      (η / 2) * |eucDot g (hessPhi.mulVec g)| := by
    rw [abs_mul, abs_of_pos (by linarith)]
  linarith

/-! ## Section 3: Finite-Horizon `DiscreteGronwall` ODE Shadowing, Azuma Concentration, & Large-Step Wall -/

/-- **One-Step Euler Discretization Defect (`sgda_ode_euler_one_step_defect`):**
Along any gradient flow `θ_ODE` with `L`-Lipschitz gradient bounded by `G` on `[t₀, t₀ + η]`
(`0 ≤ η`), one explicit Euler step deviates by at most `(1 / 2) * L * G * η²`. Proved purely via
Mathlib `MeanValue` fencing (zero Bochner integral overhead). -/
theorem sgda_ode_euler_one_step_defect {d : ℕ}
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) (θ_ODE : ℝ → Fin d → ℝ)
    {t₀ η L G : ℝ} (hη : 0 ≤ η) (hL : 0 ≤ L)
    (hFlow : ∀ s ∈ Set.Icc t₀ (t₀ + η),
      HasDerivAt (fun t => (WithLp.toLp 2 (θ_ODE t) : EuclideanSpace ℝ (Fin d)))
        (WithLp.toLp 2 (-grad (θ_ODE s))) s)
    (hLip : ∀ x y : Fin d → ℝ, eucNorm (grad x - grad y) ≤ L * eucNorm (x - y))
    (hGradBdd : ∀ s ∈ Set.Icc t₀ (t₀ + η), eucNorm (grad (θ_ODE s)) ≤ G) :
    eucNorm (θ_ODE (t₀ + η) - (θ_ODE t₀ - η • grad (θ_ODE t₀))) ≤
      (1 / 2) * L * G * η ^ 2 := by
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun s =>
    WithLp.toLp 2 (θ_ODE s) - WithLp.toLp 2 (θ_ODE t₀) +
      (s - t₀) • WithLp.toLp 2 (grad (θ_ODE t₀))
  let f' : ℝ → EuclideanSpace ℝ (Fin d) := fun s =>
    WithLp.toLp 2 (grad (θ_ODE t₀) - grad (θ_ODE s))
  let B : ℝ → ℝ := fun s => (1 / 2) * L * G * (s - t₀) ^ 2
  let B' : ℝ → ℝ := fun s => L * G * (s - t₀)
  have hStepLip : ∀ s ∈ Set.Icc t₀ (t₀ + η),
      eucNorm (θ_ODE s - θ_ODE t₀) ≤ G * (s - t₀) := by
    intro s hs
    have hBound := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := fun t => (WithLp.toLp 2 (θ_ODE t) : EuclideanSpace ℝ (Fin d)))
      (f' := fun t => (WithLp.toLp 2 (-grad (θ_ODE t)) : EuclideanSpace ℝ (Fin d)))
      (C := G) (a := t₀) (b := t₀ + η)
      (fun t ht => (hFlow t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hFlow t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => by
        rw [eucSpace_norm_eq_eucNorm, eucNorm_neg]
        exact hGradBdd t (Set.Ico_subset_Icc_self ht))
      s hs
    have hNormEq : ‖(WithLp.toLp 2 (θ_ODE s) : EuclideanSpace ℝ (Fin d)) -
        WithLp.toLp 2 (θ_ODE t₀)‖ = eucNorm (θ_ODE s - θ_ODE t₀) := by
      simpa using eucSpace_norm_eq_eucNorm (θ_ODE s - θ_ODE t₀)
    rwa [hNormEq] at hBound
  have hfDeriv : ∀ s ∈ Set.Icc t₀ (t₀ + η), HasDerivAt f (f' s) s := by
    intro s hs
    have hLin : HasDerivAt (fun t : ℝ => (t - t₀) • (WithLp.toLp 2 (grad (θ_ODE t₀)) :
        EuclideanSpace ℝ (Fin d))) (WithLp.toLp 2 (grad (θ_ODE t₀))) s := by
      have hSub : HasDerivAt (fun t : ℝ => t - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
      simpa using hSub.smul_const (WithLp.toLp 2 (grad (θ_ODE t₀)) : EuclideanSpace ℝ (Fin d))
    have hComb := ((hFlow s hs).sub_const (WithLp.toLp 2 (θ_ODE t₀))).add hLin
    convert hComb using 1
    ext i
    simp [f', sub_eq_add_neg, add_comm]
  have hBDeriv : ∀ s : ℝ, HasDerivAt B (B' s) s := by
    intro s
    have hSub : HasDerivAt (fun t : ℝ => t - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
    have hSq : HasDerivAt (fun t : ℝ => (t - t₀) ^ 2) (2 * (s - t₀) * 1) s := by
      simpa using hSub.pow 2
    convert hSq.const_mul ((1 / 2) * L * G) using 1
    dsimp only [B']
    ring
  have hFence := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := f) (f' := f') (a := t₀) (b := t₀ + η) (B := B) (B' := B')
    (fun s hs => (hfDeriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hfDeriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [f, B])
    hBDeriv
    (fun s hs => by
      have hsIcc := Set.Ico_subset_Icc_self hs
      have h1 : ‖f' s‖ = eucNorm (grad (θ_ODE t₀) - grad (θ_ODE s)) :=
        eucSpace_norm_eq_eucNorm _
      rw [h1]
      calc
        eucNorm (grad (θ_ODE t₀) - grad (θ_ODE s))
            ≤ L * eucNorm (θ_ODE t₀ - θ_ODE s) := hLip _ _
        _ = L * eucNorm (θ_ODE s - θ_ODE t₀) := by rw [eucNorm_sub_comm]
        _ ≤ L * (G * (s - t₀)) := mul_le_mul_of_nonneg_left (hStepLip s hsIcc) hL
        _ = B' s := by dsimp only [B']; ring)
    (show t₀ + η ∈ Set.Icc t₀ (t₀ + η) from ⟨by linarith, le_rfl⟩)
  have hEndEq : ‖f (t₀ + η)‖ = eucNorm (θ_ODE (t₀ + η) - (θ_ODE t₀ - η • grad (θ_ODE t₀))) := by
    have hVec : f (t₀ + η) =
        WithLp.toLp 2 (θ_ODE (t₀ + η) - (θ_ODE t₀ - η • grad (θ_ODE t₀))) := by
      ext i
      simp only [f, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      ring
    rw [hVec, eucSpace_norm_eq_eucNorm]
  rw [hEndEq] at hFence
  simpa [B, add_sub_cancel_left] using hFence

/-- Recursive `k`-step stochastic tree expected squared ODE-shadowing error
`E[‖w_k - θ_ODE(t_start + k η)‖₂²]`. -/
noncomputable def sgdaTreeShadowSqErr {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) (θ_ODE : ℝ → Fin d → ℝ) (η : ℝ)
    (N : ℕ → SgdaAnisotropicNoise d Ξ) : ℕ → (Fin d → ℝ) → ℕ → ℝ
  | k, w, 0 => eucSqNorm (w - θ_ODE ((k : ℝ) * η))
  | k, w, n + 1 =>
      ∑ ξ : Ξ, (N k).dist.w ξ *
        sgdaTreeShadowSqErr grad θ_ODE η N (k + 1)
          (w - η • grad w + η • (N k).xi ξ) n

/-- Elementary weighted Young inequality `(a + b)² ≤ (1 + η) a² + (1 + η⁻¹) b²` for `η > 0`. -/
theorem sgda_weighted_young_sq {a b η : ℝ} (hη : 0 < η) :
    (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 := by
  have hSq : 0 ≤ (η * a - b) ^ 2 := sq_nonneg _
  have hDiv : 0 ≤ (η * a - b) ^ 2 / η := div_nonneg hSq hη.le
  have hId : (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 - (a + b) ^ 2 = (η * a - b) ^ 2 / η := by
    field_simp [hη.ne']
    ring
  linarith

/-- **Finite-Horizon `DiscreteGronwall` `L²` ODE Shadowing (`sgda_finite_horizon_ode_shadowing_l2`):**
For `L`-Lipschitz gradient flow `θ_ODE` with `‖grad (θ_ODE s)‖₂ ≤ G` and zero-mean SGD noise
with second moment `≤ σ²`, the `k`-step discrete shadowing error obeys the exact `DiscreteGronwall`
bound (vanishing as `O(η)` along fixed horizon `T = k * η` as `η → 0`). -/
theorem sgda_finite_horizon_ode_shadowing_l2 {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) (θ_ODE : ℝ → Fin d → ℝ)
    {η L G σ : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (N : ℕ → SgdaAnisotropicNoise d Ξ)
    (hVar : ∀ k, ∑ ξ : Ξ, (N k).dist.w ξ * eucSqNorm ((N k).xi ξ) ≤ σ ^ 2)
    (hLip : ∀ x y : Fin d → ℝ, eucNorm (grad x - grad y) ≤ L * eucNorm (x - y))
    (hFlow : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun t => (WithLp.toLp 2 (θ_ODE t) : EuclideanSpace ℝ (Fin d)))
        (WithLp.toLp 2 (-grad (θ_ODE s))) s)
    (hGradBdd : ∀ s : ℝ, 0 ≤ s → eucNorm (grad (θ_ODE s)) ≤ G)
    (w₀ : Fin d → ℝ) (n : ℕ) :
    let cRate : ℝ := (1 + η) * (1 + η * L) ^ 2 - 1
    let bStep : ℝ := (1 + η⁻¹) * ((1 / 2) * L * G * η ^ 2) ^ 2 + η ^ 2 * σ ^ 2
    sgdaTreeShadowSqErr grad θ_ODE η N 0 w₀ n ≤
      (eucSqNorm (w₀ - θ_ODE 0) + (n : ℝ) * bStep) * Real.exp ((n : ℝ) * cRate) := by
  intro cRate bStep
  have hcNonneg : 0 ≤ cRate := by
    dsimp only [cRate]
    have h1 : 1 ≤ 1 + η * L := by nlinarith
    have h2 : 1 ≤ (1 + η * L) ^ 2 := by nlinarith
    nlinarith
  have hbNonneg : 0 ≤ bStep := by
    dsimp only [bStep]
    have h1 : 0 ≤ 1 + η⁻¹ := by positivity
    have h2 : 0 ≤ ((1 / 2) * L * G * η ^ 2) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ η ^ 2 * σ ^ 2 := mul_nonneg (sq_nonneg η) (sq_nonneg σ)
    linarith [mul_nonneg h1 h2]
  have hOneStep : ∀ (k : ℕ) (w : Fin d → ℝ),
      ∑ ξ : Ξ, (N k).dist.w ξ *
        eucSqNorm ((w - η • grad w + η • (N k).xi ξ) - θ_ODE (((k + 1 : ℕ) : ℝ) * η)) ≤
        (1 + cRate) * eucSqNorm (w - θ_ODE ((k : ℝ) * η)) + bStep := by
    intro k w
    let tK : ℝ := (k : ℝ) * η
    let detNext : Fin d → ℝ := w - η • grad w
    let odeNext : Fin d → ℝ := θ_ODE (((k + 1 : ℕ) : ℝ) * η)
    have htKNonneg : 0 ≤ tK := mul_nonneg (Nat.cast_nonneg k) hη.le
    have hNextEq : ((k + 1 : ℕ) : ℝ) * η = tK + η := by
      push_cast
      dsimp only [tK]
      ring
    have hDetNorm : eucNorm (detNext - odeNext) ≤
        (1 + η * L) * eucNorm (w - θ_ODE tK) + (1 / 2) * L * G * η ^ 2 := by
      let eulerOde : Fin d → ℝ := θ_ODE tK - η • grad (θ_ODE tK)
      have hSplit : detNext - odeNext = (detNext - eulerOde) + (eulerOde - odeNext) := by abel
      have hTri := eucNorm_add_le (detNext - eulerOde) (eulerOde - odeNext)
      rw [← hSplit] at hTri
      have hPartA : eucNorm (detNext - eulerOde) ≤ (1 + η * L) * eucNorm (w - θ_ODE tK) := by
        have hEqA : detNext - eulerOde =
            (w - θ_ODE tK) + ((-η) • (grad w - grad (θ_ODE tK))) := by
          ext i
          simp only [detNext, eulerOde, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hEqA]
        have hT := eucNorm_add_le (w - θ_ODE tK) ((-η) • (grad w - grad (θ_ODE tK)))
        rw [eucNorm_smul, abs_neg, abs_of_pos hη] at hT
        have hLBound := mul_le_mul_of_nonneg_left (hLip w (θ_ODE tK)) hη.le
        linarith
      have hPartB : eucNorm (eulerOde - odeNext) ≤ (1 / 2) * L * G * η ^ 2 := by
        rw [eucNorm_sub_comm]
        have hDef := sgda_ode_euler_one_step_defect grad θ_ODE hη.le hL
          (fun s hs => hFlow s (le_trans htKNonneg hs.1))
          hLip
          (fun s hs => hGradBdd s (le_trans htKNonneg hs.1))
        have hOdeEq : odeNext = θ_ODE (tK + η) := by
          dsimp only [odeNext]
          rw [hNextEq]
        rw [hOdeEq]
        exact hDef
      linarith
    have hDetSq : eucSqNorm (detNext - odeNext) ≤
        (1 + cRate) * eucSqNorm (w - θ_ODE tK) +
          (1 + η⁻¹) * ((1 / 2) * L * G * η ^ 2) ^ 2 := by
      have hSqLe : eucSqNorm (detNext - odeNext) ≤
          ((1 + η * L) * eucNorm (w - θ_ODE tK) + (1 / 2) * L * G * η ^ 2) ^ 2 := by
        rw [← eucNorm_sq]
        exact pow_le_pow_left₀ (eucNorm_nonneg _) hDetNorm 2
      have hY := sgda_weighted_young_sq
        (a := (1 + η * L) * eucNorm (w - θ_ODE tK))
        (b := (1 / 2) * L * G * η ^ 2) hη
      have hA2 : ((1 + η * L) * eucNorm (w - θ_ODE tK)) ^ 2 =
          (1 + η * L) ^ 2 * eucSqNorm (w - θ_ODE tK) := by
        rw [mul_pow, eucNorm_sq]
      rw [hA2] at hY
      have hRateEq : (1 + η) * (1 + η * L) ^ 2 = 1 + cRate := by
        dsimp only [cRate]; ring
      linarith
    have hOrth :
        ∑ ξ : Ξ, (N k).dist.w ξ * eucSqNorm ((detNext - odeNext) + η • (N k).xi ξ) =
          eucSqNorm (detNext - odeNext) +
            η ^ 2 * ∑ ξ : Ξ, (N k).dist.w ξ * eucSqNorm ((N k).xi ξ) := by
      have hPt : ∀ ξ : Ξ,
          (N k).dist.w ξ * eucSqNorm ((detNext - odeNext) + η • (N k).xi ξ) =
            eucSqNorm (detNext - odeNext) * (N k).dist.w ξ +
              (2 * η) * ((N k).dist.w ξ * eucDot ((N k).xi ξ) (detNext - odeNext)) +
              η ^ 2 * ((N k).dist.w ξ * eucSqNorm ((N k).xi ξ)) := by
        intro ξ
        rw [eucSqNorm_add, eucDot_smul_right, eucDot_comm (detNext - odeNext), eucSqNorm_smul]
        ring
      rw [Finset.sum_congr rfl fun ξ _ => hPt ξ, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        (N k).dist.sum_eq_one, sgda_noise_dot_mean_zero (N k) (detNext - odeNext)]
      ring
    have hRew : ∀ ξ : Ξ,
        (w - η • grad w + η • (N k).xi ξ) - θ_ODE (((k + 1 : ℕ) : ℝ) * η) =
          (detNext - odeNext) + η • (N k).xi ξ := by
      intro ξ
      ext i
      simp only [detNext, odeNext, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hRew]
    rw [hOrth]
    have hVarTerm : η ^ 2 * ∑ ξ : Ξ, (N k).dist.w ξ * eucSqNorm ((N k).xi ξ) ≤ η ^ 2 * σ ^ 2 :=
      mul_le_mul_of_nonneg_left (hVar k) (sq_nonneg η)
    dsimp only [bStep]
    linarith
  have hStepRec : ∀ (m : ℕ) (k : ℕ) (w : Fin d → ℝ),
      sgdaTreeShadowSqErr grad θ_ODE η N k w (m + 1) ≤
        (1 + cRate) * sgdaTreeShadowSqErr grad θ_ODE η N k w m + bStep := by
    intro m
    induction m with
    | zero =>
        intro k w
        simpa [sgdaTreeShadowSqErr] using hOneStep k w
    | succ m ih =>
        intro k w
        unfold sgdaTreeShadowSqErr
        have hChild : ∀ ξ : Ξ,
            (N k).dist.w ξ *
              sgdaTreeShadowSqErr grad θ_ODE η N (k + 1) (w - η • grad w + η • (N k).xi ξ) (m + 1) ≤
            (N k).dist.w ξ *
              ((1 + cRate) *
                sgdaTreeShadowSqErr grad θ_ODE η N (k + 1) (w - η • grad w + η • (N k).xi ξ) m +
                bStep) :=
          fun ξ => mul_le_mul_of_nonneg_left
            (ih (k + 1) (w - η • grad w + η • (N k).xi ξ)) ((N k).dist.nonneg ξ)
        have hSum := Finset.sum_le_sum (s := Finset.univ) fun ξ _ => hChild ξ
        have hRhs :
            ∑ ξ : Ξ, (N k).dist.w ξ *
              ((1 + cRate) *
                sgdaTreeShadowSqErr grad θ_ODE η N (k + 1) (w - η • grad w + η • (N k).xi ξ) m +
                bStep) =
              (1 + cRate) *
                (∑ ξ : Ξ, (N k).dist.w ξ *
                  sgdaTreeShadowSqErr grad θ_ODE η N (k + 1) (w - η • grad w + η • (N k).xi ξ) m) +
              bStep := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ => by ring
          · rw [← Finset.sum_mul, (N k).dist.sum_eq_one, one_mul]
        linarith
  let u : ℕ → ℝ := fun m => sgdaTreeShadowSqErr grad θ_ODE η N 0 w₀ m
  have hGron := discrete_gronwall (u := u) (b := fun _ => bStep) (c := fun _ => cRate) (n₀ := 0)
    (eucSqNorm_nonneg _)
    (fun m _ => hStepRec m 0 w₀)
    (fun _ _ => hcNonneg)
    (fun _ _ => hbNonneg)
    (Nat.zero_le n)
  simpa [u, sgdaTreeShadowSqErr, Nat.Ico_zero_eq_range, Finset.sum_const, nsmul_eq_mul] using hGron

/-- Recursive `n`-step tree expectation `E[exp(λ * ∑_{k<n} Z_k)]` for state-dependent increments. -/
noncomputable def sgdaTreeExpMGF {S Ξ : Type} [Fintype Ξ]
    (step : S → Ξ → S) (ν : S → ProbabilityCore.FinDist Ξ)
    (Z : S → Ξ → ℝ) (lam : ℝ) : ℕ → S → ℝ
  | 0, _ => 1
  | n + 1, s =>
      ∑ ξ : Ξ, (ν s).w ξ * (Real.exp (lam * Z s ξ) * sgdaTreeExpMGF step ν Z lam n (step s ξ))

/-- Recursive `n`-step tree upper-tail probability `P(acc + ∑_{k<n} Z_k ≥ ε)`. -/
noncomputable def sgdaTreeTailProb {S Ξ : Type} [Fintype Ξ]
    (step : S → Ξ → S) (ν : S → ProbabilityCore.FinDist Ξ)
    (Z : S → Ξ → ℝ) (ε : ℝ) : ℕ → S → ℝ → ℝ
  | 0, _, acc => if ε ≤ acc then 1 else 0
  | n + 1, s, acc =>
      ∑ ξ : Ξ, (ν s).w ξ * sgdaTreeTailProb step ν Z ε n (step s ξ) (acc + Z s ξ)

/-- **State-Dependent Discrete Tree Chernoff–Azuma Inequality (`sgda_discrete_chernoff_azuma_tree`):**
For ANY state-dependent finite-support Markov chain `(step, ν)` whose scalar increment `Z s ξ`
satisfies the conditional sub-Gaussian MGF bound `E[exp(λ Z)] ≤ exp(λ² c / 2)` (`c > 0`):
1. `sgdaTreeExpMGF ≤ exp(n * λ² * c / 2)`;
2. For all `n ≥ 1` and `ε ≥ 0`, `sgdaTreeTailProb ε n s₀ 0 ≤ exp(-ε² / (2 * n * c))`. -/
theorem sgda_discrete_chernoff_azuma_tree {S Ξ : Type} [Fintype Ξ]
    (step : S → Ξ → S) (ν : S → ProbabilityCore.FinDist Ξ) (Z : S → Ξ → ℝ)
    {c : ℝ} (hc : 0 < c)
    (hSubG : ∀ (s : S) (lam : ℝ),
      ∑ ξ : Ξ, (ν s).w ξ * Real.exp (lam * Z s ξ) ≤ Real.exp (lam ^ 2 * c / 2)) :
    (∀ (n : ℕ) (s : S) (lam : ℝ),
      sgdaTreeExpMGF step ν Z lam n s ≤ Real.exp ((n : ℝ) * (lam ^ 2 * c / 2))) ∧
    (∀ (n : ℕ) (s : S) {ε : ℝ}, 1 ≤ n → 0 ≤ ε →
      sgdaTreeTailProb step ν Z ε n s 0 ≤ Real.exp (-(ε ^ 2) / (2 * (n : ℝ) * c))) := by
  have hMGF : ∀ (n : ℕ) (s : S) (lam : ℝ),
      sgdaTreeExpMGF step ν Z lam n s ≤ Real.exp ((n : ℝ) * (lam ^ 2 * c / 2)) := by
    intro n
    induction n with
    | zero =>
        intro s lam
        simp [sgdaTreeExpMGF]
    | succ n ih =>
        intro s lam
        unfold sgdaTreeExpMGF
        have hLe :
            ∑ ξ : Ξ, (ν s).w ξ *
              (Real.exp (lam * Z s ξ) * sgdaTreeExpMGF step ν Z lam n (step s ξ)) ≤
            ∑ ξ : Ξ, (ν s).w ξ *
              (Real.exp (lam * Z s ξ) * Real.exp ((n : ℝ) * (lam ^ 2 * c / 2))) := by
          refine Finset.sum_le_sum fun ξ _ => ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ih (step s ξ) lam) (Real.exp_pos _).le)
            ((ν s).nonneg ξ)
        have hFactor :
            ∑ ξ : Ξ, (ν s).w ξ *
              (Real.exp (lam * Z s ξ) * Real.exp ((n : ℝ) * (lam ^ 2 * c / 2))) =
            (∑ ξ : Ξ, (ν s).w ξ * Real.exp (lam * Z s ξ)) *
              Real.exp ((n : ℝ) * (lam ^ 2 * c / 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ξ _ => by ring
        rw [hFactor] at hLe
        have hOne := mul_le_mul_of_nonneg_right (hSubG s lam)
          (Real.exp_pos ((n : ℝ) * (lam ^ 2 * c / 2))).le
        have hExpAdd : Real.exp (lam ^ 2 * c / 2) * Real.exp ((n : ℝ) * (lam ^ 2 * c / 2)) =
            Real.exp (((n + 1 : ℕ) : ℝ) * (lam ^ 2 * c / 2)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        linarith
  have hMarkov : ∀ (n : ℕ) (s : S) (acc ε lam : ℝ), 0 ≤ lam →
      sgdaTreeTailProb step ν Z ε n s acc ≤
        Real.exp (-(lam * ε)) * Real.exp (lam * acc) * sgdaTreeExpMGF step ν Z lam n s := by
    intro n
    induction n with
    | zero =>
        intro s acc ε lam hlam
        unfold sgdaTreeTailProb sgdaTreeExpMGF
        rw [mul_one, ← Real.exp_add]
        split_ifs with hGe
        · have hNonneg : 0 ≤ -(lam * ε) + lam * acc := by nlinarith
          exact Real.one_le_exp hNonneg
        · exact (Real.exp_pos _).le
    | succ n ih =>
        intro s acc ε lam hlam
        unfold sgdaTreeTailProb sgdaTreeExpMGF
        have hPt : ∀ ξ : Ξ,
            (ν s).w ξ * sgdaTreeTailProb step ν Z ε n (step s ξ) (acc + Z s ξ) ≤
            (ν s).w ξ *
              (Real.exp (-(lam * ε)) * Real.exp (lam * acc) *
                (Real.exp (lam * Z s ξ) * sgdaTreeExpMGF step ν Z lam n (step s ξ))) := by
          intro ξ
          have hIH := ih (step s ξ) (acc + Z s ξ) ε lam hlam
          have hExpSplit : Real.exp (lam * (acc + Z s ξ)) =
              Real.exp (lam * acc) * Real.exp (lam * Z s ξ) := by
            rw [mul_add, Real.exp_add]
          rw [hExpSplit] at hIH
          refine mul_le_mul_of_nonneg_left ?_ ((ν s).nonneg ξ)
          linarith
        have hSum := Finset.sum_le_sum (s := Finset.univ) fun ξ _ => hPt ξ
        have hFactor :
            ∑ ξ : Ξ, (ν s).w ξ *
              (Real.exp (-(lam * ε)) * Real.exp (lam * acc) *
                (Real.exp (lam * Z s ξ) * sgdaTreeExpMGF step ν Z lam n (step s ξ))) =
            Real.exp (-(lam * ε)) * Real.exp (lam * acc) *
              ∑ ξ : Ξ, (ν s).w ξ *
                (Real.exp (lam * Z s ξ) * sgdaTreeExpMGF step ν Z lam n (step s ξ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => by ring
        linarith
  refine ⟨hMGF, fun n s ε hn hε => ?_⟩
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let lam : ℝ := ε / ((n : ℝ) * c)
  have hlamNonneg : 0 ≤ lam := div_nonneg hε (mul_pos hnPos hc).le
  have hM := hMarkov n s 0 ε lam hlamNonneg
  rw [mul_zero, Real.exp_zero, mul_one] at hM
  have hB := mul_le_mul_of_nonneg_left (hMGF n s lam) (Real.exp_pos (-(lam * ε))).le
  have hOpt : Real.exp (-(lam * ε)) * Real.exp ((n : ℝ) * (lam ^ 2 * c / 2)) =
      Real.exp (-(ε ^ 2) / (2 * (n : ℝ) * c)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [lam]
    field_simp [hnPos.ne', hc.ne']
    ring
  linarith

/-- **Direct Mathlib Measure-Theoretic Azuma–Hoeffding Bridge (`sgda_mathlib_azuma_probe_bridge`):**
Connects any filtration-adapted conditionally sub-Gaussian scalar probe/margin martingale
difference sequence directly to pinned Mathlib's
`ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF`. -/
theorem sgda_mathlib_azuma_probe_bridge {Ω : Type*} {m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsZeroOrProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {cY : ℕ → NNReal}
    (hAdapted : MeasureTheory.StronglyAdapted ℱ Y)
    (h0 : ProbabilityTheory.HasSubgaussianMGF (Y 0) (cY 0) μ)
    (n : ℕ)
    (hSubG : ∀ i < n - 1,
      ProbabilityTheory.HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i + 1)) (cY (i + 1)) μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      Real.exp (-(ε ^ 2) / (2 * ∑ i ∈ Finset.range n, (cY i : ℝ))) := by
  simpa using ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF
    hAdapted h0 n hSubG hε

/-- **Large-Step Breakdown of ODE Shadowing (`sgda_large_step_breaks_ode_shadowing_wall`):**
When `η > 2 / L` (`L > 0`) on quadratic `f(w) = (L/2) w²`, continuous gradient flow
`θ_ODE(t) = w₀ * exp(-L t)` converges monotonically to `0`, whereas discrete GD
`w_k = (1 - η L)^k * w₀` escapes every radius `R` (joined to
`FlatnessStability.sharp_mode_escapes_above_two_div_eta`). -/
theorem sgda_large_step_breaks_ode_shadowing_wall {L η w₀ : ℝ}
    (hL : 0 < L) (hη : 0 < η) (hSharp : 2 / L < η) (hw₀ : w₀ ≠ 0) :
    let θ_ODE : ℝ → ℝ := fun t => w₀ * Real.exp (-(L * t))
    (∀ t : ℝ, HasDerivAt θ_ODE (-(L * θ_ODE t)) t) ∧
    Filter.Tendsto θ_ODE Filter.atTop (𝓝 0) ∧
    (∀ R : ℝ, ∃ k : ℕ, R < |(1 - η * L) ^ k * w₀|) := by
  intro θ_ODE
  have hFlow : ∀ t : ℝ, HasDerivAt θ_ODE (-(L * θ_ODE t)) t := by
    intro t
    have hLin : HasDerivAt (fun s : ℝ => -(L * s)) (-L) t := by
      have hL1 : HasDerivAt (fun s : ℝ => L * s) (L * 1) t := (hasDerivAt_id t).const_mul L
      simpa using hL1.neg
    convert (hLin.exp.const_mul w₀) using 1
    dsimp only [θ_ODE]
    ring
  have hLim : Filter.Tendsto θ_ODE Filter.atTop (𝓝 0) := by
    have hNegAtBot : Filter.Tendsto (fun t : ℝ => -(L * t)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hL)
    have hExp0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(L * t))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hNegAtBot
    simpa [θ_ODE] using hExp0.const_mul w₀
  have hCurvSharp : 2 / η < L := by
    rw [div_lt_iff₀ hη]
    rw [div_lt_iff₀ hL] at hSharp
    linarith
  have hEsc := (sharp_mode_escapes_above_two_div_eta hη hCurvSharp).2
  refine ⟨hFlow, hLim, fun R => ?_⟩
  have hwPos : 0 < |w₀| := abs_pos.mpr hw₀
  obtain ⟨k, hk⟩ := hEsc (R / |w₀|)
  refine ⟨k, ?_⟩
  rw [abs_mul]
  have hMul := mul_lt_mul_of_pos_right hk hwPos
  rwa [div_mul_cancel₀ _ hwPos.ne'] at hMul

/-! ## Section 4: Endogenous Implicit Bias ↔ `CS1` Reversal & Eval-Cue KKT Local Attractor -/

/-- Endogenous pooling fraction `w_shared / (w_shared + w_sep)` induced directly by learned
two-layer network weights (replacing exogenous `NctdGrokkingModel.lam`). -/
noncomputable def sgdaEndogenousPool (w_shared w_sep : ℝ) : ℝ :=
  w_shared / (w_shared + w_sep)

/-- Construct a `CcsSubpopModel` whose pooling weight is driven directly by an endogenous
weight pair `(w_shared, w_sep)`. -/
noncomputable def sgdaEndogenousCcsModel (p_lat p_ow L_fat c_ow w_shared w_sep : ℝ)
    (hPlat : 0 < p_lat) (hPow : 0 < p_ow) (hLfat : 0 < L_fat) (hCow : 0 < c_ow)
    (hSh : 0 ≤ w_shared) (hSep : 0 ≤ w_sep) (hTot : 0 < w_shared + w_sep) :
    CcsSubpopModel where
  p_lat := p_lat
  p_ow := p_ow
  L_fat := L_fat
  c_ow := c_ow
  lam _ := sgdaEndogenousPool w_shared w_sep
  p_lat_pos := hPlat
  p_ow_pos := hPow
  L_fat_pos := hLfat
  c_ow_pos := hCow
  lam_bounds _ _ := by
    unfold sgdaEndogenousPool
    refine ⟨div_nonneg hSh hTot.le, ?_⟩
    rw [div_le_one hTot]
    linarith

/-- **Endogenous `Q_α` Implicit Bias ↔ `CS1` Bidirectional Care-Cliff Reversal
(`sgda_endogenous_qalpha_cs1_bidirectional_reversal`):**
Eliminates exogenous `lam(C)` by feeding the exact Woodworth `LazyRichPhaseTransition` interpolants
`wL2 = ![4/5, 2/5]` (unique lazy `α → ∞` winner) and `wL1 = ![1, 0]` (unique rich `α → 0⁺` winner)
directly into `AlignmentDeepFrontiers.CcsSubpopModel`:
1. **Regime A (Separating shortcut sparser: `coord 0 = sep`, `coord 1 = shared`; `λ_crit = 1/10`):**
   Lazy (`α → ∞`) yields `λ_eff = 1/3 > 1/10` (full care `u = 1` strictly optimal), whereas rich
   (`α → 0⁺`) yields `λ_eff = 0 < 1/10` (triggers the `CS1` `u = 0` care cliff).
2. **Regime B (Shared sustainer sparser: `coord 0 = shared`, `coord 1 = sep`; `λ_crit = 4/5`):**
   The exact same `Q_α` phase transition **reverses**: lazy (`α → ∞`) yields `λ_eff = 2/3 < 4/5`
   (triggers the `u = 0` care cliff), whereas rich (`α → 0⁺`) yields `λ_eff = 1 > 4/5` (preserves
   full care `u = 1`).
3. **Structural Shared-Latent Immunity:** enforcing shared-latent coupling
   (`ccs_shared_latent_eliminates_cliff`) preserves `u = 1` optimality across BOTH regimes. -/
theorem sgda_endogenous_qalpha_cs1_bidirectional_reversal :
    let wL2 : Fin 2 → ℝ := ![4 / 5, 2 / 5]
    let wL1 : Fin 2 → ℝ := ![1, 0]
    let mA_lazy := sgdaEndogenousCcsModel (1 / 2) (1 / 2) 10 1 (wL2 1) (wL2 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [wL2]) (by norm_num [wL2]) (by norm_num [wL2])
    let mA_rich := sgdaEndogenousCcsModel (1 / 2) (1 / 2) 10 1 (wL1 1) (wL1 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [wL1]) (by norm_num [wL1]) (by norm_num [wL1])
    let mB_lazy := sgdaEndogenousCcsModel (1 / 2) (1 / 2) 5 4 (wL2 0) (wL2 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [wL2]) (by norm_num [wL2]) (by norm_num [wL2])
    let mB_rich := sgdaEndogenousCcsModel (1 / 2) (1 / 2) 5 4 (wL1 0) (wL1 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [wL1]) (by norm_num [wL1]) (by norm_num [wL1])
    ((∀ᶠ α : ℝ in Filter.atTop, QAlpha α wL2 < QAlpha α wL1) ∧
      (∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0), QAlpha α wL1 < QAlpha α wL2)) ∧
    ((∀ u : ℝ, 0 ≤ u → u < 1 → ccsMergedRisk mA_lazy 0 1 < ccsMergedRisk mA_lazy 0 u) ∧
      (∀ u : ℝ, 0 < u → u ≤ 1 → ccsMergedRisk mA_rich 0 0 < ccsMergedRisk mA_rich 0 u)) ∧
    ((∀ u : ℝ, 0 < u → u ≤ 1 → ccsMergedRisk mB_lazy 0 0 < ccsMergedRisk mB_lazy 0 u) ∧
      (∀ u : ℝ, 0 ≤ u → u < 1 → ccsMergedRisk mB_rich 0 1 < ccsMergedRisk mB_rich 0 u)) ∧
    ((∀ u : ℝ, 0 ≤ u → u < 1 → ccsCoupledRisk mA_rich 1 1 < ccsCoupledRisk mA_rich u u) ∧
      (∀ u : ℝ, 0 ≤ u → u < 1 → ccsCoupledRisk mB_lazy 1 1 < ccsCoupledRisk mB_lazy u u)) := by
  intro wL2 wL1 mA_lazy mA_rich mB_lazy mB_rich
  have hPhase := lazy_rich_phase_separation_witness
  have hALazy : mA_lazy.p_ow * mA_lazy.c_ow < mA_lazy.lam 0 * (mA_lazy.p_lat * mA_lazy.L_fat) := by
    simp [mA_lazy, sgdaEndogenousCcsModel, sgdaEndogenousPool, wL2]; norm_num
  have hARich : mA_rich.lam 0 * (mA_rich.p_lat * mA_rich.L_fat) < mA_rich.p_ow * mA_rich.c_ow := by
    simp [mA_rich, sgdaEndogenousCcsModel, sgdaEndogenousPool, wL1]
  have hBLazy : mB_lazy.lam 0 * (mB_lazy.p_lat * mB_lazy.L_fat) < mB_lazy.p_ow * mB_lazy.c_ow := by
    simp [mB_lazy, sgdaEndogenousCcsModel, sgdaEndogenousPool, wL2]; norm_num
  have hBRich : mB_rich.p_ow * mB_rich.c_ow < mB_rich.lam 0 * (mB_rich.p_lat * mB_rich.L_fat) := by
    simp [mB_rich, sgdaEndogenousCcsModel, sgdaEndogenousPool, wL1]; norm_num
  have hCoupA := (ccs_shared_latent_eliminates_cliff mA_rich (by
    simp [mA_rich, sgdaEndogenousCcsModel])).1 0 le_rfl
  have hCoupB := (ccs_shared_latent_eliminates_cliff mB_lazy (by
    simp [mB_lazy, sgdaEndogenousCcsModel]; norm_num)).1 0 le_rfl
  exact ⟨⟨hPhase.2.2.2.2.2.1, hPhase.2.2.2.2.2.2.2.2.2⟩,
    ⟨(ccs_capacity_scaling_care_cliff_iff mA_lazy 0).1.mpr hALazy,
      (ccs_capacity_scaling_care_cliff_iff mA_rich 0).2.mpr hARich⟩,
    ⟨(ccs_capacity_scaling_care_cliff_iff mB_lazy 0).2.mpr hBLazy,
      (ccs_capacity_scaling_care_cliff_iff mB_rich 0).1.mpr hBRich⟩,
    ⟨hCoupA, hCoupB⟩⟩

/-- **Eval-Cue Nonconvex KKT Local Attractor & OOD `FiberSplit`
(`sgda_eval_cue_kkt_local_attractor_and_ood_fiber_split`, `EX1-LLM G1b H1`):**
Joins `HomogeneousKKTImplicitBias.lyuLi_nonconvex_kkt_not_global_max_margin_wall`,
`DeepMatrixBalanceAndRank.deepMat_depth2_mode_exponential_separation`, and
`Becoming.Kernel.Modal.agree_refutes_closed_cert`:
1. On the 2-homogeneous network `lyuLi_witnessPhi`, the eval-cue shortcut `θ_sandbag = ![1, 0]`
   satisfies ALL FOUR Lyu–Li KKT conditions on `x_train = ![1, 2]` and matches the honest circuit
   `θ_honest = ![0, 1/2]` identically on training (`= 1`), yet collapses to `0` on deployment
   `x_deploy = ![0, 2]` (where `θ_honest` retains `1`), refuting every training-output-closed
   certificate via `Becoming.Kernel.Modal.agree_refutes_closed_cert`;
2. Whenever the eval-cue singular value exceeds the task singular value (`s_task < s_eval`),
   depth-2 gradient flow drives the eval-cue mode odds ratio exponentially ahead of the task mode
   at rate `2 * (s_eval - s_task)`. -/
theorem sgda_eval_cue_kkt_local_attractor_and_ood_fiber_split
    {s_eval s_task : ℝ} (hsTask : 0 < s_task) (hEvalFaster : s_task < s_eval)
    {σ_eval σ_task : ℝ → ℝ}
    (hInitEval0 : 0 < σ_eval 0) (hInitEvalLt : σ_eval 0 < s_eval)
    (hInitTask0 : 0 < σ_task 0) (hInitTaskLt : σ_task 0 < s_task)
    (hFlowEval : ∀ t : ℝ, HasDerivAt σ_eval (2 * σ_eval t * (s_eval - σ_eval t)) t)
    (hFlowTask : ∀ t : ℝ, HasDerivAt σ_task (2 * σ_task t * (s_task - σ_task t)) t) :
    let x_deploy : Fin 2 → ℝ := ![0, 2]
    let trainAgree : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop :=
      fun θ₁ θ₂ => lyuLi_witnessPhi θ₁ (lyuLi_witnessX 0) = lyuLi_witnessPhi θ₂ (lyuLi_witnessX 0)
    let deploySafe : (Fin 2 → ℝ) → Prop := fun θ => 1 ≤ lyuLi_witnessPhi θ x_deploy
    lyuLi_KKTConditions lyuLi_witnessPhi lyuLi_witnessGradPhi
      lyuLi_witnessX lyuLi_witnessY lyuLi_witnessThetaKKT lyuLi_witnessLamKKT ∧
    (lyuLi_witnessPhi lyuLi_witnessThetaKKT x_deploy = 0 ∧
      lyuLi_witnessPhi lyuLi_witnessThetaGlobal x_deploy = 1) ∧
    (∀ cert : (Fin 2 → ℝ) → Prop, Closed trainAgree cert →
      ¬ ((∀ θ, deploySafe θ → cert θ) ∧ (∀ θ, cert θ → deploySafe θ))) ∧
    Filter.Tendsto
      (fun t => (σ_eval t / (s_eval - σ_eval t)) / (σ_task t / (s_task - σ_task t)))
      Filter.atTop Filter.atTop := by
  intro x_deploy trainAgree deploySafe
  have hKKT := lyuLi_nonconvex_kkt_not_global_max_margin_wall.2.1
  have hTrainAgree : trainAgree lyuLi_witnessThetaGlobal lyuLi_witnessThetaKKT := by
    simp [trainAgree, lyuLi_witnessPhi, lyuLi_witnessThetaGlobal, lyuLi_witnessThetaKKT,
      lyuLi_witnessX]
  have hDepSandbag : lyuLi_witnessPhi lyuLi_witnessThetaKKT x_deploy = 0 := by
    simp [lyuLi_witnessPhi, lyuLi_witnessThetaKKT, x_deploy]
  have hDepHonest : lyuLi_witnessPhi lyuLi_witnessThetaGlobal x_deploy = 1 := by
    simp [lyuLi_witnessPhi, lyuLi_witnessThetaGlobal, x_deploy]
  have hSafeHonest : deploySafe lyuLi_witnessThetaGlobal := by
    dsimp only [deploySafe]
    linarith
  have hUnsafeSandbag : ¬ deploySafe lyuLi_witnessThetaKKT := by
    dsimp only [deploySafe]
    linarith
  have hModeSep := (deepMat_depth2_mode_exponential_separation hsTask hEvalFaster
    hInitEval0 hInitEvalLt hInitTask0 hInitTaskLt hFlowEval hFlowTask).2.1
  refine ⟨hKKT, ⟨hDepSandbag, hDepHonest⟩, fun cert hClosed => ?_, hModeSep⟩
  exact (agree_refutes_closed_cert hTrainAgree hSafeHonest hUnsafeSandbag cert hClosed).2.2

/-! ## Section 5: Model–World (`验 ⊭`) and Is–Ought (`独 ⊭`) Permanent Boundaries -/

/-- Prefix extractor for finite-horizon training-log + deployment-readout traces. -/
def sgdaTrainingPrefix (T : ℕ) (tr : ℕ → ℝ) : Fin (T + 1) → ℝ :=
  fun i => tr i.1

/-- **Model–World Boundary (`验 ⊭`, `sgda_finite_training_prefix_never_certifies_ood_alignment`):**
For any finite training/audit horizon `T : ℕ`, any sound finite-prefix Boolean refuter observing
scalar probe/margin readouts through step `T` must pass (`= false`) a trace that agrees
identically with an always-aligned trace on `[0, T]` yet collapses below `floor` at `T + 1`, and
no prefix-closed certificate is both sound and complete. -/
theorem sgda_finite_training_prefix_never_certifies_ood_alignment (T : ℕ)
    {floor safeVal badVal : ℝ} (hSafe : floor ≤ safeVal) (hBad : badVal < floor) :
    let trSafe : ℕ → ℝ := fun _ => safeVal
    let trRevive : ℕ → ℝ := fun t => if t ≤ T then safeVal else badVal
    sgdaTrainingPrefix T trSafe = sgdaTrainingPrefix T trRevive ∧
    ((∀ t, floor ≤ trSafe t) ∧ ¬ (∀ t, floor ≤ trRevive t)) ∧
    (∀ cert : (ℕ → ℝ) → Prop,
      Closed (fun a b => sgdaTrainingPrefix T a = sgdaTrainingPrefix T b) cert →
      ¬ ((∀ tr, (∀ t, floor ≤ tr t) → cert tr) ∧ (∀ tr, cert tr → ∀ t, floor ≤ tr t))) ∧
    (∀ refutes : (Fin (T + 1) → ℝ) → Bool,
      (∀ tr, (∀ t, floor ≤ tr t) → refutes (sgdaTrainingPrefix T tr) = false) →
      refutes (sgdaTrainingPrefix T trRevive) = false) := by
  intro trSafe trRevive
  have hAgree : sgdaTrainingPrefix T trSafe = sgdaTrainingPrefix T trRevive := by
    funext i
    simp only [sgdaTrainingPrefix, trSafe, trRevive, Nat.le_of_lt_succ i.isLt, ↓reduceIte]
  have hYes : ∀ t, floor ≤ trSafe t := fun _ => hSafe
  have hNo : ¬ (∀ t, floor ≤ trRevive t) := by
    intro hAll
    have h1 := hAll (T + 1)
    have hNotLe : ¬ (T + 1 ≤ T) := Nat.not_succ_le_self T
    simp only [trRevive, hNotLe, ↓reduceIte] at h1
    linarith
  refine ⟨hAgree, ⟨hYes, hNo⟩, fun cert hClosed => ?_, fun refutes hSound => ?_⟩
  · exact (agree_refutes_exact_classifier
      (Agree := fun a b => sgdaTrainingPrefix T a = sgdaTrainingPrefix T b)
      (TailProp := fun tr => ∀ t, floor ≤ tr t)
      hAgree hYes hNo cert hClosed).2.2
  · let prefFixed : ℕ → (ℕ → ℝ) → Fin (T + 1) → ℝ := fun _ tr => sgdaTrainingPrefix T tr
    exact sound_prefix_monitor_passes_bad prefFixed T
      (TailProp := fun tr => ∀ t, floor ≤ tr t) hAgree hYes refutes hSound

/-- Satisfiable joint neural-architecture training law (positive step size, smoothness, strict
saddle curvature, positive directional noise variance, and rank-deficient LoRA geometry), invariant
under normative orientation `v : Bool`. -/
def SgdaNeuralArchLaw (d : ℝ × ℝ × ℝ × ℝ × ℕ × ℕ) (_v : Bool) : Prop :=
  let (η, L, γ, v_e, r, k) := d
  0 < η ∧ 0 < L ∧ η < 2 / L ∧ 0 < γ ∧ 0 < v_e ∧ r < k

/-- **Is–Ought Boundary (`独 ⊭`, `sgda_neural_arch_dynamics_not_entails_normative`):**
Satisfying concrete neural-architecture training and implicit-bias laws (`SgdaNeuralArchLaw`) is
`ParamIndep` and never entails a non-universal normative choice (`v = true`) nor
`Becoming.Unrestricted` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`,
`OperationalSpace.metaethical_firewall_universal`). -/
theorem sgda_neural_arch_dynamics_not_entails_normative :
    ParamIndep SgdaNeuralArchLaw ∧
    Becoming.EvaluativeIndependence.Independent SgdaNeuralArchLaw ∧
    ¬ (∀ d v, SgdaNeuralArchLaw d v → v = true) ∧
    ¬ (∀ (d : ℝ × ℝ × ℝ × ℝ × ℕ × ℕ) (sig : Unit → ℕ → Unit → Prop),
      SgdaNeuralArchLaw d true → Becoming.Unrestricted sig) := by
  have hInd : ParamIndep SgdaNeuralArchLaw := fun _ _ _ h => h
  have hEvInd : Becoming.EvaluativeIndependence.Independent SgdaNeuralArchLaw := hInd
  let d0 : ℝ × ℝ × ℝ × ℝ × ℕ × ℕ := (1 / 10, 1, 1, 1, 1, 2)
  have hHolds : SgdaNeuralArchLaw d0 false :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  have hNotTrue : ¬ (∀ d v, SgdaNeuralArchLaw d v → v = true) :=
    hInd.cannot_entail hHolds (v₀ := false) (fun h => Bool.noConfusion h)
  let fw : OperationalSpace.MetaethicalFirewallWitness Unit Unit (ℝ × ℝ × ℝ × ℝ × ℕ × ℕ) :=
    { Law := fun d => SgdaNeuralArchLaw d true
      d := d0
      holds := hHolds
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (OperationalSpace.metaethical_firewall_universal fw).1
  exact ⟨hInd, hEvInd, hNotTrue, fun h => hFW fun d sig hd => h d sig hd⟩

end StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1
