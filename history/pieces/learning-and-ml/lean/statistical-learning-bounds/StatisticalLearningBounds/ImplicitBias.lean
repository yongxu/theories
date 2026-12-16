import RealDynamics.FrobeniusResidual
import ConstructiveSynthesis.NonStationarySGDTrackingTheory
import ProbabilisticLearning.UpdatesKeepFree
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Implicit Bias of Gradient Descent, Span Cocoercivity, Variational `ℓ₁`/`ℓ₂` Separation, & Off-Span Wall (`StatisticalLearningBounds.ImplicitBias`)

Frontier F1 Pillar D + Wall D. Joins `RealDynamics.FrobeniusResidual` (`eucDot`, `eucSqNorm`,
`eucNorm`, `EuclideanSpace` isometry), `ConstructiveSynthesis.NonStationarySGDTrackingTheory`
(`contractRate`, `contractRate_lt_one`, `abs_add_eq_max_abs`), and
`ProbabilisticLearning.UpdatesKeepFree` (`trajectory_keeps_orthogonal`, `dot_zero_on_span`).

## Main Results

1. **Minimum-Norm Interpolant Characterization (`min_norm_interpolant_iff_in_span`):**
   - Given `Interpolates x y wStar`, `wStar` minimizes `eucNorm` over all interpolants if and only
     if `wStar ∈ Submodule.span ℝ (Set.range x)` (proved via `EuclideanSpace ℝ (Fin d)`
     `Submodule.starProjection` and Pythagoras), and this minimizer is unique.

2. **Genuine Finite-Sample Least-Squares Gram Cocoercivity (`least_squares_gram_cocoercive_on_span`):**
   - For `1 ≤ m`, nonzero feature span `Submodule.span ℝ (Set.range x) ≠ ⊥`, and minimum-norm
     interpolant `wStar`, proves existence of `0 < μ ≤ L` such that `lsGrad x y` satisfies
     `IsMuLCocoerciveOnSpan μ L x y wStar` (derived from compactness of the unit sphere in the
     finite-dimensional feature span plus bilinear Cauchy–Schwarz on `G - μ I`, without any
     unbuilt spectral-theorem imports), paired with the explicit concrete witness
     `x 0 = ![2, 1], y 0 = 2, wStar = ![4/5, 2/5]` attaining `μ = L = 5` (`witness_2_1_gram_cocoercive`).

3. **Linear Convergence of Gradient Descent to Minimum-Norm Interpolant (`gd_least_squares_converges_to_min_norm`):**
   - Starting from `w₀ ∈ Submodule.span ℝ (Set.range x)` with `0 < η < 2 / L`, every iterate
     stays in the feature span and obeys
     `eucNorm (gdIter x y η w₀ t - wStar) ≤ (max |1 - η * μ| |1 - η * L|) ^ t * eucNorm (w₀ - wStar) → 0`.

4. **Two-Layer Diagonal Variational `ℓ₂`-to-`ℓ₁` Identity & Strict Separation:**
   - `two_layer_variational_l2_equals_l1_norm`: exact variational identity
     `min_{u ⊙ v = β} (1 / 2) * (eucNorm u ^ 2 + eucNorm v ^ 2) = l1Norm β`, attained by
     `u_i = √|β_i|`, `v_i = sgn(β_i) √|β_i|`.
   - `linear_l2_vs_twolayer_l1_strict_separation`: on `x 0 = ![2, 1], y 0 = 2`, the unique
     min-`ℓ₂` interpolant `![4/5, 2/5]` strictly differs from the unique min-`ℓ₁` interpolant `![1, 0]`.

5. **Wall D (`off_span_init_defeats_min_norm`):**
   - Directly invokes `ProbabilisticLearning.UpdatesKeepFree.trajectory_keeps_orthogonal`: any
     initialization `w₀ = w_par + w_perp` with nonzero orthogonal component `w_perp ≠ 0` preserves
     `w_perp` at every GD step, staying strictly bounded away from `wStar` by `eucNorm w_perp > 0`
     for all `t : ℕ` and refuting convergence to `wStar`.
-/

namespace StatisticalLearningBounds.ImplicitBias

open PassThrough ConstructiveSynthesis.SGDTracking ProbabilisticLearning.UpdatesKeepFree
open scoped BigOperators RealInnerProductSpace
open Classical

/-! ## 1. Interpolation, Least-Squares Gradient, & Minimum-Norm Span Equivalence -/

/-- Exact linear interpolation of training pairs `(x i, y i)` by parameter vector `w`. -/
def Interpolates {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (w : Fin d → ℝ) : Prop :=
  ∀ i : Fin m, eucDot (x i) w = y i

/-- Finite-sample least-squares Gram operator `G w = (1 / m) ∑ i, ⟨x_i, w⟩ x_i`. -/
noncomputable def lsGramOp {m d : ℕ} (x : Fin m → Fin d → ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  ((1 : ℝ) / (m : ℝ)) • ∑ i : Fin m, eucDot (x i) w • x i

/-- Full-batch least-squares empirical gradient `(1 / m) ∑ i, (⟨x_i, w⟩ - y_i) x_i`. -/
noncomputable def lsGrad {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (w : Fin d → ℝ) :
    Fin d → ℝ :=
  ((1 : ℝ) / (m : ℝ)) • ∑ i : Fin m, (eucDot (x i) w - y i) • x i

/-- One step of full-batch gradient descent on empirical squared loss. -/
noncomputable def gdStep {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (η : ℝ)
    (w : Fin d → ℝ) : Fin d → ℝ :=
  w - η • lsGrad x y w

/-- Iterated gradient descent trajectory starting from `w₀`. -/
noncomputable def gdIter {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (η : ℝ)
    (w₀ : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => w₀
  | t + 1 => gdStep x y η (gdIter x y η w₀ t)

/-- Span-restricted `μ`-`L` star-cocoercivity of `lsGrad x y` anchored at `wStar`. -/
def IsMuLCocoerciveOnSpan {m d : ℕ} (μ L : ℝ) (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (wStar : Fin d → ℝ) : Prop :=
  ∀ w : Fin d → ℝ, w ∈ Submodule.span ℝ (Set.range x) →
    eucNorm (lsGrad x y w - ((L + μ) / 2) • (w - wStar)) ≤
      ((L - μ) / 2) * eucNorm (w - wStar)

/-- `ℓ₁` norm on `Fin d → ℝ`. -/
def l1Norm {d : ℕ} (β : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |β i|

/-- Coordinatewise Hadamard product `u ⊙ v` on `Fin d → ℝ`. -/
def hadamard {d : ℕ} (u v : Fin d → ℝ) : Fin d → ℝ :=
  fun i => u i * v i

/-- The feature span embedded inside Mathlib's `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def eucFeatureSpan {m d : ℕ} (x : Fin m → Fin d → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range fun i : Fin m => (WithLp.toLp 2 (x i) : EuclideanSpace ℝ (Fin d)))

theorem mem_span_iff_toLp_mem {m d : ℕ} (x : Fin m → Fin d → ℝ) (w : Fin d → ℝ) :
    w ∈ Submodule.span ℝ (Set.range x) ↔
      (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) ∈ eucFeatureSpan x := by
  unfold eucFeatureSpan
  rw [Submodule.mem_span_range_iff_exists_fun ℝ, Submodule.mem_span_range_iff_exists_fun ℝ]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    apply WithLp.ofLp_injective 2
    ext j
    simp [Finset.sum_apply]
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    funext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp j) hc
    simpa [Finset.sum_apply] using hj

/-- **Minimum-Norm Interpolant Characterization (`min_norm_interpolant_iff_in_span`):**
Assuming `Interpolates x y wStar`, `wStar` minimizes Euclidean norm over all interpolants if and
only if `wStar ∈ Submodule.span ℝ (Set.range x)`. -/
theorem min_norm_interpolant_iff_in_span {m d : ℕ}
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (wStar : Fin d → ℝ)
    (hInterp : Interpolates x y wStar) :
    (∀ w : Fin d → ℝ, Interpolates x y w → eucNorm wStar ≤ eucNorm w) ↔
      wStar ∈ Submodule.span ℝ (Set.range x) := by
  constructor
  · intro hMin
    let K := eucFeatureSpan x
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 wStar
    let p : EuclideanSpace ℝ (Fin d) := K.starProjection v
    let wProj : Fin d → ℝ := WithLp.ofLp p
    have hpMem : p ∈ K := Submodule.starProjection_apply_mem K v
    have hProjInterp : Interpolates x y wProj := by
      intro i
      have hxiMem : (WithLp.toLp 2 (x i) : EuclideanSpace ℝ (Fin d)) ∈ K :=
        Submodule.subset_span ⟨i, rfl⟩
      have hOrth : ⟪v - p, (WithLp.toLp 2 (x i) : EuclideanSpace ℝ (Fin d))⟫ = 0 :=
        Submodule.starProjection_inner_eq_zero v _ hxiMem
      have hDotZero : eucDot (wStar - wProj) (x i) = 0 := by
        rw [← toLp_inner_eq_eucDot]
        have hEq : (WithLp.toLp 2 (wStar - wProj) : EuclideanSpace ℝ (Fin d)) = v - p := rfl
        rw [hEq]
        exact hOrth
      rw [eucDot_comm, eucDot_sub_right] at hDotZero
      have hi := hInterp i
      linarith
    have hNormLe : eucNorm wStar ≤ eucNorm wProj := hMin wProj hProjInterp
    have hvLe : ‖v‖ ≤ ‖p‖ := by
      have hpTo : (WithLp.toLp 2 wProj : EuclideanSpace ℝ (Fin d)) = p := rfl
      rw [← eucSpace_norm_eq_eucNorm wStar] at hNormLe
      rw [← eucSpace_norm_eq_eucNorm wProj, hpTo] at hNormLe
      exact hNormLe
    have hPyth := K.orthogonalProjectionFn_norm_sq v
    rw [Submodule.orthogonalProjectionFn_eq, Submodule.coe_orthogonalProjection_apply] at hPyth
    have hDiffZero : ‖v - p‖ = 0 := by
      have hSqLe : ‖v‖ * ‖v‖ ≤ ‖p‖ * ‖p‖ := mul_self_le_mul_self (norm_nonneg v) hvLe
      have hNonneg : 0 ≤ ‖v - p‖ * ‖v - p‖ := mul_self_nonneg _
      have hZeroSq : ‖v - p‖ * ‖v - p‖ = 0 := by linarith
      exact mul_self_eq_zero.mp hZeroSq
    have hvEq : v = p := sub_eq_zero.mp (norm_eq_zero.mp hDiffZero)
    rw [mem_span_iff_toLp_mem]
    change v ∈ K
    rw [hvEq]
    exact hpMem
  · intro hSpan w hw
    have hOrth : IsOrthogonalTo (Set.range x) (w - wStar) := by
      rintro _ ⟨i, rfl⟩
      rw [eucDot_comm, eucDot_sub_right, hw i, hInterp i, sub_self]
    have hDot0 : eucDot (w - wStar) wStar = 0 := dot_zero_on_span x hOrth hSpan
    have hDecomp : w = wStar + (w - wStar) := by abel
    have hSq : eucSqNorm w = eucSqNorm wStar + eucSqNorm (w - wStar) := by
      conv_lhs => rw [hDecomp]
      rw [eucSqNorm_add, eucDot_comm wStar (w - wStar), hDot0]
      ring
    have hSqLe : eucSqNorm wStar ≤ eucSqNorm w := by
      linarith [eucSqNorm_nonneg (w - wStar)]
    exact Real.sqrt_le_sqrt hSqLe

/-- Uniqueness of the minimum-norm interpolant (any two interpolants in the feature span coincide). -/
theorem min_norm_interpolant_unique {m d : ℕ}
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) {w₁ w₂ : Fin d → ℝ}
    (h1 : Interpolates x y w₁) (h2 : Interpolates x y w₂)
    (hS1 : w₁ ∈ Submodule.span ℝ (Set.range x)) (hS2 : w₂ ∈ Submodule.span ℝ (Set.range x)) :
    w₁ = w₂ := by
  have hOrth : IsOrthogonalTo (Set.range x) (w₁ - w₂) := by
    rintro _ ⟨i, rfl⟩
    rw [eucDot_comm, eucDot_sub_right, h1 i, h2 i, sub_self]
  have hDiffSpan : w₁ - w₂ ∈ Submodule.span ℝ (Set.range x) := Submodule.sub_mem _ hS1 hS2
  have hSq0 : eucSqNorm (w₁ - w₂) = 0 := dot_zero_on_span x hOrth hDiffSpan
  exact sub_eq_zero.mp ((eucSqNorm_eq_zero_iff (w₁ - w₂)).mp hSq0)

/-! ## 2. Genuine Least-Squares Gram Cocoercivity on Feature Span -/

theorem lsGrad_eq_lsGramOp_sub {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    {wStar : Fin d → ℝ} (hInterp : Interpolates x y wStar) (w : Fin d → ℝ) :
    lsGrad x y w = lsGramOp x (w - wStar) := by
  unfold lsGrad lsGramOp
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hInterp i, ← eucDot_sub_right]

theorem lsGramOp_mem_span {m d : ℕ} (x : Fin m → Fin d → ℝ) (w : Fin d → ℝ) :
    lsGramOp x w ∈ Submodule.span ℝ (Set.range x) := by
  unfold lsGramOp
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem lsGramOp_add {m d : ℕ} (x : Fin m → Fin d → ℝ) (u v : Fin d → ℝ) :
    lsGramOp x (u + v) = lsGramOp x u + lsGramOp x v := by
  unfold lsGramOp
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eucDot_add_right, add_smul]

theorem lsGramOp_smul {m d : ℕ} (x : Fin m → Fin d → ℝ) (c : ℝ) (u : Fin d → ℝ) :
    lsGramOp x (c • u) = c • lsGramOp x u := by
  unfold lsGramOp
  rw [smul_comm c ((1 : ℝ) / (m : ℝ))]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eucDot_smul_right, mul_smul]

theorem eucDot_lsGramOp {m d : ℕ} (x : Fin m → Fin d → ℝ) (u v : Fin d → ℝ) :
    eucDot (lsGramOp x u) v = ((1 : ℝ) / (m : ℝ)) * ∑ i : Fin m, eucDot (x i) u * eucDot (x i) v := by
  unfold lsGramOp
  rw [eucDot_smul_left]
  congr 1
  unfold eucDot
  calc ∑ j : Fin d, (∑ i : Fin m, (∑ k : Fin d, x i k * u k) • x i) j * v j
      = ∑ j : Fin d, ∑ i : Fin m, (∑ k : Fin d, x i k * u k) * (x i j * v j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    _ = ∑ i : Fin m, ∑ j : Fin d, (∑ k : Fin d, x i k * u k) * (x i j * v j) := Finset.sum_comm
    _ = ∑ i : Fin m, (∑ k : Fin d, x i k * u k) * ∑ j : Fin d, x i j * v j := by
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

theorem lsGramOp_symm {m d : ℕ} (x : Fin m → Fin d → ℝ) (u v : Fin d → ℝ) :
    eucDot (lsGramOp x u) v = eucDot u (lsGramOp x v) := by
  rw [eucDot_lsGramOp, eucDot_comm u, eucDot_lsGramOp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Elementary Cauchy–Schwarz inequality for any symmetric positive semidefinite linear operator
restricted to a subspace `S ⊆ (Fin d → ℝ)`. -/
theorem psd_bilinear_cauchy_schwarz {d : ℕ} (S : Submodule ℝ (Fin d → ℝ))
    (H : (Fin d → ℝ) → (Fin d → ℝ))
    (hAdd : ∀ u ∈ S, ∀ v ∈ S, H (u + v) = H u + H v)
    (hSmul : ∀ c : ℝ, ∀ u ∈ S, H (c • u) = c • H u)
    (hSymm : ∀ u ∈ S, ∀ v ∈ S, eucDot (H u) v = eucDot u (H v))
    (hPsd : ∀ u ∈ S, 0 ≤ eucDot (H u) u)
    {u v : Fin d → ℝ} (hu : u ∈ S) (hv : v ∈ S) :
    (eucDot (H u) v) ^ 2 ≤ eucDot (H u) u * eucDot (H v) v := by
  let a : ℝ := eucDot (H v) v
  let b : ℝ := eucDot (H u) v
  let c : ℝ := eucDot (H u) u
  have ha : 0 ≤ a := hPsd v hv
  have hc : 0 ≤ c := hPsd u hu
  have hQuad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have hMem : u + t • v ∈ S := S.add_mem hu (S.smul_mem t hv)
    have hNN := hPsd (u + t • v) hMem
    rw [hAdd u hu (t • v) (S.smul_mem t hv), hSmul t v hv,
      eucDot_add_left, eucDot_add_right, eucDot_add_right,
      eucDot_smul_left, eucDot_smul_right, eucDot_smul_left, eucDot_smul_right,
      eucDot_comm (H v) u, ← hSymm u hu v hv] at hNN
    dsimp only [a, b, c]
    linarith
  rcases eq_or_lt_of_le ha with ha0 | haPos
  · have hb0 : b = 0 := by
      by_contra hne
      have hneg := hQuad (-(c + 1) / (2 * b))
      rw [← ha0, zero_mul, zero_add] at hneg
      have hEq : 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
        field_simp [h2b]
        ring
      linarith
    dsimp only [b] at hb0
    dsimp only [a] at ha0
    rw [hb0, ← ha0]
    norm_num
  · have hMin := hQuad (-b / a)
    have hEq : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b ^ 2 / a := by
      field_simp [haPos.ne']
      ring
    rw [hEq] at hMin
    have hMul := mul_le_mul_of_nonneg_left (by linarith : b ^ 2 / a ≤ c) haPos.le
    have hCancel : a * (b ^ 2 / a) = b ^ 2 := mul_div_cancel₀ _ haPos.ne'
    rw [hCancel] at hMul
    linarith

/-- **Genuine Least-Squares Gram Cocoercivity on the Feature Span (`least_squares_gram_cocoercive_on_span`):**
For `1 ≤ m`, nontrivial feature span `Submodule.span ℝ (Set.range x) ≠ ⊥`, and any minimum-norm
interpolant `wStar`, the finite-sample Gram operator admits strictly positive curvature bounds
`0 < μ ≤ L` such that `IsMuLCocoerciveOnSpan μ L x y wStar`. -/
theorem least_squares_gram_cocoercive_on_span {m d : ℕ} (hm : 1 ≤ m)
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (hNonBot : Submodule.span ℝ (Set.range x) ≠ ⊥)
    {wStar : Fin d → ℝ} (hInterp : Interpolates x y wStar)
    (hStarSpan : wStar ∈ Submodule.span ℝ (Set.range x)) :
    ∃ μ L : ℝ, 0 < μ ∧ μ ≤ L ∧ IsMuLCocoerciveOnSpan μ L x y wStar := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  let K := eucFeatureSpan x
  haveI : ProperSpace K := FiniteDimensional.proper ℝ K
  -- Find a unit vector in `K`.
  have hNonemptySphere : (Metric.sphere (0 : K) 1).Nonempty := by
    have hEx : ∃ u ∈ Submodule.span ℝ (Set.range x), u ≠ 0 := by
      by_contra hAll
      push Not at hAll
      apply hNonBot
      rw [Submodule.eq_bot_iff]
      exact hAll
    rcases hEx with ⟨u, huSpan, huNe⟩
    let v : K := ⟨WithLp.toLp 2 u, (mem_span_iff_toLp_mem x u).mp huSpan⟩
    have hvNe : v ≠ 0 := by
      intro hv0
      apply huNe
      have h1 : (v : EuclideanSpace ℝ (Fin d)) = 0 := congrArg Subtype.val hv0
      exact (WithLp.toLp_eq_zero 2).mp h1
    have hNormPos : 0 < ‖v‖ := norm_pos_iff.mpr hvNe
    refine ⟨(‖v‖⁻¹) • v, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hNormPos), inv_mul_cancel₀ hNormPos.ne']
  -- Define the continuous Rayleigh quotient `v ↦ ⟨G v, v⟩` on `K`.
  let qFun : K → ℝ := fun v =>
    ((1 : ℝ) / (m : ℝ)) *
      ∑ i : Fin m, (⟪(WithLp.toLp 2 (x i) : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫) ^ 2
  have hqEq : ∀ v : K, qFun v = eucDot (lsGramOp x (WithLp.ofLp v.1)) (WithLp.ofLp v.1) := by
    intro v
    dsimp only [qFun]
    rw [eucDot_lsGramOp]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdot := toLp_inner_eq_eucDot (x i) (WithLp.ofLp v.1)
    have hto : (WithLp.toLp 2 (WithLp.ofLp v.1) : EuclideanSpace ℝ (Fin d)) = v.1 := rfl
    rw [hto] at hdot
    rw [hdot, sq]
  have hqCont : Continuous qFun := by
    unfold qFun
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => ?_)
    exact (Continuous.inner continuous_const continuous_subtype_val).pow 2
  have hqPosUnit : ∀ v ∈ Metric.sphere (0 : K) 1, 0 < qFun v := by
    intro v hv
    have hvNorm : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hv
    have hNN : 0 ≤ qFun v := by
      unfold qFun
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    refine lt_of_le_of_ne hNN fun hZero => ?_
    have hSumZero : ∑ i : Fin m,
        (⟪(WithLp.toLp 2 (x i) : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫) ^ 2 = 0 := by
      have h1 : ((1 : ℝ) / (m : ℝ)) *
          ∑ i : Fin m, (⟪(WithLp.toLp 2 (x i) : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫) ^ 2 = 0 :=
        hZero.symm
      exact (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero hmPos.ne')
    have hEachZero : ∀ i : Fin m, eucDot (x i) (WithLp.ofLp v.1) = 0 := by
      intro i
      have hSq0 : (⟪(WithLp.toLp 2 (x i) : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hSumZero i (Finset.mem_univ i)
      have hIn0 : ⟪(WithLp.toLp 2 (x i) : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫ = 0 :=
        sq_eq_zero_iff.mp hSq0
      have hdot := toLp_inner_eq_eucDot (x i) (WithLp.ofLp v.1)
      have hto : (WithLp.toLp 2 (WithLp.ofLp v.1) : EuclideanSpace ℝ (Fin d)) = v.1 := rfl
      rw [hto] at hdot
      linarith
    have hOrth : IsOrthogonalTo (Set.range x) (WithLp.ofLp v.1) := by
      rintro _ ⟨i, rfl⟩
      rw [eucDot_comm]
      exact hEachZero i
    have hvSpan : WithLp.ofLp v.1 ∈ Submodule.span ℝ (Set.range x) :=
      (mem_span_iff_toLp_mem x (WithLp.ofLp v.1)).mpr v.2
    have hSelf0 : eucSqNorm (WithLp.ofLp v.1) = 0 := dot_zero_on_span x hOrth hvSpan
    have hNorm0 : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 0 := by
      have hEq := eucSpace_norm_eq_eucNorm (WithLp.ofLp v.1)
      have hto : (WithLp.toLp 2 (WithLp.ofLp v.1) : EuclideanSpace ℝ (Fin d)) = v.1 := rfl
      rw [hto] at hEq
      rw [hEq, eucNorm, hSelf0, Real.sqrt_zero]
    linarith
  have hCompact : IsCompact (Metric.sphere (0 : K) 1) := isCompact_sphere (0 : K) 1
  obtain ⟨vMin, hvMin, hIsMin⟩ := hCompact.exists_isMinOn hNonemptySphere hqCont.continuousOn
  obtain ⟨vMax, hvMax, hIsMax⟩ := hCompact.exists_isMaxOn hNonemptySphere hqCont.continuousOn
  let μ : ℝ := qFun vMin
  let L : ℝ := qFun vMax
  have hμPos : 0 < μ := hqPosUnit vMin hvMin
  have hμL : μ ≤ L := hIsMin hvMax
  -- Scale unit-sphere bounds to all vectors in `Submodule.span ℝ (Set.range x)`.
  have hRayleigh : ∀ e ∈ Submodule.span ℝ (Set.range x),
      μ * eucSqNorm e ≤ eucDot (lsGramOp x e) e ∧ eucDot (lsGramOp x e) e ≤ L * eucSqNorm e := by
    intro e heSpan
    by_cases he0 : e = 0
    · subst he0
      simp [eucSqNorm_zero, lsGramOp, eucDot_zero_right]
    · have hNormPos : 0 < eucNorm e := eucNorm_pos_of_ne_zero he0
      let u : Fin d → ℝ := (eucNorm e)⁻¹ • e
      have huSpan : u ∈ Submodule.span ℝ (Set.range x) := Submodule.smul_mem _ _ heSpan
      let v : K := ⟨WithLp.toLp 2 u, (mem_span_iff_toLp_mem x u).mp huSpan⟩
      have hvMem : v ∈ Metric.sphere (0 : K) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        change ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ = 1
        rw [eucSpace_norm_eq_eucNorm u]
        dsimp only [u]
        rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hNormPos), inv_mul_cancel₀ hNormPos.ne']
      have hMinLe : μ ≤ qFun v := hIsMin hvMem
      have hMaxGe : qFun v ≤ L := hIsMax hvMem
      have hqScale : eucDot (lsGramOp x e) e = eucSqNorm e * qFun v := by
        rw [hqEq v]
        change eucDot (lsGramOp x e) e = eucSqNorm e * eucDot (lsGramOp x u) u
        dsimp only [u]
        rw [lsGramOp_smul, eucDot_smul_left, eucDot_smul_right, ← eucNorm_sq e]
        field_simp [hNormPos.ne']
      rw [hqScale]
      constructor
      · have := mul_le_mul_of_nonneg_left hMinLe (eucSqNorm_nonneg e)
        linarith
      · have := mul_le_mul_of_nonneg_left hMaxGe (eucSqNorm_nonneg e)
        linarith
  -- Apply PSD Cauchy–Schwarz to `H e := lsGramOp x e - μ • e` on the feature span.
  let S := Submodule.span ℝ (Set.range x)
  let H : (Fin d → ℝ) → (Fin d → ℝ) := fun e => lsGramOp x e - μ • e
  have hHMem : ∀ e ∈ S, H e ∈ S := fun e he =>
    S.sub_mem (lsGramOp_mem_span x e) (S.smul_mem μ he)
  have hHAdd : ∀ u ∈ S, ∀ v ∈ S, H (u + v) = H u + H v := by
    intro u _ v _
    dsimp only [H]
    rw [lsGramOp_add, smul_add]
    abel
  have hHSmul : ∀ c : ℝ, ∀ u ∈ S, H (c • u) = c • H u := by
    intro c u _
    dsimp only [H]
    rw [lsGramOp_smul, smul_sub, smul_comm c μ u]
  have hHSymm : ∀ u ∈ S, ∀ v ∈ S, eucDot (H u) v = eucDot u (H v) := by
    intro u _ v _
    dsimp only [H]
    rw [eucDot_sub_left, eucDot_sub_right, lsGramOp_symm, eucDot_smul_left, eucDot_smul_right]
  have hHPsd : ∀ e ∈ S, 0 ≤ eucDot (H e) e := by
    intro e he
    dsimp only [H]
    rw [eucDot_sub_left, eucDot_smul_left]
    change 0 ≤ eucDot (lsGramOp x e) e - μ * eucSqNorm e
    linarith [(hRayleigh e he).1]
  have hHUpper : ∀ e ∈ S, eucDot (H e) e ≤ (L - μ) * eucSqNorm e := by
    intro e he
    dsimp only [H]
    rw [eucDot_sub_left, eucDot_smul_left]
    change eucDot (lsGramOp x e) e - μ * eucSqNorm e ≤ (L - μ) * eucSqNorm e
    linarith [(hRayleigh e he).2]
  have hCoco : IsMuLCocoerciveOnSpan μ L x y wStar := by
    intro w hwSpan
    let e : Fin d → ℝ := w - wStar
    have heSpan : e ∈ S := S.sub_mem hwSpan hStarSpan
    have hHNormSq : eucSqNorm (H e) ≤ (L - μ) * eucDot (H e) e := by
      rcases eq_or_lt_of_le (eucSqNorm_nonneg (H e)) with h0 | hPos
      · rw [← h0]
        exact mul_nonneg (by linarith) (hHPsd e heSpan)
      · have hCS := psd_bilinear_cauchy_schwarz S H hHAdd hHSmul hHSymm hHPsd heSpan (hHMem e heSpan)
        have hUp := hHUpper (H e) (hHMem e heSpan)
        have hStep : (eucSqNorm (H e)) ^ 2 ≤ eucDot (H e) e * ((L - μ) * eucSqNorm (H e)) := by
          change (eucDot (H e) (H e)) ^ 2 ≤ _
          exact le_trans hCS (mul_le_mul_of_nonneg_left hUp (hHPsd e heSpan))
        nlinarith
    have hInnerIneq : eucSqNorm (lsGramOp x e) + μ * L * eucSqNorm e ≤
        (L + μ) * eucDot (lsGramOp x e) e := by
      dsimp only [H] at hHNormSq
      rw [eucSqNorm_sub, eucDot_smul_right, eucSqNorm_smul, eucDot_sub_left, eucDot_smul_left]
        at hHNormSq
      change eucSqNorm (lsGramOp x e) - 2 * (μ * eucDot (lsGramOp x e) e) + μ ^ 2 * eucSqNorm e ≤
        (L - μ) * (eucDot (lsGramOp x e) e - μ * eucSqNorm e) at hHNormSq
      nlinarith
    rw [lsGrad_eq_lsGramOp_sub x y hInterp w]
    change eucNorm (lsGramOp x e - ((L + μ) / 2) • e) ≤ ((L - μ) / 2) * eucNorm e
    have hSqBound : eucSqNorm (lsGramOp x e - ((L + μ) / 2) • e) ≤
        (((L - μ) / 2) * eucNorm e) ^ 2 := by
      rw [eucSqNorm_sub, eucDot_smul_right, eucSqNorm_smul, mul_pow, eucNorm_sq]
      nlinarith
    have hRhsNN : 0 ≤ ((L - μ) / 2) * eucNorm e := mul_nonneg (by linarith) (eucNorm_nonneg e)
    have hSqrt := Real.sqrt_le_sqrt hSqBound
    rwa [Real.sqrt_sq hRhsNN] at hSqrt
  exact ⟨μ, L, hμPos, hμL, hCoco⟩

/-- Concrete non-vacuity witness on `x 0 = ![2, 1]`, `y 0 = 2`, `wStar = ![4/5, 2/5]`:
verifies `Interpolates`, `wStar ∈ span(range x)`, and exact `IsMuLCocoerciveOnSpan 5 5`. -/
theorem witness_2_1_gram_cocoercive :
    let x : Fin 1 → Fin 2 → ℝ := fun _ => ![2, 1]
    let y : Fin 1 → ℝ := fun _ => 2
    let wStar : Fin 2 → ℝ := ![4 / 5, 2 / 5]
    Interpolates x y wStar ∧
    wStar ∈ Submodule.span ℝ (Set.range x) ∧
    IsMuLCocoerciveOnSpan 5 5 x y wStar := by
  intro x y wStar
  have hInterp : Interpolates x y wStar := by
    intro i
    fin_cases i
    norm_num [x, y, wStar, eucDot, Fin.sum_univ_two]
  have hSpan : wStar ∈ Submodule.span ℝ (Set.range x) := by
    rw [Submodule.mem_span_range_iff_exists_fun ℝ]
    refine ⟨fun _ => (2 / 5 : ℝ), ?_⟩
    funext j
    fin_cases j <;> norm_num [x, wStar, Fin.sum_univ_one]
  have hCoco : IsMuLCocoerciveOnSpan 5 5 x y wStar := by
    intro w hwSpan
    rw [lsGrad_eq_lsGramOp_sub x y hInterp w]
    have heSpan : w - wStar ∈ Submodule.span ℝ (Set.range x) := Submodule.sub_mem _ hwSpan hSpan
    rw [Submodule.mem_span_range_iff_exists_fun ℝ] at heSpan
    rcases heSpan with ⟨c, hc⟩
    have hGramEq : lsGramOp x (w - wStar) = (5 : ℝ) • (w - wStar) := by
      rw [← hc]
      funext j
      fin_cases j <;>
        simp [lsGramOp, x, eucDot, Fin.sum_univ_two] <;> ring
    rw [hGramEq]
    have hZero : (5 : ℝ) • (w - wStar) - ((5 + 5) / 2 : ℝ) • (w - wStar) = 0 := by
      funext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    rw [hZero, eucNorm_zero]
    norm_num
  exact ⟨hInterp, hSpan, hCoco⟩

/-! ## 3. Gradient Descent Linear Convergence to Minimum-Norm Interpolant -/

/-- Starting in the feature span, every full-batch gradient descent iterate remains in the span. -/
theorem gdIter_mem_span {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (η : ℝ)
    {w₀ : Fin d → ℝ} (h0 : w₀ ∈ Submodule.span ℝ (Set.range x)) :
    ∀ t : ℕ, gdIter x y η w₀ t ∈ Submodule.span ℝ (Set.range x)
  | 0 => h0
  | t + 1 => by
      have ih := gdIter_mem_span x y η h0 t
      change gdIter x y η w₀ t - η • lsGrad x y (gdIter x y η w₀ t) ∈
        Submodule.span ℝ (Set.range x)
      refine Submodule.sub_mem _ ih (Submodule.smul_mem _ _ ?_)
      unfold lsGrad
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- One-step Euclidean contraction on the feature span with exact rate
`contractRate μ L η = max |1 - η * μ| |1 - η * L|`. -/
theorem cocoerciveOnSpan_one_step_contraction {m d : ℕ} {μ L η : ℝ} (hμL : μ ≤ L)
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) {wStar : Fin d → ℝ}
    (hcoco : IsMuLCocoerciveOnSpan μ L x y wStar)
    {w : Fin d → ℝ} (hw : w ∈ Submodule.span ℝ (Set.range x)) :
    eucNorm (gdStep x y η w - wStar) ≤ contractRate μ L η * eucNorm (w - wStar) := by
  let e : Fin d → ℝ := w - wStar
  let mid : ℝ := (L + μ) / 2
  let rad : ℝ := (L - μ) / 2
  have hdecomp : gdStep x y η w - wStar =
      (1 - η * mid) • e + (-η) • (lsGrad x y w - mid • e) := by
    funext i
    simp only [gdStep, e, mid, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have htri : eucNorm (gdStep x y η w - wStar) ≤
      |1 - η * mid| * eucNorm e + |η| * eucNorm (lsGrad x y w - mid • e) := by
    rw [hdecomp]
    calc eucNorm ((1 - η * mid) • e + (-η) • (lsGrad x y w - mid • e))
        ≤ eucNorm ((1 - η * mid) • e) + eucNorm ((-η) • (lsGrad x y w - mid • e)) :=
          eucNorm_add_le _ _
      _ = |1 - η * mid| * eucNorm e + |-η| * eucNorm (lsGrad x y w - mid • e) := by
          rw [eucNorm_smul, eucNorm_smul]
      _ = |1 - η * mid| * eucNorm e + |η| * eucNorm (lsGrad x y w - mid • e) := by
          rw [abs_neg]
  have hstep : eucNorm (gdStep x y η w - wStar) ≤ (|1 - η * mid| + |η| * rad) * eucNorm e := by
    have hc : |η| * eucNorm (lsGrad x y w - mid • e) ≤ |η| * (rad * eucNorm e) :=
      mul_le_mul_of_nonneg_left (hcoco w hw) (abs_nonneg η)
    linarith
  have hrate : |1 - η * mid| + |η| * rad = contractRate μ L η := by
    have hrad_nn : 0 ≤ rad := by dsimp only [rad]; linarith
    have hb_nn : 0 ≤ |η| * rad := mul_nonneg (abs_nonneg η) hrad_nn
    rw [abs_add_eq_max_abs (1 - η * mid) (|η| * rad) hb_nn]
    rcases le_total 0 η with hη | hη
    · rw [abs_of_nonneg hη]
      unfold contractRate
      have hplus : 1 - η * mid + η * rad = 1 - η * μ := by dsimp only [mid, rad]; ring
      have hminus : 1 - η * mid - η * rad = 1 - η * L := by dsimp only [mid, rad]; ring
      rw [hplus, hminus]
    · rw [abs_of_nonpos hη]
      unfold contractRate
      have hplus : 1 - η * mid + -η * rad = 1 - η * L := by dsimp only [mid, rad]; ring
      have hminus : 1 - η * mid - -η * rad = 1 - η * μ := by dsimp only [mid, rad]; ring
      rw [hplus, hminus, max_comm]
  rw [hrate] at hstep
  exact hstep

/-- **Gradient Descent Convergence to Minimum-Norm Interpolant (`gd_least_squares_converges_to_min_norm`):**
Given `Interpolates x y wStar`, `wStar ∈ span(range x)`, `w₀ ∈ span(range x)`,
`IsMuLCocoerciveOnSpan μ L x y wStar` with `0 < μ ≤ L`, and `0 < η < 2 / L`:
1. `wStar` is the minimum-norm interpolant,
2. at every step `t`, `eucNorm (gdIter x y η w₀ t - wStar) ≤ (max |1 - η * μ| |1 - η * L|) ^ t * eucNorm (w₀ - wStar)`,
3. `eucNorm (gdIter x y η w₀ t - wStar) → 0` as `t → ∞`. -/
theorem gd_least_squares_converges_to_min_norm {m d : ℕ}
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    {wStar w₀ : Fin d → ℝ} (hInterp : Interpolates x y wStar)
    (hStarSpan : wStar ∈ Submodule.span ℝ (Set.range x))
    (hInitSpan : w₀ ∈ Submodule.span ℝ (Set.range x))
    {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hcoco : IsMuLCocoerciveOnSpan μ L x y wStar)
    (hη0 : 0 < η) (hηL : η < 2 / L) :
    (∀ w : Fin d → ℝ, Interpolates x y w → eucNorm wStar ≤ eucNorm w) ∧
    (∀ t : ℕ, eucNorm (gdIter x y η w₀ t - wStar) ≤
      (max |1 - η * μ| |1 - η * L|) ^ t * eucNorm (w₀ - wStar)) ∧
    Filter.Tendsto (fun t : ℕ => eucNorm (gdIter x y η w₀ t - wStar)) Filter.atTop (nhds 0) := by
  have hMin : ∀ w : Fin d → ℝ, Interpolates x y w → eucNorm wStar ≤ eucNorm w :=
    (min_norm_interpolant_iff_in_span x y wStar hInterp).mpr hStarSpan
  have hRate : ∀ t : ℕ, eucNorm (gdIter x y η w₀ t - wStar) ≤
      (contractRate μ L η) ^ t * eucNorm (w₀ - wStar) := by
    intro t
    induction t with
    | zero =>
        simp [gdIter]
    | succ t ih =>
        have hMem : gdIter x y η w₀ t ∈ Submodule.span ℝ (Set.range x) :=
          gdIter_mem_span x y η hInitSpan t
        have hOne := cocoerciveOnSpan_one_step_contraction (η := η) hμL x y hcoco hMem
        have hqNN : 0 ≤ contractRate μ L η := contractRate_nonneg μ L η
        have hMul := mul_le_mul_of_nonneg_left ih hqNN
        change eucNorm (gdStep x y η (gdIter x y η w₀ t) - wStar) ≤ _
        calc eucNorm (gdStep x y η (gdIter x y η w₀ t) - wStar)
            ≤ contractRate μ L η * eucNorm (gdIter x y η w₀ t - wStar) := hOne
          _ ≤ contractRate μ L η * ((contractRate μ L η) ^ t * eucNorm (w₀ - wStar)) := hMul
          _ = (contractRate μ L η) ^ (t + 1) * eucNorm (w₀ - wStar) := by
              rw [pow_succ]; ring
  have hq := contractRate_lt_one hμ hμL hη0 hηL
  have hUpperTendsto :
      Filter.Tendsto (fun t : ℕ => (contractRate μ L η) ^ t * eucNorm (w₀ - wStar))
        Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).mul_const (eucNorm (w₀ - wStar))
  have hTendsto :
      Filter.Tendsto (fun t : ℕ => eucNorm (gdIter x y η w₀ t - wStar)) Filter.atTop (nhds 0) :=
    squeeze_zero (fun t => eucNorm_nonneg _) hRate hUpperTendsto
  exact ⟨hMin, hRate, hTendsto⟩

/-! ## 4. Two-Layer Diagonal Variational `ℓ₂`-to-`ℓ₁` Identity & Strict Separation -/

/-- **Two-Layer Diagonal Variational `ℓ₂`-to-`ℓ₁` Identity (`two_layer_variational_l2_equals_l1_norm`):**
For every effective linear predictor `β : Fin d → ℝ`, the minimum of `(1/2) * (‖u‖₂² + ‖v‖₂²)`
over all diagonal two-layer factorizations `u ⊙ v = β` equals `l1Norm β = ∑ i, |β i|`, attained by
`u_i = √|β_i|`, `v_i = sgn(β_i) √|β_i|`. (Variational equivalence only; does not claim trajectory
convergence of nonlinear GD.) -/
theorem two_layer_variational_l2_equals_l1_norm {d : ℕ} (β : Fin d → ℝ) :
    (∀ u v : Fin d → ℝ, hadamard u v = β →
      l1Norm β ≤ (1 / 2 : ℝ) * (eucNorm u ^ 2 + eucNorm v ^ 2)) ∧
    (∃ u v : Fin d → ℝ, hadamard u v = β ∧
      (1 / 2 : ℝ) * (eucNorm u ^ 2 + eucNorm v ^ 2) = l1Norm β) ∧
    IsGLB
      { r : ℝ | ∃ u v : Fin d → ℝ, hadamard u v = β ∧
          r = (1 / 2 : ℝ) * (eucNorm u ^ 2 + eucNorm v ^ 2) }
      (l1Norm β) := by
  have hLower : ∀ u v : Fin d → ℝ, hadamard u v = β →
      l1Norm β ≤ (1 / 2 : ℝ) * (eucNorm u ^ 2 + eucNorm v ^ 2) := by
    intro u v huv
    rw [eucNorm_sq u, eucNorm_sq v]
    unfold l1Norm eucSqNorm eucDot
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : u i * v i = β i := congrFun huv i
    rw [← hi, abs_mul]
    have hSq : 0 ≤ (|u i| - |v i|) ^ 2 := sq_nonneg _
    have hu2 : |u i| ^ 2 = u i * u i := by rw [sq_abs, sq]
    have hv2 : |v i| ^ 2 = v i * v i := by rw [sq_abs, sq]
    nlinarith
  let uStar : Fin d → ℝ := fun i => Real.sqrt |β i|
  let vStar : Fin d → ℝ := fun i => if 0 ≤ β i then Real.sqrt |β i| else -Real.sqrt |β i|
  have hHad : hadamard uStar vStar = β := by
    funext i
    dsimp only [hadamard, uStar, vStar]
    by_cases hbi : 0 ≤ β i
    · rw [if_pos hbi, Real.mul_self_sqrt (abs_nonneg _), abs_of_nonneg hbi]
    · rw [if_neg hbi, mul_neg, Real.mul_self_sqrt (abs_nonneg _), abs_of_neg (lt_of_not_ge hbi),
        neg_neg]
  have hAtt : (1 / 2 : ℝ) * (eucNorm uStar ^ 2 + eucNorm vStar ^ 2) = l1Norm β := by
    rw [eucNorm_sq uStar, eucNorm_sq vStar]
    unfold l1Norm eucSqNorm eucDot
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [uStar, vStar]
    have hSq : Real.sqrt |β i| * Real.sqrt |β i| = |β i| := Real.mul_self_sqrt (abs_nonneg _)
    split_ifs <;> nlinarith [hSq]
  have hGLB : IsGLB
      { r : ℝ | ∃ u v : Fin d → ℝ, hadamard u v = β ∧
          r = (1 / 2 : ℝ) * (eucNorm u ^ 2 + eucNorm v ^ 2) }
      (l1Norm β) := by
    constructor
    · rintro r ⟨u, v, huv, rfl⟩
      exact hLower u v huv
    · intro B hB
      exact hB ⟨uStar, vStar, hHad, hAtt.symm⟩
  exact ⟨hLower, ⟨uStar, vStar, hHad, hAtt⟩, hGLB⟩

/-- **Strict Separation Between Minimum-`ℓ₂` and Minimum-`ℓ₁` Interpolants (`linear_l2_vs_twolayer_l1_strict_separation`):**
On `x 0 = ![2, 1], y 0 = 2`, the unique min-`ℓ₂` interpolant `![4/5, 2/5]` strictly differs from
the unique min-`ℓ₁` interpolant `![1, 0]`, with strictly smaller `ℓ₂` norm (`2/√5 < 1`) and
strictly larger `ℓ₁` norm (`6/5 > 1`). -/
theorem linear_l2_vs_twolayer_l1_strict_separation :
    let x : Fin 1 → Fin 2 → ℝ := fun _ => ![2, 1]
    let y : Fin 1 → ℝ := fun _ => 2
    let wL2 : Fin 2 → ℝ := ![4 / 5, 2 / 5]
    let wL1 : Fin 2 → ℝ := ![1, 0]
    Interpolates x y wL2 ∧
    (∀ w : Fin 2 → ℝ, Interpolates x y w →
      eucNorm wL2 ≤ eucNorm w ∧ (eucNorm w = eucNorm wL2 → w = wL2)) ∧
    Interpolates x y wL1 ∧
    (∀ w : Fin 2 → ℝ, Interpolates x y w →
      l1Norm wL1 ≤ l1Norm w ∧ (l1Norm w = l1Norm wL1 → w = wL1)) ∧
    wL2 ≠ wL1 ∧
    eucNorm wL2 < eucNorm wL1 ∧
    l1Norm wL1 < l1Norm wL2 := by
  intro x y wL2 wL1
  have hW2 := witness_2_1_gram_cocoercive
  have hInterpL2 : Interpolates x y wL2 := hW2.1
  have hSpanL2 : wL2 ∈ Submodule.span ℝ (Set.range x) := hW2.2.1
  have hL2Min : ∀ w : Fin 2 → ℝ, Interpolates x y w →
      eucNorm wL2 ≤ eucNorm w ∧ (eucNorm w = eucNorm wL2 → w = wL2) := by
    intro w hw
    have hLe : eucNorm wL2 ≤ eucNorm w :=
      (min_norm_interpolant_iff_in_span x y wL2 hInterpL2).mpr hSpanL2 w hw
    refine ⟨hLe, fun hEq => ?_⟩
    have hOrth : IsOrthogonalTo (Set.range x) (w - wL2) := by
      rintro _ ⟨i, rfl⟩
      rw [eucDot_comm, eucDot_sub_right, hw i, hInterpL2 i, sub_self]
    have hDot0 : eucDot (w - wL2) wL2 = 0 := dot_zero_on_span x hOrth hSpanL2
    have hDecomp : w = wL2 + (w - wL2) := by abel
    have hSq : eucSqNorm w = eucSqNorm wL2 + eucSqNorm (w - wL2) := by
      conv_lhs => rw [hDecomp]
      rw [eucSqNorm_add, eucDot_comm wL2 (w - wL2), hDot0]
      ring
    have hSqEq : eucSqNorm w = eucSqNorm wL2 := by
      rw [← eucNorm_sq w, ← eucNorm_sq wL2, hEq]
    have hDiff0 : eucSqNorm (w - wL2) = 0 := by linarith
    exact sub_eq_zero.mp ((eucSqNorm_eq_zero_iff (w - wL2)).mp hDiff0)
  have hInterpL1 : Interpolates x y wL1 := by
    intro i
    fin_cases i
    norm_num [x, y, wL1, eucDot, Fin.sum_univ_two]
  have hL1Val : l1Norm wL1 = 1 := by
    norm_num [l1Norm, wL1, Fin.sum_univ_two]
  have hL1OfL2 : l1Norm wL2 = 6 / 5 := by
    norm_num [l1Norm, wL2, Fin.sum_univ_two]
  have hL1Min : ∀ w : Fin 2 → ℝ, Interpolates x y w →
      l1Norm wL1 ≤ l1Norm w ∧ (l1Norm w = l1Norm wL1 → w = wL1) := by
    intro w hw
    have hLin : 2 * w 0 + w 1 = 2 := by
      have h0 := hw 0
      simpa [x, y, eucDot, Fin.sum_univ_two] using h0
    have hNormW : l1Norm w = |w 0| + |w 1| := by
      simp [l1Norm, Fin.sum_univ_two]
    have hLower : 1 ≤ |w 0| + |w 1| := by
      have h1 : 2 ≤ 2 * |w 0| + |w 1| := by
        have ha : 2 * w 0 ≤ 2 * |w 0| := by linarith [le_abs_self (w 0)]
        have hb : w 1 ≤ |w 1| := le_abs_self (w 1)
        linarith
      linarith [abs_nonneg (w 1)]
    refine ⟨by rw [hL1Val, hNormW]; exact hLower, fun hEq => ?_⟩
    rw [hL1Val, hNormW] at hEq
    have hw1Zero : w 1 = 0 := by
      have h1 : 2 * w 0 ≤ 2 * |w 0| := by linarith [le_abs_self (w 0)]
      have h2 : w 1 ≤ |w 1| := le_abs_self (w 1)
      have hAbs1Zero : |w 1| ≤ 0 := by linarith
      exact abs_eq_zero.mp (le_antisymm hAbs1Zero (abs_nonneg _))
    have hw0One : w 0 = 1 := by linarith
    funext j
    fin_cases j
    · simpa [wL1] using hw0One
    · simpa [wL1] using hw1Zero
  have hNe : wL2 ≠ wL1 := by
    intro hEq
    have h0 := congrFun hEq 0
    norm_num [wL2, wL1] at h0
  have hEucLt : eucNorm wL2 < eucNorm wL1 := by
    have hSq2 : eucSqNorm wL2 = 4 / 5 := by
      norm_num [eucSqNorm, eucDot, wL2, Fin.sum_univ_two]
    have hSq1 : eucSqNorm wL1 = 1 := by
      norm_num [eucSqNorm, eucDot, wL1, Fin.sum_univ_two]
    unfold eucNorm
    rw [hSq2, hSq1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hL1Lt : l1Norm wL1 < l1Norm wL2 := by linarith
  exact ⟨hInterpL2, hL2Min, hInterpL1, hL1Min, hNe, hEucLt, hL1Lt⟩

/-! ## 5. Wall D — Off-Span Initialization Defeats Minimum-Norm Convergence -/

/-- **Wall D (`off_span_init_defeats_min_norm`):**
Directly invokes `ProbabilisticLearning.UpdatesKeepFree.trajectory_keeps_orthogonal`: if
`w₀ = w_par + w_perp` with `w_par ∈ span(range x)`, `IsOrthogonalTo (Set.range x) w_perp`, and
`w_perp ≠ 0`, then full-batch least-squares GD preserves the orthogonal projection
`eucDot w_perp (w_t) = eucDot w_perp w₀` at every step, keeping `w_t` permanently separated from
every `wStar ∈ span(range x)` by at least `eucNorm w_perp > 0`. -/
theorem off_span_init_defeats_min_norm {m d : ℕ}
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (η : ℝ)
    {w₀ w_par w_perp wStar : Fin d → ℝ}
    (hDecomp : w₀ = w_par + w_perp)
    (hParSpan : w_par ∈ Submodule.span ℝ (Set.range x))
    (hPerpOrth : IsOrthogonalTo (Set.range x) w_perp)
    (hPerpNe : w_perp ≠ 0)
    (hStarSpan : wStar ∈ Submodule.span ℝ (Set.range x)) :
    0 < eucNorm w_perp ∧
    (∀ t : ℕ, eucDot w_perp (gdIter x y η w₀ t) = eucDot w_perp w₀) ∧
    (∀ t : ℕ, eucNorm w_perp ≤ eucNorm (gdIter x y η w₀ t - wStar)) ∧
    ¬ Filter.Tendsto (fun t : ℕ => eucNorm (gdIter x y η w₀ t - wStar)) Filter.atTop (nhds 0) := by
  have hPerpPos : 0 < eucNorm w_perp := eucNorm_pos_of_ne_zero hPerpNe
  have hStepForm : ∀ t : ℕ,
      gdIter x y η w₀ (t + 1) =
        gdIter x y η w₀ t -
          ∑ i ∈ (Finset.univ : Finset (Fin m)),
            ((η * ((1 : ℝ) / (m : ℝ))) * (eucDot (x i) (gdIter x y η w₀ t) - y i)) • x i := by
    intro t
    change gdIter x y η w₀ t - η • lsGrad x y (gdIter x y η w₀ t) = _
    unfold lsGrad
    congr 1
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  have hKeep : ∀ t : ℕ, eucDot w_perp (gdIter x y η w₀ t) = eucDot w_perp w₀ := fun t =>
    trajectory_keeps_orthogonal x (fun _ => Finset.univ)
      (fun _ w i => (η * ((1 : ℝ) / (m : ℝ))) * (eucDot (x i) w - y i))
      (gdIter x y η w₀) hStepForm w_perp hPerpOrth t
  have hInitDot : eucDot w_perp w₀ = eucSqNorm w_perp := by
    rw [hDecomp, eucDot_add_right, dot_zero_on_span x hPerpOrth hParSpan, zero_add]
    rfl
  have hBound : ∀ t : ℕ, eucNorm w_perp ≤ eucNorm (gdIter x y η w₀ t - wStar) := by
    intro t
    have hDotEq : eucDot w_perp (gdIter x y η w₀ t - wStar) = eucNorm w_perp ^ 2 := by
      rw [eucDot_sub_right, hKeep t, hInitDot, dot_zero_on_span x hPerpOrth hStarSpan, sub_zero,
        eucNorm_sq]
    have hCS := eucDot_le_mul_eucNorm w_perp (gdIter x y η w₀ t - wStar)
    rw [hDotEq] at hCS
    nlinarith
  have hNoConv :
      ¬ Filter.Tendsto (fun t : ℕ => eucNorm (gdIter x y η w₀ t - wStar)) Filter.atTop (nhds 0) := by
    intro hTend
    have hLe0 : eucNorm w_perp ≤ 0 :=
      ge_of_tendsto' hTend hBound
    linarith
  exact ⟨hPerpPos, hKeep, hBound, hNoConv⟩

end StatisticalLearningBounds.ImplicitBias
