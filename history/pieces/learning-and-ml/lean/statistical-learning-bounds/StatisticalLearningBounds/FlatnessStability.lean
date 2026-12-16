import Representation
import RealDynamics.FrobeniusResidual
import StatisticalLearningBounds.ImplicitBias
import Mathlib.Tactic

/-!
# Edge-of-Stability, Nonconvex Hyperbola Flatness Filtering, Label-Noise SGD, & Non-Normal Kickout (`StatisticalLearningBounds.FlatnessStability`)

Frontier F1 / SLB2 Pillar H + Wall H. Folds discrete linear stability, nonconvex zero-loss
manifold flatness filtering, label-noise SGD tightening, and non-normal transient escape onto
`Becoming.Representation.rate` and `Becoming.Representation.nonnormal_damped_transient_amplification_wall`.

## Main Results

1. **Exact `2 / η` Spectral Flatness Threshold (`gd_error_step_rate_eq_abs`,
   `gd_linear_stability_iff_curvature_lt_two_div_eta`, `sharp_mode_escapes_above_two_div_eta`):**
   - Evaluates the scalar multiplier rate `Becoming.Representation.rate r = |r|`.
   - Proves `Becoming.Representation.rate (1 - η * lam) < 1 ↔ lam < 2 / η` for `0 < η`, `0 < lam`,
     and shows that every mode with `2 / η < lam` satisfies `1 < rate (1 - η * lam)` and escapes
     every bound `K` via `Becoming.Representation.unbounded_of_one_lt`.

2. **Nonconvex Two-Layer Hyperbola Zero-Loss Manifold Flatness Filter
   (`hyperbola_normal_curvature_eq`, `hyperbola_flatness_stability_iff`,
   `sharp_unbalanced_interpolants_ejected`, `balanced_flat_minimum_unique_widest_eta`):**
   - On `hyperLoss u v = (1 / 2) * (u * v - 1) ^ 2` along `u = α, v = α⁻¹` (`α > 0`), verifies
     via `HasDerivAt` and the explicit `2 × 2` Hessian `hyperHessian` that the unit normal
     `hyperNormal α` is an eigenvector with eigenvalue `hyperCurvature α = α ^ 2 + α ^ (-2)` and
     the tangent `(α, -α⁻¹)` lies in the kernel (`0` curvature).
   - Proves `2 ≤ hyperCurvature α` with equality iff `α = 1`, characterizes linear stability by
     `hyperCurvature α < 2 / η`, proves both large-`α` and small-`α` tails are ejected for every
     `0 < η < 1`, and proves `(1, 1)` is the unique zero-loss point stable across all `0 < η < 1`.

3. **Label-Noise SGD Strictly Tighter Flatness Bound (`label_noise_sgd_stability_iff`,
   `label_noise_strictly_tightens_flatness_bound`):**
   - Proves `(1 - η * lam) ^ 2 + η ^ 2 * σ ^ 2 * lam ^ 2 < 1 ↔ lam < 2 / (η * (1 + σ ^ 2))`,
     strictly tighter than `2 / η`, exhibiting intermediate curvatures stable under GD yet
     divergent in second moment under label-noise SGD.

4. **Wall H — Non-Normal Transient Basin-Escape Wall
   (`nonnormal_flat_minimum_transient_kickout_wall`):**
   - Directly invokes `Becoming.Representation.nonnormal_damped_transient_amplification_wall K hK`:
     a system with `rate M = 1 / 2 < 1` and asymptotic decay `‖dampedWeb (1 / 2) S _ t‖ → 0`
     nonetheless reaches step-1 norm `1 / 2 + K > K`, escaping every ball of radius `R ≤ K`.
-/

namespace StatisticalLearningBounds.FlatnessStability

open Becoming.Representation PassThrough Filter
open scoped BigOperators

/-! ## 1. Exact `2 / η` Spectral Flatness Threshold -/

/-- Exact spectral rate of a scalar error multiplier `r : ℝ`. -/
theorem gd_error_step_rate_eq_abs (r : ℝ) :
    Becoming.Representation.rate r = |r| :=
  Becoming.Representation.rate_real r

/-- Linear gradient-descent error stability threshold `2 / η` for positive curvature `lam > 0`
and step size `η > 0`. -/
theorem gd_linear_stability_iff_curvature_lt_two_div_eta {η lam : ℝ}
    (hη : 0 < η) (hLam : 0 < lam) :
    Becoming.Representation.rate (1 - η * lam) < 1 ↔ lam < 2 / η := by
  rw [gd_error_step_rate_eq_abs, abs_lt]
  have hPos : 0 < η * lam := mul_pos hη hLam
  constructor
  · intro h
    rw [lt_div_iff₀ hη]
    linarith [h.1, mul_comm lam η]
  · intro h
    have hMul : η * lam < 2 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hη).mp h
    constructor <;> linarith

/-- Equivalence between asymptotic error decay and `lam < 2 / η`. -/
theorem gd_error_vanishes_iff_curvature_lt_two_div_eta {η lam : ℝ}
    (hη : 0 < η) (hLam : 0 < lam) :
    Tendsto (fun t : ℕ => ‖(1 - η * lam) ^ t‖) atTop (nhds 0) ↔ lam < 2 / η :=
  (Becoming.Representation.vanishes_iff (1 - η * lam)).trans
    (gd_linear_stability_iff_curvature_lt_two_div_eta hη hLam)

/-- Any curvature strictly exceeding `2 / η` has spectral rate `> 1` and escapes every bound `K`
via `Becoming.Representation.unbounded_of_one_lt`. -/
theorem sharp_mode_escapes_above_two_div_eta {η lam : ℝ}
    (hη : 0 < η) (hSharp : 2 / η < lam) :
    1 < Becoming.Representation.rate (1 - η * lam) ∧
    ∀ K : ℝ, ∃ t : ℕ, K < |(1 - η * lam) ^ t| := by
  have hMul : 2 < η * lam := by
    have hDiv : 2 < lam * η := (div_lt_iff₀ hη).mp hSharp
    linarith [mul_comm lam η]
  have hRate : 1 < Becoming.Representation.rate (1 - η * lam) := by
    rw [gd_error_step_rate_eq_abs, abs_of_neg (by linarith)]
    linarith
  refine ⟨hRate, fun K => ?_⟩
  obtain ⟨t, ht⟩ := Becoming.Representation.unbounded_of_one_lt hRate K
  exact ⟨t, by simpa [Real.norm_eq_abs] using ht⟩

/-! ## 2. Nonconvex Two-Layer Hyperbola Zero-Loss Manifold Flatness Filter -/

/-- Two-layer scalar factorization squared loss `L(u, v) = (1 / 2) * (u * v - 1) ^ 2`. -/
noncomputable def hyperLoss (u v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u * v - 1) ^ 2

/-- Normal curvature `α ^ 2 + α ^ (-2)` along the zero-loss manifold `(α, α⁻¹)`. -/
noncomputable def hyperCurvature (α : ℝ) : ℝ :=
  α ^ 2 + α ^ (-2 : ℤ)

/-- Unit normal vector to the zero-loss hyperbola `u * v = 1` at `(α, α⁻¹)`. -/
noncomputable def hyperNormal (α : ℝ) : Fin 2 → ℝ :=
  (Real.sqrt (hyperCurvature α))⁻¹ • ![α⁻¹, α]

/-- Tangent vector `(α, -α⁻¹)` to the zero-loss hyperbola `u * v = 1` at `(α, α⁻¹)`. -/
noncomputable def hyperTangent (α : ℝ) : Fin 2 → ℝ :=
  ![α, -α⁻¹]

/-- Explicit `2 × 2` Hessian matrix of `hyperLoss` at `(u, v)`. -/
noncomputable def hyperHessian (u v : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![v ^ 2, 2 * u * v - 1], ![2 * u * v - 1, u ^ 2]]

/-- Every point `(α, α⁻¹)` with `α ≠ 0` achieves exact zero loss. -/
theorem hyperLoss_zero_on_manifold {α : ℝ} (hα : α ≠ 0) :
    hyperLoss α α⁻¹ = 0 := by
  simp [hyperLoss, mul_inv_cancel₀ hα]

/-- Explicit reciprocal-square form `α ^ 2 + (α ^ 2)⁻¹` of `hyperCurvature α`. -/
theorem hyperCurvature_eq_add_inv_sq (α : ℝ) :
    hyperCurvature α = α ^ 2 + (α ^ 2)⁻¹ := by
  unfold hyperCurvature
  rw [show (-2 : ℤ) = Int.negSucc 1 by rfl, zpow_negSucc]

/-- Along the zero-loss hyperbola (`α > 0`), normal curvature satisfies `2 ≤ hyperCurvature α`,
with equality `hyperCurvature α = 2` if and only if `α = 1`. -/
theorem hyperCurvature_ge_two {α : ℝ} (hα : 0 < α) :
    2 ≤ hyperCurvature α ∧ (hyperCurvature α = 2 ↔ α = 1) := by
  have hNe : α ≠ 0 := hα.ne'
  have hCurv : hyperCurvature α = α ^ 2 + (α ^ 2)⁻¹ := hyperCurvature_eq_add_inv_sq α
  have hDiffSq : hyperCurvature α - 2 = (α - α⁻¹) ^ 2 := by
    rw [hCurv]
    field_simp [hNe]
    ring
  refine ⟨by linarith [sq_nonneg (α - α⁻¹)], ?_⟩
  constructor
  · intro hEq
    have hSq0 : (α - α⁻¹) ^ 2 = 0 := by linarith
    have hInv : α = α⁻¹ := sub_eq_zero.mp (sq_eq_zero_iff.mp hSq0)
    have hMul1 : α ^ 2 = 1 := by
      calc α ^ 2 = α * α := sq α
        _ = α * α⁻¹ := by rw [← hInv]
        _ = 1 := mul_inv_cancel₀ hNe
    have hFac : (α - 1) * (α + 1) = 0 := by
      calc (α - 1) * (α + 1) = α ^ 2 - 1 := by ring
        _ = 0 := by linarith
    have hSub : α - 1 = 0 := (mul_eq_zero.mp hFac).resolve_right (by linarith)
    linarith
  · rintro rfl
    rw [hyperCurvature_eq_add_inv_sq]
    norm_num

/-- Normal curvature along the zero-loss manifold (`α > 0`) is strictly positive. -/
theorem hyperCurvature_pos {α : ℝ} (hα : 0 < α) :
    0 < hyperCurvature α :=
  lt_of_lt_of_le (by norm_num) (hyperCurvature_ge_two hα).1

/-- `hyperNormal α` has Euclidean norm `1` for every `α > 0`. -/
theorem hyperNormal_unit {α : ℝ} (hα : 0 < α) :
    eucNorm (hyperNormal α) = 1 := by
  have hC : 0 < hyperCurvature α := hyperCurvature_pos hα
  have hSqrtPos : 0 < Real.sqrt (hyperCurvature α) := Real.sqrt_pos.mpr hC
  have hSq : eucSqNorm ![α⁻¹, α] = hyperCurvature α := by
    simp only [eucSqNorm, eucDot, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hyperCurvature_eq_add_inv_sq]
    field_simp [hα.ne']
    ring
  have hNormVec : eucNorm ![α⁻¹, α] = Real.sqrt (hyperCurvature α) := by
    unfold eucNorm
    rw [hSq]
  unfold hyperNormal
  rw [eucNorm_smul, hNormVec, abs_of_pos (inv_pos.mpr hSqrtPos), inv_mul_cancel₀ hSqrtPos.ne']

/-- `hyperNormal α` is orthogonal to the tangent vector `hyperTangent α`. -/
theorem hyperNormal_orth_hyperTangent {α : ℝ} (hα : 0 < α) :
    eucDot (hyperNormal α) (hyperTangent α) = 0 := by
  unfold hyperNormal hyperTangent
  rw [eucDot_smul_left]
  simp only [eucDot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [inv_mul_cancel₀ hα.ne', mul_neg, mul_inv_cancel₀ hα.ne']
  ring

/-- Second directional derivative of `hyperLoss` at `(α, α⁻¹)` along any direction `d` equals the
Hessian quadratic form `eucDot d (matVec (hyperHessian α α⁻¹) d)`. -/
theorem hyperbola_second_dir_deriv {α : ℝ} (hα : 0 < α) (d : Fin 2 → ℝ) :
    ∃ γ' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun s => hyperLoss (α + s * d 0) (α⁻¹ + s * d 1)) (γ' t) t) ∧
      HasDerivAt γ' (eucDot d (matVec (hyperHessian α α⁻¹) d)) 0 := by
  let r : ℝ → ℝ := fun t => (α + t * d 0) * (α⁻¹ + t * d 1) - 1
  let dr : ℝ → ℝ := fun t => d 0 * (α⁻¹ + t * d 1) + (α + t * d 0) * d 1
  have hrDeriv : ∀ t : ℝ, HasDerivAt r (dr t) t := fun t => by
    have hu : HasDerivAt (fun s => α + s * d 0) (d 0) t :=
      (hasDerivAt_mul_const (d 0)).const_add α
    have hv : HasDerivAt (fun s => α⁻¹ + s * d 1) (d 1) t :=
      (hasDerivAt_mul_const (d 1)).const_add α⁻¹
    exact (hu.fun_mul hv).sub_const 1
  refine ⟨fun t => r t * dr t, fun t => ?_, ?_⟩
  · have hPow : HasDerivAt (fun s => (1 / 2 : ℝ) * (r s) ^ 2)
        ((1 / 2 : ℝ) * (2 * (r t) ^ (2 - 1) * dr t)) t :=
      ((hrDeriv t).fun_pow 2).const_mul (1 / 2 : ℝ)
    convert hPow using 1
    simp only [Nat.reduceSub, pow_one]
    ring
  · have hdr : HasDerivAt dr (2 * d 0 * d 1) 0 := by
      have hLin : HasDerivAt (fun s => (d 0 * α⁻¹ + α * d 1) + s * (2 * d 0 * d 1))
          (2 * d 0 * d 1) 0 :=
        (hasDerivAt_mul_const (2 * d 0 * d 1)).const_add (d 0 * α⁻¹ + α * d 1)
      have hEq : (fun s => (d 0 * α⁻¹ + α * d 1) + s * (2 * d 0 * d 1)) = dr := by
        funext s
        dsimp [dr]
        ring
      rwa [hEq] at hLin
    have hProd := (hrDeriv 0).fun_mul hdr
    have hrZero : r 0 = 0 := by simp [r, mul_inv_cancel₀ hα.ne']
    have hQuad : eucDot d (matVec (hyperHessian α α⁻¹) d) =
        dr 0 * dr 0 + r 0 * (2 * d 0 * d 1) := by
      rw [hrZero]
      simp only [dr, hyperHessian, matVec, matRow, eucDot, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hα.ne']
      ring
    rwa [hQuad]

/-- Hessian eigenstructure along the zero-loss hyperbola (`α > 0`): `hyperNormal α` is a unit
normal eigenvector of `hyperHessian α α⁻¹` with eigenvalue and second directional derivative
`hyperCurvature α`, while `hyperTangent α` lies in the kernel with curvature `0`. -/
theorem hyperbola_normal_curvature_eq {α : ℝ} (hα : 0 < α) :
    hyperLoss α α⁻¹ = 0 ∧
    eucNorm (hyperNormal α) = 1 ∧
    eucDot (hyperNormal α) (hyperTangent α) = 0 ∧
    matVec (hyperHessian α α⁻¹) (hyperNormal α) = hyperCurvature α • hyperNormal α ∧
    eucDot (hyperNormal α) (matVec (hyperHessian α α⁻¹) (hyperNormal α)) = hyperCurvature α ∧
    matVec (hyperHessian α α⁻¹) (hyperTangent α) = 0 ∧
    eucDot (hyperTangent α) (matVec (hyperHessian α α⁻¹) (hyperTangent α)) = 0 ∧
    (∃ γ' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s => hyperLoss (α + s * hyperNormal α 0) (α⁻¹ + s * hyperNormal α 1)) (γ' t) t) ∧
      HasDerivAt γ' (hyperCurvature α) 0) ∧
    (∃ γ' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s => hyperLoss (α + s * hyperTangent α 0) (α⁻¹ + s * hyperTangent α 1)) (γ' t) t) ∧
      HasDerivAt γ' 0 0) := by
  have hSqrtNe : Real.sqrt (hyperCurvature α) ≠ 0 :=
    (Real.sqrt_pos.mpr (hyperCurvature_pos hα)).ne'
  have hEig : matVec (hyperHessian α α⁻¹) (hyperNormal α) =
      hyperCurvature α • hyperNormal α := by
    funext i
    fin_cases i
    · change matVec (hyperHessian α α⁻¹) (hyperNormal α) 0 =
        (hyperCurvature α • hyperNormal α) 0
      simp only [hyperHessian, hyperNormal, matVec, matRow, eucDot, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hyperCurvature_eq_add_inv_sq]
      field_simp [hα.ne', hSqrtNe]
      ring
    · change matVec (hyperHessian α α⁻¹) (hyperNormal α) 1 =
        (hyperCurvature α • hyperNormal α) 1
      simp only [hyperHessian, hyperNormal, matVec, matRow, eucDot, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hyperCurvature_eq_add_inv_sq]
      field_simp [hα.ne', hSqrtNe]
      ring
  have hQuadNorm :
      eucDot (hyperNormal α) (matVec (hyperHessian α α⁻¹) (hyperNormal α)) = hyperCurvature α := by
    rw [hEig, eucDot_smul_right]
    change hyperCurvature α * eucSqNorm (hyperNormal α) = hyperCurvature α
    rw [← eucNorm_sq, hyperNormal_unit hα]
    ring
  have hKer : matVec (hyperHessian α α⁻¹) (hyperTangent α) = 0 := by
    funext i
    fin_cases i
    · change matVec (hyperHessian α α⁻¹) (hyperTangent α) 0 = (0 : Fin 2 → ℝ) 0
      simp only [hyperHessian, hyperTangent, matVec, matRow, eucDot, Fin.sum_univ_two,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hα.ne']
      ring
    · change matVec (hyperHessian α α⁻¹) (hyperTangent α) 1 = (0 : Fin 2 → ℝ) 1
      simp only [hyperHessian, hyperTangent, matVec, matRow, eucDot, Fin.sum_univ_two,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hα.ne']
      ring
  have hQuadTan :
      eucDot (hyperTangent α) (matVec (hyperHessian α α⁻¹) (hyperTangent α)) = 0 := by
    rw [hKer, eucDot_zero_right]
  refine ⟨hyperLoss_zero_on_manifold hα.ne', hyperNormal_unit hα,
    hyperNormal_orth_hyperTangent hα, hEig, hQuadNorm, hKer, hQuadTan, ?_, ?_⟩
  · obtain ⟨γ', h1, h2⟩ := hyperbola_second_dir_deriv hα (hyperNormal α)
    exact ⟨γ', h1, hQuadNorm ▸ h2⟩
  · obtain ⟨γ', h1, h2⟩ := hyperbola_second_dir_deriv hα (hyperTangent α)
    exact ⟨γ', h1, hQuadTan ▸ h2⟩

/-- Linear normal stability at `(α, α⁻¹)` on the zero-loss hyperbola holds if and only if
`hyperCurvature α < 2 / η`. -/
theorem hyperbola_flatness_stability_iff {η α : ℝ} (hη : 0 < η) (hα : 0 < α) :
    Becoming.Representation.rate (1 - η * hyperCurvature α) < 1 ↔
      hyperCurvature α < 2 / η :=
  gd_linear_stability_iff_curvature_lt_two_div_eta hη (hyperCurvature_pos hα)

/-- For any step size `0 < η < 1`, both sufficiently unbalanced tails (`α ≥ 2 / η` and
`0 < α ≤ η / 2`) of the zero-loss hyperbola have `1 < rate (1 - η * hyperCurvature α)` and
escape every bound. -/
theorem sharp_unbalanced_interpolants_ejected {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (∃ αHi : ℝ, 1 < αHi ∧ ∀ α : ℝ, αHi ≤ α →
      hyperLoss α α⁻¹ = 0 ∧
      1 < Becoming.Representation.rate (1 - η * hyperCurvature α) ∧
      ∀ K : ℝ, ∃ t : ℕ, K < |(1 - η * hyperCurvature α) ^ t|) ∧
    (∃ αLo : ℝ, 0 < αLo ∧ αLo < 1 ∧ ∀ α : ℝ, 0 < α → α ≤ αLo →
      hyperLoss α α⁻¹ = 0 ∧
      1 < Becoming.Representation.rate (1 - η * hyperCurvature α) ∧
      ∀ K : ℝ, ∃ t : ℕ, K < |(1 - η * hyperCurvature α) ^ t|) := by
  have hTwoDivGtTwo : 2 < 2 / η := by
    rw [lt_div_iff₀ hη0]
    linarith
  refine ⟨⟨2 / η, by linarith, fun α hα => ?_⟩,
    ⟨η / 2, by positivity, by linarith, fun α hαPos hαLe => ?_⟩⟩
  · have hαPos : 0 < α := by linarith
    have hDivPos : 0 < 2 / η := by positivity
    have hMulLt : 2 * (2 / η) < (2 / η) * (2 / η) := mul_lt_mul_of_pos_right hTwoDivGtTwo hDivPos
    have hSqLe : (2 / η) * (2 / η) ≤ α * α := mul_le_mul hα hα hDivPos.le hαPos.le
    have hSqGt : 2 / η < α ^ 2 := by
      rw [sq]
      linarith
    have hSharp : 2 / η < hyperCurvature α := by
      rw [hyperCurvature_eq_add_inv_sq]
      have hInvPos : 0 < (α ^ 2)⁻¹ := by positivity
      linarith
    obtain ⟨hRate, hEsc⟩ := sharp_mode_escapes_above_two_div_eta hη0 hSharp
    exact ⟨hyperLoss_zero_on_manifold hαPos.ne', hRate, hEsc⟩
  · have hDivPos : 0 < 2 / η := by positivity
    have hInvGe : 2 / η ≤ α⁻¹ := by
      rw [div_le_iff₀ hη0]
      have hCancel : α * α⁻¹ = 1 := mul_inv_cancel₀ hαPos.ne'
      have hInvPos : 0 < α⁻¹ := inv_pos.mpr hαPos
      have hStep : α * α⁻¹ ≤ (η / 2) * α⁻¹ := mul_le_mul_of_nonneg_right hαLe hInvPos.le
      linarith [mul_comm α⁻¹ η]
    have hMulLt : 2 * (2 / η) < (2 / η) * (2 / η) := mul_lt_mul_of_pos_right hTwoDivGtTwo hDivPos
    have hSqLe : (2 / η) * (2 / η) ≤ α⁻¹ * α⁻¹ :=
      mul_le_mul hInvGe hInvGe hDivPos.le (inv_pos.mpr hαPos).le
    have hInvSqGt : 2 / η < (α ^ 2)⁻¹ := by
      have hInvPow : (α ^ 2)⁻¹ = α⁻¹ ^ 2 := (inv_pow α 2).symm
      rw [hInvPow, sq]
      linarith
    have hSharp : 2 / η < hyperCurvature α := by
      rw [hyperCurvature_eq_add_inv_sq]
      have hSqPos : 0 < α ^ 2 := by positivity
      linarith
    obtain ⟨hRate, hEsc⟩ := sharp_mode_escapes_above_two_div_eta hη0 hSharp
    exact ⟨hyperLoss_zero_on_manifold hαPos.ne', hRate, hEsc⟩

/-- The balanced minimum `(1, 1)` (`α = 1`) is the unique point on the zero-loss hyperbola that
remains linearly stable across every step size `0 < η < 1`; every unbalanced point `α ≠ 1` is
ejected at some `η ∈ (0, 1)`. -/
theorem balanced_flat_minimum_unique_widest_eta {α : ℝ} (hα : 0 < α) :
    ((∀ η : ℝ, 0 < η → η < 1 →
        Becoming.Representation.rate (1 - η * hyperCurvature α) < 1 ∧
        Tendsto (fun t : ℕ => ‖(1 - η * hyperCurvature α) ^ t‖) atTop (nhds 0)) ↔
      α = 1) ∧
    (α ≠ 1 → ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      1 < Becoming.Representation.rate (1 - η * hyperCurvature α) ∧
      ∀ K : ℝ, ∃ t : ℕ, K < |(1 - η * hyperCurvature α) ^ t|) := by
  have hEject : α ≠ 1 → ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      1 < Becoming.Representation.rate (1 - η * hyperCurvature α) ∧
      ∀ K : ℝ, ∃ t : ℕ, K < |(1 - η * hyperCurvature α) ^ t| := by
    intro hNe
    have hGe : 2 ≤ hyperCurvature α := (hyperCurvature_ge_two hα).1
    have hNeTwo : hyperCurvature α ≠ 2 := fun hEq =>
      hNe ((hyperCurvature_ge_two hα).2.mp hEq)
    have hGtTwo : 2 < hyperCurvature α := lt_of_le_of_ne hGe hNeTwo.symm
    have hCurvPos : 0 < hyperCurvature α := by linarith
    let η : ℝ := (2 / hyperCurvature α + 1) / 2
    have hDivPos : 0 < 2 / hyperCurvature α := div_pos (by norm_num) hCurvPos
    have hDivLtOne : 2 / hyperCurvature α < 1 := (div_lt_one hCurvPos).mpr hGtTwo
    have hηPos : 0 < η := by dsimp [η]; linarith
    have hηLtOne : η < 1 := by dsimp [η]; linarith
    have hDivLtEta : 2 / hyperCurvature α < η := by dsimp [η]; linarith
    have hTwoLtMul : 2 < η * hyperCurvature α := by
      have h := (div_lt_iff₀ hCurvPos).mp hDivLtEta
      linarith [mul_comm (hyperCurvature α) η]
    have hSharp : 2 / η < hyperCurvature α := by
      rw [div_lt_iff₀ hηPos]
      linarith [mul_comm (hyperCurvature α) η]
    obtain ⟨hRate, hEsc⟩ := sharp_mode_escapes_above_two_div_eta hηPos hSharp
    exact ⟨η, hηPos, hηLtOne, hRate, hEsc⟩
  refine ⟨?_, hEject⟩
  constructor
  · intro hAll
    by_contra hNe
    obtain ⟨η, hηPos, hηLtOne, hRate, _⟩ := hEject hNe
    have hLt := (hAll η hηPos hηLtOne).1
    linarith
  · rintro rfl η hηPos hηLtOne
    have hC : hyperCurvature 1 = 2 := (hyperCurvature_ge_two (by norm_num)).2.mpr rfl
    have hLt : hyperCurvature 1 < 2 / η := by
      rw [hC, lt_div_iff₀ hηPos]
      linarith
    have hRate : Becoming.Representation.rate (1 - η * hyperCurvature 1) < 1 :=
      (hyperbola_flatness_stability_iff hηPos (by norm_num)).mpr hLt
    exact ⟨hRate, (Becoming.Representation.vanishes_iff _).mpr hRate⟩

/-! ## 3. Label-Noise SGD Strictly Tighter Flatness Bound -/

/-- Second-moment contraction condition for label-noise SGD with noise level `σ > 0`:
`(1 - η * lam) ^ 2 + η ^ 2 * σ ^ 2 * lam ^ 2 < 1 ↔ lam < 2 / (η * (1 + σ ^ 2))`. -/
theorem label_noise_sgd_stability_iff {η lam σ : ℝ}
    (hη : 0 < η) (hLam : 0 < lam) (hσ : 0 < σ) :
    (1 - η * lam) ^ 2 + η ^ 2 * σ ^ 2 * lam ^ 2 < 1 ↔
      lam < 2 / (η * (1 + σ ^ 2)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hDenom : 0 < η * (1 + σ ^ 2) := mul_pos hη (by linarith)
  have hProdPos : 0 < η * lam := mul_pos hη hLam
  have hId : (1 - η * lam) ^ 2 + η ^ 2 * σ ^ 2 * lam ^ 2 - 1 =
      (η * lam) * (lam * (η * (1 + σ ^ 2)) - 2) := by ring
  constructor
  · intro hLt
    have hNeg : (η * lam) * (lam * (η * (1 + σ ^ 2)) - 2) < 0 := by linarith
    have hFac : lam * (η * (1 + σ ^ 2)) - 2 < 0 := by
      by_contra hGe
      rw [not_lt] at hGe
      have hNonneg : 0 ≤ (η * lam) * (lam * (η * (1 + σ ^ 2)) - 2) :=
        mul_nonneg hProdPos.le hGe
      linarith
    exact (lt_div_iff₀ hDenom).mpr (by linarith)
  · intro hLt
    have hMul : lam * (η * (1 + σ ^ 2)) < 2 := (lt_div_iff₀ hDenom).mp hLt
    have hNeg : (η * lam) * (lam * (η * (1 + σ ^ 2)) - 2) < 0 :=
      mul_neg_of_pos_of_neg hProdPos (by linarith)
    linarith

/-- Label-noise SGD strictly tightens the deterministic GD flatness bound `2 / η` to
`2 / (η * (1 + σ ^ 2))`, creating a nonempty curvature window stable under GD yet second-moment
divergent under label-noise SGD. -/
theorem label_noise_strictly_tightens_flatness_bound {η σ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) :
    2 / (η * (1 + σ ^ 2)) < 2 / η ∧
    ∃ lam : ℝ, 0 < lam ∧
      2 / (η * (1 + σ ^ 2)) < lam ∧ lam < 2 / η ∧
      Becoming.Representation.rate (1 - η * lam) < 1 ∧
      1 < (1 - η * lam) ^ 2 + η ^ 2 * σ ^ 2 * lam ^ 2 ∧
      ∀ K : ℝ, ∃ t : ℕ, K < ((1 - η * lam) ^ 2 + η ^ 2 * σ ^ 2 * lam ^ 2) ^ t := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hDenom : 0 < η * (1 + σ ^ 2) := mul_pos hη (by linarith)
  have hStrict : 2 / (η * (1 + σ ^ 2)) < 2 / η := by
    rw [div_lt_div_iff₀ hDenom hη]
    nlinarith
  let lam : ℝ := (2 / (η * (1 + σ ^ 2)) + 2 / η) / 2
  have hLamPos : 0 < lam := by
    have h0 : 0 < 2 / (η * (1 + σ ^ 2)) := div_pos (by norm_num) hDenom
    dsimp [lam]
    linarith
  have hLamGt : 2 / (η * (1 + σ ^ 2)) < lam := by dsimp [lam]; linarith
  have hLamLt : lam < 2 / η := by dsimp [lam]; linarith
  have hGD : Becoming.Representation.rate (1 - η * lam) < 1 :=
    (gd_linear_stability_iff_curvature_lt_two_div_eta hη hLamPos).mpr hLamLt
  have hProdPos : 0 < η * lam := mul_pos hη hLamPos
  have hMulGt : 2 < lam * (η * (1 + σ ^ 2)) := (div_lt_iff₀ hDenom).mp hLamGt
  have hId : (1 - η * lam) ^ 2 + η ^ 2 * σ ^ 2 * lam ^ 2 - 1 =
      (η * lam) * (lam * (η * (1 + σ ^ 2)) - 2) := by ring
  let q : ℝ := (1 - η * lam) ^ 2 + η ^ 2 * σ ^ 2 * lam ^ 2
  have hPosDiff : 0 < (η * lam) * (lam * (η * (1 + σ ^ 2)) - 2) :=
    mul_pos hProdPos (by linarith)
  have hQGt : 1 < q := by dsimp [q]; linarith
  have hRateQ : 1 < Becoming.Representation.rate q := by
    rw [gd_error_step_rate_eq_abs, abs_of_pos (by linarith)]
    exact hQGt
  refine ⟨hStrict, lam, hLamPos, hLamGt, hLamLt, hGD, hQGt, fun K => ?_⟩
  obtain ⟨t, ht⟩ := Becoming.Representation.unbounded_of_one_lt hRateQ K
  have hPowNonneg : 0 ≤ q ^ t := pow_nonneg (by linarith) t
  rw [Real.norm_eq_abs, abs_of_nonneg hPowNonneg] at ht
  exact ⟨t, ht⟩

/-! ## 4. Wall H — Non-Normal Transient Basin-Escape Wall -/

/-- Eventual Gelfand decay envelope for any spectrally stable step `M` (`rate M < 1`), contrasting
with single-step non-normal transient amplification. -/
theorem nonnormal_asymptotic_gelfand_envelope {A : Type*} [NormedRing A] [NormOneClass A]
    (M : A) (hRate : Becoming.Representation.rate M < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, ‖M ^ t‖ ≤ C * ((Becoming.Representation.rate M + 1) / 2) ^ t := by
  let ε : ℝ := (1 - Becoming.Representation.rate M) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, hCpos, hC⟩ :=
    Becoming.Representation.norm_pow_le_const_mul_rate_add_eps M hε
  refine ⟨C, hCpos, fun t => ?_⟩
  have hEq : Becoming.Representation.rate M + ε = (Becoming.Representation.rate M + 1) / 2 := by
    dsimp [ε]
    ring
  simpa [hEq] using hC t

/-- **Wall H (`nonnormal_flat_minimum_transient_kickout_wall`):**
Directly invokes `Becoming.Representation.nonnormal_damped_transient_amplification_wall K hK`:
even when asymptotic spectral rate is `1 / 2 < 1` and iterates vanish as `t → ∞`, non-normal
coupling `S = TrivSqZeroExt.inr K` (`K ≥ 1`) drives step-1 norm to `1 / 2 + K`, transiently
kicking the trajectory outside every ball of radius `R ≤ K`. -/
theorem nonnormal_flat_minimum_transient_kickout_wall (K : ℝ) (hK : 1 ≤ K) :
    let S : TrivSqZeroExt ℝ ℝ := TrivSqZeroExt.inr K
    let M : TrivSqZeroExt ℝ ℝ := algebraMap ℝ (TrivSqZeroExt ℝ ℝ) (1 / 2) + S
    Becoming.Representation.rate M = 1 / 2 ∧
    Becoming.Representation.rate M < 1 ∧
    Tendsto (fun t => ‖Becoming.Representation.dampedWeb (1 / 2) S (fun _ => true) t‖)
      atTop (nhds 0) ∧
    K ≤ ‖Becoming.Representation.dampedWeb (1 / 2) S (fun _ => true) 1‖ ∧
    1 < ‖M‖ ∧
    ∀ R : ℝ, R ≤ K → R < ‖Becoming.Representation.dampedWeb (1 / 2) S (fun _ => true) 1‖ := by
  intro S M
  obtain ⟨hRate, hTendsto, hStep1Ge, hNormGt⟩ :=
    Becoming.Representation.nonnormal_damped_transient_amplification_wall K hK
  have hStep1 : Becoming.Representation.dampedWeb (1 / 2) S (fun _ => true) 1 = M := by
    simp [Becoming.Representation.dampedWeb, M]
  have hNorm1 : ‖Becoming.Representation.dampedWeb (1 / 2) S (fun _ => true) 1‖ = 1 / 2 + K := by
    rw [hStep1, show M = TrivSqZeroExt.inl (1 / 2) + TrivSqZeroExt.inr K from rfl,
      TrivSqZeroExt.norm_def]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num), abs_of_nonneg (by linarith)]
  refine ⟨hRate, by linarith, hTendsto, hStep1Ge, hNormGt, fun R hR => ?_⟩
  linarith

/-- Any basin radius `R : ℝ` is escaped at step `1` by a spectrally stable (`rate M = 1 / 2 < 1`)
non-normal perturbation. -/
theorem nonnormal_flat_minimum_escapes_any_ball (R : ℝ) :
    ∃ (S M : TrivSqZeroExt ℝ ℝ),
      Becoming.Representation.rate M = 1 / 2 ∧
      Becoming.Representation.rate M < 1 ∧
      Tendsto (fun t => ‖Becoming.Representation.dampedWeb (1 / 2) S (fun _ => true) t‖)
        atTop (nhds 0) ∧
      R < ‖Becoming.Representation.dampedWeb (1 / 2) S (fun _ => true) 1‖ := by
  let K : ℝ := max R 1
  have hK : 1 ≤ K := le_max_right R 1
  have hRK : R ≤ K := le_max_left R 1
  obtain ⟨hRate, hRateLt, hTendsto, _, _, hEsc⟩ :=
    nonnormal_flat_minimum_transient_kickout_wall K hK
  exact ⟨TrivSqZeroExt.inr K, algebraMap ℝ (TrivSqZeroExt ℝ ℝ) (1 / 2) + TrivSqZeroExt.inr K,
    hRate, hRateLt, hTendsto, hEsc R hRK⟩

end StatisticalLearningBounds.FlatnessStability
