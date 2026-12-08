import StatisticalLearningBounds.VCRademacher
import StatisticalLearningBounds.UniformStability
import ProbabilisticLearning.Agnostic
import RealDynamics.FrobeniusResidual
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Width-Free Rademacher Complexity, Dudley Chaining, & Spectrally-Normalized Covering Bounds (`StatisticalLearningBounds.WidthFreeRademacherAndCovering`)

SLB5 Pillar B + Wall: finite-sample width-independent and logarithmic-width generalization bounds
over Mathlib `v4.30.0-rc2`, joined to `StatisticalLearningBounds.VCRademacher` (`empRademacher`,
`rademacherSign`, `massart_finite_bound`, `cosh_avg_le_exp_half_sq`),
`StatisticalLearningBounds.UniformStability` (`mcdiarmid_bounded_diff_tail_le`), and
`RealDynamics.FrobeniusResidual` (`eucNorm`, `eucDot`, `eucSqNorm`):

1. **Ledoux–Talagrand Contraction (`rademacher_ledoux_talagrand_contraction`):**
   Exact coordinate-by-coordinate inductive proof that for any `L`-Lipschitz scalar
   `φ : ℝ → ℝ` (`0 ≤ L`),
   `empRademacher m (A.image fun a i => φ (a i)) (hA.image _) ≤ L * empRademacher m A hA`.
2. **Golowich–Rakhlin–Shamir Moment Peeling & Width-Free Bound (`rademacher_relu_peeling_step`,
   `rademacher_golowich_rakhlin_shamir_width_free`):**
   - One-layer `exp`/`cosh` moment peeling step for `1`-Lipschitz positive-homogeneous activations
     and Frobenius-bounded layers `‖W‖_F ≤ M`, completely independent of layer width `d_out`.
   - Depth-`(L + 1)` width-independent finite-sample Rademacher bound
     `O(√(L + 1) * (M_out * ∏ M_l) * B_X / √m)` and finite-sample `γ`-margin generalization bound
     via ramp-loss contraction, symmetrization, and McDiarmid concentration.
3. **Finite-Sample Dyadic Dudley Chaining (`covering_dudley_chaining_bound`):**
   Telescoping chaining bound from `VCRademacher.massart_finite_bound` over dyadic `ε_k`-covers
   `ε_k = R₀ / 2^(k + 1)` with monotone cardinality envelopes.
4. **Maurey Matrix `L_{2,1}` Covering & Bartlett–Foster–Telgarsky (2017) (`covering_maurey_matrix_l21_bound`,
   `covering_bartlett_foster_telgarsky_bound`):**
   - Finite-sample Maurey empirical `L₂` covering bound
     `(max 1 (2 * d_out * d_in))^max 1 ⌈(B_H * b / ε)^2⌉` for matrix products `A H` with `‖A‖_{2,1} ≤ b`.
   - Layer-by-layer spectrally-normalized covering bound (`s_l` spectral norm, `b_l` `L_{2,1}` norm),
     yielding the Bartlett–Foster–Telgarsky (2017) finite-width spectral-norm empirical Rademacher
     complexity bound and finite-sample `γ`-margin generalization bound.
5. **Exponential Norm-Product Sharpness Wall (`rademacher_norm_blowup_wall`):**
   Explicit depth-`(L + 1)` width-`3` ReLU network realizing the exact `1`-bit linear separator
   `x ↦ x 0` on `(x 0, 0, 0)` with unit margin `γ = 1` and layerwise Frobenius norm `M_l = 2`
   (`∏ M_l = 2^(L + 1)`), rendering norm-based Rademacher bounds strictly vacuous (`> 1`) for every
   sample size `1 ≤ m ≤ 4^(L + 1)` while the `1`-bit singleton itself has `empRademacher = 0`.
-/

namespace StatisticalLearningBounds.WidthFreeRademacherAndCovering

open MeasureTheory ProbabilityTheory ProbabilisticLearning.Agnostic PassThrough
  StatisticalLearningBounds.VCRademacher StatisticalLearningBounds.UniformStability
open scoped BigOperators ENNReal NNReal
open Classical

/-! ## 1. Ledoux–Talagrand Contraction (`rademacher_ledoux_talagrand_contraction`) -/

/-- Pull a nonnegative scalar `L` out of a finite nonempty supremum. -/
theorem rademacher_sup'_mul_of_nonneg {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    S.sup' hS (fun x => L * f x) = L * S.sup' hS f := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hS _ fun x hx => ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hL
  · obtain ⟨xStar, hxStar, hxAtt⟩ := Finset.exists_mem_eq_sup' hS f
    rw [hxAtt]
    exact Finset.le_sup' (fun x => L * f x) hxStar

/-- Single-coordinate Ledoux–Talagrand contraction step over any finite nonempty family. -/
theorem rademacher_pair_contraction_step {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (c g : α → ℝ) (φ : ℝ → ℝ) (L : ℝ)
    (hLip : ∀ u v : ℝ, |φ u - φ v| ≤ L * |u - v|) :
    S.sup' hS (fun x => c x + φ (g x)) + S.sup' hS (fun x => c x - φ (g x)) ≤
      S.sup' hS (fun x => c x + L * g x) + S.sup' hS (fun x => c x - L * g x) := by
  obtain ⟨x₁, hx₁, hx₁Att⟩ := Finset.exists_mem_eq_sup' hS (fun x => c x + φ (g x))
  obtain ⟨x₂, hx₂, hx₂Att⟩ := Finset.exists_mem_eq_sup' hS (fun x => c x - φ (g x))
  rw [hx₁Att, hx₂Att]
  rcases le_total (g x₂) (g x₁) with hle | hle
  · have hφ : φ (g x₁) - φ (g x₂) ≤ L * (g x₁ - g x₂) := by
      have h1 : φ (g x₁) - φ (g x₂) ≤ |φ (g x₁) - φ (g x₂)| := le_abs_self _
      have h2 := hLip (g x₁) (g x₂)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h2
      linarith
    have hA := Finset.le_sup' (fun x => c x + L * g x) hx₁
    have hB := Finset.le_sup' (fun x => c x - L * g x) hx₂
    linarith
  · have hφ : φ (g x₁) - φ (g x₂) ≤ L * (g x₂ - g x₁) := by
      have h1 : φ (g x₁) - φ (g x₂) ≤ |φ (g x₁) - φ (g x₂)| := le_abs_self _
      have h2 := hLip (g x₁) (g x₂)
      rw [abs_sub_comm (g x₁) (g x₂), abs_of_nonneg (sub_nonneg.mpr hle)] at h2
      linarith
    have hA := Finset.le_sup' (fun x => c x + L * g x) hx₂
    have hB := Finset.le_sup' (fun x => c x - L * g x) hx₁
    linarith

/-- Inductive Ledoux–Talagrand contraction sum inequality over `Fin m`. -/
theorem rademacher_contraction_sum_aux {α : Type*} (S : Finset α) (hS : S.Nonempty) :
    ∀ (m : ℕ) (c : α → ℝ) (a : α → Fin m → ℝ) (φ : Fin m → ℝ → ℝ) (L : ℝ),
      (∀ i : Fin m, ∀ u v : ℝ, |φ i u - φ i v| ≤ L * |u - v|) →
      ∑ σ : Fin m → Bool,
        S.sup' hS (fun x => c x + ∑ i : Fin m, rademacherSign (σ i) * φ i (a x i)) ≤
      ∑ σ : Fin m → Bool,
        S.sup' hS (fun x => c x + L * ∑ i : Fin m, rademacherSign (σ i) * a x i) := by
  intro m
  induction m with
  | zero =>
      intro c _ _ _ _
      simp
  | succ m ih =>
      intro c a φ L hLip
      rw [← (consBoolEquiv m).sum_comp, Fintype.sum_prod_type]
      have hLhsEq :
          ∑ b : Bool, ∑ τ : Fin m → Bool,
            S.sup' hS (fun x => c x +
              ∑ i : Fin (m + 1), rademacherSign ((consBoolEquiv m (b, τ)) i) * φ i (a x i)) =
          ∑ τ : Fin m → Bool,
            (S.sup' hS (fun x => (c x + ∑ i : Fin m, rademacherSign (τ i) * φ i.succ (a x i.succ)) +
              φ 0 (a x 0)) +
             S.sup' hS (fun x => (c x + ∑ i : Fin m, rademacherSign (τ i) * φ i.succ (a x i.succ)) -
              φ 0 (a x 0))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Fintype.sum_bool]
        congr 1
        · refine Finset.sup'_congr hS rfl fun x _ => ?_
          rw [Fin.sum_univ_succ]
          simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, rademacherSign]
          norm_num
          ring
        · refine Finset.sup'_congr hS rfl fun x _ => ?_
          rw [Fin.sum_univ_succ]
          simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, rademacherSign]
          norm_num
          ring
      have hStep :
          ∑ τ : Fin m → Bool,
            (S.sup' hS (fun x => (c x + ∑ i : Fin m, rademacherSign (τ i) * φ i.succ (a x i.succ)) +
              φ 0 (a x 0)) +
             S.sup' hS (fun x => (c x + ∑ i : Fin m, rademacherSign (τ i) * φ i.succ (a x i.succ)) -
              φ 0 (a x 0))) ≤
          ∑ τ : Fin m → Bool,
            (S.sup' hS (fun x => (c x + ∑ i : Fin m, rademacherSign (τ i) * φ i.succ (a x i.succ)) +
              L * a x 0) +
             S.sup' hS (fun x => (c x + ∑ i : Fin m, rademacherSign (τ i) * φ i.succ (a x i.succ)) -
              L * a x 0)) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        exact rademacher_pair_contraction_step S hS
          (fun x => c x + ∑ i : Fin m, rademacherSign (τ i) * φ i.succ (a x i.succ))
          (fun x => a x 0) (φ 0) L (hLip 0)
      have hMidEq :
          ∑ τ : Fin m → Bool,
            (S.sup' hS (fun x => (c x + ∑ i : Fin m, rademacherSign (τ i) * φ i.succ (a x i.succ)) +
              L * a x 0) +
             S.sup' hS (fun x => (c x + ∑ i : Fin m, rademacherSign (τ i) * φ i.succ (a x i.succ)) -
              L * a x 0)) =
          ∑ b : Bool, ∑ τ : Fin m → Bool,
            S.sup' hS (fun x => (c x + rademacherSign b * (L * a x 0)) +
              ∑ i : Fin m, rademacherSign (τ i) * φ i.succ (a x i.succ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Fintype.sum_bool]
        congr 1
        · refine Finset.sup'_congr hS rfl fun x _ => ?_
          simp only [rademacherSign]; norm_num; ring
        · refine Finset.sup'_congr hS rfl fun x _ => ?_
          simp only [rademacherSign]; norm_num; ring
      have hTailStep :
          ∑ b : Bool, ∑ τ : Fin m → Bool,
            S.sup' hS (fun x => (c x + rademacherSign b * (L * a x 0)) +
              ∑ i : Fin m, rademacherSign (τ i) * φ i.succ (a x i.succ)) ≤
          ∑ b : Bool, ∑ τ : Fin m → Bool,
            S.sup' hS (fun x => (c x + rademacherSign b * (L * a x 0)) +
              L * ∑ i : Fin m, rademacherSign (τ i) * a x i.succ) := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact ih (fun x => c x + rademacherSign b * (L * a x 0)) (fun x i => a x i.succ)
          (fun i => φ i.succ) L (fun i => hLip i.succ)
      have hRhsEq :
          ∑ b : Bool, ∑ τ : Fin m → Bool,
            S.sup' hS (fun x => (c x + rademacherSign b * (L * a x 0)) +
              L * ∑ i : Fin m, rademacherSign (τ i) * a x i.succ) =
          ∑ σ : Fin (m + 1) → Bool,
            S.sup' hS (fun x => c x + L * ∑ i : Fin (m + 1), rademacherSign (σ i) * a x i) := by
        rw [← (consBoolEquiv m).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun τ _ => ?_
        refine Finset.sup'_congr hS rfl fun x _ => ?_
        rw [Fin.sum_univ_succ]
        simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
        ring
      rw [hLhsEq]
      exact hStep.trans ((le_of_eq hMidEq).trans (hTailStep.trans (le_of_eq hRhsEq)))

/-- Coordinate-dependent Ledoux–Talagrand contraction over any finite nonempty index family `F`. -/
theorem rademacher_ledoux_talagrand_contraction_coord {α : Type*} {m : ℕ}
    (F : Finset α) (hF : F.Nonempty) (f : α → Fin m → ℝ)
    (φ : Fin m → ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ i : Fin m, ∀ u v : ℝ, |φ i u - φ i v| ≤ L * |u - v|) :
    empRademacher m (F.image fun h i => φ i (f h i)) (hF.image _) ≤
      L * empRademacher m (F.image f) (hF.image _) := by
  unfold empRademacher
  have hLhsSup : ∀ σ : Fin m → Bool,
      (F.image fun h i => φ i (f h i)).sup' (hF.image _)
        (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m) =
      (F.sup' hF fun h => ∑ i : Fin m, rademacherSign (σ i) * φ i (f h i)) / m := by
    intro σ
    rw [Finset.sup'_image]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hF _ fun h hh => ?_
      exact div_le_div_of_nonneg_right
        (Finset.le_sup' (fun h' => ∑ i : Fin m, rademacherSign (σ i) * φ i (f h' i)) hh)
        (Nat.cast_nonneg m)
    · rcases Nat.eq_zero_or_pos m with rfl | hmPos
      · simp
      · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmPos
        rw [div_le_iff₀ hmR]
        refine Finset.sup'_le hF _ fun h hh => ?_
        have hle := Finset.le_sup'
          (fun h' => (∑ i : Fin m, rademacherSign (σ i) * φ i (f h' i)) / m) hh
        have hmul := mul_le_mul_of_nonneg_right hle hmR.le
        rwa [div_mul_cancel₀ _ hmR.ne'] at hmul
  have hRhsSup : ∀ σ : Fin m → Bool,
      (F.image f).sup' (hF.image _)
        (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m) =
      (F.sup' hF fun h => ∑ i : Fin m, rademacherSign (σ i) * f h i) / m := by
    intro σ
    rw [Finset.sup'_image]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hF _ fun h hh => ?_
      exact div_le_div_of_nonneg_right
        (Finset.le_sup' (fun h' => ∑ i : Fin m, rademacherSign (σ i) * f h' i) hh)
        (Nat.cast_nonneg m)
    · rcases Nat.eq_zero_or_pos m with rfl | hmPos
      · simp
      · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmPos
        rw [div_le_iff₀ hmR]
        refine Finset.sup'_le hF _ fun h hh => ?_
        have hle := Finset.le_sup'
          (fun h' => (∑ i : Fin m, rademacherSign (σ i) * f h' i) / m) hh
        have hmul := mul_le_mul_of_nonneg_right hle hmR.le
        rwa [div_mul_cancel₀ _ hmR.ne'] at hmul
  rw [Finset.sum_congr rfl fun σ _ => hLhsSup σ, Finset.sum_congr rfl fun σ _ => hRhsSup σ,
    ← Finset.sum_div, ← Finset.sum_div]
  have hAux := rademacher_contraction_sum_aux F hF m (fun _ => 0) f φ L hLip
  have hZeroLhs :
      ∑ σ : Fin m → Bool, F.sup' hF (fun x => (0 : ℝ) + ∑ i : Fin m, rademacherSign (σ i) * φ i (f x i)) =
      ∑ σ : Fin m → Bool, F.sup' hF (fun x => ∑ i : Fin m, rademacherSign (σ i) * φ i (f x i)) := by
    refine Finset.sum_congr rfl fun σ _ => Finset.sup'_congr hF rfl fun x _ => zero_add _
  have hZeroRhs :
      ∑ σ : Fin m → Bool, F.sup' hF (fun x => (0 : ℝ) + L * ∑ i : Fin m, rademacherSign (σ i) * f x i) =
      L * ∑ σ : Fin m → Bool, F.sup' hF (fun x => ∑ i : Fin m, rademacherSign (σ i) * f x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← rademacher_sup'_mul_of_nonneg F hF _ hL]
    exact Finset.sup'_congr hF rfl fun x _ => zero_add _
  rw [hZeroLhs, hZeroRhs] at hAux
  have hDiv := div_le_div_of_nonneg_right hAux (Nat.cast_nonneg m)
  have hMul := mul_le_mul_of_nonneg_left hDiv (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m : ℝ))
  refine hMul.trans_eq ?_
  ring

/-- **Ledoux–Talagrand Contraction Lemma (`rademacher_ledoux_talagrand_contraction`):**
For any finite nonempty vector family `A ⊆ ℝ^m` and any `L`-Lipschitz scalar `φ : ℝ → ℝ` (`0 ≤ L`),
`empRademacher m (A.image fun a i => φ (a i)) (hA.image _) ≤ L * empRademacher m A hA`. -/
theorem rademacher_ledoux_talagrand_contraction {m : ℕ} (A : Finset (Fin m → ℝ)) (hA : A.Nonempty)
    (φ : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v : ℝ, |φ u - φ v| ≤ L * |u - v|) :
    empRademacher m (A.image fun a i => φ (a i)) (hA.image _) ≤ L * empRademacher m A hA := by
  have hEq : A.image (fun a : Fin m → ℝ => a) = A := Finset.image_id
  have hCoord := rademacher_ledoux_talagrand_contraction_coord A hA (fun a => a)
    (fun _ => φ) hL (fun _ => hLip)
  simpa [hEq] using hCoord

/-! ## 2. Exponential Moment Contraction & Width-Free `exp`/`cosh` Layer Peeling -/

/-- Majorization inequality for `Real.exp` on pairs. -/
theorem rademacher_exp_majorize_pair {u₁ u₂ a₁ a₂ : ℝ}
    (h1 : u₁ ≤ max a₁ a₂) (h2 : u₂ ≤ max a₁ a₂) (hsum : u₁ + u₂ ≤ a₁ + a₂) :
    Real.exp u₁ + Real.exp u₂ ≤ Real.exp a₁ + Real.exp a₂ := by
  have hOrdered : ∀ x₁ x₂ y₁ y₂ : ℝ, y₂ ≤ y₁ → x₁ ≤ y₁ → x₂ ≤ y₁ → x₁ + x₂ ≤ y₁ + y₂ →
      Real.exp x₁ + Real.exp x₂ ≤ Real.exp y₁ + Real.exp y₂ := by
    intro x₁ x₂ y₁ y₂ hy hx₁ hx₂ hxy
    rcases le_or_gt x₁ y₂ with hx1le | hx1gt
    · rw [add_comm (Real.exp y₁) (Real.exp y₂)]
      exact add_le_add (Real.exp_le_exp.mpr hx1le) (Real.exp_le_exp.mpr hx₂)
    · rcases le_or_gt x₂ y₂ with hx2le | hx2gt
      · exact add_le_add (Real.exp_le_exp.mpr hx₁) (Real.exp_le_exp.mpr hx2le)
      · have hGapPos : 0 < y₁ - y₂ := by linarith
        let θ : ℝ := (y₁ - x₁) / (y₁ - y₂)
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx₁) hGapPos.le
        have h1θEq : 1 - θ = (x₁ - y₂) / (y₁ - y₂) := by
          dsimp only [θ]
          field_simp [hGapPos.ne']
          ring
        have h1θ0 : 0 ≤ 1 - θ := by
          rw [h1θEq]
          exact div_nonneg (sub_nonneg.mpr hx1gt.le) hGapPos.le
        have hComb1 : θ * y₂ + (1 - θ) * y₁ = x₁ := by
          dsimp only [θ]
          field_simp [hGapPos.ne']
          ring
        have hComb2 : (1 - θ) * y₂ + θ * y₁ = y₁ + y₂ - x₁ := by
          dsimp only [θ]
          field_simp [hGapPos.ne']
          ring
        have hCvx1 := convexOn_exp.2 (Set.mem_univ y₂) (Set.mem_univ y₁) hθ0 h1θ0 (by ring)
        have hCvx2 := convexOn_exp.2 (Set.mem_univ y₂) (Set.mem_univ y₁) h1θ0 hθ0 (by ring)
        simp only [smul_eq_mul] at hCvx1 hCvx2
        rw [hComb1] at hCvx1
        rw [hComb2] at hCvx2
        have hExpX2 : Real.exp x₂ ≤ Real.exp (y₁ + y₂ - x₁) :=
          Real.exp_le_exp.mpr (by linarith)
        have hAdd : Real.exp x₁ + Real.exp x₂ ≤
            (θ * Real.exp y₂ + (1 - θ) * Real.exp y₁) +
            ((1 - θ) * Real.exp y₂ + θ * Real.exp y₁) :=
          add_le_add hCvx1 (hExpX2.trans hCvx2)
        linarith
  rcases le_total a₂ a₁ with ha | ha
  · rw [max_eq_left ha] at h1 h2
    exact hOrdered u₁ u₂ a₁ a₂ ha h1 h2 hsum
  · rw [max_eq_right ha] at h1 h2
    rw [add_comm (Real.exp a₁) (Real.exp a₂)]
    exact hOrdered u₁ u₂ a₂ a₁ ha h1 h2 (by linarith)

/-- Single-coordinate exponential-supremum contraction step when `φ 0 = 0` and `φ` is `1`-Lipschitz. -/
theorem rademacher_exp_pair_contraction_step {α : Type*} (S : Set α) (hS : S.Nonempty)
    (c g : α → ℝ) (φ : ℝ → ℝ)
    (hLip : ∀ u v : ℝ, |φ u - φ v| ≤ |u - v|) (hZero : φ 0 = 0)
    (hBdd3 : BddAbove (Set.range fun x : S => Real.exp (c x.1 + g x.1)))
    (hBdd4 : BddAbove (Set.range fun x : S => Real.exp (c x.1 - g x.1))) :
    (⨆ x : S, Real.exp (c x.1 + φ (g x.1))) + (⨆ y : S, Real.exp (c y.1 - φ (g y.1))) ≤
      (⨆ x : S, Real.exp (c x.1 + g x.1)) + (⨆ y : S, Real.exp (c y.1 - g y.1)) := by
  haveI : Nonempty S := hS.to_subtype
  obtain ⟨x₀, hx₀⟩ := hS
  let S3 : ℝ := ⨆ x : S, Real.exp (c x.1 + g x.1)
  let S4 : ℝ := ⨆ y : S, Real.exp (c y.1 - g y.1)
  have hS3Pos : 0 < S3 :=
    lt_of_lt_of_le (Real.exp_pos _) (le_ciSup hBdd3 ⟨x₀, hx₀⟩)
  have hS4Pos : 0 < S4 :=
    lt_of_lt_of_le (Real.exp_pos _) (le_ciSup hBdd4 ⟨x₀, hx₀⟩)
  let A' : ℝ := Real.log S3
  let B' : ℝ := Real.log S4
  have hExpA : Real.exp A' = S3 := Real.exp_log hS3Pos
  have hExpB : Real.exp B' = S4 := Real.exp_log hS4Pos
  have hSubBdd : ∀ x : S,
      Real.exp (c x.1 + φ (g x.1)) ≤ (S3 + S4) - ⨆ y : S, Real.exp (c y.1 - φ (g y.1)) := by
    intro x
    rw [le_sub_iff_add_le, add_comm]
    rw [← le_sub_iff_add_le]
    refine ciSup_le fun y => ?_
    rw [le_sub_iff_add_le, add_comm]
    have hcx1 : c x.1 + g x.1 ≤ A' := by
      rw [← Real.exp_le_exp, hExpA]
      exact le_ciSup hBdd3 x
    have hcx2 : c x.1 - g x.1 ≤ B' := by
      rw [← Real.exp_le_exp, hExpB]
      exact le_ciSup hBdd4 x
    have hcy1 : c y.1 + g y.1 ≤ A' := by
      rw [← Real.exp_le_exp, hExpA]
      exact le_ciSup hBdd3 y
    have hcy2 : c y.1 - g y.1 ≤ B' := by
      rw [← Real.exp_le_exp, hExpB]
      exact le_ciSup hBdd4 y
    have hφx : |φ (g x.1)| ≤ |g x.1| := by
      simpa [hZero] using hLip (g x.1) 0
    have hφy : |φ (g y.1)| ≤ |g y.1| := by
      simpa [hZero] using hLip (g y.1) 0
    have hu1 : c x.1 + φ (g x.1) ≤ max A' B' := by
      have h1 : φ (g x.1) ≤ |g x.1| := (le_abs_self _).trans hφx
      rcases le_total 0 (g x.1) with hgx | hgx
      · rw [abs_of_nonneg hgx] at h1
        exact le_trans (by linarith) (le_max_left A' B')
      · rw [abs_of_nonpos hgx] at h1
        exact le_trans (by linarith) (le_max_right A' B')
    have hu2 : c y.1 - φ (g y.1) ≤ max A' B' := by
      have h2 : -φ (g y.1) ≤ |g y.1| := (neg_le_abs _).trans hφy
      rcases le_total 0 (g y.1) with hgy | hgy
      · rw [abs_of_nonneg hgy] at h2
        exact le_trans (by linarith) (le_max_left A' B')
      · rw [abs_of_nonpos hgy] at h2
        exact le_trans (by linarith) (le_max_right A' B')
    have husum : (c x.1 + φ (g x.1)) + (c y.1 - φ (g y.1)) ≤ A' + B' := by
      have hdiff : φ (g x.1) - φ (g y.1) ≤ |g x.1 - g y.1| :=
        (le_abs_self _).trans (hLip (g x.1) (g y.1))
      rcases le_total (g y.1) (g x.1) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff
        linarith
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff
        linarith
    have hMaj := rademacher_exp_majorize_pair hu1 hu2 husum
    rwa [hExpA, hExpB] at hMaj
  have hLhsLe : ⨆ x : S, Real.exp (c x.1 + φ (g x.1)) ≤
      (S3 + S4) - ⨆ y : S, Real.exp (c y.1 - φ (g y.1)) :=
    ciSup_le hSubBdd
  linarith

/-- Inductive exponential-supremum contraction over `Fin m` for `1`-Lipschitz `φ` with `φ 0 = 0`. -/
theorem rademacher_exp_contraction_iSup {α : Type*} (S : Set α) (hS : S.Nonempty) :
    ∀ (m : ℕ) (c : α → ℝ) (a : α → Fin m → ℝ) (φ : ℝ → ℝ),
      (∀ u v : ℝ, |φ u - φ v| ≤ |u - v|) → φ 0 = 0 →
      (∃ Bc : ℝ, ∀ x : S, |c x.1| ≤ Bc) →
      (∃ Ba : ℝ, ∀ (x : S) (i : Fin m), |a x.1 i| ≤ Ba) →
      ∑ σ : Fin m → Bool, ⨆ x : S, Real.exp (c x.1 + ∑ i : Fin m, rademacherSign (σ i) * φ (a x.1 i)) ≤
      ∑ σ : Fin m → Bool, ⨆ x : S, Real.exp (c x.1 + ∑ i : Fin m, rademacherSign (σ i) * a x.1 i) := by
  intro m
  induction m with
  | zero =>
      intro c _ _ _ _ _ _
      simp
  | succ m ih =>
      intro c a φ hLip hZero ⟨Bc, hBc⟩ ⟨Ba, hBa⟩
      have hφBound : ∀ u : ℝ, |φ u| ≤ |u| := fun u => by simpa [hZero] using hLip u 0
      have hBddExp : ∀ (c' : α → ℝ) (Bc' : ℝ) (hBc' : ∀ x : S, |c' x.1| ≤ Bc')
          (f' : α → ℝ) (Bf' : ℝ) (hBf' : ∀ x : S, |f' x.1| ≤ Bf'),
          BddAbove (Set.range fun x : S => Real.exp (c' x.1 + f' x.1)) := by
        intro c' Bc' hBc' f' Bf' hBf'
        refine ⟨Real.exp (Bc' + Bf'), ?_⟩
        rintro _ ⟨x, rfl⟩
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hBc' x)).2, (abs_le.mp (hBf' x)).2])
      have hBddTailΦ : ∀ (τ : Fin m → Bool) (x : S),
          |c x.1 + ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)| ≤ Bc + (m : ℝ) * Ba := by
        intro τ x
        calc |c x.1 + ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)|
            ≤ |c x.1| + |∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)| := abs_add_le _ _
          _ ≤ Bc + ∑ i : Fin m, |rademacherSign (τ i) * φ (a x.1 i.succ)| :=
              add_le_add (hBc x) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ Bc + ∑ _i : Fin m, Ba := by
              refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
              rw [abs_mul]
              have hSign : |rademacherSign (τ i)| = 1 := by
                cases τ i <;> simp [rademacherSign]
              rw [hSign, one_mul]
              exact (hφBound (a x.1 i.succ)).trans (hBa x i.succ)
          _ = Bc + (m : ℝ) * Ba := by simp [nsmul_eq_mul]
      rw [← (consBoolEquiv m).sum_comp, Fintype.sum_prod_type]
      have hLhsEq :
          ∑ b : Bool, ∑ τ : Fin m → Bool,
            ⨆ x : S, Real.exp (c x.1 +
              ∑ i : Fin (m + 1), rademacherSign ((consBoolEquiv m (b, τ)) i) * φ (a x.1 i)) =
          ∑ τ : Fin m → Bool,
            ((⨆ x : S, Real.exp ((c x.1 + ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)) +
              φ (a x.1 0))) +
             (⨆ x : S, Real.exp ((c x.1 + ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)) -
              φ (a x.1 0)))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Fintype.sum_bool]
        congr 1
        · refine iSup_congr fun x => congrArg Real.exp ?_
          rw [Fin.sum_univ_succ]
          simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, rademacherSign]
          norm_num
          ring
        · refine iSup_congr fun x => congrArg Real.exp ?_
          rw [Fin.sum_univ_succ]
          simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, rademacherSign]
          norm_num
          ring
      have hPair :
          ∑ τ : Fin m → Bool,
            ((⨆ x : S, Real.exp ((c x.1 + ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)) +
              φ (a x.1 0))) +
             (⨆ x : S, Real.exp ((c x.1 + ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)) -
              φ (a x.1 0)))) ≤
          ∑ τ : Fin m → Bool,
            ((⨆ x : S, Real.exp ((c x.1 + ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)) +
              a x.1 0)) +
             (⨆ x : S, Real.exp ((c x.1 + ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)) -
              a x.1 0))) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        let cτ : α → ℝ := fun x => c x + ∑ i : Fin m, rademacherSign (τ i) * φ (a x i.succ)
        have hcτ : ∀ x : S, |cτ x.1| ≤ Bc + (m : ℝ) * Ba := hBddTailΦ τ
        refine rademacher_exp_pair_contraction_step S hS cτ (fun x => a x 0) φ hLip hZero ?_ ?_
        · exact hBddExp cτ _ hcτ (fun x => a x 0) Ba fun x => hBa x 0
        · exact hBddExp cτ _ hcτ (fun x => -a x 0) Ba fun x => by
            rw [abs_neg]; exact hBa x 0
      have hMidEq :
          ∑ τ : Fin m → Bool,
            ((⨆ x : S, Real.exp ((c x.1 + ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)) +
              a x.1 0)) +
             (⨆ x : S, Real.exp ((c x.1 + ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)) -
              a x.1 0))) =
          ∑ b : Bool, ∑ τ : Fin m → Bool,
            ⨆ x : S, Real.exp ((c x.1 + rademacherSign b * a x.1 0) +
              ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Fintype.sum_bool]
        congr 1
        · refine iSup_congr fun x => congrArg Real.exp ?_
          simp only [rademacherSign]; norm_num; ring
        · refine iSup_congr fun x => congrArg Real.exp ?_
          simp only [rademacherSign]; norm_num; ring
      have hTailStep :
          ∑ b : Bool, ∑ τ : Fin m → Bool,
            ⨆ x : S, Real.exp ((c x.1 + rademacherSign b * a x.1 0) +
              ∑ i : Fin m, rademacherSign (τ i) * φ (a x.1 i.succ)) ≤
          ∑ b : Bool, ∑ τ : Fin m → Bool,
            ⨆ x : S, Real.exp ((c x.1 + rademacherSign b * a x.1 0) +
              ∑ i : Fin m, rademacherSign (τ i) * a x.1 i.succ) := by
        refine Finset.sum_le_sum fun b _ => ?_
        refine ih (fun x => c x + rademacherSign b * a x 0) (fun x i => a x i.succ)
          φ hLip hZero ⟨Bc + Ba, fun x => ?_⟩ ⟨Ba, fun x i => hBa x i.succ⟩
        calc |c x.1 + rademacherSign b * a x.1 0|
            ≤ |c x.1| + |rademacherSign b * a x.1 0| := abs_add_le _ _
          _ ≤ Bc + Ba := by
              refine add_le_add (hBc x) ?_
              rw [abs_mul]
              have hSign : |rademacherSign b| = 1 := by cases b <;> simp [rademacherSign]
              rw [hSign, one_mul]
              exact hBa x 0
      have hRhsEq :
          ∑ b : Bool, ∑ τ : Fin m → Bool,
            ⨆ x : S, Real.exp ((c x.1 + rademacherSign b * a x.1 0) +
              ∑ i : Fin m, rademacherSign (τ i) * a x.1 i.succ) =
          ∑ σ : Fin (m + 1) → Bool,
            ⨆ x : S, Real.exp (c x.1 + ∑ i : Fin (m + 1), rademacherSign (σ i) * a x.1 i) := by
        rw [← (consBoolEquiv m).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun τ _ => ?_
        refine iSup_congr fun x => congrArg Real.exp ?_
        rw [Fin.sum_univ_succ]
        simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
        ring
      rw [hLhsEq]
      exact hPair.trans ((le_of_eq hMidEq).trans (hTailStep.trans (le_of_eq hRhsEq)))

/-- Pointwise `1`-Lipschitz activation predicate. -/
def rademacher_IsOneLip (σ : ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, |σ u - σ v| ≤ |u - v|

/-- Positive-homogeneous activation predicate (`σ (c * u) = c * σ u` for `0 ≤ c`). -/
def rademacher_IsPosHom (σ : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ u : ℝ, σ (c * u) = c * σ u

theorem rademacher_posHom_zero {σ : ℝ → ℝ} (hPos : rademacher_IsPosHom σ) : σ 0 = 0 := by
  simpa using hPos 0 le_rfl 0

/-- Squared Frobenius norm of a rectangular `d_out × d_in` matrix. -/
def rademacher_rectFrobSqNorm {d_out d_in : ℕ} (W : Fin d_out → Fin d_in → ℝ) : ℝ :=
  ∑ r : Fin d_out, eucSqNorm (W r)

/-- Frobenius norm of a rectangular `d_out × d_in` matrix. -/
noncomputable def rademacher_rectFrobNorm {d_out d_in : ℕ} (W : Fin d_out → Fin d_in → ℝ) : ℝ :=
  Real.sqrt (rademacher_rectFrobSqNorm W)

theorem rademacher_rectFrobSqNorm_nonneg {d_out d_in : ℕ} (W : Fin d_out → Fin d_in → ℝ) :
    0 ≤ rademacher_rectFrobSqNorm W :=
  Finset.sum_nonneg fun r _ => eucSqNorm_nonneg (W r)

theorem rademacher_rectFrobNorm_nonneg {d_out d_in : ℕ} (W : Fin d_out → Fin d_in → ℝ) :
    0 ≤ rademacher_rectFrobNorm W :=
  Real.sqrt_nonneg _

theorem rademacher_rectFrobNorm_sq {d_out d_in : ℕ} (W : Fin d_out → Fin d_in → ℝ) :
    rademacher_rectFrobNorm W ^ 2 = rademacher_rectFrobSqNorm W :=
  Real.sq_sqrt (rademacher_rectFrobSqNorm_nonneg W)

theorem rademacher_rectFrobNorm_zero {d_out d_in : ℕ} :
    rademacher_rectFrobNorm (0 : Fin d_out → Fin d_in → ℝ) = 0 := by
  unfold rademacher_rectFrobNorm rademacher_rectFrobSqNorm eucSqNorm eucDot
  simp

/-- Rectangular matrix-vector product `(W x)_r = eucDot (W r) x`. -/
def rademacher_rectMatVec {d_out d_in : ℕ} (W : Fin d_out → Fin d_in → ℝ)
    (x : Fin d_in → ℝ) : Fin d_out → ℝ :=
  fun r => eucDot (W r) x

/-- Activated neural layer `r ↦ σ (eucDot (W r) x)`. -/
def rademacher_actLayer {d_out d_in : ℕ} (σ : ℝ → ℝ) (W : Fin d_out → Fin d_in → ℝ)
    (x : Fin d_in → ℝ) : Fin d_out → ℝ :=
  fun r => σ (eucDot (W r) x)

theorem rademacher_rectMatVec_eucNorm_le {d_out d_in : ℕ} (W : Fin d_out → Fin d_in → ℝ)
    (x : Fin d_in → ℝ) :
    eucNorm (rademacher_rectMatVec W x) ≤ rademacher_rectFrobNorm W * eucNorm x := by
  have hSq : eucSqNorm (rademacher_rectMatVec W x) ≤
      rademacher_rectFrobSqNorm W * eucSqNorm x := by
    unfold eucSqNorm eucDot rademacher_rectMatVec rademacher_rectFrobSqNorm
    calc ∑ r : Fin d_out, eucDot (W r) x * eucDot (W r) x
        = ∑ r : Fin d_out, (eucDot (W r) x) ^ 2 :=
          Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ r : Fin d_out, eucSqNorm (W r) * eucSqNorm x :=
          Finset.sum_le_sum fun r _ => eucDot_sq_le_mul_eucSqNorm (W r) x
      _ = (∑ r : Fin d_out, eucSqNorm (W r)) * eucSqNorm x := (Finset.sum_mul _ _ _).symm
  have hMulNN : 0 ≤ rademacher_rectFrobNorm W * eucNorm x :=
    mul_nonneg (rademacher_rectFrobNorm_nonneg W) (eucNorm_nonneg x)
  have hSqLe : eucNorm (rademacher_rectMatVec W x) ^ 2 ≤
      (rademacher_rectFrobNorm W * eucNorm x) ^ 2 := by
    rw [eucNorm_sq, mul_pow, rademacher_rectFrobNorm_sq, eucNorm_sq]
    exact hSq
  have hAbs := sq_le_sq.mp hSqLe
  rwa [abs_of_nonneg (eucNorm_nonneg _), abs_of_nonneg hMulNN] at hAbs

theorem rademacher_actLayer_eucNorm_le {d_out d_in : ℕ} {σ : ℝ → ℝ}
    (hLip : rademacher_IsOneLip σ) (hZero : σ 0 = 0)
    (W : Fin d_out → Fin d_in → ℝ) (x : Fin d_in → ℝ) :
    eucNorm (rademacher_actLayer σ W x) ≤ rademacher_rectFrobNorm W * eucNorm x := by
  have hSq : eucSqNorm (rademacher_actLayer σ W x) ≤ eucSqNorm (rademacher_rectMatVec W x) := by
    unfold eucSqNorm eucDot rademacher_actLayer rademacher_rectMatVec
    refine Finset.sum_le_sum fun r _ => ?_
    have hAbs : |σ (eucDot (W r) x)| ≤ |eucDot (W r) x| := by
      simpa [hZero] using hLip (eucDot (W r) x) 0
    have hSqComp := sq_le_sq.mpr hAbs
    linarith
  exact le_trans (Real.sqrt_le_sqrt hSq) (rademacher_rectMatVec_eucNorm_le W x)

theorem rademacher_eucDot_sum_right {ι : Type*} {d : ℕ} (s : Finset ι)
    (v : Fin d → ℝ) (f : ι → Fin d → ℝ) :
    eucDot v (∑ i ∈ s, f i) = ∑ i ∈ s, eucDot v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [eucDot_zero_right]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, eucDot_add_right, ih]

theorem rademacher_eucNorm_sum_le {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d → ℝ) :
    eucNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, eucNorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [eucNorm_zero]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (eucNorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem rademacher_abs_eucNorm_sub_le {d : ℕ} (u v : Fin d → ℝ) :
    |eucNorm u - eucNorm v| ≤ eucNorm (u - v) := by
  have h1 : eucNorm u ≤ eucNorm (u - v) + eucNorm v := by
    have heq : u = (u - v) + v := by abel
    conv_lhs => rw [heq]
    exact eucNorm_add_le (u - v) v
  have h2 : eucNorm v ≤ eucNorm (u - v) + eucNorm u := by
    have heq : v = (v - u) + u := by abel
    conv_lhs => rw [heq]
    rw [eucNorm_sub_comm u v]
    exact eucNorm_add_le (v - u) u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Golowich–Rakhlin–Shamir One-Layer Moment Peeling Step (`rademacher_relu_peeling_step`):**
For any `1`-Lipschitz positive-homogeneous activation `σ` and Frobenius-bounded layer
`rademacher_rectFrobNorm W ≤ M`, peeling the top layer doubles the MGF prefactor by `2` and scales
the exponent multiplier from `t` to `t * M`, with zero dependence on the output width `d_out`. -/
theorem rademacher_relu_peeling_step {Θ : Type*} {m d_in d_out : ℕ}
    (P : Set Θ) (hP : P.Nonempty)
    (h : Θ → Fin m → Fin d_in → ℝ)
    (hBh : ∃ Bh : ℝ, ∀ θ : P, ∀ i : Fin m, eucNorm (h θ.1 i) ≤ Bh)
    {σ : ℝ → ℝ} (hLip : rademacher_IsOneLip σ) (hPos : rademacher_IsPosHom σ)
    {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) :
    (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
      ⨆ p : {p : Θ × (Fin d_out → Fin d_in → ℝ) //
          p.1 ∈ P ∧ rademacher_rectFrobNorm p.2 ≤ M},
        Real.exp (t * eucNorm (∑ i : Fin m,
          rademacherSign (σ_rad i) • rademacher_actLayer σ p.1.2 (h p.1.1 i))) ≤
    2 * ((1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
      ⨆ θ : P, Real.exp ((t * M) * eucNorm (∑ i : Fin m,
        rademacherSign (σ_rad i) • h θ.1 i))) := by
  have hZero : σ 0 = 0 := rademacher_posHom_zero hPos
  rcases hBh with ⟨Bh, hBh⟩
  haveI : Nonempty P := hP.to_subtype
  have hPEx : ∃ θ₀, θ₀ ∈ P := hP
  obtain ⟨θ_init, hθ_init⟩ := hPEx
  haveI : Nonempty {p : Θ × (Fin d_out → Fin d_in → ℝ) //
      p.1 ∈ P ∧ rademacher_rectFrobNorm p.2 ≤ M} :=
    ⟨⟨(θ_init, 0), hθ_init, by rw [rademacher_rectFrobNorm_zero]; exact hM⟩⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmPos
  · have hLhs0 :
        (1 / (2 ^ 0 : ℝ)) * ∑ σ_rad : Fin 0 → Bool,
          ⨆ p : {p : Θ × (Fin d_out → Fin d_in → ℝ) //
              p.1 ∈ P ∧ rademacher_rectFrobNorm p.2 ≤ M},
            Real.exp (t * eucNorm (∑ i : Fin 0,
              rademacherSign (σ_rad i) • rademacher_actLayer σ p.1.2 (h p.1.1 i))) = 1 := by
      simp [eucNorm_zero]
    have hRhs0 :
        2 * ((1 / (2 ^ 0 : ℝ)) * ∑ σ_rad : Fin 0 → Bool,
          ⨆ θ : P, Real.exp ((t * M) * eucNorm (∑ i : Fin 0,
            rademacherSign (σ_rad i) • h θ.1 i))) = 2 := by
      simp [eucNorm_zero]
    rw [hLhs0, hRhs0]
    norm_num
  · let U : Set (Fin d_in → ℝ) := {w | eucNorm w ≤ 1}
    have hU : U.Nonempty := ⟨0, by simp [U, eucNorm_zero]⟩
    let Q : Set (Θ × (Fin d_in → ℝ)) := P ×ˢ U
    have hQ : Q.Nonempty := hP.prod hU
    haveI : Nonempty Q := hQ.to_subtype
    have hBddQ : ∀ (sSign : ℝ) (σ_rad : Fin m → Bool),
        BddAbove (Set.range fun q : Q =>
          Real.exp (sSign * ∑ i : Fin m,
            rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i)))) := by
      intro sSign σ_rad
      refine ⟨Real.exp (|sSign| * ((m : ℝ) * Bh)), ?_⟩
      rintro _ ⟨q, rfl⟩
      refine Real.exp_le_exp.mpr ?_
      have hSumAbs : |∑ i : Fin m, rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))| ≤
          (m : ℝ) * Bh := by
        calc |∑ i : Fin m, rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))|
            ≤ ∑ i : Fin m, |rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin m, Bh := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have hSign : |rademacherSign (σ_rad i)| = 1 := by
                cases σ_rad i <;> simp [rademacherSign]
              rw [hSign, one_mul]
              have hSig : |σ (eucDot q.1.2 (h q.1.1 i))| ≤ |eucDot q.1.2 (h q.1.1 i)| := by
                simpa [hZero] using hLip _ 0
              have hCS := abs_eucDot_le_mul_eucNorm q.1.2 (h q.1.1 i)
              have hq2 : eucNorm q.1.2 ≤ 1 := q.2.2
              have hqi : eucNorm (h q.1.1 i) ≤ Bh := hBh ⟨q.1.1, q.2.1⟩ i
              calc |σ (eucDot q.1.2 (h q.1.1 i))|
                  ≤ |eucDot q.1.2 (h q.1.1 i)| := hSig
                _ ≤ eucNorm q.1.2 * eucNorm (h q.1.1 i) := hCS
                _ ≤ 1 * Bh := mul_le_mul hq2 hqi (eucNorm_nonneg _) zero_le_one
                _ = Bh := one_mul Bh
          _ = (m : ℝ) * Bh := by simp [nsmul_eq_mul]
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hSumAbs (abs_nonneg _))
    have hPeelTerm : ∀ σ_rad : Fin m → Bool,
        ⨆ p : {p : Θ × (Fin d_out → Fin d_in → ℝ) //
            p.1 ∈ P ∧ rademacher_rectFrobNorm p.2 ≤ M},
          Real.exp (t * eucNorm (∑ i : Fin m,
            rademacherSign (σ_rad i) • rademacher_actLayer σ p.1.2 (h p.1.1 i))) ≤
        (⨆ q : Q, Real.exp ((t * M) * ∑ i : Fin m,
          rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i)))) +
        (⨆ q : Q, Real.exp (-(t * M) * ∑ i : Fin m,
          rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i)))) := by
      intro σ_rad
      rcases Nat.eq_zero_or_pos d_out with hd0 | hdPos
      · subst hd0
        refine ciSup_le fun p => ?_
        have hS0 : eucNorm (∑ i : Fin m,
            rademacherSign (σ_rad i) • rademacher_actLayer σ p.1.2 (h p.1.1 i)) = 0 := by
          unfold eucNorm eucSqNorm eucDot
          simp
        rw [hS0, mul_zero, Real.exp_zero]
        obtain ⟨θ₀, hθ₀⟩ := hP
        let q₀ : Q := ⟨(θ₀, 0), hθ₀, by simp [U, eucNorm_zero]⟩
        have hEq0 : Real.exp ((t * M) * ∑ i : Fin m,
            rademacherSign (σ_rad i) * σ (eucDot (0 : Fin d_in → ℝ) (h θ₀ i))) = 1 := by
          simp [eucDot_zero_left, hZero]
        have h1 : 1 ≤ ⨆ q : Q, Real.exp ((t * M) * ∑ i : Fin m,
            rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))) := by
          rw [← hEq0]
          exact le_ciSup (hBddQ (t * M) σ_rad) q₀
        have h2 : 0 ≤ ⨆ q : Q, Real.exp (-(t * M) * ∑ i : Fin m,
            rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))) :=
          le_trans (Real.exp_pos _).le (le_ciSup (hBddQ (-(t * M)) σ_rad) q₀)
        linarith
      · refine ciSup_le fun p => ?_
        rcases p with ⟨⟨θ, W⟩, hθP, hWM⟩
        let S_sum := ∑ i : Fin m,
          rademacherSign (σ_rad i) • rademacher_actLayer σ W (h θ i)
        let wUnit : Fin d_out → Fin d_in → ℝ := fun r =>
          if eucNorm (W r) = 0 then 0 else (1 / eucNorm (W r)) • W r
        have hwUnit : ∀ r : Fin d_out, eucNorm (wUnit r) ≤ 1 := by
          intro r
          dsimp only [wUnit]
          split_ifs with h0
          · simp [eucNorm_zero]
          · rw [eucNorm_smul, abs_of_pos (one_div_pos.mpr (lt_of_le_of_ne (eucNorm_nonneg _)
              (Ne.symm h0))), one_div_mul_cancel h0]
        let Z : Fin d_out → ℝ := fun r =>
          ∑ i : Fin m, rademacherSign (σ_rad i) * σ (eucDot (wUnit r) (h θ i))
        obtain ⟨rStar, _, hrMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d_out))
          (fun r => |Z r|) ⟨⟨0, hdPos⟩, Finset.mem_univ _⟩
        have hSqEq : eucSqNorm S_sum = ∑ r : Fin d_out, (eucNorm (W r)) ^ 2 * (Z r) ^ 2 := by
          unfold eucSqNorm eucDot
          simp only [S_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rademacher_actLayer]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hTerm : ∀ i : Fin m,
              rademacherSign (σ_rad i) * σ (eucDot (W r) (h θ i)) =
                eucNorm (W r) * (rademacherSign (σ_rad i) * σ (eucDot (wUnit r) (h θ i))) := by
            intro i
            by_cases h0 : eucNorm (W r) = 0
            · have hWr0 : W r = 0 := (eucNorm_eq_zero_iff (W r)).mp h0
              simp [hWr0, eucDot_zero_left, hZero, eucNorm_zero]
            · have hWrEq : W r = eucNorm (W r) • wUnit r := by
                dsimp only [wUnit]
                rw [if_neg h0, smul_smul, mul_one_div_cancel h0, one_smul]
              conv_lhs => rw [hWrEq, eucDot_smul_left, hPos (eucNorm (W r)) (eucNorm_nonneg _) _]
              ring
          simp_rw [hTerm, ← Finset.mul_sum]
          dsimp only [Z]
          ring
        have hSqLe : eucSqNorm S_sum ≤ (M * |Z rStar|) ^ 2 := by
          rw [hSqEq]
          calc ∑ r : Fin d_out, (eucNorm (W r)) ^ 2 * (Z r) ^ 2
              ≤ ∑ r : Fin d_out, (eucNorm (W r)) ^ 2 * (Z rStar) ^ 2 := by
                refine Finset.sum_le_sum fun r _ => ?_
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                exact sq_le_sq.mpr (hrMax r (Finset.mem_univ r))
            _ = (∑ r : Fin d_out, (eucNorm (W r)) ^ 2) * (Z rStar) ^ 2 :=
                (Finset.sum_mul _ _ _).symm
            _ = rademacher_rectFrobSqNorm W * (Z rStar) ^ 2 := by
                congr 1
                refine Finset.sum_congr rfl fun r _ => eucNorm_sq (W r)
            _ ≤ M ^ 2 * (Z rStar) ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                rw [← rademacher_rectFrobNorm_sq W]
                exact pow_le_pow_left₀ (rademacher_rectFrobNorm_nonneg W) hWM 2
            _ = (M * |Z rStar|) ^ 2 := by
                rw [mul_pow, sq_abs]
        have hNormRStar : eucNorm S_sum ≤ M * |Z rStar| := by
          have hSqBound : eucNorm S_sum ^ 2 ≤ (M * |Z rStar|) ^ 2 := by
            rw [eucNorm_sq]
            exact hSqLe
          have hAbs := sq_le_sq.mp hSqBound
          rwa [abs_of_nonneg (eucNorm_nonneg _),
            abs_of_nonneg (mul_nonneg hM (abs_nonneg _))] at hAbs
        have hExpMul : Real.exp (t * eucNorm S_sum) ≤ Real.exp ((t * M) * |Z rStar|) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hNormRStar ht])
        let qStar : Q := ⟨(θ, wUnit rStar), hθP, hwUnit rStar⟩
        rcases le_total 0 (Z rStar) with hZ | hZ
        · rw [abs_of_nonneg hZ] at hExpMul
          have hLe1 : Real.exp ((t * M) * Z rStar) ≤
              ⨆ q : Q, Real.exp ((t * M) * ∑ i : Fin m,
                rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))) :=
            le_ciSup (hBddQ (t * M) σ_rad) qStar
          have hNN2 : 0 ≤ ⨆ q : Q, Real.exp (-(t * M) * ∑ i : Fin m,
              rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))) :=
            le_trans (Real.exp_pos _).le (le_ciSup (hBddQ (-(t * M)) σ_rad) qStar)
          linarith
        · rw [abs_of_nonpos hZ] at hExpMul
          have hEqNeg : (t * M) * (-Z rStar) = -(t * M) * Z rStar := by ring
          rw [hEqNeg] at hExpMul
          have hLe2 : Real.exp (-(t * M) * Z rStar) ≤
              ⨆ q : Q, Real.exp (-(t * M) * ∑ i : Fin m,
                rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))) :=
            le_ciSup (hBddQ (-(t * M)) σ_rad) qStar
          have hNN1 : 0 ≤ ⨆ q : Q, Real.exp ((t * M) * ∑ i : Fin m,
              rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))) :=
            le_trans (Real.exp_pos _).le (le_ciSup (hBddQ (t * M) σ_rad) qStar)
          linarith
    have hSumSplit :
        ∑ σ_rad : Fin m → Bool,
          ⨆ p : {p : Θ × (Fin d_out → Fin d_in → ℝ) //
              p.1 ∈ P ∧ rademacher_rectFrobNorm p.2 ≤ M},
            Real.exp (t * eucNorm (∑ i : Fin m,
              rademacherSign (σ_rad i) • rademacher_actLayer σ p.1.2 (h p.1.1 i))) ≤
        2 * ∑ σ_rad : Fin m → Bool,
          ⨆ q : Q, Real.exp ((t * M) * ∑ i : Fin m,
            rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))) := by
      have h1 :
          ∑ σ_rad : Fin m → Bool,
            ⨆ p : {p : Θ × (Fin d_out → Fin d_in → ℝ) //
                p.1 ∈ P ∧ rademacher_rectFrobNorm p.2 ≤ M},
              Real.exp (t * eucNorm (∑ i : Fin m,
                rademacherSign (σ_rad i) • rademacher_actLayer σ p.1.2 (h p.1.1 i))) ≤
          (∑ σ_rad : Fin m → Bool,
            ⨆ q : Q, Real.exp ((t * M) * ∑ i : Fin m,
              rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i)))) +
          (∑ σ_rad : Fin m → Bool,
            ⨆ q : Q, Real.exp (-(t * M) * ∑ i : Fin m,
              rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i)))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun σ_rad _ => hPeelTerm σ_rad
      have hFlip :
          (∑ σ_rad : Fin m → Bool,
            ⨆ q : Q, Real.exp (-(t * M) * ∑ i : Fin m,
              rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i)))) =
          ∑ σ_rad : Fin m → Bool,
            ⨆ q : Q, Real.exp ((t * M) * ∑ i : Fin m,
              rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))) := by
        rw [← (negSignEquiv m).sum_comp]
        refine Finset.sum_congr rfl fun σ_rad _ => ?_
        refine iSup_congr fun q => congrArg Real.exp ?_
        simp only [negSignEquiv, Equiv.coe_fn_mk, rademacherSign_not]
        have hNeg : ∑ i : Fin m, -rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i)) =
            -(∑ i : Fin m, rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hNeg]
        ring
      linarith
    have htM : 0 ≤ t * M := mul_nonneg ht hM
    have hHomEq :
        ∑ σ_rad : Fin m → Bool,
          ⨆ q : Q, Real.exp ((t * M) * ∑ i : Fin m,
            rademacherSign (σ_rad i) * σ (eucDot q.1.2 (h q.1.1 i))) =
        ∑ σ_rad : Fin m → Bool,
          ⨆ q : Q, Real.exp (0 + ∑ i : Fin m,
            rademacherSign (σ_rad i) * σ ((t * M) * eucDot q.1.2 (h q.1.1 i))) := by
      refine Finset.sum_congr rfl fun σ_rad _ => iSup_congr fun q => congrArg Real.exp ?_
      rw [zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hPos (t * M) htM]
      ring
    have hContract := rademacher_exp_contraction_iSup Q hQ m (fun _ => 0)
      (fun q i => (t * M) * eucDot q.2 (h q.1 i)) σ hLip hZero
      ⟨0, fun _ => by simp⟩
      ⟨(t * M) * Bh, fun q i => by
        rw [abs_mul, abs_of_nonneg htM]
        refine mul_le_mul_of_nonneg_left ?_ htM
        exact (abs_eucDot_le_mul_eucNorm _ _).trans
          (mul_le_mul q.2.2 (hBh ⟨q.1.1, q.2.1⟩ i) (eucNorm_nonneg _) zero_le_one
            |>.trans (by rw [one_mul]))⟩
    have hDotBound :
        ∑ σ_rad : Fin m → Bool,
          ⨆ q : Q, Real.exp (0 + ∑ i : Fin m,
            rademacherSign (σ_rad i) * ((t * M) * eucDot q.1.2 (h q.1.1 i))) ≤
        ∑ σ_rad : Fin m → Bool,
          ⨆ θ : P, Real.exp ((t * M) * eucNorm (∑ i : Fin m,
            rademacherSign (σ_rad i) • h θ.1 i)) := by
      have hBddP : ∀ σ_rad : Fin m → Bool, BddAbove (Set.range fun θ : P =>
          Real.exp ((t * M) * eucNorm (∑ i : Fin m, rademacherSign (σ_rad i) • h θ.1 i))) := by
        intro σ_rad
        refine ⟨Real.exp ((t * M) * ((m : ℝ) * Bh)), ?_⟩
        rintro _ ⟨θ, rfl⟩
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ htM)
        calc eucNorm (∑ i : Fin m, rademacherSign (σ_rad i) • h θ.1 i)
            ≤ ∑ i : Fin m, eucNorm (rademacherSign (σ_rad i) • h θ.1 i) :=
              rademacher_eucNorm_sum_le Finset.univ _
          _ ≤ ∑ _i : Fin m, Bh := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [eucNorm_smul]
              have hSign : |rademacherSign (σ_rad i)| = 1 := by
                cases σ_rad i <;> simp [rademacherSign]
              rw [hSign, one_mul]
              exact hBh θ i
          _ = (m : ℝ) * Bh := by simp [nsmul_eq_mul]
      refine Finset.sum_le_sum fun σ_rad _ => ciSup_le fun q => ?_
      have hExpLe : Real.exp (0 + ∑ i : Fin m,
          rademacherSign (σ_rad i) * ((t * M) * eucDot q.1.2 (h q.1.1 i))) ≤
          Real.exp ((t * M) * eucNorm (∑ i : Fin m,
            rademacherSign (σ_rad i) • h q.1.1 i)) := by
        refine Real.exp_le_exp.mpr ?_
        have hSumEq : 0 + ∑ i : Fin m,
            rademacherSign (σ_rad i) * ((t * M) * eucDot q.1.2 (h q.1.1 i)) =
            (t * M) * eucDot q.1.2 (∑ i : Fin m, rademacherSign (σ_rad i) • h q.1.1 i) := by
          rw [zero_add, rademacher_eucDot_sum_right Finset.univ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [eucDot_smul_right]
          ring
        rw [hSumEq]
        refine mul_le_mul_of_nonneg_left ?_ htM
        exact (eucDot_le_mul_eucNorm q.1.2 _).trans
          (mul_le_mul_of_nonneg_right q.2.2 (eucNorm_nonneg _) |>.trans (by rw [one_mul]))
      exact hExpLe.trans (le_ciSup (hBddP σ_rad) ⟨q.1.1, q.2.1⟩)
    have hAll := hSumSplit.trans (mul_le_mul_of_nonneg_left
      (hHomEq ▸ (hContract.trans hDotBound)) (by norm_num))
    have hMul := mul_le_mul_of_nonneg_left hAll (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m : ℝ))
    linarith

/-! ## 3. Golowich–Rakhlin–Shamir Width-Free Bound & Margin Generalization (`rademacher_golowich_rakhlin_shamir_width_free`) -/

/-- Finite McDiarmid MGF bound over uniform Rademacher signs `Fin m → Bool`. -/
theorem rademacher_finite_mcdiarmid_mgf_le : ∀ (m : ℕ) (f : (Fin m → Bool) → ℝ)
    (c : Fin m → ℝ),
    (∀ (σ : Fin m → Bool) (i : Fin m) (b : Bool), |f σ - f (Function.update σ i b)| ≤ c i) →
    (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Real.exp (f σ) ≤
      Real.exp ((1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, f σ +
        (1 / 8) * ∑ i : Fin m, (c i) ^ 2)
  | 0, f, _, _ => by
      simp
  | m + 1, f, c, hDiff => by
      let f0 : (Fin m → Bool) → ℝ := fun τ => f (consBoolEquiv m (true, τ))
      let f1 : (Fin m → Bool) → ℝ := fun τ => f (consBoolEquiv m (false, τ))
      let g : (Fin m → Bool) → ℝ := fun τ => (f0 τ + f1 τ) / 2
      have hc0 : 0 ≤ c 0 := by
        let σ0 : Fin (m + 1) → Bool := fun _ => true
        exact (abs_nonneg _).trans (hDiff σ0 0 false)
      have hSplitDiff : ∀ τ : Fin m → Bool, |f0 τ - f1 τ| ≤ c 0 := by
        intro τ
        have hEqUpd : Function.update (consBoolEquiv m (true, τ)) 0 false =
            consBoolEquiv m (false, τ) := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [consBoolEquiv, Function.update]
          · intro j
            simp [consBoolEquiv, Function.update, Fin.succ_ne_zero j]
        simpa [f0, f1, hEqUpd] using hDiff (consBoolEquiv m (true, τ)) 0 false
      have hHeadStep : ∀ τ : Fin m → Bool,
          (Real.exp (f0 τ) + Real.exp (f1 τ)) / 2 ≤
            Real.exp (g τ + (c 0) ^ 2 / 8) := by
        intro τ
        have hId : (Real.exp (f0 τ) + Real.exp (f1 τ)) / 2 =
            Real.exp (g τ) * ((Real.exp ((f0 τ - f1 τ) / 2) + Real.exp (-((f0 τ - f1 τ) / 2))) / 2) := by
          have h1 : Real.exp (f0 τ) = Real.exp (g τ) * Real.exp ((f0 τ - f1 τ) / 2) := by
            rw [← Real.exp_add]; congr 1; dsimp only [g]; ring
          have h2 : Real.exp (f1 τ) = Real.exp (g τ) * Real.exp (-((f0 τ - f1 τ) / 2)) := by
            rw [← Real.exp_add]; congr 1; dsimp only [g]; ring
          rw [h1, h2]
          ring
        rw [hId]
        have hCosh := cosh_avg_le_exp_half_sq ((f0 τ - f1 τ) / 2)
        have hSq : ((f0 τ - f1 τ) / 2) ^ 2 / 2 ≤ (c 0) ^ 2 / 8 := by
          have hAbsSq : (f0 τ - f1 τ) ^ 2 ≤ (c 0) ^ 2 := by
            have h1 := abs_le.mp (hSplitDiff τ)
            nlinarith [h1.1, h1.2, hc0]
          linarith
        have hExp := hCosh.trans (Real.exp_le_exp.mpr hSq)
        have hMul := mul_le_mul_of_nonneg_left hExp (Real.exp_pos (g τ)).le
        rwa [← Real.exp_add] at hMul
      have hTailDiff : ∀ (τ : Fin m → Bool) (i : Fin m) (b : Bool),
          |g τ - g (Function.update τ i b)| ≤ c i.succ := by
        intro τ i b
        have hUpd : ∀ b0 : Bool,
            Function.update (consBoolEquiv m (b0, τ)) i.succ b =
              consBoolEquiv m (b0, Function.update τ i b) := by
          intro b0
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [consBoolEquiv, Function.update, (Fin.succ_ne_zero i).symm]
          · intro k
            by_cases hk : k = i
            · subst hk; simp [consBoolEquiv, Function.update]
            · simp [consBoolEquiv, Function.update, hk]
        have hD0 := hDiff (consBoolEquiv m (true, τ)) i.succ b
        have hD1 := hDiff (consBoolEquiv m (false, τ)) i.succ b
        rw [hUpd true] at hD0
        rw [hUpd false] at hD1
        have hG : g τ - g (Function.update τ i b) =
            ((f0 τ - f0 (Function.update τ i b)) + (f1 τ - f1 (Function.update τ i b))) / 2 := by
          dsimp only [g]
          ring
        rw [hG, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hTri := abs_add_le (f0 τ - f0 (Function.update τ i b)) (f1 τ - f1 (Function.update τ i b))
        linarith
      have hIH := rademacher_finite_mcdiarmid_mgf_le m g (fun i => c i.succ) hTailDiff
      have hLhsSplit :
          (1 / (2 ^ (m + 1) : ℝ)) * ∑ σ : Fin (m + 1) → Bool, Real.exp (f σ) =
          (1 / (2 ^ m : ℝ)) * ∑ τ : Fin m → Bool, (Real.exp (f0 τ) + Real.exp (f1 τ)) / 2 := by
        rw [← (consBoolEquiv m).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        have hEach : ∀ τ : Fin m → Bool,
            (∑ b : Bool, Real.exp (f (consBoolEquiv m (b, τ)))) = Real.exp (f0 τ) + Real.exp (f1 τ) := by
          intro τ
          rw [Fintype.sum_bool, add_comm]
        rw [Finset.sum_congr rfl fun τ _ => hEach τ, pow_succ, ← Finset.sum_div]
        ring
      have hAvgEq :
          (1 / (2 ^ (m + 1) : ℝ)) * ∑ σ : Fin (m + 1) → Bool, f σ =
          (1 / (2 ^ m : ℝ)) * ∑ τ : Fin m → Bool, g τ := by
        rw [← (consBoolEquiv m).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        have hEach : ∀ τ : Fin m → Bool,
            (∑ b : Bool, f (consBoolEquiv m (b, τ))) = f0 τ + f1 τ := by
          intro τ
          rw [Fintype.sum_bool, add_comm]
        rw [Finset.sum_congr rfl fun τ _ => hEach τ, pow_succ]
        dsimp only [g]
        rw [← Finset.sum_div]
        ring
      calc (1 / (2 ^ (m + 1) : ℝ)) * ∑ σ : Fin (m + 1) → Bool, Real.exp (f σ)
          = (1 / (2 ^ m : ℝ)) * ∑ τ : Fin m → Bool, (Real.exp (f0 τ) + Real.exp (f1 τ)) / 2 :=
            hLhsSplit
        _ ≤ (1 / (2 ^ m : ℝ)) * ∑ τ : Fin m → Bool, Real.exp (g τ + (c 0) ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => hHeadStep τ) (by positivity)
        _ = Real.exp ((c 0) ^ 2 / 8) * ((1 / (2 ^ m : ℝ)) * ∑ τ : Fin m → Bool, Real.exp (g τ)) := by
            have hPull : ∑ τ : Fin m → Bool, Real.exp (g τ + (c 0) ^ 2 / 8) =
                Real.exp ((c 0) ^ 2 / 8) * ∑ τ : Fin m → Bool, Real.exp (g τ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun τ _ => ?_
              rw [Real.exp_add, mul_comm]
            rw [hPull]; ring
        _ ≤ Real.exp ((c 0) ^ 2 / 8) *
              Real.exp ((1 / (2 ^ m : ℝ)) * ∑ τ : Fin m → Bool, g τ +
                (1 / 8) * ∑ i : Fin m, (c i.succ) ^ 2) :=
            mul_le_mul_of_nonneg_left hIH (Real.exp_pos _).le
        _ = Real.exp ((1 / (2 ^ (m + 1) : ℝ)) * ∑ σ : Fin (m + 1) → Bool, f σ +
              (1 / 8) * ∑ i : Fin (m + 1), (c i) ^ 2) := by
            rw [← Real.exp_add, hAvgEq, Fin.sum_univ_succ]
            congr 1
            ring

/-- Finite Cauchy–Schwarz / Jensen variance bound: `(E_σ[Z])^2 ≤ E_σ[Z^2]`. -/
theorem rademacher_avg_sq_le_avg_sq (m : ℕ) (Z : (Fin m → Bool) → ℝ) :
    ((1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Z σ) ^ 2 ≤
      (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, (Z σ) ^ 2 := by
  let μ : ℝ := (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Z σ
  have hCard : (Fintype.card (Fin m → Bool) : ℝ) = (2 ^ m : ℝ) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have h2mPos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hVarNN : 0 ≤ (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, (Z σ - μ) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hExpand : (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, (Z σ - μ) ^ 2 =
      (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, (Z σ) ^ 2 - μ ^ 2 := by
    have hSum : ∑ σ : Fin m → Bool, (Z σ - μ) ^ 2 =
        (∑ σ : Fin m → Bool, (Z σ) ^ 2) - 2 * μ * (∑ σ : Fin m → Bool, Z σ) +
          (2 ^ m : ℝ) * μ ^ 2 := by
      have hTerm : ∀ σ : Fin m → Bool, (Z σ - μ) ^ 2 = (Z σ) ^ 2 - 2 * μ * Z σ + μ ^ 2 :=
        fun σ => by ring
      rw [Finset.sum_congr rfl fun σ _ => hTerm σ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard, ← Finset.mul_sum]
    rw [hSum]
    have hμEq : ∑ σ : Fin m → Bool, Z σ = (2 ^ m : ℝ) * μ := by
      dsimp only [μ]
      field_simp [h2mPos.ne']
    rw [hμEq]
    field_simp [h2mPos.ne']
    ring
  linarith

/-- Orthogonality of distinct Rademacher coordinates: `∑ σ, σ i * σ j = 0` for `i ≠ j`. -/
theorem rademacher_sum_sign_mul_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    ∑ σ : Fin m → Bool, rademacherSign (σ i) * rademacherSign (σ j) = 0 := by
  have hEq : ∑ σ : Fin m → Bool, rademacherSign (σ i) * rademacherSign (σ j) =
      ∑ σ : Fin m → Bool, -(rademacherSign (σ i) * rademacherSign (σ j)) := by
    rw [← (flipCoordEquiv i).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [flipCoordEquiv, Function.update, hij.symm, rademacherSign_not]
  rw [Finset.sum_neg_distrib] at hEq
  linarith

/-- Width-free expected norm bound: `E_σ [ ‖∑ i, σ_i • x_i‖₂ ] ≤ √m * B_X`. -/
theorem rademacher_vecSum_norm_avg_le {m d : ℕ} (x : Fin m → Fin d → ℝ)
    {B_X : ℝ} (hB : 0 ≤ B_X) (hx : ∀ i : Fin m, eucNorm (x i) ≤ B_X) :
    (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool,
      eucNorm (∑ i : Fin m, rademacherSign (σ i) • x i) ≤ Real.sqrt m * B_X := by
  let Z : (Fin m → Bool) → ℝ := fun σ => eucNorm (∑ i : Fin m, rademacherSign (σ i) • x i)
  have hSq : ((1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Z σ) ^ 2 ≤
      (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, (Z σ) ^ 2 :=
    rademacher_avg_sq_le_avg_sq m Z
  have hExpSq : (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, (Z σ) ^ 2 =
      ∑ i : Fin m, eucSqNorm (x i) := by
    have hZsq : ∀ σ : Fin m → Bool, (Z σ) ^ 2 =
        ∑ j : Fin d, ∑ i : Fin m, ∑ i' : Fin m,
          (rademacherSign (σ i) * rademacherSign (σ i')) * (x i j * x i' j) := by
      intro σ
      dsimp only [Z]
      rw [eucNorm_sq]
      unfold eucSqNorm eucDot
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => by ring
    rw [Finset.sum_congr rfl fun σ _ => hZsq σ]
    rw [Finset.sum_comm]
    have hSwap1 :
        ∑ j : Fin d, ∑ σ : Fin m → Bool, ∑ i : Fin m, ∑ i' : Fin m,
          (rademacherSign (σ i) * rademacherSign (σ i')) * (x i j * x i' j) =
        ∑ j : Fin d, ∑ i : Fin m, ∑ i' : Fin m,
          (∑ σ : Fin m → Bool, rademacherSign (σ i) * rademacherSign (σ i')) * (x i j * x i' j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [← Finset.sum_mul]
    rw [hSwap1]
    have hOrtho : ∀ j : Fin d, ∀ i : Fin m,
        ∑ i' : Fin m,
          (∑ σ : Fin m → Bool, rademacherSign (σ i) * rademacherSign (σ i')) * (x i j * x i' j) =
        (2 ^ m : ℝ) * (x i j * x i j) := by
      intro j i
      rw [Finset.sum_eq_single i]
      · have hDiag : ∑ σ : Fin m → Bool, rademacherSign (σ i) * rademacherSign (σ i) = (2 ^ m : ℝ) := by
          have h1 : ∀ σ : Fin m → Bool, rademacherSign (σ i) * rademacherSign (σ i) = 1 := by
            intro σ; cases σ i <;> norm_num [rademacherSign]
          rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp [Fintype.card_bool, Fintype.card_fin]
        rw [hDiag]
      · intro i' _ hi'
        rw [rademacher_sum_sign_mul_ne hi'.symm, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hSum2 :
        ∑ j : Fin d, ∑ i : Fin m, ∑ i' : Fin m,
          (∑ σ : Fin m → Bool, rademacherSign (σ i) * rademacherSign (σ i')) * (x i j * x i' j) =
        (2 ^ m : ℝ) * ∑ i : Fin m, eucSqNorm (x i) := by
      rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hOrtho j i]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      rfl
    rw [hSum2]
    have h2mPos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    field_simp [h2mPos.ne']
  have hSumSq : ∑ i : Fin m, eucSqNorm (x i) ≤ (m : ℝ) * B_X ^ 2 := by
    calc ∑ i : Fin m, eucSqNorm (x i)
        ≤ ∑ _i : Fin m, B_X ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← eucNorm_sq]
          exact pow_le_pow_left₀ (eucNorm_nonneg _) (hx i) 2
      _ = (m : ℝ) * B_X ^ 2 := by simp [nsmul_eq_mul]
  have hFinalSq : ((1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Z σ) ^ 2 ≤ (Real.sqrt m * B_X) ^ 2 := by
    rw [mul_pow (Real.sqrt m) B_X 2, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ))]
    exact hSq.trans (hExpSq ▸ hSumSq)
  have hLhsNN : 0 ≤ (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Z σ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => eucNorm_nonneg _)
  have hRhsNN : 0 ≤ Real.sqrt m * B_X := mul_nonneg (Real.sqrt_nonneg _) hB
  have hAbs := sq_le_sq.mp hFinalSq
  rwa [abs_of_nonneg hLhsNN, abs_of_nonneg hRhsNN] at hAbs

/-- Width-free MGF bound for the Rademacher vector sum `E_σ [exp (t * ‖∑ σ_i x_i‖₂)]`. -/
theorem rademacher_vecSum_norm_mgf_le {m d : ℕ} (x : Fin m → Fin d → ℝ)
    {B_X t : ℝ} (hB : 0 ≤ B_X) (ht : 0 ≤ t) (hx : ∀ i : Fin m, eucNorm (x i) ≤ B_X) :
    (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool,
      Real.exp (t * eucNorm (∑ i : Fin m, rademacherSign (σ i) • x i)) ≤
    Real.exp (t * Real.sqrt m * B_X + t ^ 2 * (m : ℝ) * B_X ^ 2 / 2) := by
  let f : (Fin m → Bool) → ℝ := fun σ => t * eucNorm (∑ i : Fin m, rademacherSign (σ i) • x i)
  have hDiff : ∀ (σ : Fin m → Bool) (i : Fin m) (b : Bool),
      |f σ - f (Function.update σ i b)| ≤ 2 * t * B_X := by
    intro σ i b
    dsimp only [f]
    rw [← mul_sub, abs_mul, abs_of_nonneg ht]
    have hVecDiff :
        (∑ j : Fin m, rademacherSign (σ j) • x j) -
          (∑ j : Fin m, rademacherSign (Function.update σ i b j) • x j) =
        (rademacherSign (σ i) - rademacherSign b) • x i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [Function.update, sub_smul]
      · intro j _ hji
        simp [Function.update, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hNormDiff :
        |eucNorm (∑ j : Fin m, rademacherSign (σ j) • x j) -
          eucNorm (∑ j : Fin m, rademacherSign (Function.update σ i b j) • x j)| ≤
        2 * B_X := by
      calc |eucNorm (∑ j : Fin m, rademacherSign (σ j) • x j) -
              eucNorm (∑ j : Fin m, rademacherSign (Function.update σ i b j) • x j)|
          ≤ eucNorm ((∑ j : Fin m, rademacherSign (σ j) • x j) -
              (∑ j : Fin m, rademacherSign (Function.update σ i b j) • x j)) :=
            rademacher_abs_eucNorm_sub_le _ _
        _ = |rademacherSign (σ i) - rademacherSign b| * eucNorm (x i) := by
            rw [hVecDiff, eucNorm_smul]
        _ ≤ 2 * B_X := by
            have hS : |rademacherSign (σ i) - rademacherSign b| ≤ 2 := by
              cases σ i <;> cases b <;> norm_num [rademacherSign]
            exact mul_le_mul hS (hx i) (eucNorm_nonneg _) (by norm_num)
    calc t * |eucNorm _ - eucNorm _|
        ≤ t * (2 * B_X) := mul_le_mul_of_nonneg_left hNormDiff ht
      _ = 2 * t * B_X := by ring
  have hMcd := rademacher_finite_mcdiarmid_mgf_le m f (fun _ => 2 * t * B_X) hDiff
  refine hMcd.trans (Real.exp_le_exp.mpr ?_)
  have hAvg : (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, f σ ≤ t * Real.sqrt m * B_X := by
    have hEq : (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, f σ =
        t * ((1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool,
          eucNorm (∑ i : Fin m, rademacherSign (σ i) • x i)) := by
      dsimp only [f]
      rw [← Finset.mul_sum]
      ring
    rw [hEq]
    have hAvgLe := rademacher_vecSum_norm_avg_le x hB hx
    have hMul := mul_le_mul_of_nonneg_left hAvgLe ht
    linarith
  have hVarEq : (1 / 8) * ∑ _i : Fin m, (2 * t * B_X) ^ 2 = t ^ 2 * (m : ℝ) * B_X ^ 2 / 2 := by
    simp [nsmul_eq_mul]
    ring
  linarith

/-- Recursive depth-`k` feature map `Fin (dims 0) → ℝ` to `Fin (dims k) → ℝ`. -/
def rademacher_nnFeature (dims : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ) :
    (k : ℕ) → (Fin (dims 0) → ℝ) → (Fin (dims k) → ℝ) :=
  Nat.rec (motive := fun k => (Fin (dims 0) → ℝ) → (Fin (dims k) → ℝ))
    (fun x => x) (fun k prev x => rademacher_actLayer σ (W k) (prev x))

theorem rademacher_nnFeature_zero (dims : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ) (x : Fin (dims 0) → ℝ) :
    rademacher_nnFeature dims σ W 0 x = x :=
  rfl

theorem rademacher_nnFeature_succ (dims : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ) (k : ℕ) (x : Fin (dims 0) → ℝ) :
    rademacher_nnFeature dims σ W (k + 1) x =
      rademacher_actLayer σ (W k) (rademacher_nnFeature dims σ W k x) :=
  rfl

/-- Scalar evaluation of a network with `L` hidden layers `W 0..W (L - 1)` and linear readout `v`. -/
def rademacher_nnEval (dims : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ)
    (L : ℕ) (v : Fin (dims L) → ℝ) (x : Fin (dims 0) → ℝ) : ℝ :=
  eucDot v (rademacher_nnFeature dims σ W L x)

theorem rademacher_nnFeature_continuous {dims : ℕ → ℕ} {σ : ℝ → ℝ}
    (hLip : rademacher_IsOneLip σ)
    (W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ) :
    ∀ k : ℕ, Continuous (rademacher_nnFeature dims σ W k) := by
  have hContSigma : Continuous σ := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε, hε, fun v hv => ?_⟩
    rw [Real.dist_eq] at hv ⊢
    exact lt_of_le_of_lt (hLip v u) hv
  intro k
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
      refine continuous_pi fun r => hContSigma.comp ?_
      refine continuous_finsetSum Finset.univ fun j _ => ?_
      exact continuous_const.mul ((continuous_apply j).comp ih)

theorem rademacher_nnEval_continuous {dims : ℕ → ℕ} {σ : ℝ → ℝ}
    (hLip : rademacher_IsOneLip σ)
    (W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ)
    (L : ℕ) (v : Fin (dims L) → ℝ) :
    Continuous (rademacher_nnEval dims σ W L v) := by
  unfold rademacher_nnEval eucDot
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  exact continuous_const.mul ((continuous_apply j).comp (rademacher_nnFeature_continuous hLip W L))

theorem rademacher_nnFeature_eucNorm_le {dims : ℕ → ℕ} {σ : ℝ → ℝ}
    (hLip : rademacher_IsOneLip σ) (hZero : σ 0 = 0)
    (W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ)
    (M : ℕ → ℝ) (hM : ∀ l, 0 ≤ M l) :
    ∀ (k : ℕ), (∀ l < k, rademacher_rectFrobNorm (W l) ≤ M l) →
      ∀ (x : Fin (dims 0) → ℝ) {B_X : ℝ}, eucNorm x ≤ B_X →
      eucNorm (rademacher_nnFeature dims σ W k x) ≤ (∏ l ∈ Finset.range k, M l) * B_X := by
  intro k
  induction k with
  | zero =>
      intro _ x B_X hx
      simpa [rademacher_nnFeature_zero] using hx
  | succ k ih =>
      intro hW x B_X hx
      have hPrev := ih (fun l hl => hW l (Nat.lt_succ_of_lt hl)) x hx
      have hStep := rademacher_actLayer_eucNorm_le hLip hZero (W k)
        (rademacher_nnFeature dims σ W k x)
      have hWk := hW k (Nat.lt_succ_self k)
      have hProd : (∏ l ∈ Finset.range (k + 1), M l) * B_X =
          M k * ((∏ l ∈ Finset.range k, M l) * B_X) := by
        rw [Finset.prod_range_succ]; ring
      rw [rademacher_nnFeature_succ, hProd]
      exact hStep.trans (mul_le_mul hWk hPrev (eucNorm_nonneg _) (hM k))

/-- Inductive depth-`k` width-free exponential moment bound via `rademacher_relu_peeling_step`. -/
theorem rademacher_grs_mgf_inductive {m : ℕ} (dims : ℕ → ℕ)
    {σ : ℝ → ℝ} (hLip : rademacher_IsOneLip σ) (hPos : rademacher_IsPosHom σ)
    (x : Fin m → Fin (dims 0) → ℝ) {B_X : ℝ} (hB : 0 ≤ B_X) (hx : ∀ i : Fin m, eucNorm (x i) ≤ B_X)
    (M : ℕ → ℝ) (hM : ∀ l, 0 ≤ M l) :
    ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
        ⨆ W : {W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ //
            ∀ l < k, rademacher_rectFrobNorm (W l) ≤ M l},
          Real.exp (t * eucNorm (∑ i : Fin m,
            rademacherSign (σ_rad i) • rademacher_nnFeature dims σ W.1 k (x i))) ≤
      (2 ^ k : ℝ) * Real.exp ((t * ∏ l ∈ Finset.range k, M l) * Real.sqrt m * B_X +
        (t * ∏ l ∈ Finset.range k, M l) ^ 2 * (m : ℝ) * B_X ^ 2 / 2) := by
  intro k
  induction k with
  | zero =>
      intro t ht
      simp_rw [rademacher_nnFeature_zero]
      have hBase :
          (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
            ⨆ _W : {W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ //
                ∀ l < 0, rademacher_rectFrobNorm (W l) ≤ M l},
              Real.exp (t * eucNorm (∑ i : Fin m,
                rademacherSign (σ_rad i) • x i)) =
          (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
            Real.exp (t * eucNorm (∑ i : Fin m, rademacherSign (σ_rad i) • x i)) := by
        congr 1
        refine Finset.sum_congr rfl fun σ_rad _ => ?_
        haveI : Nonempty {W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ //
            ∀ l < 0, rademacher_rectFrobNorm (W l) ≤ M l} :=
          ⟨⟨fun _ _ _ => 0, fun l hl => absurd hl (Nat.not_lt_zero l)⟩⟩
        exact ciSup_const
      rw [hBase]
      have hM0 := rademacher_vecSum_norm_mgf_le x hB ht hx
      simpa using hM0
  | succ k ih =>
      intro t ht
      let P : Set ((l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ) :=
        {W | ∀ l < k, rademacher_rectFrobNorm (W l) ≤ M l}
      have hP : P.Nonempty :=
        ⟨0, fun l _ => by
          change rademacher_rectFrobNorm (0 : Fin (dims (l + 1)) → Fin (dims l) → ℝ) ≤ M l
          rw [rademacher_rectFrobNorm_zero]
          exact hM l⟩
      have hZero : σ 0 = 0 := rademacher_posHom_zero hPos
      let h : ((l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ) → Fin m → Fin (dims k) → ℝ :=
        fun W i => rademacher_nnFeature dims σ W k (x i)
      have hBh : ∃ Bh : ℝ, ∀ W : P, ∀ i : Fin m, eucNorm (h W.1 i) ≤ Bh := by
        refine ⟨(∏ l ∈ Finset.range k, M l) * B_X, fun W i => ?_⟩
        exact rademacher_nnFeature_eucNorm_le hLip hZero W.1 M hM k W.2 (x i) (hx i)
      have hPeel := rademacher_relu_peeling_step (d_out := dims (k + 1))
        P hP h hBh hLip hPos (hM k) ht
      let WSet : Type := {W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ //
        ∀ l < k + 1, rademacher_rectFrobNorm (W l) ≤ M l}
      haveI : Nonempty WSet :=
        ⟨⟨0, fun l _ => by
          change rademacher_rectFrobNorm (0 : Fin (dims (l + 1)) → Fin (dims l) → ℝ) ≤ M l
          rw [rademacher_rectFrobNorm_zero]
          exact hM l⟩⟩
      let QSet : Type := {p : ((l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ) ×
          (Fin (dims (k + 1)) → Fin (dims k) → ℝ) //
        p.1 ∈ P ∧ rademacher_rectFrobNorm p.2 ≤ M k}
      have hReindex : ∀ σ_rad : Fin m → Bool,
          (⨆ W : WSet, Real.exp (t * eucNorm (∑ i : Fin m,
            rademacherSign (σ_rad i) • rademacher_nnFeature dims σ W.1 (k + 1) (x i)))) ≤
          ⨆ p : QSet, Real.exp (t * eucNorm (∑ i : Fin m,
            rademacherSign (σ_rad i) • rademacher_actLayer σ p.1.2 (h p.1.1 i))) := by
        intro σ_rad
        have hBddQ : BddAbove (Set.range fun p : QSet =>
            Real.exp (t * eucNorm (∑ i : Fin m,
              rademacherSign (σ_rad i) • rademacher_actLayer σ p.1.2 (h p.1.1 i)))) := by
          rcases hBh with ⟨Bh, hBh'⟩
          refine ⟨Real.exp (t * ((m : ℝ) * (M k * Bh))), ?_⟩
          rintro _ ⟨p, rfl⟩
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht)
          calc eucNorm (∑ i : Fin m, rademacherSign (σ_rad i) • rademacher_actLayer σ p.1.2 (h p.1.1 i))
              ≤ ∑ i : Fin m, eucNorm (rademacherSign (σ_rad i) • rademacher_actLayer σ p.1.2 (h p.1.1 i)) :=
                rademacher_eucNorm_sum_le Finset.univ _
            _ ≤ ∑ _i : Fin m, (M k * Bh) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [eucNorm_smul]
                have hSign : |rademacherSign (σ_rad i)| = 1 := by
                  cases σ_rad i <;> simp [rademacherSign]
                rw [hSign, one_mul]
                exact (rademacher_actLayer_eucNorm_le hLip hZero p.1.2 _).trans
                  (mul_le_mul p.2.2 (hBh' ⟨p.1.1, p.2.1⟩ i) (eucNorm_nonneg _) (hM k))
            _ = (m : ℝ) * (M k * Bh) := by simp [nsmul_eq_mul]
        refine ciSup_le fun W => ?_
        let pW : QSet := ⟨(W.1, W.1 k),
          fun l hl => W.2 l (Nat.lt_succ_of_lt hl), W.2 k (Nat.lt_succ_self k)⟩
        exact le_ciSup hBddQ pW
      have hLhsLe :
          (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
            ⨆ W : WSet, Real.exp (t * eucNorm (∑ i : Fin m,
              rademacherSign (σ_rad i) • rademacher_nnFeature dims σ W.1 (k + 1) (x i))) ≤
          2 * ((1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
            ⨆ W : P, Real.exp ((t * M k) * eucNorm (∑ i : Fin m,
              rademacherSign (σ_rad i) • h W.1 i))) := by
        have hS1 : (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
            ⨆ W : WSet, Real.exp (t * eucNorm (∑ i : Fin m,
              rademacherSign (σ_rad i) • rademacher_nnFeature dims σ W.1 (k + 1) (x i))) ≤
          (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
            ⨆ p : QSet, Real.exp (t * eucNorm (∑ i : Fin m,
              rademacherSign (σ_rad i) • rademacher_actLayer σ p.1.2 (h p.1.1 i))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ_rad _ => hReindex σ_rad)
            (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m : ℝ))
        exact hS1.trans hPeel
      have hIHStep := ih (t * M k) (mul_nonneg ht (hM k))
      have hComb := hLhsLe.trans (mul_le_mul_of_nonneg_left hIHStep (by norm_num))
      refine hComb.trans_eq ?_
      rw [Finset.prod_range_succ]
      ring_nf

/-- Ramp loss `Φ_γ` for margin `γ > 0`: `1` on `u ≤ 0`, linear `1 - u/γ` on `(0, γ)`, `0` on `γ ≤ u`. -/
noncomputable def rademacher_rampLoss (γ u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if γ ≤ u then 0 else 1 - u / γ

theorem rademacher_rampLoss_mem_Icc {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    rademacher_rampLoss γ u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rademacher_rampLoss
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hPos : 0 < u := lt_of_not_ge h1
    have hLt : u < γ := lt_of_not_ge h2
    have hDiv1 : u / γ ≤ 1 := (div_le_one hγ).mpr hLt.le
    have hDiv0 : 0 ≤ u / γ := div_nonneg hPos.le hγ.le
    exact ⟨by linarith, by linarith⟩

theorem rademacher_rampLoss_lip {γ : ℝ} (hγ : 0 < γ) (u v : ℝ) :
    |rademacher_rampLoss γ u - rademacher_rampLoss γ v| ≤ (1 / γ) * |u - v| := by
  have hClip : ∀ t : ℝ, rademacher_rampLoss γ t = min 1 (max 0 (1 - t / γ)) := by
    intro t
    unfold rademacher_rampLoss
    split_ifs with h1 h2
    · have hDiv : 1 ≤ 1 - t / γ := by
        have : t / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hγ.le
        linarith
      rw [max_eq_right (by linarith), min_eq_left hDiv]
    · have hDiv : 1 - t / γ ≤ 0 := by
        have : 1 ≤ t / γ := (one_le_div hγ).mpr h2
        linarith
      rw [max_eq_left hDiv, min_eq_right zero_le_one]
    · have hPos : 0 < t := lt_of_not_ge h1
      have hLt : t < γ := lt_of_not_ge h2
      have h0 : 0 ≤ 1 - t / γ := by
        have : t / γ ≤ 1 := (div_le_one hγ).mpr hLt.le
        linarith
      have h1' : 1 - t / γ ≤ 1 := by
        have : 0 ≤ t / γ := div_nonneg hPos.le hγ.le
        linarith
      rw [max_eq_right h0, min_eq_right h1']
  rw [hClip u, hClip v]
  have hMinLip : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := by
    intro a b
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · simp [min_eq_right ha, min_eq_right hb]
    · simp only [min_eq_right ha, min_eq_left hb]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp only [min_eq_left ha, min_eq_right hb]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp [min_eq_left ha, min_eq_left hb]
  have hMaxLip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · simp only [max_eq_right ha, max_eq_left hb, sub_zero]
      rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
      linarith
    · simp only [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg]
      rw [abs_of_nonneg hb, abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left ha, max_eq_left hb]
  calc |min 1 (max 0 (1 - u / γ)) - min 1 (max 0 (1 - v / γ))|
      ≤ |max 0 (1 - u / γ) - max 0 (1 - v / γ)| := hMinLip _ _
    _ ≤ |(1 - u / γ) - (1 - v / γ)| := hMaxLip _ _
    _ = (1 / γ) * |u - v| := by
        have hEq : (1 - u / γ) - (1 - v / γ) = -(1 / γ) * (u - v) := by
          field_simp [hγ.ne']
          ring
        rw [hEq, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hγ)]

/-- Binary `0-1` classification loss for a real-valued score `f : X → ℝ`. -/
noncomputable def rademacher_zeroOneMarginLoss {X : Type*} (f : X → ℝ) (z : X × Bool) : ℝ :=
  if rademacherSign z.2 * f z.1 ≤ 0 then 1 else 0

/-- Empirical `γ`-margin failure indicator for a real-valued score `f : X → ℝ`. -/
noncomputable def rademacher_empMarginFailure {X : Type*} (γ : ℝ) (f : X → ℝ) (z : X × Bool) : ℝ :=
  if rademacherSign z.2 * f z.1 ≤ γ then 1 else 0

theorem rademacher_zeroOne_le_ramp_le_marginFailure {X : Type*} {γ : ℝ} (hγ : 0 < γ)
    (f : X → ℝ) (z : X × Bool) :
    rademacher_zeroOneMarginLoss f z ≤ rademacher_rampLoss γ (rademacherSign z.2 * f z.1) ∧
      rademacher_rampLoss γ (rademacherSign z.2 * f z.1) ≤ rademacher_empMarginFailure γ f z := by
  unfold rademacher_zeroOneMarginLoss rademacher_empMarginFailure
  have hMem := rademacher_rampLoss_mem_Icc hγ (rademacherSign z.2 * f z.1)
  by_cases h0 : rademacherSign z.2 * f z.1 ≤ 0
  · have hγu : rademacherSign z.2 * f z.1 ≤ γ := by linarith
    have hRamp1 : rademacher_rampLoss γ (rademacherSign z.2 * f z.1) = 1 := by
      unfold rademacher_rampLoss; rw [if_pos h0]
    rw [if_pos h0, if_pos hγu, hRamp1]
    exact ⟨le_rfl, le_rfl⟩
  · by_cases hγu : rademacherSign z.2 * f z.1 ≤ γ
    · rw [if_neg h0, if_pos hγu]
      exact hMem
    · have hγle : γ ≤ rademacherSign z.2 * f z.1 := le_of_not_ge hγu
      have hRamp0 : rademacher_rampLoss γ (rademacherSign z.2 * f z.1) = 0 := by
        unfold rademacher_rampLoss; rw [if_neg h0, if_pos hγle]
      rw [if_neg h0, if_neg hγu, hRamp0]
      exact ⟨le_rfl, le_rfl⟩

theorem rademacher_measurable_zeroOneMarginLoss {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) :
    Measurable (rademacher_zeroOneMarginLoss f) := by
  have hProd : Measurable (fun z : X × Bool => rademacherSign z.2 * f z.1) :=
    ((measurable_of_finite rademacherSign).comp measurable_snd).mul (hf.comp measurable_fst)
  exact Measurable.ite (measurableSet_le hProd measurable_const) measurable_const measurable_const

theorem rademacher_measurable_rampLoss {γ : ℝ} :
    Measurable (rademacher_rampLoss γ) := by
  unfold rademacher_rampLoss
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const ?_
  exact measurable_const.sub (measurable_id.div_const γ)

/-- General symmetrization bound for any finite nonempty measurable `[0, 1]`-bounded loss family. -/
theorem rademacher_expected_sup_le_two_rademacher {α Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (F : Finset α) (hF : F.Nonempty) (loss : α → Z → ℝ)
    (hMeas : ∀ h ∈ F, Measurable (loss h))
    (hBound : ∀ h ∈ F, ∀ z, loss h z ∈ Set.Icc (0 : ℝ) 1)
    {R_rad : ℝ}
    (hRad : ∀ s : Fin m → Z, empRademacher m (F.image fun h i => loss h (s i)) (hF.image _) ≤ R_rad) :
    ∫ s, F.sup' hF (fun h => risk D (loss h) - empRisk s (loss h)) ∂(draws D m) ≤ 2 * R_rad := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  let P : Measure (Fin m → Z) := draws D m
  let P2 : Measure ((Fin m → Z) × (Fin m → Z)) := P.prod P
  have hEmpRange : ∀ h ∈ F, ∀ s : Fin m → Z, empRisk s (loss h) ∈ Set.Icc (0 : ℝ) 1 := by
    intro h hh s
    unfold empRisk
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (hBound h hh (s i)).1) hmPos.le
    · rw [div_le_one hmPos]
      calc ∑ i : Fin m, loss h (s i)
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hBound h hh (s i)).2
        _ = (m : ℝ) := by simp
  have hRiskRange : ∀ h ∈ F, risk D (loss h) ∈ Set.Icc (0 : ℝ) 1 := by
    intro h hh
    have hInt : Integrable (loss h) D :=
      Integrable.of_mem_Icc 0 1 (hMeas h hh).aemeasurable (ae_of_all _ fun z => hBound h hh z)
    constructor
    · exact integral_nonneg fun z => (hBound h hh z).1
    · calc risk D (loss h)
          = ∫ z, loss h z ∂D := rfl
        _ ≤ ∫ _z, (1 : ℝ) ∂D :=
            integral_mono hInt (integrable_const 1) fun z => (hBound h hh z).2
        _ = 1 := by simp [integral_const]
  let gLHS : (Fin m → Z) → ℝ :=
    fun s => F.sup' hF (fun h => risk D (loss h) - empRisk s (loss h))
  let gPair : ((Fin m → Z) × (Fin m → Z)) → ℝ :=
    fun p => F.sup' hF (fun h => empRisk p.2 (loss h) - empRisk p.1 (loss h))
  have hgLHS_meas : Measurable gLHS :=
    measurable_finset_sup' F hF _ fun h hh => measurable_const.sub (measurable_empRisk (hMeas h hh))
  have hgLHS_int : Integrable gLHS P := by
    refine Integrable.of_mem_Icc (-1) 1 hgLHS_meas.aemeasurable (ae_of_all _ fun s => ?_)
    constructor
    · obtain ⟨h₀, hh₀⟩ := hF
      have hle := Finset.le_sup' (fun h => risk D (loss h) - empRisk s (loss h)) hh₀
      linarith [(hRiskRange h₀ hh₀).1, (hEmpRange h₀ hh₀ s).2]
    · refine Finset.sup'_le hF _ fun h hh => ?_
      linarith [(hRiskRange h hh).2, (hEmpRange h hh s).1]
  have hgPair_meas : Measurable gPair :=
    measurable_finset_sup' F hF _ fun h hh =>
      ((measurable_empRisk (hMeas h hh)).comp measurable_snd).sub
        ((measurable_empRisk (hMeas h hh)).comp measurable_fst)
  have hgPair_int : Integrable gPair P2 := by
    refine Integrable.of_mem_Icc (-1) 1 hgPair_meas.aemeasurable (ae_of_all _ fun p => ?_)
    constructor
    · obtain ⟨h₀, hh₀⟩ := hF
      have hle := Finset.le_sup' (fun h => empRisk p.2 (loss h) - empRisk p.1 (loss h)) hh₀
      linarith [(hEmpRange h₀ hh₀ p.2).1, (hEmpRange h₀ hh₀ p.1).2]
    · refine Finset.sup'_le hF _ fun h hh => ?_
      linarith [(hEmpRange h hh p.2).2, (hEmpRange h hh p.1).1]
  have hStep1 : ∫ s, gLHS s ∂P ≤ ∫ p, gPair p ∂P2 := by
    rw [MeasureTheory.integral_prod gPair hgPair_int]
    refine integral_mono hgLHS_int hgPair_int.integral_prod_left fun s => ?_
    refine Finset.sup'_le hF _ fun h hh => ?_
    have hExp : risk D (loss h) - empRisk s (loss h) =
        ∫ s', (empRisk s' (loss h) - empRisk s (loss h)) ∂P := by
      have hIntS' : Integrable (fun s' => empRisk s' (loss h)) P :=
        Integrable.of_mem_Icc 0 1 (measurable_empRisk (hMeas h hh)).aemeasurable
          (ae_of_all _ fun s' => hEmpRange h hh s')
      rw [integral_sub hIntS' (integrable_const _),
        integral_empRisk_eq_risk D hm (hMeas h hh) (hBound h hh),
        integral_const, probReal_univ, one_smul]
    rw [hExp]
    have hIntDiff : Integrable (fun s' => empRisk s' (loss h) - empRisk s (loss h)) P :=
      (Integrable.of_mem_Icc 0 1 (measurable_empRisk (hMeas h hh)).aemeasurable
        (ae_of_all _ fun s' => hEmpRange h hh s')).sub (integrable_const _)
    have hIntSlice : Integrable (fun s' => gPair (s, s')) P := by
      refine Integrable.of_mem_Icc (-1) 1
        (hgPair_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (ae_of_all _ fun s' => ?_)
      constructor
      · obtain ⟨h₀, hh₀⟩ := hF
        have hle := Finset.le_sup' (fun h' => empRisk s' (loss h') - empRisk s (loss h')) hh₀
        linarith [(hEmpRange h₀ hh₀ s').1, (hEmpRange h₀ hh₀ s).2]
      · refine Finset.sup'_le hF _ fun h' hh' => ?_
        linarith [(hEmpRange h' hh' s').2, (hEmpRange h' hh' s).1]
    exact integral_mono hIntDiff hIntSlice fun s' =>
      Finset.le_sup' (fun h' => empRisk s' (loss h') - empRisk s (loss h')) hh
  have hSwapEq : ∀ σ : Fin m → Bool, ∫ p, gPair p ∂P2 = ∫ p, gPair (swapByEquiv σ p) ∂P2 := by
    intro σ
    exact ((measurePreserving_swapByEquiv D σ).integral_comp' gPair).symm
  have hSwapInt : ∀ σ : Fin m → Bool, Integrable (fun p => gPair (swapByEquiv σ p)) P2 := by
    intro σ
    have hmp := measurePreserving_swapByEquiv D σ
    exact (hmp.integrable_comp_emb (swapByEquiv σ).measurableEmbedding).mpr hgPair_int
  let symIntegrand : ((Fin m → Z) × (Fin m → Z)) → ℝ :=
    fun p => (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, gPair (swapByEquiv σ p)
  have hStep2 : ∫ p, gPair p ∂P2 = ∫ p, symIntegrand p ∂P2 := by
    have hCard : (Fintype.card (Fin m → Bool) : ℝ) = (2 ^ m : ℝ) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have h2mPos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    dsimp only [symIntegrand]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun σ _ => hSwapInt σ)]
    rw [Finset.sum_congr rfl fun σ _ => (hSwapEq σ).symm, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hCard]
    field_simp [h2mPos.ne']
  have hPointwise : ∀ p : (Fin m → Z) × (Fin m → Z), symIntegrand p ≤ 2 * R_rad := by
    intro p
    rcases p with ⟨s, s'⟩
    have hTerm : ∀ σ : Fin m → Bool,
        gPair (swapByEquiv σ (s, s')) ≤
          F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (σ i) * loss h (s' i)) / m) +
          F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (!(σ i)) * loss h (s i)) / m) := by
      intro σ
      rw [swapByEquiv_apply]
      refine Finset.sup'_le hF _ fun h hh => ?_
      have hSplitDiff :
          empRisk (fun i => if σ i then s' i else s i) (loss h) -
            empRisk (fun i => if σ i then s i else s' i) (loss h) =
          (∑ i : Fin m, rademacherSign (σ i) * loss h (s' i)) / m +
            (∑ i : Fin m, rademacherSign (!(σ i)) * loss h (s i)) / m := by
        unfold empRisk
        rw [← sub_div, ← add_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hσ : σ i <;> simp [rademacherSign, hσ] <;> ring
      rw [hSplitDiff]
      exact add_le_add
        (Finset.le_sup' (fun h' => (∑ i : Fin m, rademacherSign (σ i) * loss h' (s' i)) / m) hh)
        (Finset.le_sup' (fun h' => (∑ i : Fin m, rademacherSign (!(σ i)) * loss h' (s i)) / m) hh)
    have hAvgLe : symIntegrand (s, s') ≤
        empRademacher m (F.image fun h i => loss h (s' i)) (hF.image _) +
          empRademacher m (F.image fun h i => loss h (s i)) (hF.image _) := by
      dsimp only [symIntegrand]
      have hSumLe :
          ∑ σ : Fin m → Bool, gPair (swapByEquiv σ (s, s')) ≤
            (∑ σ : Fin m → Bool,
              F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (σ i) * loss h (s' i)) / m)) +
            (∑ σ : Fin m → Bool,
              F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (!(σ i)) * loss h (s i)) / m)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun σ _ => hTerm σ
      have hFlip :
          ∑ σ : Fin m → Bool,
            F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (!(σ i)) * loss h (s i)) / m) =
          ∑ σ : Fin m → Bool,
            F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (σ i) * loss h (s i)) / m) :=
        (negSignEquiv m).sum_comp
          (fun σ => F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (σ i) * loss h (s i)) / m))
      rw [hFlip] at hSumLe
      have hImg : ∀ (u : Fin m → Z) (σ : Fin m → Bool),
          F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (σ i) * loss h (u i)) / m) =
          (F.image fun h i => loss h (u i)).sup' (hF.image _)
            (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m) := by
        intro u σ
        rw [Finset.sup'_image]
        rfl
      have hMul := mul_le_mul_of_nonneg_left hSumLe (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m : ℝ))
      rw [mul_add] at hMul
      refine le_trans hMul (le_of_eq ?_)
      unfold empRademacher
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun σ _ => hImg s' σ
      · congr 1; exact Finset.sum_congr rfl fun σ _ => hImg s σ
    linarith [hAvgLe, hRad s', hRad s]
  have hSymInt : Integrable symIntegrand P2 :=
    (integrable_finsetSum Finset.univ (fun σ _ => hSwapInt σ)).const_mul _
  have hStep3 : ∫ p, symIntegrand p ∂P2 ≤ 2 * R_rad := by
    calc ∫ p, symIntegrand p ∂P2
        ≤ ∫ _p, (2 * R_rad) ∂P2 := integral_mono hSymInt (integrable_const _) hPointwise
      _ = 2 * R_rad := by simp [integral_const]
  exact le_trans hStep1 (le_trans (le_of_eq hStep2) hStep3)

/-- High-probability `γ`-margin generalization bound from any uniform empirical Rademacher bound `R_rad`. -/
theorem rademacher_margin_generalization_of_rad_bound {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    {γ δ R_rad : ℝ} (hγ : 0 < γ) (hδ0 : 0 < δ)
    (F : Finset (X → ℝ)) (hF : F.Nonempty)
    (hMeas : ∀ f ∈ F, Measurable f)
    (hRad : ∀ s : Fin m → X × Bool,
      empRademacher m (F.image fun f i => f (s i).1) (hF.image _) ≤ R_rad) :
    1 - δ ≤ (draws D m).real
      {s : Fin m → X × Bool | ∀ f ∈ F,
        risk D (rademacher_zeroOneMarginLoss f) ≤
          empRisk s (rademacher_empMarginFailure γ f) + 2 * R_rad / γ +
            Real.sqrt (Real.log (1 / δ) / (2 * (m : ℝ)))} := by
  rcases le_or_gt 1 δ with hδ1 | hδLt1
  · have hNonneg : 0 ≤ (draws D m).real
        {s : Fin m → X × Bool | ∀ f ∈ F,
          risk D (rademacher_zeroOneMarginLoss f) ≤
            empRisk s (rademacher_empMarginFailure γ f) + 2 * R_rad / γ +
              Real.sqrt (Real.log (1 / δ) / (2 * (m : ℝ)))} := measureReal_nonneg
    linarith
  · have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
    let loss : (X → ℝ) → (X × Bool) → ℝ := fun f z => rademacher_rampLoss γ (rademacherSign z.2 * f z.1)
    have hLossMeas : ∀ f ∈ F, Measurable (loss f) := by
      intro f hf
      have hProd : Measurable (fun z : X × Bool => rademacherSign z.2 * f z.1) :=
        ((measurable_of_finite rademacherSign).comp measurable_snd).mul ((hMeas f hf).comp measurable_fst)
      exact rademacher_measurable_rampLoss.comp hProd
    have hLossBound : ∀ f ∈ F, ∀ z, loss f z ∈ Set.Icc (0 : ℝ) 1 := fun _ _ z =>
      rademacher_rampLoss_mem_Icc hγ _
    have hLossRad : ∀ s : Fin m → X × Bool,
        empRademacher m (F.image fun f i => loss f (s i)) (hF.image _) ≤ R_rad / γ := by
      intro s
      have hContr := rademacher_ledoux_talagrand_contraction_coord F hF
        (fun f i => f (s i).1) (fun i u => rademacher_rampLoss γ (rademacherSign (s i).2 * u))
        (one_div_nonneg.mpr hγ.le) (fun i u v => by
          have hL := rademacher_rampLoss_lip hγ (rademacherSign (s i).2 * u) (rademacherSign (s i).2 * v)
          have hSign : |rademacherSign (s i).2| = 1 := by
            cases (s i).2 <;> simp [rademacherSign]
          have hEq : rademacherSign (s i).2 * u - rademacherSign (s i).2 * v =
              rademacherSign (s i).2 * (u - v) := by ring
          rwa [hEq, abs_mul, hSign, one_mul] at hL)
      refine hContr.trans ?_
      have hMul := mul_le_mul_of_nonneg_left (hRad s) (one_div_nonneg.mpr hγ.le)
      exact hMul.trans_eq (by ring)
    have hExpSup := rademacher_expected_sup_le_two_rademacher D hm F hF loss hLossMeas hLossBound hLossRad
    let gSup : (Fin m → X × Bool) → ℝ :=
      fun s => F.sup' hF (fun f => risk D (loss f) - empRisk s (loss f))
    have hgMeas : Measurable gSup :=
      measurable_finset_sup' F hF _ fun f hf =>
        measurable_const.sub (measurable_empRisk (hLossMeas f hf))
    have hgBound : ∃ B : ℝ, ∀ s, |gSup s| ≤ B := by
      refine ⟨1, fun s => abs_le.mpr ⟨?_, ?_⟩⟩
      · obtain ⟨f₀, hf₀⟩ := hF
        have hle := Finset.le_sup' (fun f => risk D (loss f) - empRisk s (loss f)) hf₀
        have hR0 : 0 ≤ risk D (loss f₀) := integral_nonneg fun z => (hLossBound f₀ hf₀ z).1
        have hE1 : empRisk s (loss f₀) ≤ 1 := by
          unfold empRisk
          rw [div_le_one hmPos]
          exact (Finset.sum_le_sum fun i _ => (hLossBound f₀ hf₀ (s i)).2).trans (by simp)
        linarith
      · refine Finset.sup'_le hF _ fun f hf => ?_
        have hInt : Integrable (loss f) D :=
          Integrable.of_mem_Icc 0 1 (hLossMeas f hf).aemeasurable (ae_of_all _ fun z => hLossBound f hf z)
        have hR1 : risk D (loss f) ≤ 1 := by
          calc risk D (loss f) = ∫ z, loss f z ∂D := rfl
            _ ≤ ∫ _z, (1 : ℝ) ∂D := integral_mono hInt (integrable_const 1) fun z => (hLossBound f hf z).2
            _ = 1 := by simp [integral_const]
        have hE0 : 0 ≤ empRisk s (loss f) := by
          unfold empRisk
          exact div_nonneg (Finset.sum_nonneg fun i _ => (hLossBound f hf (s i)).1) hmPos.le
        linarith
    have hgDiff : HasBoundedDiff gSup (1 / (m : ℝ)) := by
      intro s i z'
      have hEmpDiff : ∀ f ∈ F, |empRisk s (loss f) - empRisk (replaceAt s i z') (loss f)| ≤ 1 / (m : ℝ) := by
        intro f hf
        unfold empRisk
        rw [← sub_div, abs_div, abs_of_pos hmPos, div_le_iff₀ hmPos, ← Finset.sum_sub_distrib]
        have hSplit :
            ∑ j : Fin m, (loss f (s j) - loss f (replaceAt s i z' j)) =
              loss f (s i) - loss f z' := by
          rw [Finset.sum_eq_single i]
          · simp [replaceAt, Function.update]
          · intro j _ hji
            simp [replaceAt, Function.update, hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hSplit, one_div_mul_cancel hmPos.ne']
        have h1 := hLossBound f hf (s i)
        have h2 := hLossBound f hf z'
        exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
      have hOneSide : ∀ s₁ s₂ : Fin m → X × Bool,
          (∀ f ∈ F, |empRisk s₁ (loss f) - empRisk s₂ (loss f)| ≤ 1 / (m : ℝ)) →
          gSup s₁ - gSup s₂ ≤ 1 / (m : ℝ) := by
        intro s₁ s₂ hED
        obtain ⟨fStar, hfStar, hAtt⟩ :=
          Finset.exists_mem_eq_sup' hF (fun f => risk D (loss f) - empRisk s₁ (loss f))
        have h1 : gSup s₁ = risk D (loss fStar) - empRisk s₁ (loss fStar) := hAtt
        have h2 : risk D (loss fStar) - empRisk s₂ (loss fStar) ≤ gSup s₂ :=
          Finset.le_sup' (fun f => risk D (loss f) - empRisk s₂ (loss f)) hfStar
        have h3 := (abs_le.mp (hED fStar hfStar)).1
        linarith
      exact abs_le.mpr
        ⟨by have := hOneSide (replaceAt s i z') s (fun f hf => by
              rw [abs_sub_comm]; exact hEmpDiff f hf); linarith,
         hOneSide s (replaceAt s i z') hEmpDiff⟩
    let ε : ℝ := Real.sqrt (Real.log (1 / δ) / (2 * (m : ℝ)))
    have hLogPos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδLt1)
    have hεPos : 0 ≤ ε := Real.sqrt_nonneg _
    have hTail := mcdiarmid_bounded_diff_tail_le D hm gSup (1 / (m : ℝ)) ε
      (one_div_pos.mpr hmPos) hεPos hgMeas hgBound hgDiff
    have hExpEq : -2 * ε ^ 2 / ((m : ℝ) * (1 / (m : ℝ)) ^ 2) = Real.log δ := by
      dsimp only [ε]
      rw [Real.sq_sqrt (div_nonneg hLogPos.le (by positivity)), Real.log_div one_ne_zero hδ0.ne',
        Real.log_one]
      field_simp [hmPos.ne']
      ring
    rw [hExpEq, Real.exp_log hδ0] at hTail
    let badSet : Set (Fin m → X × Bool) := {s | ε ≤ gSup s - ∫ u, gSup u ∂(draws D m)}
    have hBadMeas : MeasurableSet badSet :=
      measurableSet_le measurable_const (hgMeas.sub measurable_const)
    have hBadReal : (draws D m).real badSet ≤ δ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail
      rwa [← measureReal_def, ENNReal.toReal_ofReal hδ0.le] at h1
    have hCompl : 1 - δ ≤ (draws D m).real badSetᶜ := by
      rw [probReal_compl_eq_one_sub hBadMeas]
      linarith
    refine hCompl.trans (measureReal_mono ?_ (measure_ne_top _ _))
    intro s hs f hf
    have hLt : gSup s - ∫ u, gSup u ∂(draws D m) < ε := lt_of_not_ge hs
    have hBounds := rademacher_zeroOne_le_ramp_le_marginFailure hγ f
    have hRiskLe : risk D (rademacher_zeroOneMarginLoss f) ≤ risk D (loss f) := by
      have hInt1 : Integrable (rademacher_zeroOneMarginLoss f) D :=
        Integrable.of_mem_Icc 0 1 (rademacher_measurable_zeroOneMarginLoss (hMeas f hf)).aemeasurable
          (ae_of_all _ fun z => by
            unfold rademacher_zeroOneMarginLoss; split_ifs <;> norm_num)
      have hInt2 : Integrable (loss f) D :=
        Integrable.of_mem_Icc 0 1 (hLossMeas f hf).aemeasurable (ae_of_all _ fun z => hLossBound f hf z)
      exact integral_mono hInt1 hInt2 fun z => (hBounds z).1
    have hEmpLe : empRisk s (loss f) ≤ empRisk s (rademacher_empMarginFailure γ f) := by
      unfold empRisk
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (hBounds (s i)).2) hmPos.le
    have hGapLe : risk D (loss f) - empRisk s (loss f) ≤ gSup s :=
      Finset.le_sup' (fun f' => risk D (loss f') - empRisk s (loss f')) hf
    have hTwoDiv : 2 * R_rad / γ = 2 * (R_rad / γ) := by ring
    linarith

/-- **Golowich–Rakhlin–Shamir Width-Free Rademacher & Margin Generalization Theorem
(`rademacher_golowich_rakhlin_shamir_width_free`):**
For any depth `L + 1 ≥ 1` (`L` hidden layers and linear readout `v`), arbitrary layer widths
`dims : ℕ → ℕ`, `1`-Lipschitz positive-homogeneous activation `σ`, layer Frobenius norm bounds `M l`
(`0 ≤ M l`, `M_out` for readout), bounded feature map `feat : X → Fin (dims 0) → ℝ`
(`‖feat x‖₂ ≤ B_X`), and any finite nonempty subfamily `F` of bounded-norm networks:
1. `(empRademacher)` The empirical Rademacher complexity on ANY `m`-sample (`1 ≤ m`) is bounded by
   `B_GRS := ((1 + √(2 * L * log 2)) * (M_out * ∏ l < L, M l) * B_X) / √m`
   and hence by `B_GRS_sqrt := (1 + √(2 * log 2)) * √(L + 1) * (M_out * ∏ l < L, M l) * B_X / √m`,
   completely independent of all layer widths `dims k`.
2. `(margin generalization)` For any `γ > 0`, `δ > 0`, with probability at least `1 - δ` under
   `draws D m`, simultaneously for every network `p ∈ F`:
   `risk D (rademacher_zeroOneMarginLoss (netEval p ∘ feat)) ≤ empRisk s (rademacher_empMarginFailure γ (netEval p ∘ feat)) + 2 * B_GRS / γ + √(log(1/δ)/(2m))`. -/
theorem rademacher_golowich_rakhlin_shamir_width_free {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    {m L : ℕ} (hm : 1 ≤ m) (dims : ℕ → ℕ)
    {σ : ℝ → ℝ} (hLip : rademacher_IsOneLip σ) (hPos : rademacher_IsPosHom σ)
    (M : ℕ → ℝ) (hM : ∀ l, 0 ≤ M l) (M_out B_X : ℝ) (hMout : 0 ≤ M_out) (hBX : 0 ≤ B_X)
    (feat : X → Fin (dims 0) → ℝ) (hFeatMeas : Measurable feat)
    (hFeatBound : ∀ x : X, eucNorm (feat x) ≤ B_X)
    (F : Finset (((l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ) × (Fin (dims L) → ℝ)))
    (hF : F.Nonempty)
    (hFN : ∀ p ∈ F, (∀ l < L, rademacher_rectFrobNorm (p.1 l) ≤ M l) ∧ eucNorm p.2 ≤ M_out) :
    let B_GRS : ℝ :=
      (1 + Real.sqrt (2 * (L : ℝ) * Real.log 2)) * (M_out * ∏ l ∈ Finset.range L, M l) * B_X /
        Real.sqrt m
    let B_GRS_sqrt : ℝ :=
      (1 + Real.sqrt (2 * Real.log 2)) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
        (M_out * ∏ l ∈ Finset.range L, M l) * B_X / Real.sqrt m
    (∀ s : Fin m → X,
      empRademacher m (F.image fun p i => rademacher_nnEval dims σ p.1 L p.2 (feat (s i)))
        (hF.image _) ≤ B_GRS) ∧
    (B_GRS ≤ B_GRS_sqrt) ∧
    (∀ {γ δ : ℝ}, 0 < γ → 0 < δ →
      1 - δ ≤ (draws D m).real
        {s : Fin m → X × Bool | ∀ p ∈ F,
          risk D (rademacher_zeroOneMarginLoss fun x => rademacher_nnEval dims σ p.1 L p.2 (feat x)) ≤
            empRisk s (rademacher_empMarginFailure γ fun x =>
              rademacher_nnEval dims σ p.1 L p.2 (feat x)) +
            2 * B_GRS / γ + Real.sqrt (Real.log (1 / δ) / (2 * (m : ℝ)))}) := by
  intro B_GRS B_GRS_sqrt
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hSqrtMPos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmPos
  have hZero : σ 0 = 0 := rademacher_posHom_zero hPos
  have hProdNN : 0 ≤ M_out * ∏ l ∈ Finset.range L, M l :=
    mul_nonneg hMout (Finset.prod_nonneg fun l _ => hM l)
  have hRadSample : ∀ s : Fin m → X,
      empRademacher m (F.image fun p i => rademacher_nnEval dims σ p.1 L p.2 (feat (s i)))
        (hF.image _) ≤ B_GRS := by
    intro s
    let M_prod : ℝ := M_out * ∏ l ∈ Finset.range L, M l
    rcases eq_or_lt_of_le (mul_nonneg hProdNN hBX) with hZeroProd | hPosProd
    · have hZeroEval : ∀ p ∈ F, ∀ i : Fin m,
          rademacher_nnEval dims σ p.1 L p.2 (feat (s i)) = 0 := by
        intro p hp i
        have hFeatNorm := rademacher_nnFeature_eucNorm_le hLip hZero p.1 M hM L (hFN p hp).1
          (feat (s i)) (hFeatBound (s i))
        have hAbs : |rademacher_nnEval dims σ p.1 L p.2 (feat (s i))| ≤ M_prod * B_X := by
          have hCS := abs_eucDot_le_mul_eucNorm p.2 (rademacher_nnFeature dims σ p.1 L (feat (s i)))
          refine hCS.trans ?_
          have h1 := mul_le_mul (hFN p hp).2 hFeatNorm (eucNorm_nonneg _) hMout
          linarith [show M_out * ((∏ l ∈ Finset.range L, M l) * B_X) = M_prod * B_X by ring]
        rw [← hZeroProd] at hAbs
        exact abs_nonpos_iff.mp hAbs
      have hRad0 :
          empRademacher m (F.image fun p i => rademacher_nnEval dims σ p.1 L p.2 (feat (s i)))
            (hF.image _) = 0 := by
        unfold empRademacher
        have hSup0 : ∀ σ_rad : Fin m → Bool,
            (F.image fun p i => rademacher_nnEval dims σ p.1 L p.2 (feat (s i))).sup' (hF.image _)
              (fun a => (∑ i : Fin m, rademacherSign (σ_rad i) * a i) / m) = 0 := by
          intro σ_rad
          rw [Finset.sup'_image]
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le hF _ fun p hp => ?_
            have hS : ∑ i : Fin m, rademacherSign (σ_rad i) *
                rademacher_nnEval dims σ p.1 L p.2 (feat (s i)) = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [hZeroEval p hp i, mul_zero]
            simp [hS]
          · obtain ⟨p₀, hp₀⟩ := hF
            have hS : (∑ i : Fin m, rademacherSign (σ_rad i) *
                rademacher_nnEval dims σ p₀.1 L p₀.2 (feat (s i))) / m = 0 := by
              have hS0 : ∑ i : Fin m, rademacherSign (σ_rad i) *
                  rademacher_nnEval dims σ p₀.1 L p₀.2 (feat (s i)) = 0 :=
                Finset.sum_eq_zero fun i _ => by rw [hZeroEval p₀ hp₀ i, mul_zero]
              simp [hS0]
            rw [← hS]
            exact Finset.le_sup'
              (fun p => (∑ i : Fin m, rademacherSign (σ_rad i) *
                rademacher_nnEval dims σ p.1 L p.2 (feat (s i))) / m) hp₀
        simp [hSup0]
      rw [hRad0]
      dsimp only [B_GRS]
      rw [mul_assoc (1 + Real.sqrt (2 * (L : ℝ) * Real.log 2)),
        show (M_out * ∏ l ∈ Finset.range L, M l) * B_X = M_prod * B_X from rfl,
        ← hZeroProd, mul_zero, zero_div]
    · rcases Nat.eq_zero_or_pos L with rfl | hLPos
      · have hRad0 :
            empRademacher m (F.image fun p i => rademacher_nnEval dims σ p.1 0 p.2 (feat (s i)))
              (hF.image _) ≤ M_out * B_X / Real.sqrt m := by
          unfold empRademacher
          have hEach : ∀ σ_rad : Fin m → Bool,
              (F.image fun p i => rademacher_nnEval dims σ p.1 0 p.2 (feat (s i))).sup' (hF.image _)
                (fun a => (∑ i : Fin m, rademacherSign (σ_rad i) * a i) / m) ≤
              M_out * eucNorm (∑ i : Fin m, rademacherSign (σ_rad i) • feat (s i)) / m := by
            intro σ_rad
            rw [Finset.sup'_image]
            refine Finset.sup'_le hF _ fun p hp => ?_
            refine div_le_div_of_nonneg_right ?_ hmPos.le
            have hDot : ∑ i : Fin m, rademacherSign (σ_rad i) *
                rademacher_nnEval dims σ p.1 0 p.2 (feat (s i)) =
                eucDot p.2 (∑ i : Fin m, rademacherSign (σ_rad i) • feat (s i)) := by
              rw [rademacher_eucDot_sum_right Finset.univ]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [eucDot_smul_right]
              simp only [rademacher_nnEval, rademacher_nnFeature_zero]
            rw [hDot]
            exact (eucDot_le_mul_eucNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hFN p hp).2 (eucNorm_nonneg _))
          have hAvg := rademacher_vecSum_norm_avg_le (fun i => feat (s i)) hBX
            (fun i => hFeatBound (s i))
          calc (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
                (F.image fun p i => rademacher_nnEval dims σ p.1 0 p.2 (feat (s i))).sup'
                  (hF.image _) (fun a => (∑ i : Fin m, rademacherSign (σ_rad i) * a i) / m)
              ≤ (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
                  (M_out * eucNorm (∑ i : Fin m, rademacherSign (σ_rad i) • feat (s i)) / m) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ_rad _ => hEach σ_rad) (by positivity)
            _ = M_out * ((1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
                  eucNorm (∑ i : Fin m, rademacherSign (σ_rad i) • feat (s i))) / m := by
                rw [← Finset.sum_div, ← Finset.mul_sum]; ring
            _ ≤ M_out * (Real.sqrt m * B_X) / m :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAvg hMout) hmPos.le
            _ = M_out * B_X / Real.sqrt m := by
                calc M_out * (Real.sqrt m * B_X) / (m : ℝ)
                    = M_out * (Real.sqrt m * B_X) / (Real.sqrt m * Real.sqrt m) := by
                      rw [Real.mul_self_sqrt hmPos.le]
                  _ = M_out * B_X / Real.sqrt m := by
                      field_simp [hSqrtMPos.ne']
        refine hRad0.trans (le_of_eq ?_)
        dsimp only [B_GRS]
        simp
      · have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hLRealPos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLPos
        have hNumPos : 0 < Real.sqrt (2 * (L : ℝ) * Real.log 2) := by positivity
        have hDenomPos : 0 < M_prod * Real.sqrt m * B_X := by
          have h1 : M_prod * Real.sqrt m * B_X = (M_prod * B_X) * Real.sqrt m := by ring
          rw [h1]
          exact mul_pos hPosProd hSqrtMPos
        let t : ℝ := Real.sqrt (2 * (L : ℝ) * Real.log 2) / (M_prod * Real.sqrt m * B_X)
        have htPos : 0 < t := div_pos hNumPos hDenomPos
        have htMoutPos : 0 ≤ t * M_out := mul_nonneg htPos.le hMout
        let WSet := {W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ //
          ∀ l < L, rademacher_rectFrobNorm (W l) ≤ M l}
        let Z : (Fin m → Bool) → ℝ := fun σ_rad =>
          (F.image fun p i => rademacher_nnEval dims σ p.1 L p.2 (feat (s i))).sup' (hF.image _)
            (fun a => ∑ i : Fin m, rademacherSign (σ_rad i) * a i)
        have hZLe : ∀ σ_rad : Fin m → Bool,
            Real.exp (t * Z σ_rad) ≤
              ⨆ W : WSet, Real.exp ((t * M_out) * eucNorm (∑ i : Fin m,
                rademacherSign (σ_rad i) • rademacher_nnFeature dims σ W.1 L (feat (s i)))) := by
          intro σ_rad
          have hBddW : BddAbove (Set.range fun W : WSet =>
              Real.exp ((t * M_out) * eucNorm (∑ i : Fin m,
                rademacherSign (σ_rad i) • rademacher_nnFeature dims σ W.1 L (feat (s i))))) := by
            refine ⟨Real.exp ((t * M_out) * ((m : ℝ) * ((∏ l ∈ Finset.range L, M l) * B_X))), ?_⟩
            rintro _ ⟨W, rfl⟩
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ htMoutPos)
            calc eucNorm (∑ i : Fin m, rademacherSign (σ_rad i) •
                    rademacher_nnFeature dims σ W.1 L (feat (s i)))
                ≤ ∑ i : Fin m, eucNorm (rademacherSign (σ_rad i) •
                    rademacher_nnFeature dims σ W.1 L (feat (s i))) :=
                  rademacher_eucNorm_sum_le Finset.univ _
              _ ≤ ∑ _i : Fin m, ((∏ l ∈ Finset.range L, M l) * B_X) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rw [eucNorm_smul]
                  have hSign : |rademacherSign (σ_rad i)| = 1 := by
                    cases σ_rad i <;> simp [rademacherSign]
                  rw [hSign, one_mul]
                  exact rademacher_nnFeature_eucNorm_le hLip hZero W.1 M hM L W.2 (feat (s i))
                    (hFeatBound (s i))
              _ = (m : ℝ) * ((∏ l ∈ Finset.range L, M l) * B_X) := by simp [nsmul_eq_mul]
          obtain ⟨pStar, hpStar, hAtt⟩ := Finset.exists_mem_eq_sup' hF
            (fun p => ∑ i : Fin m, rademacherSign (σ_rad i) *
              rademacher_nnEval dims σ p.1 L p.2 (feat (s i)))
          have hZEq : Z σ_rad = ∑ i : Fin m, rademacherSign (σ_rad i) *
              rademacher_nnEval dims σ pStar.1 L pStar.2 (feat (s i)) := by
            dsimp only [Z]
            rw [Finset.sup'_image]
            exact hAtt
          have hDotLe : Z σ_rad ≤ M_out * eucNorm (∑ i : Fin m,
              rademacherSign (σ_rad i) • rademacher_nnFeature dims σ pStar.1 L (feat (s i))) := by
            rw [hZEq]
            have hDot : ∑ i : Fin m, rademacherSign (σ_rad i) *
                rademacher_nnEval dims σ pStar.1 L pStar.2 (feat (s i)) =
                eucDot pStar.2 (∑ i : Fin m, rademacherSign (σ_rad i) •
                  rademacher_nnFeature dims σ pStar.1 L (feat (s i))) := by
              rw [rademacher_eucDot_sum_right Finset.univ]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [eucDot_smul_right]
              simp only [rademacher_nnEval]
            rw [hDot]
            exact (eucDot_le_mul_eucNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hFN pStar hpStar).2 (eucNorm_nonneg _))
          have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDotLe htPos.le)
          let WStar : WSet := ⟨pStar.1, (hFN pStar hpStar).1⟩
          refine hExp.trans ((le_of_eq ?_).trans (le_ciSup hBddW WStar))
          congr 1; ring
        have hMgf := rademacher_grs_mgf_inductive dims hLip hPos (fun i => feat (s i)) hBX
          (fun i => hFeatBound (s i)) M hM L (t * M_out) htMoutPos
        have hAvgExp :
            Real.exp (t * ((1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool, Z σ_rad)) ≤
            (2 ^ L : ℝ) * Real.exp (t * M_prod * Real.sqrt m * B_X +
              t ^ 2 * M_prod ^ 2 * (m : ℝ) * B_X ^ 2 / 2) := by
          have hMulAvg : t * ((1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool, Z σ_rad) =
              (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool, t * Z σ_rad := by
            rw [← Finset.mul_sum]; ring
          rw [hMulAvg]
          calc Real.exp ((1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool, t * Z σ_rad)
              ≤ (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool, Real.exp (t * Z σ_rad) :=
                rademacher_avg_exp_ge m (fun σ_rad => t * Z σ_rad)
            _ ≤ (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool,
                  ⨆ W : WSet, Real.exp ((t * M_out) * eucNorm (∑ i : Fin m,
                    rademacherSign (σ_rad i) • rademacher_nnFeature dims σ W.1 L (feat (s i)))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ_rad _ => hZLe σ_rad) (by positivity)
            _ ≤ (2 ^ L : ℝ) * Real.exp (((t * M_out) * ∏ l ∈ Finset.range L, M l) * Real.sqrt m * B_X +
                  ((t * M_out) * ∏ l ∈ Finset.range L, M l) ^ 2 * (m : ℝ) * B_X ^ 2 / 2) := hMgf
            _ = (2 ^ L : ℝ) * Real.exp (t * M_prod * Real.sqrt m * B_X +
                  t ^ 2 * M_prod ^ 2 * (m : ℝ) * B_X ^ 2 / 2) := by
                congr 2; dsimp only [M_prod]; ring_nf
        have hLog := Real.log_le_log (Real.exp_pos _) hAvgExp
        rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
          Real.log_pow] at hLog
        have hAvgZ : (1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool, Z σ_rad ≤
            (1 + Real.sqrt (2 * (L : ℝ) * Real.log 2)) * M_prod * Real.sqrt m * B_X := by
          have hDivT := (le_div_iff₀ htPos).mpr (by linarith :
            ((1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool, Z σ_rad) * t ≤
            (L : ℝ) * Real.log 2 + t * M_prod * Real.sqrt m * B_X +
              t ^ 2 * M_prod ^ 2 * (m : ℝ) * B_X ^ 2 / 2)
          refine hDivT.trans (le_of_eq ?_)
          have hSq : Real.sqrt (2 * (L : ℝ) * Real.log 2) ^ 2 = 2 * (L : ℝ) * Real.log 2 :=
            Real.sq_sqrt (by positivity)
          have hSqM : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt hmPos.le
          have hT1 : ((L : ℝ) * Real.log 2) / t =
              (1 / 2) * Real.sqrt (2 * (L : ℝ) * Real.log 2) * M_prod * Real.sqrt m * B_X := by
            dsimp only [t]
            rw [div_div_eq_mul_div, div_eq_iff hNumPos.ne']
            calc (L : ℝ) * Real.log 2 * (M_prod * Real.sqrt m * B_X)
                = ((1 / 2) * (2 * (L : ℝ) * Real.log 2)) * M_prod * Real.sqrt m * B_X := by ring
              _ = ((1 / 2) * Real.sqrt (2 * (L : ℝ) * Real.log 2) ^ 2) * M_prod * Real.sqrt m * B_X := by
                  rw [hSq]
              _ = (1 / 2) * Real.sqrt (2 * (L : ℝ) * Real.log 2) * M_prod * Real.sqrt m * B_X *
                    Real.sqrt (2 * (L : ℝ) * Real.log 2) := by ring
          have hT2 : (t * M_prod * Real.sqrt m * B_X) / t = M_prod * Real.sqrt m * B_X := by
            rw [show t * M_prod * Real.sqrt m * B_X = (M_prod * Real.sqrt m * B_X) * t by ring,
              mul_div_cancel_right₀ _ htPos.ne']
          have hT3 : (t ^ 2 * M_prod ^ 2 * (m : ℝ) * B_X ^ 2 / 2) / t =
              (1 / 2) * Real.sqrt (2 * (L : ℝ) * Real.log 2) * M_prod * Real.sqrt m * B_X := by
            have hTM : t * (M_prod * Real.sqrt m * B_X) = Real.sqrt (2 * (L : ℝ) * Real.log 2) := by
              dsimp only [t]
              exact div_mul_cancel₀ _ hDenomPos.ne'
            have hStep : (t ^ 2 * M_prod ^ 2 * (m : ℝ) * B_X ^ 2 / 2) / t =
                (t * (M_prod * Real.sqrt m * B_X)) * (M_prod * Real.sqrt m * B_X) / 2 := by
              have hSqM : (m : ℝ) = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hmPos.le).symm
              rw [div_eq_iff htPos.ne']
              conv_lhs => rw [hSqM]
              ring
            rw [hStep, hTM]
            ring
          calc (((L : ℝ) * Real.log 2 + t * M_prod * Real.sqrt m * B_X +
                  t ^ 2 * M_prod ^ 2 * (m : ℝ) * B_X ^ 2 / 2) / t)
              = ((L : ℝ) * Real.log 2) / t + (t * M_prod * Real.sqrt m * B_X) / t +
                  (t ^ 2 * M_prod ^ 2 * (m : ℝ) * B_X ^ 2 / 2) / t := by
                rw [add_div, add_div]
            _ = (1 + Real.sqrt (2 * (L : ℝ) * Real.log 2)) * M_prod * Real.sqrt m * B_X := by
                rw [hT1, hT2, hT3]
                ring
        have hPullM :
            empRademacher m (F.image fun p i => rademacher_nnEval dims σ p.1 L p.2 (feat (s i)))
              (hF.image _) = ((1 / (2 ^ m : ℝ)) * ∑ σ_rad : Fin m → Bool, Z σ_rad) / m := by
          unfold empRademacher
          have hSupDiv : ∀ σ_rad : Fin m → Bool,
              (F.image fun p i => rademacher_nnEval dims σ p.1 L p.2 (feat (s i))).sup' (hF.image _)
                (fun a => (∑ i : Fin m, rademacherSign (σ_rad i) * a i) / m) = Z σ_rad / m := by
            intro σ_rad
            dsimp only [Z]
            refine le_antisymm ?_ ?_
            · refine Finset.sup'_le (hF.image _) _ fun a ha => ?_
              exact div_le_div_of_nonneg_right
                (Finset.le_sup' (fun a' => ∑ i : Fin m, rademacherSign (σ_rad i) * a' i) ha) hmPos.le
            · rw [div_le_iff₀ hmPos]
              refine Finset.sup'_le (hF.image _) _ fun a ha => ?_
              have hle := Finset.le_sup'
                (fun a' => (∑ i : Fin m, rademacherSign (σ_rad i) * a' i) / m) ha
              have hmul := mul_le_mul_of_nonneg_right hle hmPos.le
              rwa [div_mul_cancel₀ _ hmPos.ne'] at hmul
          rw [Finset.sum_congr rfl fun σ_rad _ => hSupDiv σ_rad, ← Finset.sum_div]
          ring
        rw [hPullM]
        have hDivM := div_le_div_of_nonneg_right hAvgZ hmPos.le
        refine hDivM.trans (le_of_eq ?_)
        dsimp only [B_GRS, M_prod]
        have hSqM : (m : ℝ) = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hmPos.le).symm
        rw [div_eq_div_iff hmPos.ne' hSqrtMPos.ne']
        conv_rhs => rw [hSqM]
        ring
  refine ⟨hRadSample, ?_, ?_⟩
  · have hD1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L
    have hSqrtD1 : 1 ≤ Real.sqrt ((L + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hD1
    have hSqrtL : Real.sqrt (2 * (L : ℝ) * Real.log 2) ≤
        Real.sqrt (2 * Real.log 2) * Real.sqrt ((L + 1 : ℕ) : ℝ) := by
      have hLog2NN : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
      rw [← Real.sqrt_mul hLog2NN]
      refine Real.sqrt_le_sqrt ?_
      have hLle : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ L
      nlinarith
    have hPre : 1 + Real.sqrt (2 * (L : ℝ) * Real.log 2) ≤
        (1 + Real.sqrt (2 * Real.log 2)) * Real.sqrt ((L + 1 : ℕ) : ℝ) := by
      rw [add_mul, one_mul]
      exact add_le_add hSqrtD1 hSqrtL
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPre hProdNN) hBX)
      hSqrtMPos.le
  · intro γ δ hγ hδ
    have hMeasF : ∀ p ∈ F,
        Measurable (fun x => rademacher_nnEval dims σ p.1 L p.2 (feat x)) := fun p _ =>
      (rademacher_nnEval_continuous hLip p.1 L p.2).measurable.comp hFeatMeas
    let F_fn : Finset (X → ℝ) := F.image fun p x => rademacher_nnEval dims σ p.1 L p.2 (feat x)
    have hGen := rademacher_margin_generalization_of_rad_bound D hm hγ hδ F_fn (hF.image _)
      (fun f hf => by
        rcases Finset.mem_image.mp hf with ⟨p, hp, rfl⟩
        exact hMeasF p hp)
      (fun s => by
        have hRadS := hRadSample (fun i => (s i).1)
        have hImEq : F_fn.image (fun f i => f (s i).1) =
            F.image (fun p i => rademacher_nnEval dims σ p.1 L p.2 (feat (s i).1)) := by
          ext a
          simp [F_fn]
        refine le_trans (le_of_eq ?_) hRadS
        unfold empRademacher
        congr 1
        refine Finset.sum_congr rfl fun σ_rad _ => ?_
        congr 1)
    refine hGen.trans (measureReal_mono ?_ (measure_ne_top _ _))
    intro s hs p hp
    exact hs _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

/-! ## 4. Finite-Sample Dyadic Dudley Chaining (`covering_dudley_chaining_bound`) -/

/-- Normalized empirical `L₂` norm `√((1 / m) ∑ i, (a i)^2)` on `Fin m → ℝ`. -/
noncomputable def covering_empL2Norm (m : ℕ) (a : Fin m → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin m, (a i) ^ 2) / m)

/-- Normalized empirical `L₂` distance on `Fin m → ℝ`. -/
noncomputable def covering_empL2Dist (m : ℕ) (a b : Fin m → ℝ) : ℝ :=
  covering_empL2Norm m (a - b)

theorem covering_empL2Norm_nonneg (m : ℕ) (a : Fin m → ℝ) : 0 ≤ covering_empL2Norm m a :=
  Real.sqrt_nonneg _

theorem covering_empL2Norm_eq_eucNorm_div (m : ℕ) (a : Fin m → ℝ) :
    covering_empL2Norm m a = eucNorm a / Real.sqrt m := by
  unfold covering_empL2Norm eucNorm eucSqNorm eucDot
  rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

theorem covering_empL2Norm_add_le (m : ℕ) (a b : Fin m → ℝ) :
    covering_empL2Norm m (a + b) ≤ covering_empL2Norm m a + covering_empL2Norm m b := by
  rw [covering_empL2Norm_eq_eucNorm_div, covering_empL2Norm_eq_eucNorm_div,
    covering_empL2Norm_eq_eucNorm_div, ← add_div]
  exact div_le_div_of_nonneg_right (eucNorm_add_le a b) (Real.sqrt_nonneg m)

theorem covering_empL2Dist_triangle (m : ℕ) (a b c : Fin m → ℝ) :
    covering_empL2Dist m a c ≤ covering_empL2Dist m a b + covering_empL2Dist m b c := by
  unfold covering_empL2Dist
  have hEq : a - c = (a - b) + (b - c) := by abel
  rw [hEq]
  exact covering_empL2Norm_add_le m (a - b) (b - c)

theorem covering_empL2Dist_symm (m : ℕ) (a b : Fin m → ℝ) :
    covering_empL2Dist m a b = covering_empL2Dist m b a := by
  unfold covering_empL2Dist covering_empL2Norm
  congr 2
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem covering_empL2Norm_sq_mul {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ) :
    ∑ i : Fin m, (a i) ^ 2 = (Real.sqrt m * covering_empL2Norm m a) ^ 2 := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [covering_empL2Norm_eq_eucNorm_div, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hmPos).ne',
    eucNorm_sq]
  unfold eucSqNorm eucDot
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Cauchy–Schwarz empirical Rademacher bound in terms of empirical `L₂` norm (zero log factor). -/
theorem covering_rademacher_le_empL2Norm {m : ℕ} (hm : 1 ≤ m) (A : Finset (Fin m → ℝ))
    (hA : A.Nonempty) {ε : ℝ} (hRad : ∀ a ∈ A, covering_empL2Norm m a ≤ ε) :
    empRademacher m A hA ≤ ε := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have h2mPos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  unfold empRademacher
  have hEach : ∀ σ : Fin m → Bool,
      A.sup' hA (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m) ≤ ε := by
    intro σ
    refine Finset.sup'_le hA _ fun a ha => ?_
    have hCS : ∑ i : Fin m, rademacherSign (σ i) * a i ≤
        eucNorm (fun i => rademacherSign (σ i)) * eucNorm a :=
      eucDot_le_mul_eucNorm (fun i => rademacherSign (σ i)) a
    have hSignNorm : eucNorm (fun i : Fin m => rademacherSign (σ i)) = Real.sqrt m := by
      unfold eucNorm eucSqNorm eucDot
      congr 1
      have h1 : ∀ i : Fin m, rademacherSign (σ i) * rademacherSign (σ i) = 1 := fun i => by
        cases σ i <;> norm_num [rademacherSign]
      simp [h1]
    have hNormA : eucNorm a = Real.sqrt m * covering_empL2Norm m a := by
      rw [covering_empL2Norm_eq_eucNorm_div, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hmPos).ne']
    rw [hSignNorm, hNormA] at hCS
    have hSqM : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hmPos.le
    calc (∑ i : Fin m, rademacherSign (σ i) * a i) / m
        ≤ (Real.sqrt m * (Real.sqrt m * covering_empL2Norm m a)) / m :=
          div_le_div_of_nonneg_right hCS hmPos.le
      _ = covering_empL2Norm m a := by
          rw [← mul_assoc, hSqM, mul_div_cancel_left₀ _ hmPos.ne']
      _ ≤ ε := hRad a ha
  calc (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool,
        A.sup' hA (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m)
      ≤ (1 / (2 ^ m : ℝ)) * ∑ _σ : Fin m → Bool, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hEach σ) (by positivity)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp [h2mPos.ne']

/-- Telescoping sum over `Fin K` for a sequence `f : Fin (K + 1) → M`. -/
theorem covering_telescope_sum {M : Type*} [AddCommGroup M] :
    ∀ (K : ℕ) (f : Fin (K + 1) → M),
      ∑ k : Fin K, (f k.succ - f k.castSucc) = f ⟨K, Nat.lt_succ_self K⟩ - f 0
  | 0, _ => by simp
  | K + 1, f => by
      rw [Fin.sum_univ_succ]
      have hIdx : ∀ i : Fin K, i.succ.castSucc = i.castSucc.succ := fun i => Fin.ext rfl
      have hTail : ∑ i : Fin K, (f i.succ.succ - f i.succ.castSucc) =
          f ⟨K + 1, Nat.lt_succ_self (K + 1)⟩ - f (0 : Fin (K + 1)).succ := by
        have hIH := covering_telescope_sum K (fun j => f j.succ)
        have hEqSum : ∑ i : Fin K, (f i.succ.succ - f i.succ.castSucc) =
            ∑ i : Fin K, (f i.succ.succ - f i.castSucc.succ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hIdx i]
        rw [hEqSum, hIH]
        rfl
      rw [hTail]
      change (f (0 : Fin (K + 1)).succ - f 0) +
        (f ⟨K + 1, Nat.lt_succ_self (K + 1)⟩ - f (0 : Fin (K + 1)).succ) =
        f ⟨K + 1, Nat.lt_succ_self (K + 1)⟩ - f 0
      abel

/-- Empirical `L₂` `ε`-cover predicate for `A` by a finite nonempty net `C`. -/
def covering_IsEmpNet (m : ℕ) (A C : Finset (Fin m → ℝ)) (ε : ℝ) : Prop :=
  C.Nonempty ∧ ∀ a ∈ A, ∃ c ∈ C, covering_empL2Dist m a c ≤ ε

/-- General finite-sample chaining bound from `VCRademacher.massart_finite_bound` over arbitrary
scales `ε : Fin (K + 1) → ℝ` with `C 0 = {0}`. -/
theorem covering_dudley_chaining_general {m K : ℕ} (hm : 1 ≤ m)
    (A : Finset (Fin m → ℝ)) (hA : A.Nonempty)
    (C : Fin (K + 1) → Finset (Fin m → ℝ))
    (ε : Fin (K + 1) → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (hC0 : C 0 = {0})
    (hCov : ∀ k : Fin (K + 1), covering_IsEmpNet m A (C k) (ε k)) :
    empRademacher m A hA ≤
      ε ⟨K, Nat.lt_succ_self K⟩ +
        ∑ k : Fin K,
          (ε k.castSucc + ε k.succ) *
            Real.sqrt (2 * Real.log (((C k.castSucc).card * (C k.succ).card : ℕ) : ℝ) / m) := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  let π : Fin (K + 1) → (Fin m → ℝ) → (Fin m → ℝ) := fun k a =>
    if ha : a ∈ A then Classical.choose ((hCov k).2 a ha) else 0
  have hπMem : ∀ k a, a ∈ A → π k a ∈ C k := fun k a ha => by
    dsimp only [π]
    rw [dif_pos ha]
    exact (Classical.choose_spec ((hCov k).2 a ha)).1
  have hπDist : ∀ k a, a ∈ A → covering_empL2Dist m a (π k a) ≤ ε k := fun k a ha => by
    dsimp only [π]
    rw [dif_pos ha]
    exact (Classical.choose_spec ((hCov k).2 a ha)).2
  have hπ0 : ∀ a, a ∈ A → π 0 a = 0 := fun a ha => by
    have hm0 := hπMem 0 a ha
    rw [hC0, Finset.mem_singleton] at hm0
    exact hm0
  have hTel : ∀ a ∈ A,
      a = (a - π ⟨K, Nat.lt_succ_self K⟩ a) +
        ∑ k : Fin K, (π k.succ a - π k.castSucc a) := by
    intro a ha
    have hSumTel : ∑ k : Fin K, (π k.succ a - π k.castSucc a) =
        π ⟨K, Nat.lt_succ_self K⟩ a - π 0 a :=
      covering_telescope_sum K (fun k => π k a)
    rw [hSumTel, hπ0 a ha]
    abel
  let A_res : Finset (Fin m → ℝ) := A.image fun a => a - π ⟨K, Nat.lt_succ_self K⟩ a
  let Δ : Fin K → Finset (Fin m → ℝ) := fun k =>
    A.image fun a => π k.succ a - π k.castSucc a
  have hSupPoint : ∀ σ : Fin m → Bool,
      A.sup' hA (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m) ≤
        A_res.sup' (hA.image _) (fun v => (∑ i : Fin m, rademacherSign (σ i) * v i) / m) +
        ∑ k : Fin K, (Δ k).sup' (hA.image _) (fun v => (∑ i : Fin m, rademacherSign (σ i) * v i) / m) := by
    intro σ
    refine Finset.sup'_le hA _ fun a ha => ?_
    have hSplit : (∑ i : Fin m, rademacherSign (σ i) * a i) / m =
        (∑ i : Fin m, rademacherSign (σ i) * (a - π ⟨K, Nat.lt_succ_self K⟩ a) i) / m +
        ∑ k : Fin K, (∑ i : Fin m, rademacherSign (σ i) * (π k.succ a - π k.castSucc a) i) / m := by
      conv_lhs =>
        rw [hTel a ha]
      simp only [Pi.add_apply, Finset.sum_apply, mul_add, Finset.sum_add_distrib, add_div]
      congr 1
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hSplit]
    have haRes : a - π ⟨K, Nat.lt_succ_self K⟩ a ∈ A_res := Finset.mem_image_of_mem _ ha
    have haΔ : ∀ k : Fin K, π k.succ a - π k.castSucc a ∈ Δ k := fun k =>
      Finset.mem_image_of_mem _ ha
    exact add_le_add
      (Finset.le_sup' (fun v => (∑ i : Fin m, rademacherSign (σ i) * v i) / m) haRes)
      (Finset.sum_le_sum fun k _ =>
        Finset.le_sup' (fun v => (∑ i : Fin m, rademacherSign (σ i) * v i) / m) (haΔ k))
  have hAvgLe : empRademacher m A hA ≤
      empRademacher m A_res (hA.image _) +
        ∑ k : Fin K, empRademacher m (Δ k) (hA.image _) := by
    unfold empRademacher
    have hSum :
        ∑ σ : Fin m → Bool, A.sup' hA (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m) ≤
          (∑ σ : Fin m → Bool, A_res.sup' (hA.image _)
            (fun v => (∑ i : Fin m, rademacherSign (σ i) * v i) / m)) +
          ∑ k : Fin K, ∑ σ : Fin m → Bool, (Δ k).sup' (hA.image _)
            (fun v => (∑ i : Fin m, rademacherSign (σ i) * v i) / m) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun σ _ => hSupPoint σ
    have hMul := mul_le_mul_of_nonneg_left hSum (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m : ℝ))
    refine hMul.trans_eq ?_
    rw [mul_add]
    congr 1
    exact Finset.mul_sum _ _ _
  have hResLe : empRademacher m A_res (hA.image _) ≤ ε ⟨K, Nat.lt_succ_self K⟩ := by
    refine covering_rademacher_le_empL2Norm hm A_res (hA.image _) fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    exact hπDist ⟨K, Nat.lt_succ_self K⟩ a ha
  have hLinkLe : ∀ k : Fin K, empRademacher m (Δ k) (hA.image _) ≤
      (ε k.castSucc + ε k.succ) *
        Real.sqrt (2 * Real.log (((C k.castSucc).card * (C k.succ).card : ℕ) : ℝ) / m) := by
    intro k
    have hRadK : ∀ v ∈ Δ k, ∑ i : Fin m, (v i) ^ 2 ≤
        (Real.sqrt m * (ε k.castSucc + ε k.succ)) ^ 2 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      rw [covering_empL2Norm_sq_mul hm]
      refine pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (covering_empL2Norm_nonneg _ _)) ?_ 2
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have hTri := covering_empL2Dist_triangle m (π k.succ a) a (π k.castSucc a)
      rw [covering_empL2Dist_symm m (π k.succ a) a, add_comm] at hTri
      exact hTri.trans (add_le_add (hπDist k.castSucc a ha) (hπDist k.succ a ha))
    have hMass := massart_finite_bound hm (Δ k) (hA.image _)
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (hε k.castSucc) (hε k.succ))) hRadK
    have hCardSub : Δ k ⊆ (C k.castSucc ×ˢ C k.succ).image (fun p => p.2 - p.1) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨(π k.castSucc a, π k.succ a),
        Finset.mem_product.mpr ⟨hπMem k.castSucc a ha, hπMem k.succ a ha⟩, rfl⟩
    have hCardLe : ((Δ k).card : ℝ) ≤ ((C k.castSucc).card * (C k.succ).card : ℕ) := by
      exact_mod_cast (Finset.card_le_card hCardSub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_product]))
    have hCardPos : (0 : ℝ) < ((Δ k).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hA.image _))
    have hLogLe := Real.log_le_log hCardPos hCardLe
    have hLog2Le : 2 * Real.log ((Δ k).card : ℝ) ≤
        2 * Real.log (((C k.castSucc).card * (C k.succ).card : ℕ) : ℝ) := by linarith
    have hStep := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLog2Le)
        (mul_nonneg (Real.sqrt_nonneg (m : ℝ)) (add_nonneg (hε k.castSucc) (hε k.succ)))) hmPos.le
    refine hMass.trans (hStep.trans (le_of_eq ?_))
    have hCardProd1 : (1 : ℝ) ≤ ((C k.castSucc).card * (C k.succ).card : ℕ) := by
      have h1 : 1 ≤ (C k.castSucc).card := Finset.one_le_card.mpr (hCov k.castSucc).1
      have h2 : 1 ≤ (C k.succ).card := Finset.one_le_card.mpr (hCov k.succ).1
      exact_mod_cast Nat.mul_pos h1 h2
    have hLogNN : 0 ≤ 2 * Real.log (((C k.castSucc).card * (C k.succ).card : ℕ) : ℝ) :=
      mul_nonneg (by norm_num) (Real.log_nonneg hCardProd1)
    rw [Real.sqrt_div hLogNN]
    have hSqrtMPos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmPos
    have hSqrtSq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt hmPos.le
    field_simp [hSqrtMPos.ne', hmPos.ne']
    rw [sq, hSqrtSq]
    ring
  exact hAvgLe.trans (add_le_add hResLe (Finset.sum_le_sum fun k _ => hLinkLe k))

/-- **Finite-Sample Dyadic Dudley Chaining Bound (`covering_dudley_chaining_bound`):**
For `1 ≤ m`, `A ⊆ ℝ^m` contained in the empirical `L₂` ball of radius `R₀ ≥ 0`, and dyadic
`R₀ / 2^(k + 1)`-nets `C k` (`k : Fin K`) whose sizes satisfy a monotone envelope
`(C k).card ≤ N (k.1 + 1)` (`Monotone N`, `1 ≤ N 0`),
`empRademacher m A hA ≤ R₀ / 2 ^ K + 6 * ∑ k : Fin K, (R₀ / 2 ^ (k.1 + 1)) * √(log (N (k.1 + 1)) / m)`. -/
theorem covering_dudley_chaining_bound {m K : ℕ} (hm : 1 ≤ m)
    (A : Finset (Fin m → ℝ)) (hA : A.Nonempty)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hRad : ∀ a ∈ A, covering_empL2Norm m a ≤ R₀)
    (C : Fin K → Finset (Fin m → ℝ))
    (hCov : ∀ k : Fin K, covering_IsEmpNet m A (C k) (R₀ / 2 ^ (k.1 + 1)))
    (N : ℕ → ℕ) (hN1 : 1 ≤ N 0) (hNMono : Monotone N)
    (hCard : ∀ k : Fin K, (C k).card ≤ N (k.1 + 1)) :
    empRademacher m A hA ≤
      R₀ / 2 ^ K +
        6 * ∑ k : Fin K,
          (R₀ / 2 ^ (k.1 + 1)) * Real.sqrt (Real.log (N (k.1 + 1) : ℝ) / m) := by
  let C' : Fin (K + 1) → Finset (Fin m → ℝ) := fun k =>
    if hk : k.1 = 0 then {0} else C ⟨k.1 - 1, by have := k.2; omega⟩
  let ε' : Fin (K + 1) → ℝ := fun k => R₀ / 2 ^ k.1
  have hC0 : C' 0 = {0} := by simp [C']
  have hCov' : ∀ k : Fin (K + 1), covering_IsEmpNet m A (C' k) (ε' k) := by
    intro k
    by_cases hk : k.1 = 0
    · refine ⟨by dsimp only [C']; rw [dif_pos hk]; exact Finset.singleton_nonempty 0, fun a ha =>
        ⟨0, by dsimp only [C']; rw [dif_pos hk]; exact Finset.mem_singleton_self 0, ?_⟩⟩
      simpa [covering_empL2Dist, ε', hk] using hRad a ha
    · have hkPos : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr hk
      have hSub : k.1 - 1 + 1 = k.1 := Nat.sub_add_cancel hkPos
      have hNet := hCov ⟨k.1 - 1, by have := k.2; omega⟩
      have hEpsEq : R₀ / 2 ^ ((⟨k.1 - 1, by have := k.2; omega⟩ : Fin K).1 + 1) = ε' k := by
        dsimp only [ε']
        rw [hSub]
      rw [hEpsEq] at hNet
      dsimp only [C']
      rw [dif_neg hk]
      exact hNet
  have hGen := covering_dudley_chaining_general hm A hA C' ε'
    (fun k => div_nonneg hR₀ (by positivity)) hC0 hCov'
  refine hGen.trans ?_
  have hFinK : ε' ⟨K, Nat.lt_succ_self K⟩ = R₀ / 2 ^ K := rfl
  rw [hFinK, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  have hRadEq : ε' k.castSucc + ε' k.succ = 3 * (R₀ / 2 ^ (k.1 + 1)) := by
    dsimp only [ε']
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring
  have hCardProd : ((C' k.castSucc).card * (C' k.succ).card : ℕ) ≤ N (k.1 + 1) ^ 2 := by
    have hLeft : (C' k.castSucc).card ≤ N (k.1 + 1) := by
      by_cases hk : k.1 = 0
      · dsimp only [C']
        rw [dif_pos (by simp [hk])]
        exact Finset.card_singleton 0 |>.trans_le (hN1.trans (hNMono (Nat.zero_le _)))
      · dsimp only [C']
        rw [dif_neg (by simp [hk])]
        simp only [Fin.val_castSucc]
        exact (hCard ⟨k.1 - 1, by have := k.2; omega⟩).trans
          (hNMono (Nat.add_le_add_right (Nat.sub_le k.1 1) 1))
    have hRight : (C' k.succ).card ≤ N (k.1 + 1) := by
      dsimp only [C']
      rw [dif_neg (by simp)]
      have hIdx : (⟨(k.succ).1 - 1, by rw [Fin.val_succ, Nat.add_sub_cancel]; exact k.2⟩ : Fin K) = k :=
        Fin.ext (Nat.add_sub_cancel k.1 1)
      rw [hIdx]
      exact hCard k
    rw [sq]
    exact Nat.mul_le_mul hLeft hRight
  have hCardPos : 1 ≤ (C' k.castSucc).card * (C' k.succ).card :=
    Nat.mul_pos (Finset.one_le_card.mpr (hCov' k.castSucc).1)
      (Finset.one_le_card.mpr (hCov' k.succ).1)
  have hLogLe : 2 * Real.log (((C' k.castSucc).card * (C' k.succ).card : ℕ) : ℝ) ≤
      4 * Real.log (N (k.1 + 1) : ℝ) := by
    have hCardReal : (((C' k.castSucc).card * (C' k.succ).card : ℕ) : ℝ) ≤ (N (k.1 + 1) : ℝ) ^ 2 := by
      calc (((C' k.castSucc).card * (C' k.succ).card : ℕ) : ℝ)
          ≤ ((N (k.1 + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hCardProd
        _ = (N (k.1 + 1) : ℝ) ^ 2 := by push_cast; rfl
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hCardPos) hCardReal
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith
  have hSqrtLe :
      Real.sqrt (2 * Real.log (((C' k.castSucc).card * (C' k.succ).card : ℕ) : ℝ) / m) ≤
      2 * Real.sqrt (Real.log (N (k.1 + 1) : ℝ) / m) := by
    have hEq4 : 4 * Real.log (N (k.1 + 1) : ℝ) / m = 2 ^ 2 * (Real.log (N (k.1 + 1) : ℝ) / m) := by
      ring
    have hSqrt4 : Real.sqrt (4 * Real.log (N (k.1 + 1) : ℝ) / m) =
        2 * Real.sqrt (Real.log (N (k.1 + 1) : ℝ) / m) := by
      rw [hEq4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [← hSqrt4]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hLogLe (Nat.cast_nonneg m))
  rw [hRadEq]
  have h3NN : 0 ≤ 3 * (R₀ / 2 ^ (k.1 + 1)) := by positivity
  have hMul := mul_le_mul_of_nonneg_left hSqrtLe h3NN
  exact hMul.trans_eq (by ring)

/-! ## 5. Maurey Matrix `L_{2,1}` Covering & Bartlett–Foster–Telgarsky (2017) -/

/-- Matrix `(2, 1)`-norm `∑ r, ‖A r‖₂` (sum of row `ℓ₂`-norms). -/
noncomputable def covering_matL21Norm {d_out d_in : ℕ} (A : Fin d_out → Fin d_in → ℝ) : ℝ :=
  ∑ r : Fin d_out, eucNorm (A r)

/-- Spectral (operator) norm upper bound predicate for a rectangular matrix. -/
def covering_HasSpecNormAtMost {d_out d_in : ℕ} (A : Fin d_out → Fin d_in → ℝ) (s : ℝ) : Prop :=
  ∀ x : Fin d_in → ℝ, eucNorm (rademacher_rectMatVec A x) ≤ s * eucNorm x

/-- Empirical `L₂` matrix norm `√((1 / m) ∑ i, ‖H i‖₂^2)` on `Fin m → Fin d → ℝ`. -/
noncomputable def covering_empMatNorm {m d : ℕ} (H : Fin m → Fin d → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin m, eucSqNorm (H i)) / m)

/-- Empirical `L₂` matrix distance on `Fin m → Fin d → ℝ`. -/
noncomputable def covering_empMatDist {m d : ℕ} (H₁ H₂ : Fin m → Fin d → ℝ) : ℝ :=
  covering_empMatNorm (fun i r => H₁ i r - H₂ i r)

theorem covering_empMatNorm_nonneg {m d : ℕ} (H : Fin m → Fin d → ℝ) :
    0 ≤ covering_empMatNorm H :=
  Real.sqrt_nonneg _

theorem covering_empMatDist_symm {m d : ℕ} (H₁ H₂ : Fin m → Fin d → ℝ) :
    covering_empMatDist H₁ H₂ = covering_empMatDist H₂ H₁ := by
  unfold covering_empMatDist covering_empMatNorm eucSqNorm eucDot
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

theorem covering_empMatNorm_eq_flatten {m d : ℕ} (H : Fin m → Fin d → ℝ) :
    covering_empMatNorm H =
      eucNorm (fun idx : Fin (m * d) => H (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) /
        Real.sqrt m := by
  unfold covering_empMatNorm eucNorm eucSqNorm eucDot
  rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]
  congr 1
  congr 1
  have hSum :
      ∑ i : Fin m, ∑ r : Fin d, H i r * H i r =
        ∑ p : Fin m × Fin d, H p.1 p.2 * H p.1 p.2 :=
    (Fintype.sum_prod_type fun p : Fin m × Fin d => H p.1 p.2 * H p.1 p.2).symm
  rw [hSum]
  exact Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin m × Fin d => H p.1 p.2 * H p.1 p.2)
    (fun idx : Fin (m * d) =>
      H (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 *
        H (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    fun p => by simp

theorem covering_empMatDist_triangle {m d : ℕ} (H₁ H₂ H₃ : Fin m → Fin d → ℝ) :
    covering_empMatDist H₁ H₃ ≤ covering_empMatDist H₁ H₂ + covering_empMatDist H₂ H₃ := by
  unfold covering_empMatDist
  rw [covering_empMatNorm_eq_flatten, covering_empMatNorm_eq_flatten,
    covering_empMatNorm_eq_flatten, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg m)
  have hEq :
      (fun idx : Fin (m * d) =>
        H₁ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 -
          H₃ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) =
      (fun idx : Fin (m * d) =>
        H₁ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 -
          H₂ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) +
      (fun idx : Fin (m * d) =>
        H₂ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 -
          H₃ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) := by
    funext idx; simp only [Pi.add_apply]; ring
  rw [hEq]
  exact eucNorm_add_le _ _

theorem covering_empMatNorm_smul {m d : ℕ} (c : ℝ) (H : Fin m → Fin d → ℝ) :
    covering_empMatNorm (fun i r => c * H i r) = |c| * covering_empMatNorm H := by
  unfold covering_empMatNorm eucSqNorm eucDot
  have hSum : ∑ i : Fin m, ∑ r : Fin d, (c * H i r) * (c * H i r) =
      c ^ 2 * ∑ i : Fin m, ∑ r : Fin d, H i r * H i r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hSum, mul_div_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem covering_empMatNorm_apply_matVec_le {m d_out d_in : ℕ}
    (A : Fin d_out → Fin d_in → ℝ) {s : ℝ} (hSpec : covering_HasSpecNormAtMost A s)
    (H : Fin m → Fin d_in → ℝ) :
    covering_empMatNorm (fun i => rademacher_rectMatVec A (H i)) ≤ |s| * covering_empMatNorm H := by
  unfold covering_empMatNorm
  have hSum : ∑ i : Fin m, eucSqNorm (rademacher_rectMatVec A (H i)) ≤
      s ^ 2 * ∑ i : Fin m, eucSqNorm (H i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← eucNorm_sq, ← eucNorm_sq]
    have h1 := hSpec (H i)
    have h2 : eucNorm (rademacher_rectMatVec A (H i)) ^ 2 ≤ (|s| * eucNorm (H i)) ^ 2 := by
      refine pow_le_pow_left₀ (eucNorm_nonneg _) ?_ 2
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self s) (eucNorm_nonneg _))
    rwa [mul_pow, sq_abs] at h2
  have hDiv := div_le_div_of_nonneg_right hSum (Nat.cast_nonneg m)
  rw [mul_div_assoc] at hDiv
  have hSqrt := Real.sqrt_le_sqrt hDiv
  rwa [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs] at hSqrt

theorem covering_empMatNorm_actLayer_le {m d_out d_in : ℕ} {σ : ℝ → ℝ}
    (hLip : rademacher_IsOneLip σ) (hZero : σ 0 = 0)
    (A : Fin d_out → Fin d_in → ℝ) {s : ℝ} (hSpec : covering_HasSpecNormAtMost A s)
    (H : Fin m → Fin d_in → ℝ) :
    covering_empMatNorm (fun i => rademacher_actLayer σ A (H i)) ≤ |s| * covering_empMatNorm H := by
  have h1 : covering_empMatNorm (fun i => rademacher_actLayer σ A (H i)) ≤
      covering_empMatNorm (fun i => rademacher_rectMatVec A (H i)) := by
    unfold covering_empMatNorm
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_)
      (Nat.cast_nonneg m))
    unfold eucSqNorm eucDot rademacher_actLayer rademacher_rectMatVec
    refine Finset.sum_le_sum fun r _ => ?_
    have hAbs : |σ (eucDot (A r) (H i))| ≤ |eucDot (A r) (H i)| := by
      simpa [hZero] using hLip _ 0
    have hSq := sq_le_sq.mpr hAbs
    linarith
  exact h1.trans (covering_empMatNorm_apply_matVec_le A hSpec H)

/-- Radial clipping of a sample matrix `H` to empirical norm `≤ R`. -/
noncomputable def covering_clipMat {m d : ℕ} (R : ℝ) (H : Fin m → Fin d → ℝ) :
    Fin m → Fin d → ℝ :=
  if covering_empMatNorm H ≤ R then H else (R / covering_empMatNorm H) • H

theorem covering_clipMat_norm_le {m d : ℕ} {R : ℝ} (hR : 0 ≤ R) (H : Fin m → Fin d → ℝ) :
    covering_empMatNorm (covering_clipMat R H) ≤ R := by
  unfold covering_clipMat
  split_ifs with hle
  · exact hle
  · have hPos : 0 < covering_empMatNorm H := lt_of_le_of_lt hR (lt_of_not_ge hle)
    have hEq : (R / covering_empMatNorm H) • H = fun i r => (R / covering_empMatNorm H) * H i r := rfl
    rw [hEq, covering_empMatNorm_smul, abs_of_nonneg (div_nonneg hR hPos.le),
      div_mul_cancel₀ _ hPos.ne']

theorem covering_clipMat_dist_le {m d : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R)
    (H G : Fin m → Fin d → ℝ) (hG : covering_empMatNorm G ≤ R) :
    covering_empMatDist (covering_clipMat R H) G ≤ covering_empMatDist H G := by
  unfold covering_clipMat
  split_ifs with hle
  · exact le_rfl
  · have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hPos : 0 < covering_empMatNorm H := lt_of_le_of_lt hR (lt_of_not_ge hle)
    let c : ℝ := R / covering_empMatNorm H
    let flat : (Fin m → Fin d → ℝ) → Fin (m * d) → ℝ := fun M idx =>
      M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
    have hNormFlat : ∀ M : Fin m → Fin d → ℝ,
        covering_empMatNorm M = eucNorm (flat M) / Real.sqrt m := fun M =>
      covering_empMatNorm_eq_flatten M
    have hDistFlat : ∀ M₁ M₂ : Fin m → Fin d → ℝ,
        covering_empMatDist M₁ M₂ = eucNorm (flat M₁ - flat M₂) / Real.sqrt m := fun M₁ M₂ =>
      covering_empMatNorm_eq_flatten (fun i r => M₁ i r - M₂ i r)
    rw [hDistFlat, hDistFlat]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg m)
    have hFlatC : flat (c • H) = c • flat H := rfl
    rw [hFlatC]
    have hCS : eucDot (flat H) (flat G) ≤ eucNorm (flat H) * eucNorm (flat G) :=
      eucDot_le_mul_eucNorm _ _
    have hGLe : eucNorm (flat G) ≤ c * eucNorm (flat H) := by
      have hG' : eucNorm (flat G) / Real.sqrt m ≤ R := by rw [← hNormFlat G]; exact hG
      have hH' : eucNorm (flat H) / Real.sqrt m = covering_empMatNorm H := (hNormFlat H).symm
      have hSqrtPos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmPos
      have hFlatHNe : eucNorm (flat H) ≠ 0 := by
        intro hz
        rw [hz, zero_div] at hH'
        exact hPos.ne' hH'.symm
      have hMul := mul_le_mul_of_nonneg_right hG' hSqrtPos.le
      rw [div_mul_cancel₀ _ hSqrtPos.ne'] at hMul
      refine hMul.trans (le_of_eq ?_)
      dsimp only [c]
      rw [← hH']
      field_simp [hSqrtPos.ne', hFlatHNe]
    have hc1 : c < 1 := (div_lt_one hPos).mpr (lt_of_not_ge hle)
    have hSqDiff : eucSqNorm (c • flat H - flat G) ≤ eucSqNorm (flat H - flat G) := by
      rw [eucSqNorm_sub, eucSqNorm_sub, eucDot_smul_left]
      have hSmulSq : eucSqNorm (c • flat H) = c ^ 2 * eucSqNorm (flat H) := by
        rw [← eucNorm_sq, eucNorm_smul, mul_pow, sq_abs, eucNorm_sq]
      rw [hSmulSq]
      have hProdLe : eucDot (flat H) (flat G) ≤ c * eucSqNorm (flat H) := by
        refine hCS.trans ?_
        rw [← eucNorm_sq, sq]
        have hMul := mul_le_mul_of_nonneg_left hGLe (eucNorm_nonneg (flat H))
        linarith
      have hDiffFac :
          (c ^ 2 * eucSqNorm (flat H) - 2 * (c * eucDot (flat H) (flat G)) + eucSqNorm (flat G)) -
            (eucSqNorm (flat H) - 2 * eucDot (flat H) (flat G) + eucSqNorm (flat G)) =
          (c - 1) * ((c + 1) * eucSqNorm (flat H) - 2 * eucDot (flat H) (flat G)) := by
        ring
      have hNonpos : (c - 1) * ((c + 1) * eucSqNorm (flat H) - 2 * eucDot (flat H) (flat G)) ≤ 0 := by
        refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
        have hNN : 0 ≤ (1 - c) * eucSqNorm (flat H) := mul_nonneg (by linarith) (eucSqNorm_nonneg _)
        linarith
      linarith
    exact Real.sqrt_le_sqrt hSqDiff

/-- Core Maurey simplex averaging lemma: any convex combination `y = ∑ p_j V_j` with `‖V_j‖₂² ≤ R`
is approximated to squared Euclidean error `R / k` by a uniform `k`-average of `k` atoms. -/
theorem covering_maurey_simplex_approx {ι : Type*} [Fintype ι] [Nonempty ι] {N k : ℕ}
    (hk : 1 ≤ k) (V : ι → Fin N → ℝ) {R : ℝ} (hV : ∀ j : ι, eucSqNorm (V j) ≤ R)
    (p : ι → ℝ) (hp0 : ∀ j : ι, 0 ≤ p j) (hp1 : ∑ j : ι, p j = 1) :
    let y : Fin N → ℝ := fun idx => ∑ j : ι, p j * V j idx
    ∃ f : Fin k → ι,
      eucSqNorm (y - fun idx => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx) ≤ R / (k : ℝ) := by
  intro y
  have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  let w : (Fin k → ι) → ℝ := fun f => ∏ t : Fin k, p (f t)
  have hw0 : ∀ f : Fin k → ι, 0 ≤ w f := fun f =>
    Finset.prod_nonneg fun t _ => hp0 (f t)
  have hw1 : ∑ f : Fin k → ι, w f = 1 := by
    have hEq := Fintype.prod_sum (fun (_ : Fin k) (j : ι) => p j)
    simpa [w, hp1] using hEq.symm
  have hSingle : ∀ (t₀ : Fin k) (g : ι → ℝ),
      ∑ f : Fin k → ι, w f * g (f t₀) = ∑ j : ι, p j * g j := by
    intro t₀ g
    have hProd : ∀ f : Fin k → ι,
        w f * g (f t₀) = ∏ t : Fin k, (if t = t₀ then p (f t) * g (f t) else p (f t)) := by
      intro f
      have hG : ∏ t : Fin k, (if t = t₀ then g (f t) else (1 : ℝ)) = g (f t₀) := by simp
      rw [← hG, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      split_ifs <;> ring
    simp_rw [hProd]
    rw [← Fintype.prod_sum (fun (t : Fin k) (j : ι) => if t = t₀ then p j * g j else p j)]
    have hSumTerm : ∀ t : Fin k,
        (∑ j : ι, if t = t₀ then p j * g j else p j) = if t = t₀ then ∑ j : ι, p j * g j else 1 := by
      intro t
      split_ifs
      · rfl
      · exact hp1
    simp_rw [hSumTerm]
    simp
  have hPair : ∀ (t₀ t₁ : Fin k) (_ : t₀ ≠ t₁) (g h : ι → ℝ),
      ∑ f : Fin k → ι, w f * (g (f t₀) * h (f t₁)) =
        (∑ j : ι, p j * g j) * (∑ j : ι, p j * h j) := by
    intro t₀ t₁ ht g h
    have hProd : ∀ f : Fin k → ι,
        w f * (g (f t₀) * h (f t₁)) =
          ∏ t : Fin k, (if t = t₀ then p (f t) * g (f t) else
            if t = t₁ then p (f t) * h (f t) else p (f t)) := by
      intro f
      dsimp only [w]
      have hG : ∏ t : Fin k, (if t = t₀ then g (f t) else (1 : ℝ)) = g (f t₀) := by simp
      have hH : ∏ t : Fin k, (if t = t₁ then h (f t) else (1 : ℝ)) = h (f t₁) := by simp
      rw [← hG, ← hH, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      split_ifs with h1 h2
      · subst h1; exact absurd h2 ht
      · ring
      · ring
      · ring
    simp_rw [hProd]
    rw [← Fintype.prod_sum (fun (t : Fin k) (j : ι) =>
      if t = t₀ then p j * g j else if t = t₁ then p j * h j else p j)]
    have hSumTerm : ∀ t : Fin k,
        (∑ j : ι, if t = t₀ then p j * g j else if t = t₁ then p j * h j else p j) =
          if t = t₀ then ∑ j : ι, p j * g j else if t = t₁ then ∑ j : ι, p j * h j else 1 := by
      intro t
      split_ifs
      · rfl
      · rfl
      · exact hp1
    simp_rw [hSumTerm]
    have hEqProd :
        (∏ t : Fin k, if t = t₀ then ∑ j : ι, p j * g j else
          if t = t₁ then ∑ j : ι, p j * h j else 1) =
        (∑ j : ι, p j * g j) * (∑ j : ι, p j * h j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀), if_pos rfl]
      congr 1
      have ht1Mem : t₁ ∈ Finset.univ.erase t₀ := Finset.mem_erase.mpr ⟨ht.symm, Finset.mem_univ t₁⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase t₀) _ ht1Mem,
        if_neg ht.symm, if_pos rfl]
      have hRest1 : ∀ t ∈ (Finset.univ.erase t₀).erase t₁,
          (if t = t₀ then ∑ j : ι, p j * g j else if t = t₁ then ∑ j : ι, p j * h j else 1) = 1 := by
        intro t htMem
        have hne1 : t ≠ t₁ := (Finset.mem_erase.mp htMem).1
        have hne0 : t ≠ t₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp htMem).2).1
        rw [if_neg hne0, if_neg hne1]
      rw [Finset.prod_congr rfl hRest1, Finset.prod_const_one, mul_one]
    exact hEqProd
  let avg : (Fin k → ι) → (Fin N → ℝ) := fun f idx => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx
  have hAvgDot : ∑ f : Fin k → ι, w f * eucDot y (avg f) = eucSqNorm y := by
    have hTerm : ∀ f : Fin k → ι, w f * eucDot y (avg f) =
        (1 / (k : ℝ)) * ∑ t : Fin k, ∑ idx : Fin N, y idx * (w f * V (f t) idx) := by
      intro f
      unfold eucDot avg
      rw [Finset.mul_sum]
      calc ∑ idx : Fin N, w f * (y idx * ((1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx))
          = ∑ idx : Fin N, (1 / (k : ℝ)) * ∑ t : Fin k, y idx * (w f * V (f t) idx) := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = (1 / (k : ℝ)) * ∑ idx : Fin N, ∑ t : Fin k, y idx * (w f * V (f t) idx) :=
              (Finset.mul_sum _ _ _).symm
        _ = (1 / (k : ℝ)) * ∑ t : Fin k, ∑ idx : Fin N, y idx * (w f * V (f t) idx) := by
              rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun f _ => hTerm f, ← Finset.mul_sum, Finset.sum_comm]
    have hSwap :
        ∑ t : Fin k, ∑ f : Fin k → ι, ∑ idx : Fin N, y idx * (w f * V (f t) idx) =
        ∑ t : Fin k, ∑ idx : Fin N, y idx * ∑ f : Fin k → ι, w f * V (f t) idx := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Finset.mul_sum]
    rw [hSwap]
    have hEachT : ∀ t : Fin k,
        (∑ idx : Fin N, y idx * ∑ f : Fin k → ι, w f * V (f t) idx) = eucSqNorm y := by
      intro t
      unfold eucSqNorm eucDot
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [hSingle t (fun j => V j idx)]
    rw [Finset.sum_congr rfl fun t _ => hEachT t, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkPos.ne']
  have hAvgSq : ∑ f : Fin k → ι, w f * eucSqNorm (avg f) =
      (1 / (k : ℝ)) * (∑ j : ι, p j * eucSqNorm (V j)) +
        ((k : ℝ) - 1) / (k : ℝ) * eucSqNorm y := by
    have hTerm : ∀ f : Fin k → ι, w f * eucSqNorm (avg f) =
        (1 / (k : ℝ) ^ 2) * ∑ t : Fin k, ∑ t' : Fin k, w f * eucDot (V (f t)) (V (f t')) := by
      intro f
      unfold eucSqNorm eucDot avg
      have hSq : ∑ idx : Fin N,
          ((1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx) *
            ((1 / (k : ℝ)) * ∑ t' : Fin k, V (f t') idx) =
          (1 / (k : ℝ) ^ 2) * ∑ t : Fin k, ∑ t' : Fin k,
            ∑ idx : Fin N, V (f t) idx * V (f t') idx := by
        have h1 : ∀ idx : Fin N,
            ((1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx) *
              ((1 / (k : ℝ)) * ∑ t' : Fin k, V (f t') idx) =
            (1 / (k : ℝ) ^ 2) * ∑ t : Fin k, ∑ t' : Fin k, V (f t) idx * V (f t') idx := by
          intro idx
          have h2 : (∑ t : Fin k, V (f t) idx) * (∑ t' : Fin k, V (f t') idx) =
              ∑ t : Fin k, ∑ t' : Fin k, V (f t) idx * V (f t') idx := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
          rw [← h2]; ring
        rw [Finset.sum_congr rfl fun idx _ => h1 idx, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
      rw [hSq, ← mul_assoc, mul_comm (w f) _, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun f _ => hTerm f, ← Finset.mul_sum, Finset.sum_comm]
    have hSwap :
        ∑ t : Fin k, ∑ f : Fin k → ι, ∑ t' : Fin k, w f * eucDot (V (f t)) (V (f t')) =
        ∑ t : Fin k, ∑ t' : Fin k, ∑ f : Fin k → ι, w f * eucDot (V (f t)) (V (f t')) :=
      Finset.sum_congr rfl fun t _ => Finset.sum_comm
    rw [hSwap]
    have hSplitPair : ∀ t t' : Fin k,
        ∑ f : Fin k → ι, w f * eucDot (V (f t)) (V (f t')) =
          if t = t' then ∑ j : ι, p j * eucSqNorm (V j) else eucSqNorm y := by
      intro t t'
      by_cases htt : t = t'
      · subst htt
        rw [if_pos rfl]
        exact hSingle t (fun j => eucSqNorm (V j))
      · rw [if_neg htt]
        have hExp : ∀ f : Fin k → ι, w f * eucDot (V (f t)) (V (f t')) =
            ∑ idx : Fin N, w f * (V (f t) idx * V (f t') idx) := fun f => by
          unfold eucDot; rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun f _ => hExp f, Finset.sum_comm]
        have hIdx : ∀ idx : Fin N,
            (∑ f : Fin k → ι, w f * (V (f t) idx * V (f t') idx)) = y idx * y idx := by
          intro idx
          exact hPair t t' htt (fun j => V j idx) (fun j => V j idx)
        rw [Finset.sum_congr rfl fun idx _ => hIdx idx]
        rfl
    have hDoubleSum :
        ∑ t : Fin k, ∑ t' : Fin k, ∑ f : Fin k → ι, w f * eucDot (V (f t)) (V (f t')) =
          (k : ℝ) * (∑ j : ι, p j * eucSqNorm (V j)) +
            ((k : ℝ) * ((k : ℝ) - 1)) * eucSqNorm y := by
      rw [Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => hSplitPair t t']
      have hRow : ∀ t : Fin k,
          (∑ t' : Fin k, if t = t' then ∑ j : ι, p j * eucSqNorm (V j) else eucSqNorm y) =
            (∑ j : ι, p j * eucSqNorm (V j)) + ((k : ℝ) - 1) * eucSqNorm y := by
        intro t
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t), if_pos rfl]
        congr 1
        have hErase : ∀ t' ∈ Finset.univ.erase t,
            (if t = t' then ∑ j : ι, p j * eucSqNorm (V j) else eucSqNorm y) = eucSqNorm y := by
          intro t' ht'
          rw [if_neg (Finset.mem_erase.mp ht').1.symm]
        rw [Finset.sum_congr rfl hErase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]
      rw [Finset.sum_congr rfl fun t _ => hRow t, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hDoubleSum]
    field_simp [hkPos.ne']
    try ring
  have hExpErr : ∑ f : Fin k → ι, w f * eucSqNorm (y - avg f) ≤ R / (k : ℝ) := by
    have hExpand : ∑ f : Fin k → ι, w f * eucSqNorm (y - avg f) =
        (∑ f : Fin k → ι, w f * eucSqNorm y) -
          2 * (∑ f : Fin k → ι, w f * eucDot y (avg f)) +
          (∑ f : Fin k → ι, w f * eucSqNorm (avg f)) := by
      have hTerm : ∀ f : Fin k → ι, w f * eucSqNorm (y - avg f) =
          w f * eucSqNorm y - 2 * (w f * eucDot y (avg f)) + w f * eucSqNorm (avg f) := by
        intro f
        rw [eucSqNorm_sub]
        ring
      rw [Finset.sum_congr rfl fun f _ => hTerm f, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    have hSumY : ∑ f : Fin k → ι, w f * eucSqNorm y = eucSqNorm y := by
      rw [← Finset.sum_mul, hw1, one_mul]
    rw [hExpand, hSumY, hAvgDot, hAvgSq]
    have hVAvg : ∑ j : ι, p j * eucSqNorm (V j) ≤ R := by
      calc ∑ j : ι, p j * eucSqNorm (V j)
          ≤ ∑ j : ι, p j * R := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hV j) (hp0 j)
        _ = R := by rw [← Finset.sum_mul, hp1, one_mul]
    have hYNN : 0 ≤ eucSqNorm y := eucSqNorm_nonneg y
    have hSimplify : eucSqNorm y - 2 * eucSqNorm y +
        ((1 / (k : ℝ)) * (∑ j : ι, p j * eucSqNorm (V j)) +
          ((k : ℝ) - 1) / (k : ℝ) * eucSqNorm y) =
        (1 / (k : ℝ)) * ((∑ j : ι, p j * eucSqNorm (V j)) - eucSqNorm y) := by
      field_simp [hkPos.ne']
      try ring
    rw [hSimplify]
    calc (1 / (k : ℝ)) * ((∑ j : ι, p j * eucSqNorm (V j)) - eucSqNorm y)
        ≤ (1 / (k : ℝ)) * (R - 0) :=
          mul_le_mul_of_nonneg_left (sub_le_sub hVAvg hYNN) (by positivity)
      _ = R / (k : ℝ) := by ring
  by_contra hAllGt
  push Not at hAllGt
  have hGtSum : R / (k : ℝ) < ∑ f : Fin k → ι, w f * eucSqNorm (y - avg f) := by
    calc R / (k : ℝ)
        = ∑ f : Fin k → ι, w f * (R / (k : ℝ)) := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ < ∑ f : Fin k → ι, w f * eucSqNorm (y - avg f) := by
          have hExistsPos : ∃ f₀ : Fin k → ι, 0 < w f₀ := by
            by_contra hNone
            push Not at hNone
            have hZero : ∑ f : Fin k → ι, w f = 0 :=
              Finset.sum_eq_zero fun f _ => le_antisymm (hNone f) (hw0 f)
            linarith [hw1]
          rcases hExistsPos with ⟨f₀, hf₀Pos⟩
          exact Finset.sum_lt_sum
            (fun f _ => mul_le_mul_of_nonneg_left (hAllGt f).le (hw0 f))
            ⟨f₀, Finset.mem_univ f₀, mul_lt_mul_of_pos_left (hAllGt f₀) hf₀Pos⟩
  linarith

/-- **Maurey Empirical `L₂` Matrix Covering Bound (`covering_maurey_matrix_l21_bound`):**
For `1 ≤ m`, sample features `H : Fin m → Fin d_in → ℝ` with `covering_empMatNorm H ≤ B_H`,
target `(2, 1)`-norm bound `b ≥ 0`, and resolution `ε > 0`, there exists a single empirical
`ε`-cover `C_mat : Finset (Fin m → Fin d_out → ℝ)` of all matrix products
`{i ↦ A (H i) | covering_matL21Norm A ≤ b}` with cardinality at most
`(max 1 (2 * d_out * d_in)) ^ max 1 (Nat.ceil ((B_H * b / ε) ^ 2))`. -/
theorem covering_maurey_matrix_l21_bound {m d_in d_out : ℕ} (hm : 1 ≤ m)
    (H : Fin m → Fin d_in → ℝ) {B_H b ε : ℝ} (hBH : 0 ≤ B_H) (hb : 0 ≤ b) (hε : 0 < ε)
    (hHNorm : covering_empMatNorm H ≤ B_H) :
    let k : ℕ := max 1 (Nat.ceil ((B_H * b / ε) ^ 2))
    ∃ C_mat : Finset (Fin m → Fin d_out → ℝ),
      C_mat.Nonempty ∧
      C_mat.card ≤ (max 1 (2 * d_out * d_in)) ^ k ∧
      (∀ A : Fin d_out → Fin d_in → ℝ, covering_matL21Norm A ≤ b →
        ∃ Y ∈ C_mat, covering_empMatDist (fun i => rademacher_rectMatVec A (H i)) Y ≤ ε) := by
  intro k
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  by_cases hDeg : d_out = 0 ∨ d_in = 0 ∨ B_H * b = 0
  · refine ⟨{0}, Finset.singleton_nonempty 0, ?_, fun A hA => ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
    · simp only [Finset.card_singleton]
      exact Nat.one_le_pow _ _ (le_max_left 1 _)
    · rcases hDeg with rfl | rfl | hProd0
      · have hDist0 : covering_empMatDist (fun i => rademacher_rectMatVec A (H i)) 0 = 0 := by
          unfold covering_empMatDist covering_empMatNorm eucSqNorm eucDot
          simp
        rw [hDist0]
        exact hε.le
      · have hDist0 : covering_empMatDist (fun i => rademacher_rectMatVec A (H i)) 0 = 0 := by
          unfold covering_empMatDist covering_empMatNorm eucSqNorm rademacher_rectMatVec eucDot
          simp
        rw [hDist0]
        exact hε.le
      · have hMat0 : ∀ i : Fin m, ∀ r : Fin d_out, rademacher_rectMatVec A (H i) r = 0 := by
          intro i r
          have hSumSq : ∑ c : Fin d_in, (H i c) ^ 2 ≤ (m : ℝ) * B_H ^ 2 := by
            have hSingle : eucSqNorm (H i) ≤ ∑ j : Fin m, eucSqNorm (H j) :=
              Finset.single_le_sum (fun j _ => eucSqNorm_nonneg _) (Finset.mem_univ i)
            have hNormSq : (∑ j : Fin m, eucSqNorm (H j)) / m ≤ B_H ^ 2 := by
              rw [← Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => eucSqNorm_nonneg _) hmPos.le)]
              exact pow_le_pow_left₀ (covering_empMatNorm_nonneg H) hHNorm 2
            have hMul := (div_le_iff₀ hmPos).mp hNormSq
            calc ∑ c : Fin d_in, (H i c) ^ 2
                = eucSqNorm (H i) := by unfold eucSqNorm eucDot; refine Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ B_H ^ 2 * (m : ℝ) := hSingle.trans hMul
              _ = (m : ℝ) * B_H ^ 2 := by ring
          rcases mul_eq_zero.mp hProd0 with rfl | rfl
          · have hHi0 : eucNorm (H i) = 0 := by
              have h0 : eucSqNorm (H i) = 0 := le_antisymm (by
                unfold eucSqNorm eucDot
                simpa [sq] using hSumSq) (eucSqNorm_nonneg _)
              unfold eucNorm; rw [h0, Real.sqrt_zero]
            have hCS := abs_eucDot_le_mul_eucNorm (A r) (H i)
            rw [hHi0, mul_zero] at hCS
            exact abs_nonpos_iff.mp hCS
          · have hAr0 : eucNorm (A r) = 0 := by
              have hL21 : covering_matL21Norm A = 0 :=
                le_antisymm hA (Finset.sum_nonneg fun r' _ => eucNorm_nonneg _)
              have hSingle : eucNorm (A r) ≤ covering_matL21Norm A :=
                Finset.single_le_sum (fun r' _ => eucNorm_nonneg _) (Finset.mem_univ r)
              linarith [eucNorm_nonneg (A r)]
            have hCS := abs_eucDot_le_mul_eucNorm (A r) (H i)
            rw [hAr0, zero_mul] at hCS
            exact abs_nonpos_iff.mp hCS
        have hDist0 : covering_empMatDist (fun i => rademacher_rectMatVec A (H i)) 0 = 0 := by
          unfold covering_empMatDist covering_empMatNorm eucSqNorm eucDot
          simp [hMat0]
        rw [hDist0]
        exact hε.le
  · push Not at hDeg
    rcases hDeg with ⟨hdOutPos, hdInPos, hProdNe⟩
    have hdOutNat : 0 < d_out := Nat.pos_of_ne_zero hdOutPos
    have hdInNat : 0 < d_in := Nat.pos_of_ne_zero hdInPos
    have hProdPos : 0 < B_H * b := lt_of_le_of_ne (mul_nonneg hBH hb) (Ne.symm hProdNe)
    let ι := Fin d_out × Fin d_in × Bool
    haveI : Nonempty ι := ⟨(⟨0, hdOutNat⟩, ⟨0, hdInNat⟩, true)⟩
    let colNorm : Fin d_in → ℝ := fun c => Real.sqrt ((∑ i : Fin m, (H i c) ^ 2) / m)
    have hColSqSum : ∑ c : Fin d_in, (colNorm c) ^ 2 ≤ B_H ^ 2 := by
      have hSq : ∀ c : Fin d_in, (colNorm c) ^ 2 = (∑ i : Fin m, (H i c) ^ 2) / m := fun c =>
        Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hmPos.le)
      rw [Finset.sum_congr rfl fun c _ => hSq c, ← Finset.sum_div, Finset.sum_comm]
      have hEqH : (∑ i : Fin m, ∑ c : Fin d_in, (H i c) ^ 2) / m = (covering_empMatNorm H) ^ 2 := by
        unfold covering_empMatNorm eucSqNorm eucDot
        rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_self_nonneg _) hmPos.le)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
      rw [hEqH]
      exact pow_le_pow_left₀ (covering_empMatNorm_nonneg H) hHNorm 2
    let V : ι → Fin (m * d_out) → ℝ := fun j idx =>
      let p := finProdFinEquiv.symm idx
      if p.2 = j.1 then
        if colNorm j.2.1 = 0 then 0 else rademacherSign j.2.2 * (H p.1 j.2.1 / colNorm j.2.1)
      else 0
    have hVNorm : ∀ j : ι, eucSqNorm (V j) ≤ (m : ℝ) := by
      intro j
      unfold eucSqNorm eucDot
      have hSum :
          ∑ idx : Fin (m * d_out), V j idx * V j idx =
            ∑ p : Fin m × Fin d_out, V j (finProdFinEquiv p) * V j (finProdFinEquiv p) :=
        (Fintype.sum_equiv finProdFinEquiv
          (fun p => V j (finProdFinEquiv p) * V j (finProdFinEquiv p))
          (fun idx => V j idx * V j idx) fun _ => rfl).symm
      rw [hSum, Fintype.sum_prod_type]
      have hEachI : ∀ i : Fin m,
          ∑ r : Fin d_out, V j (finProdFinEquiv (i, r)) * V j (finProdFinEquiv (i, r)) =
            if colNorm j.2.1 = 0 then 0 else (H i j.2.1 / colNorm j.2.1) ^ 2 := by
        intro i
        rw [Finset.sum_eq_single j.1]
        · dsimp only [V]
          simp only [Equiv.symm_apply_apply, ↓reduceIte]
          split_ifs with hc0
          · simp
          · have hSign2 : rademacherSign j.2.2 * rademacherSign j.2.2 = 1 := by
              cases j.2.2 <;> norm_num [rademacherSign]
            calc (rademacherSign j.2.2 * (H i j.2.1 / colNorm j.2.1)) *
                    (rademacherSign j.2.2 * (H i j.2.1 / colNorm j.2.1))
                = (rademacherSign j.2.2 * rademacherSign j.2.2) * (H i j.2.1 / colNorm j.2.1) ^ 2 := by ring
              _ = (H i j.2.1 / colNorm j.2.1) ^ 2 := by rw [hSign2, one_mul]
        · intro r _ hr
          dsimp only [V]
          simp [Equiv.symm_apply_apply, hr]
        · intro hj
          exact absurd (Finset.mem_univ j.1) hj
      rw [Finset.sum_congr rfl fun i _ => hEachI i]
      by_cases hc0 : colNorm j.2.1 = 0
      · simp [hc0, hmPos.le]
      · simp only [hc0, ↓reduceIte]
        have hSqSum : ∑ i : Fin m, (H i j.2.1 / colNorm j.2.1) ^ 2 = (m : ℝ) := by
          have hDiv : ∀ i : Fin m, (H i j.2.1 / colNorm j.2.1) ^ 2 = (H i j.2.1) ^ 2 / (colNorm j.2.1) ^ 2 :=
            fun i => div_pow _ _ 2
          rw [Finset.sum_congr rfl fun i _ => hDiv i, ← Finset.sum_div]
          have hColSq : (colNorm j.2.1) ^ 2 = (∑ i : Fin m, (H i j.2.1) ^ 2) / m :=
            Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hmPos.le)
          rw [hColSq]
          have hColSqNe : (colNorm j.2.1) ^ 2 ≠ 0 := pow_ne_zero 2 hc0
          rw [hColSq] at hColSqNe
          have hSumNe : ∑ i : Fin m, H i j.2.1 ^ 2 ≠ 0 := by
            intro hz
            rw [hz, zero_div] at hColSqNe
            exact hColSqNe rfl
          field_simp [hmPos.ne', hSumNe]
        rw [hSqSum]
    let toMat : (Fin (m * d_out) → ℝ) → (Fin m → Fin d_out → ℝ) := fun v i r =>
      (B_H * b) * v (finProdFinEquiv (i, r))
    let C_mat : Finset (Fin m → Fin d_out → ℝ) :=
      Finset.univ.image fun f : Fin k → ι =>
        toMat (fun idx => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx)
    refine ⟨C_mat, Finset.Nonempty.image Finset.univ_nonempty _, ?_, ?_⟩
    · refine Finset.card_image_le.trans (le_of_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
        Fintype.card_bool, ι]
      have hMaxEq : max 1 (2 * d_out * d_in) = d_out * (d_in * 2) := by
        have hGe : 1 ≤ 2 * d_out * d_in := by nlinarith
        rw [max_eq_right hGe]
        ring
      rw [hMaxEq]
    · intro A hA
      let r0 : Fin d_out := ⟨0, hdOutNat⟩
      let c0 : Fin d_in := ⟨0, hdInNat⟩
      let q : ι → ℝ := fun j =>
        if j.2.2 = decide (0 ≤ A j.1 j.2.1) then
          colNorm j.2.1 * |A j.1 j.2.1| / (B_H * b)
        else 0
      have hq0 : ∀ j : ι, 0 ≤ q j := fun j => by
        dsimp only [q]
        split_ifs
        · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hProdPos.le
        · exact le_rfl
      have hqSum : ∑ j : ι, q j ≤ 1 := by
        have hEqSum : ∑ j : ι, q j =
            (∑ r : Fin d_out, ∑ c : Fin d_in, colNorm c * |A r c|) / (B_H * b) := by
          dsimp only [ι]
          simp_rw [Fintype.sum_prod_type]
          have hInner : ∀ r c, (∑ x : Bool, q (r, c, x)) = colNorm c * |A r c| / (B_H * b) := by
            intro r c
            rw [Fintype.sum_bool]
            dsimp only [q]
            by_cases hNonneg : 0 ≤ A r c <;> simp [hNonneg]
          simp_rw [hInner, ← Finset.sum_div]
        rw [hEqSum, div_le_one hProdPos]
        have hRowCS : ∀ r : Fin d_out, ∑ c : Fin d_in, colNorm c * |A r c| ≤ B_H * eucNorm (A r) := by
          intro r
          have h1 : ∑ c : Fin d_in, colNorm c * |A r c| =
              eucDot colNorm (fun c => |A r c|) := rfl
          rw [h1]
          have hCS := eucDot_le_mul_eucNorm colNorm (fun c => |A r c|)
          have hColB : eucNorm colNorm ≤ B_H := by
            unfold eucNorm eucSqNorm eucDot
            rw [← Real.sqrt_sq hBH]
            refine Real.sqrt_le_sqrt ?_
            calc ∑ c : Fin d_in, colNorm c * colNorm c
                = ∑ c : Fin d_in, (colNorm c) ^ 2 := Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ B_H ^ 2 := hColSqSum
          have hAbsAr : eucNorm (fun c => |A r c|) = eucNorm (A r) := by
            unfold eucNorm eucSqNorm eucDot
            congr 1
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← sq, ← sq, sq_abs]
          rw [hAbsAr] at hCS
          exact hCS.trans (mul_le_mul_of_nonneg_right hColB (eucNorm_nonneg _))
        calc ∑ r : Fin d_out, ∑ c : Fin d_in, colNorm c * |A r c|
            ≤ ∑ r : Fin d_out, B_H * eucNorm (A r) := Finset.sum_le_sum fun r _ => hRowCS r
          _ = B_H * covering_matL21Norm A := (Finset.mul_sum _ _ _).symm
          _ ≤ B_H * b := mul_le_mul_of_nonneg_left hA hBH
      let slack : ℝ := (1 - ∑ j : ι, q j) / 2
      have hSlack0 : 0 ≤ slack := div_nonneg (sub_nonneg.mpr hqSum) (by norm_num)
      let p : ι → ℝ := fun j =>
        q j + (if j = (r0, c0, true) then slack else 0) + (if j = (r0, c0, false) then slack else 0)
      have hp0 : ∀ j : ι, 0 ≤ p j := fun j => by
        dsimp only [p]
        have h1 : 0 ≤ (if j = (r0, c0, true) then slack else 0) := by split_ifs <;> linarith
        have h2 : 0 ≤ (if j = (r0, c0, false) then slack else 0) := by split_ifs <;> linarith
        linarith [hq0 j]
      have hp1 : ∑ j : ι, p j = 1 := by
        dsimp only [p]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        dsimp only [slack]
        ring
      let y : Fin (m * d_out) → ℝ := fun idx => ∑ j : ι, p j * V j idx
      have hyEq : toMat y = fun i => rademacher_rectMatVec A (H i) := by
        funext i r
        dsimp only [toMat, y]
        have hSlackCancel :
            slack * V (r0, c0, true) (finProdFinEquiv (i, r)) +
              slack * V (r0, c0, false) (finProdFinEquiv (i, r)) = 0 := by
          dsimp only [V]
          simp only [Equiv.symm_apply_apply]
          split_ifs with hr hc0
          · ring
          · simp [rademacherSign]; try ring
          · ring
        have hSumSplit :
            (B_H * b) * ∑ j : ι, p j * V j (finProdFinEquiv (i, r)) =
              (B_H * b) * ∑ j : ι, q j * V j (finProdFinEquiv (i, r)) := by
          congr 1
          have hEach : ∀ j : ι, p j * V j (finProdFinEquiv (i, r)) =
              q j * V j (finProdFinEquiv (i, r)) +
                (if j = (r0, c0, true) then slack * V j (finProdFinEquiv (i, r)) else 0) +
                (if j = (r0, c0, false) then slack * V j (finProdFinEquiv (i, r)) else 0) := by
            intro j
            dsimp only [p]
            split_ifs <;> ring
          rw [Finset.sum_congr rfl fun j _ => hEach j, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          linarith
        rw [hSumSplit]
        dsimp only [ι]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · rw [Finset.mul_sum]
          unfold rademacher_rectMatVec eucDot
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Fintype.sum_bool]
          dsimp only [q, V]
          simp only [Equiv.symm_apply_apply, ↓reduceIte]
          by_cases hc0 : colNorm c = 0
          · have hColSq0 : (∑ i' : Fin m, (H i' c) ^ 2) / m = 0 := by
              have hcSq : colNorm c ^ 2 = 0 := by rw [hc0]; norm_num
              dsimp only [colNorm] at hcSq
              rwa [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hmPos.le)] at hcSq
            have hSum0 : ∑ i' : Fin m, (H i' c) ^ 2 = 0 := by
              rcases div_eq_zero_iff.mp hColSq0 with h | h
              · exact h
              · exact absurd h hmPos.ne'
            have hHic0 : (H i c) ^ 2 = 0 := le_antisymm (by
              have := Finset.single_le_sum (fun i' _ => sq_nonneg (H i' c)) (Finset.mem_univ i)
              linarith) (sq_nonneg _)
            have hHic : H i c = 0 := sq_eq_zero_iff.mp hHic0
            simp [hc0, hHic]
          · simp only [hc0, ↓reduceIte]
            have ⟨hBNe, hbNe⟩ := mul_ne_zero_iff.mp hProdPos.ne'
            by_cases hArc : 0 ≤ A r c
            · simp only [hArc, decide_true, Bool.false_eq_true, ↓reduceIte,
                zero_mul, add_zero, rademacherSign, one_mul]
              rw [abs_of_nonneg hArc]
              field_simp [hBNe, hbNe, hc0]
              try ring
            · simp only [hArc, decide_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
                zero_mul, zero_add, rademacherSign]
              have hArcLt : A r c < 0 := lt_of_not_ge hArc
              rw [abs_of_neg hArcLt]
              field_simp [hBNe, hbNe, hc0]
              try ring
        · intro r' _ hr'
          rw [Finset.sum_eq_zero]
          intro c _
          rw [Fintype.sum_bool]
          dsimp only [V]
          simp [Equiv.symm_apply_apply, hr'.symm]
        · intro hr
          exact absurd (Finset.mem_univ r) hr
      obtain ⟨f, hf⟩ := covering_maurey_simplex_approx hk1 V hVNorm p hp0 hp1
      refine ⟨toMat (fun idx => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx),
        Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩, ?_⟩
      rw [← hyEq]
      have hDistEq : covering_empMatDist (toMat y)
          (toMat (fun idx => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx)) =
          (B_H * b) * Real.sqrt (eucSqNorm (y - fun idx => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx) / m) := by
        unfold covering_empMatDist covering_empMatNorm toMat
        have hSum :
            ∑ i : Fin m, eucSqNorm (fun r => (B_H * b) * y (finProdFinEquiv (i, r)) -
              (B_H * b) * ((1 / (k : ℝ)) * ∑ t : Fin k, V (f t) (finProdFinEquiv (i, r)))) =
            (B_H * b) ^ 2 * eucSqNorm (y - fun idx => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx) := by
          unfold eucSqNorm eucDot
          have hFlat :
              ∑ idx : Fin (m * d_out),
                (y - fun idx' => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx') idx *
                (y - fun idx' => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx') idx =
              ∑ p : Fin m × Fin d_out,
                (y - fun idx' => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx') (finProdFinEquiv p) *
                (y - fun idx' => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx') (finProdFinEquiv p) :=
            (Fintype.sum_equiv finProdFinEquiv
              (fun p => (y - fun idx' => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx') (finProdFinEquiv p) *
                (y - fun idx' => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx') (finProdFinEquiv p))
              (fun idx => (y - fun idx' => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx') idx *
                (y - fun idx' => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx') idx)
              fun _ => rfl).symm
          rw [hFlat, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Pi.sub_apply]
          ring
        rw [hSum, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hProdPos.le]
      rw [hDistEq]
      have hSqLe : eucSqNorm (y - fun idx => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx) / m ≤ 1 / (k : ℝ) := by
        rw [div_le_iff₀ hmPos]
        exact hf.trans_eq (by ring)
      have hBound : (B_H * b) * Real.sqrt
          (eucSqNorm (y - fun idx => (1 / (k : ℝ)) * ∑ t : Fin k, V (f t) idx) / m) ≤
          (B_H * b) * Real.sqrt (1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSqLe) hProdPos.le
      refine hBound.trans ?_
      have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hkGe : (B_H * b / ε) ^ 2 ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 (Nat.ceil ((B_H * b / ε) ^ 2))))
      have hSqrt : B_H * b / ε ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_sq (div_nonneg hProdPos.le hε.le)]
        exact Real.sqrt_le_sqrt hkGe
      have hDiv : B_H * b / Real.sqrt (k : ℝ) ≤ ε := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hkPos)]
        have hMul := mul_le_mul_of_nonneg_right hSqrt hε.le
        rw [div_mul_cancel₀ _ hε.ne'] at hMul
        exact hMul.trans_eq (mul_comm _ _)
      refine le_trans (le_of_eq ?_) hDiv
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      ring

theorem covering_prod_Ico_succ_top (f : ℕ → ℝ) {a k : ℕ} (hak : a ≤ k) :
    ∏ t ∈ Finset.Ico a (k + 1), f t = (∏ t ∈ Finset.Ico a k, f t) * f k := by
  have hEq : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hEq, Finset.prod_insert (by simp [Finset.mem_Ico]), mul_comm]

theorem covering_prod_Ico_consecutive (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∏ t ∈ Finset.Ico a b, f t) * (∏ t ∈ Finset.Ico b c, f t) = ∏ t ∈ Finset.Ico a c, f t := by
  induction c with
  | zero =>
      have h0 : b = 0 := Nat.eq_zero_of_le_zero hbc
      subst h0
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0
      simp
  | succ c ih =>
      rcases eq_or_lt_of_le hbc with rfl | hlt
      · simp
      · have hbc' : b ≤ c := Nat.lt_succ_iff.mp hlt
        have hac' : a ≤ c := hab.trans hbc'
        rw [covering_prod_Ico_succ_top f hbc', covering_prod_Ico_succ_top f hac', ← mul_assoc, ih hbc']

theorem covering_prod_univ_eq_prod_range (f : ℕ → ℝ) (n : ℕ) :
    (∏ i : Fin n, f i.1) = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.prod_univ_castSucc, Finset.prod_range_succ]
      simp only [Fin.val_castSucc, Fin.val_last, ih]

/-- Bartlett–Foster–Telgarsky (2017) spectral complexity
`(∏ l, s l) * (∑ l, (b l / s l)^(2/3))^(3/2)`. -/
noncomputable def covering_bftComplexity (L : ℕ) (s b : Fin L → ℝ) : ℝ :=
  (∏ l : Fin L, s l) * (∑ l : Fin L, (b l / s l) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)

theorem covering_bftComplexity_nonneg {L : ℕ} (s b : Fin L → ℝ)
    (hs : ∀ l : Fin L, 0 < s l) (hb : ∀ l : Fin L, 0 ≤ b l) :
    0 ≤ covering_bftComplexity L s b := by
  unfold covering_bftComplexity
  refine mul_nonneg (Finset.prod_nonneg fun l _ => (hs l).le) ?_
  exact Real.rpow_nonneg (Finset.sum_nonneg fun l _ =>
    Real.rpow_nonneg (div_nonneg (hb l) (hs l).le) _) _

theorem covering_nnFeature_empMatNorm_le {m : ℕ} (dims : ℕ → ℕ)
    {σ : ℝ → ℝ} (hLip : rademacher_IsOneLip σ) (hZero : σ 0 = 0)
    (x : Fin m → Fin (dims 0) → ℝ) {B_X : ℝ} (hx : covering_empMatNorm x ≤ B_X)
    (s : ℕ → ℝ) (hs : ∀ l, 0 ≤ s l)
    (W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ) :
    ∀ k : ℕ, (∀ l < k, covering_HasSpecNormAtMost (W l) (s l)) →
      covering_empMatNorm (fun i => rademacher_nnFeature dims σ W k (x i)) ≤
        B_X * ∏ l ∈ Finset.range k, s l := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa [rademacher_nnFeature_zero] using hx
  | succ k ih =>
      intro hW
      have hPrev := ih (fun l hl => hW l (Nat.lt_succ_of_lt hl))
      have hStep := covering_empMatNorm_actLayer_le hLip hZero (W k) (hW k (Nat.lt_succ_self k))
        (fun i => rademacher_nnFeature dims σ W k (x i))
      rw [abs_of_nonneg (hs k)] at hStep
      have hMul := hStep.trans (mul_le_mul_of_nonneg_left hPrev (hs k))
      refine hMul.trans_eq ?_
      rw [Finset.prod_range_succ]
      ring

/-- Inductive layer-by-layer Maurey covering construction for hidden layers `0..k-1`. -/
theorem covering_bft_layerwise_net {m : ℕ} (hm : 1 ≤ m) (dims : ℕ → ℕ)
    {σ : ℝ → ℝ} (hLip : rademacher_IsOneLip σ) (hZero : σ 0 = 0)
    (x : Fin m → Fin (dims 0) → ℝ) {B_X : ℝ} (hBX : 0 ≤ B_X) (hx : covering_empMatNorm x ≤ B_X)
    (s b : ℕ → ℝ) (hs : ∀ l, 0 ≤ s l) (hb : ∀ l, 0 ≤ b l) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) :
    ∀ k : ℕ,
      let R_k : ℕ → ℝ := fun j => B_X * ∏ l ∈ Finset.range j, s l
      let D_max : ℕ := max 1 (2 * ((Finset.range (k + 1)).sup dims) ^ 2)
      let stepsSum : ℕ := ∑ l ∈ Finset.range k,
        max 1 (Nat.ceil ((R_k l * b l / ε l) ^ 2))
      ∃ C_k : Finset (Fin m → Fin (dims k) → ℝ),
        C_k.Nonempty ∧
        C_k.card ≤ D_max ^ stepsSum ∧
        (∀ H ∈ C_k, covering_empMatNorm H ≤ R_k k) ∧
        (∀ W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ,
          (∀ l < k, covering_HasSpecNormAtMost (W l) (s l) ∧ covering_matL21Norm (W l) ≤ b l) →
          ∃ H_cov ∈ C_k,
            covering_empMatDist (fun i => rademacher_nnFeature dims σ W k (x i)) H_cov ≤
              ∑ l ∈ Finset.range k, ε l * ∏ j ∈ Finset.Ico (l + 1) k, s j) := by
  intro k
  induction k with
  | zero =>
      refine ⟨{covering_clipMat B_X x}, Finset.singleton_nonempty _, ?_, ?_, ?_⟩
      · simp
      · intro H hH
        rw [Finset.mem_singleton] at hH
        rw [hH]
        simpa using covering_clipMat_norm_le hBX x
      · intro W _
        refine ⟨covering_clipMat B_X x, Finset.mem_singleton_self _, ?_⟩
        have hEq : covering_clipMat B_X x = x := by
          unfold covering_clipMat
          rw [if_pos hx]
        rw [hEq]
        have hDist0 : covering_empMatDist (fun i => rademacher_nnFeature dims σ W 0 (x i)) x = 0 := by
          unfold covering_empMatDist covering_empMatNorm eucSqNorm eucDot
          simp [rademacher_nnFeature_zero]
        rw [hDist0]
        simp
  | succ k ih =>
      rcases ih with ⟨C_prev, hCprevNE, hCprevCard, hCprevNorm, hCprevCov⟩
      let R_k : ℕ → ℝ := fun j => B_X * ∏ l ∈ Finset.range j, s l
      have hRkNN : ∀ j, 0 ≤ R_k j := fun j =>
        mul_nonneg hBX (Finset.prod_nonneg fun l _ => hs l)
      let step_k : ℕ := max 1 (Nat.ceil ((R_k k * b k / ε k) ^ 2))
      let nextNet : {H // H ∈ C_prev} → Finset (Fin m → Fin (dims (k + 1)) → ℝ) := fun H =>
        let spec := covering_maurey_matrix_l21_bound (d_in := dims k) (d_out := dims (k + 1)) hm
          H.1 (hRkNN k) (hb k) (hε k) (hCprevNorm H.1 H.2)
        (Classical.choose spec).image fun Y =>
          covering_clipMat (R_k (k + 1)) (fun i r => σ (Y i r))
      let C_next : Finset (Fin m → Fin (dims (k + 1)) → ℝ) := C_prev.attach.biUnion nextNet
      have hNextSpec : ∀ H : {H // H ∈ C_prev},
          (nextNet H).Nonempty ∧
          (nextNet H).card ≤ (max 1 (2 * dims (k + 1) * dims k)) ^ step_k ∧
          (∀ Y ∈ nextNet H, covering_empMatNorm Y ≤ R_k (k + 1)) := by
        intro H
        let spec := covering_maurey_matrix_l21_bound (d_in := dims k) (d_out := dims (k + 1)) hm
          H.1 (hRkNN k) (hb k) (hε k) (hCprevNorm H.1 H.2)
        obtain ⟨hRawNE, hRawCard, _⟩ := Classical.choose_spec spec
        refine ⟨hRawNE.image _, Finset.card_image_le.trans hRawCard, ?_⟩
        intro Y hY
        rcases Finset.mem_image.mp hY with ⟨Y₀, _, rfl⟩
        exact covering_clipMat_norm_le (hRkNN (k + 1)) _
      let D_prev : ℕ := max 1 (2 * ((Finset.range (k + 1)).sup dims) ^ 2)
      let D_next : ℕ := max 1 (2 * ((Finset.range (k + 2)).sup dims) ^ 2)
      refine ⟨C_next, ?_, ?_, ?_, ?_⟩
      · obtain ⟨H₀, hH₀⟩ := hCprevNE
        obtain ⟨Y₀, hY₀⟩ := (hNextSpec ⟨H₀, hH₀⟩).1
        exact ⟨Y₀, Finset.mem_biUnion.mpr ⟨⟨H₀, hH₀⟩, Finset.mem_attach _ _, hY₀⟩⟩
      · have hDLe : D_prev ≤ D_next := by
          dsimp only [D_prev, D_next]
          refine max_le_max le_rfl (Nat.mul_le_mul_left 2 ?_)
          exact Nat.pow_le_pow_left
            (Finset.sup_mono (Finset.range_mono (Nat.le_succ (k + 1)))) 2
        have hLayerD : max 1 (2 * dims (k + 1) * dims k) ≤ D_next := by
          dsimp only [D_next]
          refine max_le_max le_rfl ?_
          have h1 : dims (k + 1) ≤ (Finset.range (k + 2)).sup dims :=
            Finset.le_sup (f := dims) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))
          have h2 : dims k ≤ (Finset.range (k + 2)).sup dims :=
            Finset.le_sup (f := dims) (Finset.mem_range.mpr (by omega))
          calc 2 * dims (k + 1) * dims k
              = 2 * (dims (k + 1) * dims k) := by ring
            _ ≤ 2 * (((Finset.range (k + 2)).sup dims) ^ 2) := by
                rw [sq]
                exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
        calc C_next.card
            ≤ ∑ H ∈ C_prev.attach, (nextNet H).card := Finset.card_biUnion_le
          _ ≤ ∑ _H ∈ C_prev.attach, D_next ^ step_k := by
              refine Finset.sum_le_sum fun H _ => ?_
              exact (hNextSpec H).2.1.trans (Nat.pow_le_pow_left hLayerD _)
          _ = C_prev.card * D_next ^ step_k := by
              simp [Finset.card_attach]
          _ ≤ (D_prev ^ (∑ l ∈ Finset.range k, max 1 (Nat.ceil ((R_k l * b l / ε l) ^ 2)))) *
                D_next ^ step_k := by
              dsimp only at hCprevCard ⊢
              exact Nat.mul_le_mul_right _ hCprevCard
          _ ≤ (D_next ^ (∑ l ∈ Finset.range k, max 1 (Nat.ceil ((R_k l * b l / ε l) ^ 2)))) *
                D_next ^ step_k :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hDLe _)
          _ = D_next ^ (∑ l ∈ Finset.range (k + 1), max 1 (Nat.ceil ((R_k l * b l / ε l) ^ 2))) := by
              dsimp only [step_k, R_k]
              rw [← pow_add, Finset.sum_range_succ]
      · intro Y hY
        rcases Finset.mem_biUnion.mp hY with ⟨H, _, hYH⟩
        exact (hNextSpec H).2.2 Y hYH
      · intro W hW
        obtain ⟨H_cov, hHcovMem, hHcovDist⟩ :=
          hCprevCov W (fun l hl => hW l (Nat.lt_succ_of_lt hl))
        let spec := covering_maurey_matrix_l21_bound (d_in := dims k) (d_out := dims (k + 1)) hm
          H_cov (hRkNN k) (hb k) (hε k) (hCprevNorm H_cov hHcovMem)
        obtain ⟨_, _, hRawCov⟩ := Classical.choose_spec spec
        obtain ⟨Y₀, hY₀Mem, hY₀Dist⟩ := hRawCov (W k) (hW k (Nat.lt_succ_self k)).2
        let Y_clip : Fin m → Fin (dims (k + 1)) → ℝ :=
          covering_clipMat (R_k (k + 1)) (fun i r => σ (Y₀ i r))
        have hYclipMem : Y_clip ∈ C_next :=
          Finset.mem_biUnion.mpr ⟨⟨H_cov, hHcovMem⟩, Finset.mem_attach _ _,
            Finset.mem_image.mpr ⟨Y₀, hY₀Mem, rfl⟩⟩
        refine ⟨Y_clip, hYclipMem, ?_⟩
        let H_true : Fin m → Fin (dims (k + 1)) → ℝ :=
          fun i => rademacher_nnFeature dims σ W (k + 1) (x i)
        have hTrueNorm : covering_empMatNorm H_true ≤ R_k (k + 1) :=
          covering_nnFeature_empMatNorm_le dims hLip hZero x hx s hs W (k + 1)
            (fun l hl => (hW l hl).1)
        have hClipDist : covering_empMatDist H_true Y_clip ≤
            covering_empMatDist H_true (fun i r => σ (Y₀ i r)) := by
          rw [covering_empMatDist_symm H_true Y_clip,
            covering_empMatDist_symm H_true (fun i r => σ (Y₀ i r))]
          exact covering_clipMat_dist_le hm (hRkNN (k + 1)) (fun i r => σ (Y₀ i r)) H_true hTrueNorm
        have hTri := covering_empMatDist_triangle H_true
          (fun i => rademacher_actLayer σ (W k) (H_cov i)) (fun i r => σ (Y₀ i r))
        have hTerm1 : covering_empMatDist H_true (fun i => rademacher_actLayer σ (W k) (H_cov i)) ≤
            s k * covering_empMatDist (fun i => rademacher_nnFeature dims σ W k (x i)) H_cov := by
          have hDiffLip : covering_empMatDist H_true (fun i => rademacher_actLayer σ (W k) (H_cov i)) ≤
              covering_empMatNorm (fun i => rademacher_rectMatVec (W k)
                (fun r => rademacher_nnFeature dims σ W k (x i) r - H_cov i r)) := by
            unfold covering_empMatDist covering_empMatNorm
            refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_)
              (Nat.cast_nonneg m))
            unfold eucSqNorm eucDot rademacher_actLayer rademacher_rectMatVec H_true
            refine Finset.sum_le_sum fun r _ => ?_
            dsimp only
            rw [rademacher_nnFeature_succ]
            unfold rademacher_actLayer
            have hSubDot : eucDot (W k r) (rademacher_nnFeature dims σ W k (x i)) -
                eucDot (W k r) (H_cov i) =
                eucDot (W k r) (fun c => rademacher_nnFeature dims σ W k (x i) c - H_cov i c) :=
              (eucDot_sub_right (W k r) (rademacher_nnFeature dims σ W k (x i)) (H_cov i)).symm
            have h1 := hLip (eucDot (W k r) (rademacher_nnFeature dims σ W k (x i)))
              (eucDot (W k r) (H_cov i))
            rw [hSubDot] at h1
            rw [← sq, ← sq]
            exact sq_le_sq.mpr h1
          have hSpec := covering_empMatNorm_apply_matVec_le (W k) (hW k (Nat.lt_succ_self k)).1
            (fun i r => rademacher_nnFeature dims σ W k (x i) r - H_cov i r)
          rw [abs_of_nonneg (hs k)] at hSpec
          exact hDiffLip.trans hSpec
        have hTerm2 : covering_empMatDist (fun i => rademacher_actLayer σ (W k) (H_cov i))
            (fun i r => σ (Y₀ i r)) ≤ ε k := by
          refine le_trans ?_ hY₀Dist
          unfold covering_empMatDist covering_empMatNorm
          refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_)
            (Nat.cast_nonneg m))
          unfold eucSqNorm eucDot rademacher_actLayer rademacher_rectMatVec
          refine Finset.sum_le_sum fun r _ => ?_
          have h1 := hLip (eucDot (W k r) (H_cov i)) (Y₀ i r)
          rw [← sq, ← sq]
          exact sq_le_sq.mpr h1
        have hSumBound :
            s k * (∑ l ∈ Finset.range k, ε l * ∏ j ∈ Finset.Ico (l + 1) k, s j) + ε k =
            ∑ l ∈ Finset.range (k + 1), ε l * ∏ j ∈ Finset.Ico (l + 1) (k + 1), s j := by
          rw [Finset.sum_range_succ, Finset.mul_sum]
          have hEmpty : ∏ j ∈ Finset.Ico (k + 1) (k + 1), s j = 1 := by simp
          rw [hEmpty, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlLt : l + 1 ≤ k := Finset.mem_range.mp hl
          rw [covering_prod_Ico_succ_top s hlLt]
          ring
        calc covering_empMatDist H_true Y_clip
            ≤ covering_empMatDist H_true (fun i r => σ (Y₀ i r)) := hClipDist
          _ ≤ covering_empMatDist H_true (fun i => rademacher_actLayer σ (W k) (H_cov i)) +
                covering_empMatDist (fun i => rademacher_actLayer σ (W k) (H_cov i))
                  (fun i r => σ (Y₀ i r)) := hTri
          _ ≤ s k * covering_empMatDist (fun i => rademacher_nnFeature dims σ W k (x i)) H_cov +
                ε k := add_le_add hTerm1 hTerm2
          _ ≤ s k * (∑ l ∈ Finset.range k, ε l * ∏ j ∈ Finset.Ico (l + 1) k, s j) + ε k :=
              add_le_add (mul_le_mul_of_nonneg_left hHcovDist (hs k)) le_rfl
          _ = ∑ l ∈ Finset.range (k + 1), ε l * ∏ j ∈ Finset.Ico (l + 1) (k + 1), s j := hSumBound

/-- Full depth-`(L + 1)` spectrally-normalized empirical `ε`-covering net for scalar outputs. -/
theorem covering_bft_net_of_eps {m L : ℕ} (hm : 1 ≤ m) (dims : ℕ → ℕ)
    {σ : ℝ → ℝ} (hLip : rademacher_IsOneLip σ) (hZero : σ 0 = 0)
    (x : Fin m → Fin (dims 0) → ℝ) {B_X : ℝ} (hBX : 0 ≤ B_X)
    (hx : covering_empMatNorm x ≤ B_X)
    (s b : Fin (L + 1) → ℝ) (hs : ∀ l, 0 < s l) (hb : ∀ l, 0 ≤ b l)
    {ε : ℝ} (hε : 0 < ε) :
    let W_max : ℕ := max 1 ((Finset.range (L + 1)).sup dims)
    let D_max : ℕ := max 1 (2 * W_max ^ 2)
    let R_BFT : ℝ := covering_bftComplexity (L + 1) s b
    let k_tot : ℕ := Nat.ceil ((2 * B_X * R_BFT / ε) ^ 2) + 2 * (L + 1)
    ∃ C_out : Finset (Fin m → ℝ),
      C_out.Nonempty ∧
      C_out.card ≤ D_max ^ k_tot ∧
      (∀ (W : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ) (v : Fin (dims L) → ℝ),
        (∀ l : Fin L, covering_HasSpecNormAtMost (W l.1) (s l.castSucc) ∧
          covering_matL21Norm (W l.1) ≤ b l.castSucc) →
        eucNorm v ≤ s (Fin.last L) → eucNorm v ≤ b (Fin.last L) →
        ∃ c ∈ C_out,
          covering_empL2Dist m (fun i => rademacher_nnEval dims σ W L v (x i)) c ≤ ε) := by
  intro W_max D_max R_BFT k_tot
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hDMax1 : 1 ≤ D_max := le_max_left 1 _
  let sNat : ℕ → ℝ := fun l => if h : l < L + 1 then s ⟨l, h⟩ else 1
  let bNat : ℕ → ℝ := fun l => if h : l < L + 1 then b ⟨l, h⟩ else 0
  have hsNat : ∀ l, 0 < sNat l := fun l => by
    dsimp only [sNat]; split_ifs with h; exact hs ⟨l, h⟩; exact zero_lt_one
  have hbNat : ∀ l, 0 ≤ bNat l := fun l => by
    dsimp only [bNat]; split_ifs with h; exact hb ⟨l, h⟩; exact le_rfl
  let w : Fin (L + 1) → ℝ := fun l => (b l / s l) ^ (2 / 3 : ℝ)
  have hwNN : ∀ l, 0 ≤ w l := fun l => Real.rpow_nonneg (div_nonneg (hb l) (hs l).le) _
  let W_sum : ℝ := ∑ l : Fin (L + 1), w l
  have hWsumNN : 0 ≤ W_sum := Finset.sum_nonneg fun l _ => hwNN l
  rcases eq_or_lt_of_le (mul_nonneg hBX hWsumNN) with hZeroCase | hPosCase
  · refine ⟨{0}, Finset.singleton_nonempty 0, ?_, fun W v hW _ hvb =>
        ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
    · simp only [Finset.card_singleton]
      exact Nat.one_le_pow _ _ hDMax1
    · have hEval0 : ∀ i : Fin m, rademacher_nnEval dims σ W L v (x i) = 0 := by
        rcases mul_eq_zero.mp hZeroCase.symm with hBX0 | hW0
        · rw [hBX0] at hx
          have hFeatNorm : covering_empMatNorm (fun i => rademacher_nnFeature dims σ W L (x i)) ≤ 0 := by
            have h1 := covering_nnFeature_empMatNorm_le dims hLip hZero x hx sNat
              (fun l => (hsNat l).le) W L (fun l hl => by
                dsimp only [sNat]
                rw [dif_pos (Nat.lt_succ_of_lt hl)]
                exact (hW ⟨l, hl⟩).1)
            simpa using h1
          have hNorm0 : covering_empMatNorm (fun i => rademacher_nnFeature dims σ W L (x i)) = 0 :=
            le_antisymm hFeatNorm (covering_empMatNorm_nonneg _)
          have hZeroSq : (∑ i : Fin m, eucSqNorm (rademacher_nnFeature dims σ W L (x i))) / m = 0 := by
            have hSq0 := congrArg (· ^ 2) hNorm0
            unfold covering_empMatNorm at hSq0
            dsimp only at hSq0
            rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => eucSqNorm_nonneg _) hmPos.le),
              zero_pow (by norm_num)] at hSq0
            exact hSq0
          have hSum0 : ∑ i : Fin m, eucSqNorm (rademacher_nnFeature dims σ W L (x i)) = 0 := by
            rcases div_eq_zero_iff.mp hZeroSq with h | h
            · exact h
            · exact absurd h hmPos.ne'
          intro i
          have hSingle : eucSqNorm (rademacher_nnFeature dims σ W L (x i)) = 0 :=
            le_antisymm (by
              have := Finset.single_le_sum (fun j _ => eucSqNorm_nonneg
                (rademacher_nnFeature dims σ W L (x j))) (Finset.mem_univ i)
              linarith) (eucSqNorm_nonneg _)
          have hVec0 : rademacher_nnFeature dims σ W L (x i) = 0 :=
            (eucSqNorm_eq_zero_iff _).mp hSingle
          unfold rademacher_nnEval
          rw [hVec0, eucDot_zero_right]
        · have hwLast : w (Fin.last L) = 0 := le_antisymm (by
            have := Finset.single_le_sum (fun l _ => hwNN l) (Finset.mem_univ (Fin.last L))
            dsimp only [W_sum] at hW0
            linarith) (hwNN (Fin.last L))
          have hRatio0 : b (Fin.last L) / s (Fin.last L) = 0 := by
            by_contra hNe
            have hPos : 0 < b (Fin.last L) / s (Fin.last L) :=
              lt_of_le_of_ne (div_nonneg (hb _) (hs _).le) (Ne.symm hNe)
            have hWPos : 0 < w (Fin.last L) := Real.rpow_pos_of_pos hPos (2 / 3 : ℝ)
            linarith
          have hb0 : b (Fin.last L) = 0 := by
            rcases div_eq_zero_iff.mp hRatio0 with h | h
            · exact h
            · exact absurd h (hs _).ne'
          have hv0 : v = 0 := (eucNorm_eq_zero_iff v).mp
            (le_antisymm (hb0 ▸ hvb) (eucNorm_nonneg v))
          intro i
          unfold rademacher_nnEval
          rw [hv0, eucDot_zero_left]
      have hDist0 : covering_empL2Dist m (fun i => rademacher_nnEval dims σ W L v (x i)) 0 = 0 := by
        unfold covering_empL2Dist covering_empL2Norm
        simp [hEval0]
      rw [hDist0]
      exact hε.le
  · have hBXPos : 0 < B_X := lt_of_le_of_ne hBX (fun h => by
      rw [← h, zero_mul] at hPosCase; exact lt_irrefl 0 hPosCase)
    have hWsumPos : 0 < W_sum := lt_of_le_of_ne hWsumNN (fun h => by
      rw [← h, mul_zero] at hPosCase; exact lt_irrefl 0 hPosCase)
    let R_all : ℕ → ℝ := fun k => B_X * ∏ l ∈ Finset.range k, sNat l
    have hRallPos : ∀ k, 0 < R_all k := fun k =>
      mul_pos hBXPos (Finset.prod_pos fun l _ => hsNat l)
    let sufProd : Fin (L + 1) → ℝ := fun l => ∏ j ∈ Finset.Ico (l.1 + 1) (L + 1), sNat j
    have hSufPos : ∀ l, 0 < sufProd l := fun l =>
      Finset.prod_pos fun j _ => hsNat j
    let ε_fn : Fin (L + 1) → ℝ := fun l =>
      (if w l = 0 then ε / (2 * ((L + 1 : ℕ) : ℝ)) else (w l / W_sum) * (ε / 2)) / sufProd l
    have hεPos : ∀ l, 0 < ε_fn l := fun l => by
      dsimp only [ε_fn]
      refine div_pos ?_ (hSufPos l)
      split_ifs with hw0
      · positivity
      · have hwPos : 0 < w l := lt_of_le_of_ne (hwNN l) (Ne.symm hw0)
        positivity
    let εNat : ℕ → ℝ := fun l => if h : l < L + 1 then ε_fn ⟨l, h⟩ else 1
    have hεNatPos : ∀ l, 0 < εNat l := fun l => by
      dsimp only [εNat]; split_ifs with h; exact hεPos ⟨l, h⟩; exact zero_lt_one
    obtain ⟨C_L, hCLNE, hCLCard, hCLNorm, hCLCov⟩ :=
      covering_bft_layerwise_net hm dims hLip hZero x hBX hx sNat bNat
        (fun l => (hsNat l).le) hbNat εNat hεNatPos L
    let step_last : ℕ := max 1 (Nat.ceil ((R_all L * b (Fin.last L) / ε_fn (Fin.last L)) ^ 2))
    let outNet : {H // H ∈ C_L} → Finset (Fin m → ℝ) := fun H =>
      let spec := covering_maurey_matrix_l21_bound (d_in := dims L) (d_out := 1) hm
        H.1 (hRallPos L).le (hb (Fin.last L)) (hεPos (Fin.last L)) (hCLNorm H.1 H.2)
      (Classical.choose spec).image fun Y i => Y i 0
    let C_out : Finset (Fin m → ℝ) := C_L.attach.biUnion outNet
    have hOutSpec : ∀ H : {H // H ∈ C_L},
        (outNet H).Nonempty ∧
        (outNet H).card ≤ (max 1 (2 * 1 * dims L)) ^ step_last := by
      intro H
      let spec := covering_maurey_matrix_l21_bound (d_in := dims L) (d_out := 1) hm
        H.1 (hRallPos L).le (hb (Fin.last L)) (hεPos (Fin.last L)) (hCLNorm H.1 H.2)
      obtain ⟨hRawNE, hRawCard, _⟩ := Classical.choose_spec spec
      exact ⟨hRawNE.image _, Finset.card_image_le.trans hRawCard⟩
    refine ⟨C_out, ?_, ?_, ?_⟩
    · obtain ⟨H₀, hH₀⟩ := hCLNE
      obtain ⟨c₀, hc₀⟩ := (hOutSpec ⟨H₀, hH₀⟩).1
      exact ⟨c₀, Finset.mem_biUnion.mpr ⟨⟨H₀, hH₀⟩, Finset.mem_attach _ _, hc₀⟩⟩
    · have hDL : max 1 (2 * ((Finset.range (L + 1)).sup dims) ^ 2) ≤ D_max := by
        dsimp only [D_max, W_max]
        refine max_le_max le_rfl (Nat.mul_le_mul_left 2 ?_)
        exact Nat.pow_le_pow_left (le_max_right 1 _) 2
      have hDLast : max 1 (2 * 1 * dims L) ≤ D_max := by
        dsimp only [D_max, W_max]
        refine max_le_max le_rfl ?_
        have h1 : 1 ≤ max 1 ((Finset.range (L + 1)).sup dims) := le_max_left 1 _
        have h2 : dims L ≤ max 1 ((Finset.range (L + 1)).sup dims) :=
          (Finset.le_sup (f := dims) (Finset.mem_range.mpr (Nat.lt_succ_self L))).trans
            (le_max_right 1 _)
        calc 2 * 1 * dims L = 2 * (1 * dims L) := by ring
          _ ≤ 2 * (max 1 ((Finset.range (L + 1)).sup dims)) ^ 2 := by
              rw [sq]
              exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
      let steps_all : ℕ :=
        (∑ l ∈ Finset.range L, max 1 (Nat.ceil ((R_all l * bNat l / εNat l) ^ 2))) + step_last
      have hCardSteps : C_out.card ≤ D_max ^ steps_all := by
        calc C_out.card
            ≤ ∑ H ∈ C_L.attach, (outNet H).card := Finset.card_biUnion_le
          _ ≤ ∑ _H ∈ C_L.attach, D_max ^ step_last := by
              refine Finset.sum_le_sum fun H _ => ?_
              exact (hOutSpec H).2.trans (Nat.pow_le_pow_left hDLast _)
          _ = C_L.card * D_max ^ step_last := by
              simp [Finset.card_attach]
          _ ≤ (max 1 (2 * ((Finset.range (L + 1)).sup dims) ^ 2)) ^
                (∑ l ∈ Finset.range L, max 1 (Nat.ceil ((R_all l * bNat l / εNat l) ^ 2))) *
                D_max ^ step_last := by
              dsimp only at hCLCard ⊢
              exact Nat.mul_le_mul_right _ hCLCard
          _ ≤ D_max ^ (∑ l ∈ Finset.range L, max 1 (Nat.ceil ((R_all l * bNat l / εNat l) ^ 2))) *
                D_max ^ step_last :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hDL _)
          _ = D_max ^ steps_all := by rw [← pow_add]
      refine hCardSteps.trans (Nat.pow_le_pow_right hDMax1 ?_)
      have hStepsEq : steps_all =
          ∑ l : Fin (L + 1), max 1 (Nat.ceil ((R_all l.1 * b l / ε_fn l) ^ 2)) := by
        dsimp only [steps_all, step_last]
        rw [Fin.sum_univ_castSucc]
        refine congrArg₂ (· + ·) ?_ rfl
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [bNat, εNat]
        rw [dif_pos (Nat.lt_succ_of_lt l.2), dif_pos (Nat.lt_succ_of_lt l.2)]
        rfl
      have hProdFactor : ∀ l : Fin (L + 1),
          R_all l.1 * s l * sufProd l = B_X * ∏ j : Fin (L + 1), s j := by
        intro l
        dsimp only [R_all, sufProd]
        have hSplitProd : (∏ j ∈ Finset.range l.1, sNat j) * s l *
            (∏ j ∈ Finset.Ico (l.1 + 1) (L + 1), sNat j) =
            ∏ j ∈ Finset.range (L + 1), sNat j := by
          have hIco1 : (∏ j ∈ Finset.range l.1, sNat j) = ∏ j ∈ Finset.Ico 0 l.1, sNat j := by
            rw [Nat.Ico_zero_eq_range]
          have hSplit1 : (∏ j ∈ Finset.Ico 0 l.1, sNat j) * sNat l.1 =
              ∏ j ∈ Finset.Ico 0 (l.1 + 1), sNat j := by
            rw [covering_prod_Ico_succ_top sNat (Nat.zero_le l.1)]
          have hEqS : s l = sNat l.1 := by
            dsimp only [sNat]
            rw [dif_pos l.2]
          rw [hIco1, hEqS, hSplit1, ← Nat.Ico_zero_eq_range]
          exact covering_prod_Ico_consecutive sNat (Nat.zero_le (l.1 + 1)) (Nat.succ_le_of_lt l.2)
        have hProdS : (∏ j : Fin (L + 1), s j) = ∏ j ∈ Finset.range (L + 1), sNat j := by
          calc (∏ j : Fin (L + 1), s j)
              = ∏ j : Fin (L + 1), sNat j.1 := by
                  refine Finset.prod_congr rfl fun j _ => ?_
                  dsimp only [sNat]
                  rw [dif_pos j.2]
            _ = ∏ j ∈ Finset.range (L + 1), sNat j :=
                  covering_prod_univ_eq_prod_range sNat (L + 1)
        calc (B_X * ∏ j ∈ Finset.range l.1, sNat j) * s l *
              (∏ j ∈ Finset.Ico (l.1 + 1) (L + 1), sNat j)
            = B_X * ((∏ j ∈ Finset.range l.1, sNat j) * s l *
                (∏ j ∈ Finset.Ico (l.1 + 1) (L + 1), sNat j)) := by ring
          _ = B_X * ∏ j ∈ Finset.range (L + 1), sNat j := by rw [hSplitProd]
          _ = B_X * ∏ j : Fin (L + 1), s j := by rw [hProdS]
      have hTermBound : ∀ l : Fin (L + 1),
          (R_all l.1 * b l / ε_fn l) ^ 2 ≤
            (2 * B_X * (∏ j : Fin (L + 1), s j) * W_sum / ε) ^ 2 * w l := by
        intro l
        by_cases hwl0 : w l = 0
        · have hb0 : b l = 0 := by
            by_contra hNe
            have hPos : 0 < b l / s l := div_pos (lt_of_le_of_ne (hb l) (Ne.symm hNe)) (hs l)
            have hWPos : 0 < w l := Real.rpow_pos_of_pos hPos (2 / 3 : ℝ)
            exact absurd hwl0 (ne_of_gt hWPos)
          rw [hb0, hwl0]
          simp
        · have hblPos : 0 < b l / s l := by
            by_contra hLe
            have h0 : b l / s l = 0 := le_antisymm (not_lt.mp hLe) (div_nonneg (hb l) (hs l).le)
            have hw0' : w l = 0 := by dsimp only [w]; rw [h0]; norm_num
            exact hwl0 hw0'
          have hEpsEq : ε_fn l = (w l / W_sum) * (ε / 2) / sufProd l := by
            dsimp only [ε_fn]; rw [if_neg hwl0]
          have hRatio : R_all l.1 * b l / ε_fn l =
              (2 * B_X * (∏ j : Fin (L + 1), s j) * W_sum / ε) * ((b l / s l) / w l) := by
            have hNumEq : 2 * B_X * (∏ j : Fin (L + 1), s j) * W_sum / ε =
                2 * (B_X * ∏ j : Fin (L + 1), s j) * W_sum / ε := by ring
            rw [hEpsEq, hNumEq, ← hProdFactor l]
            have hwPos : 0 < w l := lt_of_le_of_ne (hwNN l) (Ne.symm hwl0)
            field_simp [hwPos.ne', hWsumPos.ne', hε.ne', (hs l).ne', (hSufPos l).ne']
            try ring
          have hRpowSq : ((b l / s l) / w l) ^ 2 = w l := by
            dsimp only [w]
            have h1 : b l / s l = (b l / s l) ^ (1 / 3 : ℝ) * (b l / s l) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_add hblPos]
              norm_num
            have hPos23 : 0 < (b l / s l) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hblPos _
            have hDiv : (b l / s l) / (b l / s l) ^ (2 / 3 : ℝ) = (b l / s l) ^ (1 / 3 : ℝ) := by
              conv_lhs => arg 1; rw [h1]
              exact mul_div_cancel_right₀ _ hPos23.ne'
            rw [hDiv, ← Real.rpow_two, ← Real.rpow_mul hblPos.le]
            norm_num
          rw [hRatio, mul_pow, hRpowSq]
      have hSumTerms : ∑ l : Fin (L + 1), (R_all l.1 * b l / ε_fn l) ^ 2 ≤
          (2 * B_X * R_BFT / ε) ^ 2 := by
        calc ∑ l : Fin (L + 1), (R_all l.1 * b l / ε_fn l) ^ 2
            ≤ ∑ l : Fin (L + 1), (2 * B_X * (∏ j : Fin (L + 1), s j) * W_sum / ε) ^ 2 * w l :=
              Finset.sum_le_sum fun l _ => hTermBound l
          _ = (2 * B_X * (∏ j : Fin (L + 1), s j) * W_sum / ε) ^ 2 * W_sum :=
              (Finset.mul_sum _ _ _).symm
          _ = (2 * B_X * R_BFT / ε) ^ 2 := by
              dsimp only [R_BFT, covering_bftComplexity]
              have hW3 : W_sum ^ 2 * W_sum = (W_sum ^ (3 / 2 : ℝ)) ^ 2 := by
                have hPow3 : W_sum ^ 2 * W_sum = W_sum ^ (3 : ℕ) := by ring
                rw [hPow3, ← Real.rpow_natCast W_sum 3,
                  ← Real.rpow_two (W_sum ^ (3 / 2 : ℝ)), ← Real.rpow_mul hWsumNN]
                congr 1
                norm_num
              have hEq : (2 * B_X * (∏ j : Fin (L + 1), s j) * W_sum / ε) ^ 2 * W_sum =
                  (2 * B_X * (∏ j : Fin (L + 1), s j) / ε) ^ 2 * (W_sum ^ 2 * W_sum) := by ring
              rw [hEq, hW3]
              ring
      have hStepsLt : (steps_all : ℝ) < (k_tot : ℝ) := by
        rw [hStepsEq, Nat.cast_sum]
        have hEachLt : ∀ l : Fin (L + 1),
            ((max 1 (Nat.ceil ((R_all l.1 * b l / ε_fn l) ^ 2)) : ℕ) : ℝ) <
              (R_all l.1 * b l / ε_fn l) ^ 2 + 2 := by
          intro l
          have hCeilLt := Nat.ceil_lt_add_one (sq_nonneg (R_all l.1 * b l / ε_fn l))
          have hMaxNat : max 1 (Nat.ceil ((R_all l.1 * b l / ε_fn l) ^ 2)) ≤
              Nat.ceil ((R_all l.1 * b l / ε_fn l) ^ 2) + 1 :=
            max_le (Nat.le_add_left 1 _) (Nat.le_succ _)
          have hMaxLe : ((max 1 (Nat.ceil ((R_all l.1 * b l / ε_fn l) ^ 2)) : ℕ) : ℝ) ≤
              (Nat.ceil ((R_all l.1 * b l / ε_fn l) ^ 2) : ℝ) + 1 := by
            exact_mod_cast hMaxNat
          linarith
        have hSumLt :
            ∑ l : Fin (L + 1), ((max 1 (Nat.ceil ((R_all l.1 * b l / ε_fn l) ^ 2)) : ℕ) : ℝ) <
              ∑ l : Fin (L + 1), ((R_all l.1 * b l / ε_fn l) ^ 2 + 2) :=
          Finset.sum_lt_sum (fun l _ => (hEachLt l).le)
            ⟨0, Finset.mem_univ 0, hEachLt 0⟩
        have hRhsSum : ∑ l : Fin (L + 1), ((R_all l.1 * b l / ε_fn l) ^ 2 + 2) =
            (∑ l : Fin (L + 1), (R_all l.1 * b l / ε_fn l) ^ 2) + 2 * ((L + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        have hCeilLe : (2 * B_X * R_BFT / ε) ^ 2 ≤ (Nat.ceil ((2 * B_X * R_BFT / ε) ^ 2) : ℝ) :=
          Nat.le_ceil ((2 * B_X * R_BFT / ε) ^ 2)
        have hkTotEq : (k_tot : ℝ) = (Nat.ceil ((2 * B_X * R_BFT / ε) ^ 2) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ) := by
          dsimp only [k_tot]
          push_cast
          ring
        linarith [hSumLt, hRhsSum, hSumTerms, hCeilLe, hkTotEq]
      exact Nat.le_of_lt (Nat.cast_lt.mp hStepsLt)
    · intro W v hW hvs hvb
      obtain ⟨H_cov, hHcovMem, hHcovDist⟩ := hCLCov W fun l hl => by
        dsimp only [sNat, bNat]
        rw [dif_pos (Nat.lt_succ_of_lt hl), dif_pos (Nat.lt_succ_of_lt hl)]
        exact hW ⟨l, hl⟩
      let spec := covering_maurey_matrix_l21_bound (d_in := dims L) (d_out := 1) hm
        H_cov (hRallPos L).le (hb (Fin.last L)) (hεPos (Fin.last L)) (hCLNorm H_cov hHcovMem)
      obtain ⟨_, _, hRawCov⟩ := Classical.choose_spec spec
      let A_v : Fin 1 → Fin (dims L) → ℝ := fun _ => v
      have hAvNorm : covering_matL21Norm A_v ≤ b (Fin.last L) := by
        simpa [covering_matL21Norm, A_v] using hvb
      obtain ⟨Y_cov, hYcovMem, hYcovDist⟩ := hRawCov A_v hAvNorm
      let c_out : Fin m → ℝ := fun i => Y_cov i 0
      have hcMem : c_out ∈ C_out :=
        Finset.mem_biUnion.mpr ⟨⟨H_cov, hHcovMem⟩, Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨Y_cov, hYcovMem, rfl⟩⟩
      refine ⟨c_out, hcMem, ?_⟩
      let H_true : Fin m → Fin (dims L) → ℝ := fun i => rademacher_nnFeature dims σ W L (x i)
      let evalMat : Fin m → Fin 1 → ℝ := fun i _ => rademacher_nnEval dims σ W L v (x i)
      have hDistEq : covering_empL2Dist m (fun i => rademacher_nnEval dims σ W L v (x i)) c_out =
          covering_empMatDist evalMat Y_cov := by
        unfold covering_empL2Dist covering_empL2Norm covering_empMatDist covering_empMatNorm
          eucSqNorm eucDot evalMat c_out
        simp [sq]
      rw [hDistEq]
      have hTri := covering_empMatDist_triangle evalMat
        (fun i => rademacher_rectMatVec A_v (H_cov i)) Y_cov
      have hTerm1 : covering_empMatDist evalMat (fun i => rademacher_rectMatVec A_v (H_cov i)) ≤
          s (Fin.last L) * covering_empMatDist H_true H_cov := by
        have hEqEval : evalMat = fun i => rademacher_rectMatVec A_v (H_true i) := rfl
        rw [hEqEval]
        have hSubMat :
            (fun i r => rademacher_rectMatVec A_v (H_true i) r - rademacher_rectMatVec A_v (H_cov i) r) =
            (fun i => rademacher_rectMatVec A_v (fun c => H_true i c - H_cov i c)) := by
          funext i r
          exact (eucDot_sub_right v (H_true i) (H_cov i)).symm
        unfold covering_empMatDist
        rw [hSubMat]
        have hSpecV : covering_HasSpecNormAtMost A_v (s (Fin.last L)) := fun u => by
          unfold rademacher_rectMatVec A_v
          rw [eucNorm_fin1]
          exact (abs_eucDot_le_mul_eucNorm v u).trans
            (mul_le_mul_of_nonneg_right hvs (eucNorm_nonneg u))
        have hApp := covering_empMatNorm_apply_matVec_le A_v hSpecV
          (fun i c => H_true i c - H_cov i c)
        rw [abs_of_nonneg (hs (Fin.last L)).le] at hApp
        exact hApp
      have hSumEps : s (Fin.last L) *
          (∑ l ∈ Finset.range L, εNat l * ∏ j ∈ Finset.Ico (l + 1) L, sNat j) +
          ε_fn (Fin.last L) ≤ ε := by
        have hEqSum :
            s (Fin.last L) *
              (∑ l ∈ Finset.range L, εNat l * ∏ j ∈ Finset.Ico (l + 1) L, sNat j) +
              ε_fn (Fin.last L) =
            ∑ l : Fin (L + 1), ε_fn l * sufProd l := by
          rw [Fin.sum_univ_castSucc, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
          congr 1
          · refine Finset.sum_congr rfl fun l _ => ?_
            have hEpsL : εNat l.1 = ε_fn l.castSucc := by
              dsimp only [εNat]
              rw [dif_pos (Nat.lt_succ_of_lt l.2)]
              rfl
            have hSufL : (∏ j ∈ Finset.Ico (l.1 + 1) L, sNat j) * s (Fin.last L) =
                sufProd l.castSucc := by
              dsimp only [sufProd]
              have hLastEq : s (Fin.last L) = sNat L := by
                dsimp only [sNat]
                rw [dif_pos (Nat.lt_succ_self L)]
                rfl
              rw [hLastEq, ← covering_prod_Ico_succ_top sNat (Nat.succ_le_of_lt l.2)]
              rfl
            rw [hEpsL, ← hSufL]
            ring
          · have hEmpty : sufProd (Fin.last L) = 1 := by
              dsimp only [sufProd]
              simp
            rw [hEmpty, mul_one]
        rw [hEqSum]
        have hEachLe : ∀ l : Fin (L + 1),
            ε_fn l * sufProd l ≤ ε / (2 * ((L + 1 : ℕ) : ℝ)) + (w l / W_sum) * (ε / 2) := by
          intro l
          dsimp only [ε_fn]
          split_ifs <;> rw [div_mul_cancel₀ _ (hSufPos l).ne']
          · have hNN : 0 ≤ (w l / W_sum) * (ε / 2) := by positivity
            linarith
          · have hNN : 0 ≤ ε / (2 * ((L + 1 : ℕ) : ℝ)) := by positivity
            linarith
        calc ∑ l : Fin (L + 1), ε_fn l * sufProd l
            ≤ ∑ l : Fin (L + 1), (ε / (2 * ((L + 1 : ℕ) : ℝ)) + (w l / W_sum) * (ε / 2)) :=
              Finset.sum_le_sum fun l _ => hEachLe l
          _ = (∑ _l : Fin (L + 1), ε / (2 * ((L + 1 : ℕ) : ℝ))) +
                (∑ l : Fin (L + 1), w l / W_sum) * (ε / 2) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          _ = ε / 2 + ε / 2 := by
              have hL1Pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos L)
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hW : (∑ l : Fin (L + 1), w l / W_sum) = 1 := by
                rw [← Finset.sum_div Finset.univ w W_sum]
                exact div_self hWsumPos.ne'
              rw [hW, one_mul]
              congr 1
              field_simp [hL1Pos.ne']
              try ring
          _ = ε := by ring
      have hMulDist := mul_le_mul_of_nonneg_left hHcovDist (hs (Fin.last L)).le
      linarith

theorem covering_clog_two_le {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.log m / Real.log 2 + 1 := by
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hcPos : 0 < Nat.clog 2 m := by
      by_contra h0
      have hc0 : Nat.clog 2 m = 0 := Nat.eq_zero_of_not_pos h0
      have hle := Nat.le_pow_clog (by decide : 1 < 2) m
      rw [hc0, pow_zero] at hle
      omega
    have hLt : Nat.clog 2 m - 1 < Nat.clog 2 m := Nat.sub_lt hcPos Nat.zero_lt_one
    have hPowLt : (2 ^ (Nat.clog 2 m - 1) : ℕ) < m := Nat.pow_lt_of_lt_clog hLt
    have hRealLt : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hPowLt
    have hLogLt := Real.log_lt_log (by positivity) hRealLt
    rw [Real.log_pow] at hLogLt
    have hDiv := (lt_div_iff₀ hLog2Pos).mpr hLogLt
    have hCast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hcPos, Nat.cast_one]
    linarith

theorem covering_sum_dyadic_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∀ K : ℕ, ∑ k : Fin K, R₀ / 2 ^ (k.1 + 1) ≤ R₀ := by
  intro K
  induction K with
  | zero => simp [hR₀]
  | succ K ih =>
      have hShift : ∑ k : Fin (K + 1), R₀ / 2 ^ (k.1 + 1) =
          R₀ / 2 + (1 / 2 : ℝ) * ∑ k : Fin K, R₀ / 2 ^ (k.1 + 1) := by
        rw [Fin.sum_univ_succ]
        congr 1
        · simp
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Fin.val_succ, pow_succ]
          ring
      rw [hShift]
      linarith

/-- **Bartlett–Foster–Telgarsky (2017) Spectral-Norm Covering, Rademacher, & Margin Bound
(`covering_bartlett_foster_telgarsky_bound`):**
For depth `L + 1 ≥ 1` networks with `1`-Lipschitz activation `σ` (`σ 0 = 0`), layer spectral norm
bounds `s l > 0` and `(2, 1)`-norm bounds `b l ≥ 0`, input radius `B_X ≥ 0`, width envelope
`W_max = max 1 (sup_{k ≤ L} dims k)`, and `D_max = max 1 (2 * W_max ^ 2)`:
1. `(empRademacher)` On any `m`-sample (`1 ≤ m`),
   `empRademacher m (F.image ...) ≤ B_BFT`, where
   `B_BFT = (R₀ + 6 * (2 * (log m / log 2 + 2) * B_X * R_BFT + R₀ * √(2 L + 3)) * √(log D_max)) / √m`
   with `R₀ = B_X * ∏ l, s l` and `R_BFT = covering_bftComplexity (L + 1) s b`.
2. `(margin generalization)` For any `γ > 0`, `δ > 0`, with probability at least `1 - δ` under
   `draws D m`, simultaneously for every `p ∈ F`:
   `risk D (rademacher_zeroOneMarginLoss (netEval p ∘ feat)) ≤ empRisk st (rademacher_empMarginFailure γ (netEval p ∘ feat)) + 2 * B_BFT / γ + √(log(1/δ)/(2m))`. -/
theorem covering_bartlett_foster_telgarsky_bound {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    {m L : ℕ} (hm : 1 ≤ m) (dims : ℕ → ℕ)
    {σ : ℝ → ℝ} (hLip : rademacher_IsOneLip σ) (hZero : σ 0 = 0)
    (s b : Fin (L + 1) → ℝ) (hs : ∀ l, 0 < s l) (hb : ∀ l, 0 ≤ b l)
    {B_X : ℝ} (hBX : 0 ≤ B_X)
    (feat : X → Fin (dims 0) → ℝ) (hFeatMeas : Measurable feat)
    (hFeatBound : ∀ x : X, eucNorm (feat x) ≤ B_X)
    (F : Finset (((l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → ℝ) × (Fin (dims L) → ℝ)))
    (hF : F.Nonempty)
    (hFN : ∀ p ∈ F,
      (∀ l : Fin L, covering_HasSpecNormAtMost (p.1 l.1) (s l.castSucc) ∧
        covering_matL21Norm (p.1 l.1) ≤ b l.castSucc) ∧
      eucNorm p.2 ≤ s (Fin.last L) ∧ eucNorm p.2 ≤ b (Fin.last L)) :
    let R₀ : ℝ := B_X * ∏ l : Fin (L + 1), s l
    let R_BFT : ℝ := covering_bftComplexity (L + 1) s b
    let W_max : ℕ := max 1 ((Finset.range (L + 1)).sup dims)
    let D_max : ℕ := max 1 (2 * W_max ^ 2)
    let B_BFT : ℝ :=
      (R₀ + 6 * (2 * (Real.log m / Real.log 2 + 2) * B_X * R_BFT +
        R₀ * Real.sqrt (2 * (L : ℝ) + 3)) * Real.sqrt (Real.log D_max)) / Real.sqrt m
    (∀ st : Fin m → X,
      empRademacher m (F.image fun p i => rademacher_nnEval dims σ p.1 L p.2 (feat (st i)))
        (hF.image _) ≤ B_BFT) ∧
    (∀ {γ δ : ℝ}, 0 < γ → 0 < δ →
      1 - δ ≤ (draws D m).real
        {st : Fin m → X × Bool | ∀ p ∈ F,
          risk D (rademacher_zeroOneMarginLoss fun x => rademacher_nnEval dims σ p.1 L p.2 (feat x)) ≤
            empRisk st (rademacher_empMarginFailure γ fun x =>
              rademacher_nnEval dims σ p.1 L p.2 (feat x)) +
            2 * B_BFT / γ + Real.sqrt (Real.log (1 / δ) / (2 * (m : ℝ)))}) := by
  intro R₀ R_BFT W_max D_max B_BFT
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hSqrtMPos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmPos
  have hSProdPos : 0 < ∏ l : Fin (L + 1), s l := Finset.prod_pos fun l _ => hs l
  have hR0NN : 0 ≤ R₀ := mul_nonneg hBX hSProdPos.le
  have hRBftNN : 0 ≤ R_BFT := covering_bftComplexity_nonneg s b hs hb
  have hDMaxGe2 : 2 ≤ D_max := by
    dsimp only [D_max, W_max]
    have hW1 : 1 ≤ max 1 ((Finset.range (L + 1)).sup dims) := le_max_left 1 _
    have h2W : 2 ≤ 2 * (max 1 ((Finset.range (L + 1)).sup dims)) ^ 2 := by nlinarith
    exact h2W.trans (le_max_right 1 _)
  have hLogDMaxNN : 0 ≤ Real.log D_max :=
    Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hDMaxGe2)
  have hRadSample : ∀ st : Fin m → X,
      empRademacher m (F.image fun p i => rademacher_nnEval dims σ p.1 L p.2 (feat (st i)))
        (hF.image _) ≤ B_BFT := by
    intro st
    let xMat : Fin m → Fin (dims 0) → ℝ := fun i => feat (st i)
    have hxMatNorm : covering_empMatNorm xMat ≤ B_X := by
      unfold covering_empMatNorm
      rw [← Real.sqrt_sq hBX]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ hmPos]
      calc ∑ i : Fin m, eucSqNorm (xMat i)
          ≤ ∑ _i : Fin m, B_X ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← eucNorm_sq]
            exact pow_le_pow_left₀ (eucNorm_nonneg _) (hFeatBound (st i)) 2
        _ = B_X ^ 2 * (m : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    let sNat : ℕ → ℝ := fun l => if h : l < L + 1 then s ⟨l, h⟩ else 1
    have hsNat : ∀ l, 0 ≤ sNat l := fun l => by
      dsimp only [sNat]; split_ifs with h; exact (hs ⟨l, h⟩).le; exact zero_le_one
    let A : Finset (Fin m → ℝ) := F.image fun p i => rademacher_nnEval dims σ p.1 L p.2 (xMat i)
    have hA : A.Nonempty := hF.image _
    have hARad : ∀ a ∈ A, covering_empL2Norm m a ≤ R₀ := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
      have hFeatM := covering_nnFeature_empMatNorm_le dims hLip hZero xMat hxMatNorm sNat hsNat
        p.1 L (fun l hl => by
          dsimp only [sNat]
          rw [dif_pos (Nat.lt_succ_of_lt hl)]
          exact ((hFN p hp).1 ⟨l, hl⟩).1)
      have hEvalNorm : covering_empL2Norm m (fun i => rademacher_nnEval dims σ p.1 L p.2 (xMat i)) ≤
          s (Fin.last L) * covering_empMatNorm (fun i => rademacher_nnFeature dims σ p.1 L (xMat i)) := by
        unfold covering_empL2Norm covering_empMatNorm
        have hSum : ∑ i : Fin m, (rademacher_nnEval dims σ p.1 L p.2 (xMat i)) ^ 2 ≤
            s (Fin.last L) ^ 2 * ∑ i : Fin m, eucSqNorm (rademacher_nnFeature dims σ p.1 L (xMat i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hAbs := abs_eucDot_le_mul_eucNorm p.2 (rademacher_nnFeature dims σ p.1 L (xMat i))
          have hLe : |rademacher_nnEval dims σ p.1 L p.2 (xMat i)| ≤
              s (Fin.last L) * eucNorm (rademacher_nnFeature dims σ p.1 L (xMat i)) :=
            hAbs.trans (mul_le_mul_of_nonneg_right (hFN p hp).2.1 (eucNorm_nonneg _))
          have hSq := pow_le_pow_left₀ (abs_nonneg _) hLe 2
          rw [sq_abs, mul_pow, eucNorm_sq] at hSq
          exact hSq
        have hDiv := div_le_div_of_nonneg_right hSum hmPos.le
        rw [mul_div_assoc] at hDiv
        have hSqrt := Real.sqrt_le_sqrt hDiv
        rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hs (Fin.last L)).le] at hSqrt
      have hProdEq : s (Fin.last L) * (B_X * ∏ l ∈ Finset.range L, sNat l) = R₀ := by
        dsimp only [R₀]
        rw [Fin.prod_univ_castSucc, ← covering_prod_univ_eq_prod_range]
        have hP : (∏ l : Fin L, sNat l.1) = ∏ l : Fin L, s l.castSucc := by
          refine Finset.prod_congr rfl fun l _ => ?_
          dsimp only [sNat]
          rw [dif_pos (Nat.lt_succ_of_lt l.2)]
          rfl
        rw [hP]
        ring
      exact hEvalNorm.trans ((mul_le_mul_of_nonneg_left hFeatM (hs (Fin.last L)).le).trans
        (le_of_eq hProdEq))
    rcases eq_or_lt_of_le hR0NN with hR0Zero | hR0Pos
    · have hRad0 : empRademacher m A hA ≤ 0 :=
        covering_rademacher_le_empL2Norm hm A hA fun a ha => (hARad a ha).trans hR0Zero.symm.le
      have hBftNN : 0 ≤ B_BFT := by
        dsimp only [B_BFT]
        have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hLogMNN : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
        refine div_nonneg (add_nonneg hR0NN (mul_nonneg (mul_nonneg (by norm_num)
          (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
            (add_nonneg (div_nonneg hLogMNN hLog2Pos.le) (by norm_num))) hBX) hRBftNN)
            (mul_nonneg hR0NN (Real.sqrt_nonneg _))))
          (Real.sqrt_nonneg _))) hSqrtMPos.le
      exact hRad0.trans hBftNN
    · let K : ℕ := Nat.clog 2 m + 1
      have h2KGe : (2 * m : ℝ) ≤ (2 ^ K : ℝ) := by
        have hClog := Nat.le_pow_clog (by decide : 1 < 2) m
        have hNat : 2 * m ≤ 2 ^ K := by
          dsimp only [K]
          rw [pow_succ']
          exact Nat.mul_le_mul_left 2 hClog
        exact_mod_cast hNat
      have hPowSq : Real.sqrt m ≤ (2 ^ K : ℝ) := by
        have h1 : Real.sqrt m ≤ (m : ℝ) := by
          have hM1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          calc Real.sqrt m ≤ Real.sqrt ((m : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith)
            _ = (m : ℝ) := Real.sqrt_sq hmPos.le
        have hM2M : (m : ℝ) ≤ 2 * (m : ℝ) := by linarith
        exact h1.trans (hM2M.trans h2KGe)
      let C : Fin K → Finset (Fin m → ℝ) := fun k =>
        Classical.choose (covering_bft_net_of_eps hm dims hLip hZero xMat hBX hxMatNorm s b hs hb
          (div_pos hR0Pos (by positivity : (0 : ℝ) < 2 ^ (k.1 + 1))))
      have hCNet : ∀ k : Fin K, covering_IsEmpNet m A (C k) (R₀ / 2 ^ (k.1 + 1)) := by
        intro k
        obtain ⟨hNE, _, hCov⟩ := Classical.choose_spec
          (covering_bft_net_of_eps hm dims hLip hZero xMat hBX hxMatNorm s b hs hb
            (div_pos hR0Pos (by positivity : (0 : ℝ) < 2 ^ (k.1 + 1))))
        refine ⟨hNE, fun a ha => ?_⟩
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        exact hCov p.1 p.2 (hFN p hp).1 (hFN p hp).2.1 (hFN p hp).2.2
      let N : ℕ → ℕ := fun t => D_max ^ (Nat.ceil ((2 * B_X * R_BFT / (R₀ / 2 ^ t)) ^ 2) + 2 * (L + 1))
      have hN1 : 1 ≤ N 0 := Nat.one_le_pow _ _ (le_trans (by decide : 1 ≤ 2) hDMaxGe2)
      have hNMono : Monotone N := by
        intro t₁ t₂ ht
        refine Nat.pow_le_pow_right (le_trans (by decide : 1 ≤ 2) hDMaxGe2) (Nat.add_le_add_right ?_ _)
        refine Nat.ceil_mono (pow_le_pow_left₀ (by positivity) ?_ 2)
        refine div_le_div_of_nonneg_left (by positivity) (div_pos hR0Pos (by positivity)) ?_
        exact div_le_div_of_nonneg_left hR0Pos.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) ht)
      have hCard : ∀ k : Fin K, (C k).card ≤ N (k.1 + 1) := by
        intro k
        obtain ⟨_, hCardK, _⟩ := Classical.choose_spec
          (covering_bft_net_of_eps hm dims hLip hZero xMat hBX hxMatNorm s b hs hb
            (div_pos hR0Pos (by positivity : (0 : ℝ) < 2 ^ (k.1 + 1))))
        exact hCardK
      have hDudley := covering_dudley_chaining_bound hm A hA hR0NN hARad C hCNet N hN1 hNMono hCard
      have hTermLe : ∀ k : Fin K,
          (R₀ / 2 ^ (k.1 + 1)) * Real.sqrt (Real.log (N (k.1 + 1) : ℝ) / m) ≤
          (2 * B_X * R_BFT + (R₀ / 2 ^ (k.1 + 1)) * Real.sqrt (2 * (L : ℝ) + 3)) *
            Real.sqrt (Real.log D_max) / Real.sqrt m := by
        intro k
        let ε_k : ℝ := R₀ / 2 ^ (k.1 + 1)
        have hεkPos : 0 < ε_k := div_pos hR0Pos (by positivity)
        have hLogN : Real.log (N (k.1 + 1) : ℝ) ≤
            ((2 * B_X * R_BFT / ε_k) ^ 2 + (2 * (L : ℝ) + 3)) * Real.log D_max := by
          dsimp only [N]
          push_cast
          rw [Real.log_pow]
          refine mul_le_mul_of_nonneg_right ?_ hLogDMaxNN
          have hCeil := Nat.ceil_lt_add_one (sq_nonneg (2 * B_X * R_BFT / ε_k))
          dsimp only [ε_k] at hCeil ⊢
          push_cast at hCeil ⊢
          linarith
        have hProdSq : ε_k ^ 2 * Real.log (N (k.1 + 1) : ℝ) ≤
            ((2 * B_X * R_BFT + ε_k * Real.sqrt (2 * (L : ℝ) + 3)) * Real.sqrt (Real.log D_max)) ^ 2 := by
          have h1 : ε_k ^ 2 * ((2 * B_X * R_BFT / ε_k) ^ 2 + (2 * (L : ℝ) + 3)) =
              (2 * B_X * R_BFT) ^ 2 + ε_k ^ 2 * (2 * (L : ℝ) + 3) := by
            field_simp [hεkPos.ne']
          have h2 : (2 * B_X * R_BFT) ^ 2 + ε_k ^ 2 * (2 * (L : ℝ) + 3) ≤
              (2 * B_X * R_BFT + ε_k * Real.sqrt (2 * (L : ℝ) + 3)) ^ 2 := by
            rw [add_sq, mul_pow ε_k (Real.sqrt (2 * (L : ℝ) + 3)) 2, Real.sq_sqrt (by positivity)]
            have hCross : 0 ≤ 2 * (2 * B_X * R_BFT) * (ε_k * Real.sqrt (2 * (L : ℝ) + 3)) := by
              positivity
            linarith
          calc ε_k ^ 2 * Real.log (N (k.1 + 1) : ℝ)
              ≤ ε_k ^ 2 * (((2 * B_X * R_BFT / ε_k) ^ 2 + (2 * (L : ℝ) + 3)) * Real.log D_max) :=
                mul_le_mul_of_nonneg_left hLogN (sq_nonneg _)
            _ = (ε_k ^ 2 * ((2 * B_X * R_BFT / ε_k) ^ 2 + (2 * (L : ℝ) + 3))) * Real.log D_max := by ring
            _ ≤ (2 * B_X * R_BFT + ε_k * Real.sqrt (2 * (L : ℝ) + 3)) ^ 2 * Real.log D_max :=
                mul_le_mul_of_nonneg_right (h1 ▸ h2) hLogDMaxNN
            _ = ((2 * B_X * R_BFT + ε_k * Real.sqrt (2 * (L : ℝ) + 3)) * Real.sqrt (Real.log D_max)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hLogDMaxNN]
        have hSqrtProd : ε_k * Real.sqrt (Real.log (N (k.1 + 1) : ℝ)) ≤
            (2 * B_X * R_BFT + ε_k * Real.sqrt (2 * (L : ℝ) + 3)) * Real.sqrt (Real.log D_max) := by
          have hSq := Real.sqrt_le_sqrt hProdSq
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hεkPos.le,
            Real.sqrt_sq (by positivity)] at hSq
          exact hSq
        have hLogNNN : 0 ≤ Real.log (N (k.1 + 1) : ℝ) := by
          have hNGe1 : (1 : ℝ) ≤ (N (k.1 + 1) : ℝ) := by
            exact_mod_cast Nat.one_le_pow _ _ (le_trans (by decide : 1 ≤ 2) hDMaxGe2)
          exact Real.log_nonneg hNGe1
        rw [Real.sqrt_div hLogNNN]
        calc ε_k * (Real.sqrt (Real.log (N (k.1 + 1) : ℝ)) / Real.sqrt m)
            = (ε_k * Real.sqrt (Real.log (N (k.1 + 1) : ℝ))) / Real.sqrt m := by ring
          _ ≤ ((2 * B_X * R_BFT + ε_k * Real.sqrt (2 * (L : ℝ) + 3)) * Real.sqrt (Real.log D_max)) /
                Real.sqrt m :=
              div_le_div_of_nonneg_right hSqrtProd hSqrtMPos.le
      have hSumTerms :
          ∑ k : Fin K, (R₀ / 2 ^ (k.1 + 1)) * Real.sqrt (Real.log (N (k.1 + 1) : ℝ) / m) ≤
          (2 * (Real.log m / Real.log 2 + 2) * B_X * R_BFT +
            R₀ * Real.sqrt (2 * (L : ℝ) + 3)) * Real.sqrt (Real.log D_max) / Real.sqrt m := by
        calc ∑ k : Fin K, (R₀ / 2 ^ (k.1 + 1)) * Real.sqrt (Real.log (N (k.1 + 1) : ℝ) / m)
            ≤ ∑ k : Fin K, (2 * B_X * R_BFT + (R₀ / 2 ^ (k.1 + 1)) * Real.sqrt (2 * (L : ℝ) + 3)) *
                Real.sqrt (Real.log D_max) / Real.sqrt m :=
              Finset.sum_le_sum fun k _ => hTermLe k
          _ = ((K : ℝ) * (2 * B_X * R_BFT) +
                (∑ k : Fin K, R₀ / 2 ^ (k.1 + 1)) * Real.sqrt (2 * (L : ℝ) + 3)) *
                Real.sqrt (Real.log D_max) / Real.sqrt m := by
              rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
          _ ≤ (2 * (Real.log m / Real.log 2 + 2) * B_X * R_BFT +
                R₀ * Real.sqrt (2 * (L : ℝ) + 3)) * Real.sqrt (Real.log D_max) / Real.sqrt m := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
                hSqrtMPos.le
              have hKLe : (K : ℝ) ≤ Real.log m / Real.log 2 + 2 := by
                dsimp only [K]
                push_cast
                linarith [covering_clog_two_le hm]
              have hFirst : (K : ℝ) * (2 * B_X * R_BFT) ≤
                  2 * (Real.log m / Real.log 2 + 2) * B_X * R_BFT := by
                have hMul := mul_le_mul_of_nonneg_right hKLe (by positivity : 0 ≤ 2 * B_X * R_BFT)
                linarith
              have hSecond := mul_le_mul_of_nonneg_right (covering_sum_dyadic_le hR0NN K)
                (Real.sqrt_nonneg (2 * (L : ℝ) + 3))
              exact add_le_add hFirst hSecond
      have hTailLe : R₀ / 2 ^ K ≤ R₀ / Real.sqrt m :=
        div_le_div_of_nonneg_left hR0NN hSqrtMPos hPowSq
      have hAllLe :
          R₀ / 2 ^ K + 6 * ∑ k : Fin K,
            (R₀ / 2 ^ (k.1 + 1)) * Real.sqrt (Real.log (N (k.1 + 1) : ℝ) / m) ≤ B_BFT := by
        dsimp only [B_BFT]
        rw [add_div]
        refine add_le_add hTailLe ?_
        have h6 := mul_le_mul_of_nonneg_left hSumTerms (by norm_num : (0 : ℝ) ≤ 6)
        exact h6.trans_eq (by ring)
      exact hDudley.trans hAllLe
  refine ⟨hRadSample, ?_⟩
  intro γ δ hγ hδ
  have hMeasF : ∀ p ∈ F,
      Measurable (fun x => rademacher_nnEval dims σ p.1 L p.2 (feat x)) := fun p _ =>
    (rademacher_nnEval_continuous hLip p.1 L p.2).measurable.comp hFeatMeas
  let F_fn : Finset (X → ℝ) := F.image fun p x => rademacher_nnEval dims σ p.1 L p.2 (feat x)
  have hGen := rademacher_margin_generalization_of_rad_bound D hm hγ hδ F_fn (hF.image _)
    (fun f hf => by
      rcases Finset.mem_image.mp hf with ⟨p, hp, rfl⟩
      exact hMeasF p hp)
    (fun st => by
      have hRadS := hRadSample (fun i => (st i).1)
      have hImEq : F_fn.image (fun f i => f (st i).1) =
          F.image (fun p i => rademacher_nnEval dims σ p.1 L p.2 (feat (st i).1)) := by
        ext a
        simp [F_fn]
      refine le_trans (le_of_eq ?_) hRadS
      unfold empRademacher
      congr 1
      refine Finset.sum_congr rfl fun σ_rad _ => ?_
      congr 1)
  refine hGen.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro st hst p hp
  exact hst _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

/-! ## 6. Exponential Layer-Norm Product Sharpness Wall (`rademacher_norm_blowup_wall`) -/

/-- ReLU activation `max 0 u`. -/
def rademacher_relu (u : ℝ) : ℝ := max 0 u

theorem rademacher_relu_isOneLip : rademacher_IsOneLip rademacher_relu := by
  intro u v
  unfold rademacher_relu
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · simp [max_eq_right hu, max_eq_right hv]
  · simp only [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · simp only [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · simp [max_eq_left hu, max_eq_left hv]

theorem rademacher_relu_isPosHom : rademacher_IsPosHom rademacher_relu := by
  intro c hc u
  unfold rademacher_relu
  rcases le_total 0 u with hu | hu
  · have hcu : 0 ≤ c * u := mul_nonneg hc hu
    rw [max_eq_right hcu, max_eq_right hu]
  · have hcu : c * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hu
    rw [max_eq_left hcu, max_eq_left hu, mul_zero]

/-- Explicit width-`3` layer matrices achieving exact Frobenius norm `2` at every layer. -/
noncomputable def rademacher_wallNetW : (l : ℕ) → Fin 3 → Fin 3 → ℝ
  | 0 => fun r j =>
      if r = 0 then (if j = 0 then 1 else 0)
      else if r = 1 then (if j = 0 then -1 else 0)
      else (if j = 2 then Real.sqrt 2 else 0)
  | _ + 1 => fun r j =>
      if r = 0 then (if j = 0 then 1 else 0)
      else if r = 1 then (if j = 1 then 1 else 0)
      else (if j = 2 then Real.sqrt 2 else 0)

/-- Explicit width-`3` readout vector achieving exact Euclidean norm `2`. -/
noncomputable def rademacher_wallNetV : ℕ → Fin 3 → ℝ
  | 0 => fun j => if j = 0 then 1 else if j = 2 then Real.sqrt 3 else 0
  | _ + 1 => fun j => if j = 0 then 1 else if j = 1 then -1 else Real.sqrt 2

theorem rademacher_wallNetW_frobNorm (l : ℕ) :
    rademacher_rectFrobNorm (rademacher_wallNetW l) = 2 := by
  unfold rademacher_rectFrobNorm rademacher_rectFrobSqNorm eucSqNorm eucDot
  have hM2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  cases l with
  | zero =>
      simp [rademacher_wallNetW, Fin.sum_univ_three]
      try rw [hM2]
      norm_num
  | succ l' =>
      simp [rademacher_wallNetW, Fin.sum_univ_three]
      try rw [hM2]
      norm_num

theorem rademacher_wallNetV_eucNorm (L : ℕ) :
    eucNorm (rademacher_wallNetV L) = 2 := by
  unfold eucNorm eucSqNorm eucDot
  have hM2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hM3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  cases L with
  | zero =>
      simp [rademacher_wallNetV, Fin.sum_univ_three]
      try rw [hM3]
      norm_num
  | succ L' =>
      simp [rademacher_wallNetV, Fin.sum_univ_three]
      try rw [hM2]
      norm_num

theorem rademacher_wallNet_eval_eq (L : ℕ) (x0 : ℝ) :
    rademacher_nnEval (fun _ => 3) rademacher_relu rademacher_wallNetW L (rademacher_wallNetV L)
      (fun j => if j = 0 then x0 else 0) = x0 := by
  let x : Fin 3 → ℝ := fun j => if j = 0 then x0 else 0
  have hFeatSucc : ∀ k : ℕ,
      rademacher_nnFeature (fun _ => 3) rademacher_relu rademacher_wallNetW (k + 1) x =
        fun r : Fin 3 => if r = 0 then rademacher_relu x0
          else if r = 1 then rademacher_relu (-x0) else 0 := by
    intro k
    induction k with
    | zero =>
        funext r
        rw [rademacher_nnFeature_succ, rademacher_nnFeature_zero]
        unfold rademacher_actLayer eucDot rademacher_wallNetW x
        fin_cases r
        · simp
        · simp
        · simp [rademacher_relu]
    | succ k ih =>
        funext r
        rw [rademacher_nnFeature_succ, ih]
        unfold rademacher_actLayer eucDot rademacher_wallNetW
        fin_cases r
        · simp [Fin.sum_univ_three]
          unfold rademacher_relu
          exact max_eq_right (le_max_left 0 x0)
        · simp [Fin.sum_univ_three]
          unfold rademacher_relu
          exact max_eq_right (le_max_left 0 (-x0))
        · simp [Fin.sum_univ_three, rademacher_relu]
  cases L with
  | zero =>
      unfold rademacher_nnEval eucDot
      rw [rademacher_nnFeature_zero]
      simp [rademacher_wallNetV]
  | succ L' =>
      unfold rademacher_nnEval eucDot
      rw [hFeatSucc L']
      simp [rademacher_wallNetV, Fin.sum_univ_three, rademacher_relu]
      rcases le_total 0 x0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring

/-- Bundled witness properties for `rademacher_norm_blowup_wall`. -/
structure rademacher_NormBlowupWitness (L m : ℕ) : Prop where
  layer_frob_norm : ∀ l : ℕ, rademacher_rectFrobNorm (rademacher_wallNetW l) = 2
  readout_norm : eucNorm (rademacher_wallNetV L) = 2
  norm_product_exp :
    eucNorm (rademacher_wallNetV L) * ∏ _l ∈ Finset.range L, (2 : ℝ) = (2 ^ (L + 1) : ℝ)
  exact_linear_separator : ∀ x0 : ℝ,
    rademacher_nnEval (fun _ => 3) rademacher_relu rademacher_wallNetW L (rademacher_wallNetV L)
      (fun j => if j = 0 then x0 else 0) = x0
  singleton_true_rademacher_zero : ∀ xs : Fin m → ℝ,
    empRademacher m
      ({fun i => rademacher_nnEval (fun _ => 3) rademacher_relu rademacher_wallNetW
        L (rademacher_wallNetV L) (fun j => if j = 0 then xs i else 0)} :
        Finset (Fin m → ℝ))
      (Finset.singleton_nonempty _) = 0
  grs_bound_vacuous :
    1 < (1 + Real.sqrt (2 * Real.log 2)) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
      (eucNorm (rademacher_wallNetV L) *
        ∏ l ∈ Finset.range L, rademacher_rectFrobNorm (rademacher_wallNetW l)) * 1 /
      Real.sqrt m

/-- **Exponential Layer-Norm Product Sharpness Wall (`rademacher_norm_blowup_wall`):**
For every depth `L + 1` (`L : ℕ`) and every sample size `1 ≤ m ≤ 4 ^ (L + 1)`, the width-`3` ReLU
network `(rademacher_wallNetW, rademacher_wallNetV L)` computes the exact `1`-bit linear
separator `x ↦ x 0` on `(x 0, 0, 0)` (having unit margin `γ = 1` on `x 0 ∈ {-1, 1}` and zero
singleton empirical Rademacher complexity), yet has `∏ M_l = 2 ^ (L + 1)`, rendering norm-based
Rademacher bounds strictly vacuous (`> 1`). -/
theorem rademacher_norm_blowup_wall (L m : ℕ) (hm1 : 1 ≤ m) (hm4 : m ≤ 4 ^ (L + 1)) :
    rademacher_NormBlowupWitness L m := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hSqrtMPos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmPos
  refine ⟨rademacher_wallNetW_frobNorm, rademacher_wallNetV_eucNorm L, ?_,
    rademacher_wallNet_eval_eq L, ?_, ?_⟩
  · rw [rademacher_wallNetV_eucNorm L, Finset.prod_const, Finset.card_range, ← pow_succ']
  · intro xs
    unfold empRademacher
    simp only [Finset.sup'_singleton, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hInner : ∑ i : Fin m, ∑ σ : Fin m → Bool,
        rademacherSign (σ i) * rademacher_nnEval (fun _ => 3) rademacher_relu
          rademacher_wallNetW L (rademacher_wallNetV L) (fun j => if j = 0 then xs i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_mul, rademacher_sum_sign_zero m i, zero_mul]
    rw [hInner]
    simp
  · have hProdEq : eucNorm (rademacher_wallNetV L) *
        ∏ l ∈ Finset.range L, rademacher_rectFrobNorm (rademacher_wallNetW l) =
        (2 ^ (L + 1) : ℝ) := by
      rw [rademacher_wallNetV_eucNorm L]
      have hProd : ∏ l ∈ Finset.range L, rademacher_rectFrobNorm (rademacher_wallNetW l) =
          (2 ^ L : ℝ) := by
        rw [Finset.prod_congr rfl fun l _ => rademacher_wallNetW_frobNorm l]
        simp
      rw [hProd, pow_succ']
    rw [hProdEq]
    have hSqrtLe : Real.sqrt m ≤ (2 ^ (L + 1) : ℝ) := by
      have hmReal : (m : ℝ) ≤ (2 ^ (L + 1) : ℝ) ^ 2 := by
        have h4 : (4 ^ (L + 1) : ℕ) = (2 ^ (L + 1)) ^ 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
        exact_mod_cast (hm4.trans_eq h4)
      have h1 := Real.sqrt_le_sqrt hmReal
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hRatioGe1 : 1 ≤ (2 ^ (L + 1) : ℝ) / Real.sqrt m :=
      (one_le_div hSqrtMPos).mpr hSqrtLe
    have hSqrtLGe1 : 1 ≤ Real.sqrt ((L + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos L)
    have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hFactorGt1 : 1 < (1 + Real.sqrt (2 * Real.log 2)) * Real.sqrt ((L + 1 : ℕ) : ℝ) := by
      have h1 : 1 < 1 + Real.sqrt (2 * Real.log 2) := by linarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.log 2)]
      nlinarith
    have hEq : (1 + Real.sqrt (2 * Real.log 2)) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
        (2 ^ (L + 1) : ℝ) * 1 / Real.sqrt m =
        ((1 + Real.sqrt (2 * Real.log 2)) * Real.sqrt ((L + 1 : ℕ) : ℝ)) *
          ((2 ^ (L + 1) : ℝ) / Real.sqrt m) := by ring
    rw [hEq]
    nlinarith

end StatisticalLearningBounds.WidthFreeRademacherAndCovering
