import Becoming.FreeMass
import ProbabilisticLearning.Agnostic
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# VC Dimension, Sauer–Shelah, Rademacher Complexity, & Uniform Convergence (`StatisticalLearningBounds.VCRademacher`)

Frontier F1 Pillar A + Wall A. Machine-checked finite-sample statistical learning bounds over
Mathlib `v4.30.0-rc2` joined to `ProbabilisticLearning.Agnostic` and `Becoming.FreeMass.shattering_wall`.

## Main Results

1. **VC Dimension & Sauer–Shelah Trace Bound:**
   - `traceFamily H s`: finite set family of subsets of `Fin m` realized by `H` on `s : Fin m → X`.
   - `HasVCDimAtMost H d`: every finite sample `s : Fin m → X` has `(traceFamily H s).vcDim ≤ d`.
   - `sauer_shelah_trace_card_le`: `(traceFamily H s).card ≤ ∑ k ∈ Finset.Iic d, m.choose k`,
     derived directly from `Finset.card_le_card_shatterer` and `Finset.card_shatterer_le_sum_vcDim`.

2. **Signed Empirical Rademacher Complexity & Massart Finite Bound:**
   - `empRademacher m A hA`: uniform average over Rademacher signs `σ : Fin m → Bool` (`±1`)
     of the **signed** supremum `A.sup' hA (fun a => (∑ i, rademacherSign (σ i) * a i) / m)`.
   - `massart_finite_bound`: for `1 ≤ m`, nonempty finite `A`, and unnormalized `ℓ₂` radius `R ≥ 0`
     (`∀ a ∈ A, ∑ i, (a i)^2 ≤ R^2`), `empRademacher m A hA ≤ R * Real.sqrt (2 * Real.log A.card) / m`.

3. **VC Expected & High-Probability Uniform Convergence:**
   - `vc_expected_uniform_generalization`: for `1 ≤ m`, probability law `D` on `X × Bool`,
     `HasVCDimAtMost H d`, and any finite nonempty measurable subfamily `F ⊆ H`,
     `∫ s, F.sup' hF (fun h => risk D (zeroOneLoss h) - empRisk s (zeroOneLoss h)) ∂(draws D m) ≤
       2 * Real.sqrt (2 * Real.log (∑ k ∈ Finset.Iic d, m.choose k) / m)`.
     *Measurability & finiteness note:* Restricting the supremum to a finite (or countable)
     measurable subfamily `F` is mathematically essential; on `ω₁`, the countable-cocountable
     tail class has VC dimension `1`, yet its uncountable supremum over `H` can fail measurability
     and exhibit an unremovable generalization gap of `1`.
   - `vc_uniform_error_le`: for `1 ≤ m`, `0 < ε`, `4 * Real.exp (-(m : ℝ) * ε^2 / 2) ≤ 1`,
     `HasVCDimAtMost H d`, and finite nonempty measurable `F ⊆ H`,
     `(draws D m) {s | ∃ h ∈ F, |risk D (zeroOneLoss h) - empRisk s (zeroOneLoss h)| ≥ ε} ≤
       ENNReal.ofReal (4 * (∑ k ∈ Finset.Iic d, (2 * m).choose k : ℝ) * Real.exp (-(m : ℝ) * ε^2 / 8))`.

4. **Wall A — Infinite VC Dimension & No-Free-Lunch Shattering Wall:**
   - `univ_not_finite_vcDim`: `Set.univ : Set (ℕ → Bool)` fails `HasVCDimAtMost _ d` for every `d`.
   - `traceFamily_shatters_univ_to_freeMass_shattering_wall` & `infinite_vcDim_univ_hits_shattering_wall`:
     explicit bridge to `Becoming.FreeMass.shattering_wall`, recovering the exact `1/4` mean-risk
     and `1/7` tail-at-`1/8` no-free-lunch lower bounds on any shattered `2 * m` sample.
-/

namespace StatisticalLearningBounds.VCRademacher

open MeasureTheory ProbabilityTheory ProbabilisticLearning.Agnostic
open scoped BigOperators ENNReal
open Classical

/-! ## 1. Trace Family, VC Dimension, & Sauer–Shelah -/

/-- The finite set family of subsets of `Fin m` cut out by `H` on sample points `s : Fin m → X`. -/
noncomputable def traceFamily {X : Type*} {m : ℕ} (H : Set (X → Bool)) (s : Fin m → X) :
    Finset (Finset (Fin m)) :=
  Finset.univ.filter fun A : Finset (Fin m) => ∃ h ∈ H, ∀ i : Fin m, i ∈ A ↔ h (s i) = true

theorem mem_traceFamily_iff {X : Type*} {m : ℕ} (H : Set (X → Bool)) (s : Fin m → X)
    (A : Finset (Fin m)) :
    A ∈ traceFamily H s ↔ ∃ h ∈ H, ∀ i : Fin m, i ∈ A ↔ h (s i) = true := by
  simp [traceFamily]

/-- A hypothesis class `H` has VC dimension at most `d` when every finite restriction
`traceFamily H s` has Mathlib `Finset.vcDim` at most `d`. -/
def HasVCDimAtMost {X : Type*} (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ (m : ℕ) (s : Fin m → X), (traceFamily H s).vcDim ≤ d

/-- The Sauer–Shelah binomial sum is always at least `1` (from the `k = 0` term). -/
theorem growth_sum_pos (d m : ℕ) : 1 ≤ ∑ k ∈ Finset.Iic d, m.choose k := by
  have h0 : (0 : ℕ) ∈ Finset.Iic d := Finset.mem_Iic.mpr (Nat.zero_le d)
  have hsingle : m.choose 0 ≤ ∑ k ∈ Finset.Iic d, m.choose k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  simpa [Nat.choose_zero_right] using hsingle

/-- **Sauer–Shelah Trace Cardinality Bound:**
For any class `H` with `HasVCDimAtMost H d`, the trace on any `m`-point sample has cardinality at
most `∑ k ∈ Finset.Iic d, m.choose k`. -/
theorem sauer_shelah_trace_card_le {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hVC : HasVCDimAtMost H d) {m : ℕ} (s : Fin m → X) :
    (traceFamily H s).card ≤ ∑ k ∈ Finset.Iic d, m.choose k := by
  have h1 : (traceFamily H s).card ≤ (traceFamily H s).shatterer.card :=
    Finset.card_le_card_shatterer (traceFamily H s)
  have h2 : (traceFamily H s).shatterer.card ≤
      ∑ k ∈ Finset.Iic (traceFamily H s).vcDim, m.choose k := by
    simpa [Fintype.card_fin] using Finset.card_shatterer_le_sum_vcDim (𝒜 := traceFamily H s)
  have h3 : ∑ k ∈ Finset.Iic (traceFamily H s).vcDim, m.choose k ≤
      ∑ k ∈ Finset.Iic d, m.choose k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr (hVC m s))
      (fun _ _ _ => Nat.zero_le _)
  exact le_trans h1 (le_trans h2 h3)

/-! ## 2. Signed Empirical Rademacher Complexity & Massart Finite Bound -/

/-- Rademacher sign `±1` associated with a Boolean coin. -/
def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by
  cases b <;> norm_num [rademacherSign]

/-- Signed empirical Rademacher complexity of a finite nonempty vector family `A ⊆ ℝ^m`:
`E_σ [ sup_{a ∈ A} (1 / m) ∑ i, σ_i a_i ]` with independent uniform signs `σ_i ∈ {±1}`. -/
noncomputable def empRademacher (m : ℕ) (A : Finset (Fin m → ℝ)) (hA : A.Nonempty) : ℝ :=
  (1 / (2 ^ m : ℝ)) *
    ∑ σ : Fin m → Bool, A.sup' hA (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m)

/-- Elementary hyperbolic cosine bound `(e^x + e^{-x}) / 2 ≤ e^{x^2 / 2}` for all `x : ℝ`. -/
theorem cosh_avg_le_exp_half_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  let h : ℝ → ℝ := fun y => (y - 1) * Real.exp y + (y + 1) * Real.exp (-y)
  have hhDeriv : ∀ y : ℝ, HasDerivAt h (y * (Real.exp y - Real.exp (-y))) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => (t - 1) * Real.exp t)
        (1 * Real.exp y + (y - 1) * Real.exp y) y :=
      ((hasDerivAt_id y).sub_const 1).mul (Real.hasDerivAt_exp y)
    have h2 : HasDerivAt (fun t : ℝ => (t + 1) * Real.exp (-t))
        (1 * Real.exp (-y) + (y + 1) * (Real.exp (-y) * (-1))) y :=
      ((hasDerivAt_id y).add_const 1).mul ((hasDerivAt_id y).neg.exp)
    have hsum := h1.add h2
    convert hsum using 1
    ring
  have hhDiff : Differentiable ℝ h := fun y => (hhDeriv y).differentiableAt
  have hhMono : MonotoneOn h (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hhDiff.continuous.continuousOn
      hhDiff.differentiableOn ?_
    intro y hy
    rw [interior_Ici, Set.mem_Ioi] at hy
    rw [(hhDeriv y).deriv]
    have hexp : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
    exact mul_nonneg hy.le (sub_nonneg.mpr hexp)
  have hhNonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ h y := by
    intro y hy
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]
    exact hhMono Set.self_mem_Ici hy hy
  let g : ℝ → ℝ := fun y => y ^ 2 / 2 - Real.log ((Real.exp y + Real.exp (-y)) / 2)
  have hgPos : ∀ y : ℝ, 0 < (Real.exp y + Real.exp (-y)) / 2 := fun y => by positivity
  have hgDeriv : ∀ y : ℝ, HasDerivAt g (h y / (Real.exp y + Real.exp (-y))) y := by
    intro y
    have hp1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 * y ^ (2 - 1)) / 2) y :=
      (hasDerivAt_pow 2 y).div_const 2
    have hnum : HasDerivAt (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2)
        ((Real.exp y + Real.exp (-y) * (-1)) / 2) y :=
      ((Real.hasDerivAt_exp y).add ((hasDerivAt_id y).neg.exp)).div_const 2
    have hlog := hnum.log (hgPos y).ne'
    have hsub := hp1.sub hlog
    convert hsub using 1
    have hden : Real.exp y + Real.exp (-y) ≠ 0 := by positivity
    dsimp only [h]
    field_simp [hden]
    ring
  have hgDiff : Differentiable ℝ g := fun y => (hgDeriv y).differentiableAt
  have hgMono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hgDiff.continuous.continuousOn
      hgDiff.differentiableOn ?_
    intro y hy
    rw [interior_Ici, Set.mem_Ioi] at hy
    rw [(hgDeriv y).deriv]
    exact div_nonneg (hhNonneg y hy.le) (by positivity)
  have hgNonneg : ∀ y : ℝ, 0 ≤ g y := by
    intro y
    have h0 : g 0 = 0 := by
      dsimp only [g]
      norm_num
    rcases le_total 0 y with hy | hy
    · rw [← h0]
      exact hgMono Set.self_mem_Ici hy hy
    · have hsym : g y = g (-y) := by
        dsimp only [g]
        rw [neg_sq, neg_neg, add_comm (Real.exp y) (Real.exp (-y))]
      rw [hsym, ← h0]
      exact hgMono Set.self_mem_Ici (neg_nonneg.mpr hy) (neg_nonneg.mpr hy)
  have hlogLe : Real.log ((Real.exp x + Real.exp (-x)) / 2) ≤ x ^ 2 / 2 := by
    have := hgNonneg x
    dsimp only [g] at this
    linarith
  have hexpLe := Real.exp_le_exp.mpr hlogLe
  rwa [Real.exp_log (hgPos x)] at hexpLe

/-- Explicit equivalence splitting `Fin (m + 1) → Bool` into head bit and tail signs. -/
def consBoolEquiv (m : ℕ) : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun σ := (σ 0, fun i => σ i.succ)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv σ := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp

/-- Exact Rademacher MGF upper bound: `E_σ [exp (t ∑ σ_i a_i)] ≤ exp (t^2 ∑ a_i^2 / 2)`. -/
theorem rademacher_mgf_le : ∀ (m : ℕ) (a : Fin m → ℝ) (t : ℝ),
    (1 / (2 ^ m : ℝ)) *
      ∑ σ : Fin m → Bool, Real.exp (t * ∑ i : Fin m, rademacherSign (σ i) * a i) ≤
      Real.exp (t ^ 2 * (∑ i : Fin m, (a i) ^ 2) / 2)
  | 0, _, _ => by
      simp
  | m + 1, a, t => by
      let aTail : Fin m → ℝ := fun i => a i.succ
      have hSplit :
          (∑ σ : Fin (m + 1) → Bool, Real.exp (t * ∑ i : Fin (m + 1), rademacherSign (σ i) * a i)) =
          (Real.exp (t * a 0) + Real.exp (-(t * a 0))) *
            ∑ τ : Fin m → Bool, Real.exp (t * ∑ i : Fin m, rademacherSign (τ i) * aTail i) := by
        rw [← (consBoolEquiv m).sum_comp, Fintype.sum_prod_type]
        have hEach : ∀ b : Bool,
            ∑ τ : Fin m → Bool,
              Real.exp (t * ∑ i : Fin (m + 1), rademacherSign ((consBoolEquiv m (b, τ)) i) * a i) =
            Real.exp (t * (rademacherSign b * a 0)) *
              ∑ τ : Fin m → Bool, Real.exp (t * ∑ i : Fin m, rademacherSign (τ i) * aTail i) := by
          intro b
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Fin.sum_univ_succ]
          simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, aTail]
          rw [mul_add, Real.exp_add]
        rw [Finset.sum_congr rfl fun b _ => hEach b, Fintype.sum_bool, ← add_mul]
        congr 1
        simp [rademacherSign]
      rw [hSplit]
      have hFactor :
          (1 / (2 ^ (m + 1) : ℝ)) *
            ((Real.exp (t * a 0) + Real.exp (-(t * a 0))) *
              ∑ τ : Fin m → Bool, Real.exp (t * ∑ i : Fin m, rademacherSign (τ i) * aTail i)) =
          ((Real.exp (t * a 0) + Real.exp (-(t * a 0))) / 2) *
            ((1 / (2 ^ m : ℝ)) *
              ∑ τ : Fin m → Bool, Real.exp (t * ∑ i : Fin m, rademacherSign (τ i) * aTail i)) := by
        rw [pow_succ]
        ring
      rw [hFactor]
      have hHead := cosh_avg_le_exp_half_sq (t * a 0)
      have hTail := rademacher_mgf_le m aTail t
      have hTailNN : 0 ≤ (1 / (2 ^ m : ℝ)) *
          ∑ τ : Fin m → Bool, Real.exp (t * ∑ i : Fin m, rademacherSign (τ i) * aTail i) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      have hProd :
          ((Real.exp (t * a 0) + Real.exp (-(t * a 0))) / 2) *
            ((1 / (2 ^ m : ℝ)) *
              ∑ τ : Fin m → Bool, Real.exp (t * ∑ i : Fin m, rademacherSign (τ i) * aTail i)) ≤
          Real.exp ((t * a 0) ^ 2 / 2) * Real.exp (t ^ 2 * (∑ i : Fin m, (aTail i) ^ 2) / 2) :=
        mul_le_mul hHead hTail hTailNN (Real.exp_pos _).le
      refine le_trans hProd ?_
      rw [← Real.exp_add]
      refine le_of_eq (congrArg Real.exp ?_)
      rw [Fin.sum_univ_succ]
      dsimp only [aTail]
      ring

/-- Finite Jensen inequality for `Real.exp` over uniform Rademacher signs (via `1 + u ≤ e^u`). -/
theorem rademacher_avg_exp_ge (m : ℕ) (f : (Fin m → Bool) → ℝ) :
    Real.exp ((1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, f σ) ≤
      (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Real.exp (f σ) := by
  let μ : ℝ := (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, f σ
  have hCard : (Fintype.card (Fin m → Bool) : ℝ) = (2 ^ m : ℝ) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have h2mPos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hStep : ∑ σ : Fin m → Bool, (1 + (f σ - μ)) ≤
      ∑ σ : Fin m → Bool, Real.exp (f σ - μ) :=
    Finset.sum_le_sum fun σ _ => by linarith [Real.add_one_le_exp (f σ - μ)]
  have hLHS : ∑ σ : Fin m → Bool, (1 + (f σ - μ)) = (2 ^ m : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, hCard, mul_one]
    dsimp only [μ]
    field_simp [h2mPos.ne']
    ring
  have hRHS : ∑ σ : Fin m → Bool, Real.exp (f σ - μ) =
      (∑ σ : Fin m → Bool, Real.exp (f σ)) / Real.exp μ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => Real.exp_sub (f σ) μ
  rw [hLHS, hRHS] at hStep
  have hMul := (le_div_iff₀ (Real.exp_pos μ)).mp hStep
  have hDiv := mul_le_mul_of_nonneg_left hMul (one_div_nonneg.mpr h2mPos.le)
  have hEq : (1 / (2 ^ m : ℝ)) * ((2 ^ m : ℝ) * Real.exp μ) = Real.exp μ := by
    field_simp [h2mPos.ne']
  rw [hEq] at hDiv
  exact hDiv

/-- Involution flipping coordinate `i` of a Rademacher sign vector. -/
def flipCoordEquiv {m : ℕ} (i : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun σ := Function.update σ i (!(σ i))
  invFun σ := Function.update σ i (!(σ i))
  left_inv σ := by
    funext j
    by_cases hij : j = i
    · subst hij
      simp
    · simp [Function.update, hij]
  right_inv σ := by
    funext j
    by_cases hij : j = i
    · subst hij
      simp
    · simp [Function.update, hij]

/-- Every single Rademacher coordinate has mean zero. -/
theorem rademacher_sum_sign_zero (m : ℕ) (i : Fin m) :
    ∑ σ : Fin m → Bool, rademacherSign (σ i) = 0 := by
  have hEq : ∑ σ : Fin m → Bool, rademacherSign (σ i) =
      ∑ σ : Fin m → Bool, -rademacherSign (σ i) := by
    rw [← (flipCoordEquiv i).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [flipCoordEquiv, rademacherSign_not]
  rw [Finset.sum_neg_distrib] at hEq
  linarith

/-- Negation involution on Rademacher sign vectors. -/
def negSignEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun σ i := !(σ i)
  invFun σ i := !(σ i)
  left_inv σ := by
    funext i
    simp
  right_inv σ := by
    funext i
    simp

/-- **Massart's Finite Class Bound (`massart_finite_bound`):**
For `1 ≤ m`, nonempty finite `A ⊆ ℝ^m`, and unnormalized `ℓ₂` radius `R ≥ 0`
(`∀ a ∈ A, ∑ i, (a i)^2 ≤ R^2`), the signed empirical Rademacher complexity obeys
`empRademacher m A hA ≤ R * Real.sqrt (2 * Real.log A.card) / m`. -/
theorem massart_finite_bound {m : ℕ} (hm : 1 ≤ m) (A : Finset (Fin m → ℝ)) (hA : A.Nonempty)
    {R : ℝ} (hR : 0 ≤ R) (hRad : ∀ a ∈ A, ∑ i : Fin m, (a i) ^ 2 ≤ R ^ 2) :
    empRademacher m A hA ≤ R * Real.sqrt (2 * Real.log A.card) / m := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hCardPos : 1 ≤ A.card := Finset.one_le_card.mpr hA
  rcases eq_or_lt_of_le hCardPos with hCard1 | hCardGt1
  · obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hCard1.symm
    have hZero : empRademacher m {a₀} hA = 0 := by
      unfold empRademacher
      simp only [Finset.sup'_singleton, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have hInner : ∑ i : Fin m, ∑ σ : Fin m → Bool, rademacherSign (σ i) * a₀ i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_mul, rademacher_sum_sign_zero m i, zero_mul]
      rw [hInner]
      simp
    rw [hZero, Finset.card_singleton]
    simp
  · rcases eq_or_lt_of_le hR with rfl | hRPos
    · have hAllZero : ∀ a ∈ A, ∀ i : Fin m, a i = 0 := by
        intro a ha i
        have hSum := hRad a ha
        have hSq0 : (a i) ^ 2 ≤ 0 := by
          have hSingle : (a i) ^ 2 ≤ ∑ j : Fin m, (a j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
          linarith
        exact sq_eq_zero_iff.mp (le_antisymm hSq0 (sq_nonneg (a i)))
      have hZero : empRademacher m A hA = 0 := by
        unfold empRademacher
        have hSup : ∀ σ : Fin m → Bool,
            A.sup' hA (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m) = 0 := by
          intro σ
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le hA _ fun a ha => ?_
            have hS : ∑ i : Fin m, rademacherSign (σ i) * a i = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [hAllZero a ha i, mul_zero]
            rw [hS, zero_div]
          · obtain ⟨a₀, ha₀⟩ := hA
            have hS : (∑ i : Fin m, rademacherSign (σ i) * a₀ i) / m = 0 := by
              have hS0 : ∑ i : Fin m, rademacherSign (σ i) * a₀ i = 0 :=
                Finset.sum_eq_zero fun i _ => by rw [hAllZero a₀ ha₀ i, mul_zero]
              rw [hS0, zero_div]
            rw [← hS]
            exact Finset.le_sup' (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m) ha₀
        simp [hSup]
      rw [hZero]
      simp
    · have hLogPos : 0 < Real.log (A.card : ℝ) :=
        Real.log_pos (Nat.one_lt_cast.mpr hCardGt1)
      have hSqrtPos : 0 < Real.sqrt (2 * Real.log (A.card : ℝ)) :=
        Real.sqrt_pos.mpr (by linarith)
      let t : ℝ := Real.sqrt (2 * Real.log (A.card : ℝ)) / R
      have htPos : 0 < t := div_pos hSqrtPos hRPos
      let Z : (Fin m → Bool) → ℝ := fun σ =>
        A.sup' hA (fun a => ∑ i : Fin m, rademacherSign (σ i) * a i)
      have hPullM : empRademacher m A hA =
          ((1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Z σ) / m := by
        unfold empRademacher
        have hSupDiv : ∀ σ : Fin m → Bool,
            A.sup' hA (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m) = Z σ / m := by
          intro σ
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le hA _ fun a ha => ?_
            exact div_le_div_of_nonneg_right
              (Finset.le_sup' (fun a => ∑ i : Fin m, rademacherSign (σ i) * a i) ha) hmPos.le
          · rw [div_le_iff₀ hmPos]
            refine Finset.sup'_le hA _ fun a ha => ?_
            have hle := Finset.le_sup'
              (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m) ha
            have := mul_le_mul_of_nonneg_right hle hmPos.le
            rwa [div_mul_cancel₀ _ hmPos.ne'] at this
        rw [Finset.sum_congr rfl fun σ _ => hSupDiv σ, ← Finset.sum_div]
        ring
      have hExpBound :
          Real.exp (t * ((1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Z σ)) ≤
            (A.card : ℝ) * Real.exp (t ^ 2 * R ^ 2 / 2) := by
        have hMulAvg : t * ((1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Z σ) =
            (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, (t * Z σ) := by
          rw [← Finset.mul_sum]
          ring
        rw [hMulAvg]
        calc
          Real.exp ((1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, t * Z σ)
              ≤ (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Real.exp (t * Z σ) :=
                rademacher_avg_exp_ge m (fun σ => t * Z σ)
          _ ≤ (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool,
                ∑ a ∈ A, Real.exp (t * ∑ i : Fin m, rademacherSign (σ i) * a i) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
                obtain ⟨aStar, haStar, hAtt⟩ :=
                  Finset.exists_mem_eq_sup' hA (fun a => ∑ i : Fin m, rademacherSign (σ i) * a i)
                have hEq : Z σ = ∑ i : Fin m, rademacherSign (σ i) * aStar i := hAtt
                rw [hEq]
                exact Finset.single_le_sum
                  (f := fun a => Real.exp (t * ∑ i : Fin m, rademacherSign (σ i) * a i))
                  (fun a _ => (Real.exp_pos _).le) haStar
          _ = ∑ a ∈ A, (1 / (2 ^ m : ℝ)) *
                ∑ σ : Fin m → Bool, Real.exp (t * ∑ i : Fin m, rademacherSign (σ i) * a i) := by
                rw [Finset.sum_comm, Finset.mul_sum]
          _ ≤ ∑ _a ∈ A, Real.exp (t ^ 2 * R ^ 2 / 2) := by
                refine Finset.sum_le_sum fun a ha => ?_
                refine le_trans (rademacher_mgf_le m a t) ?_
                exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hRad a ha) (sq_nonneg t)) (by norm_num))
          _ = (A.card : ℝ) * Real.exp (t ^ 2 * R ^ 2 / 2) := by
                simp [nsmul_eq_mul]
      have hLogLe := Real.log_le_log (Real.exp_pos _) hExpBound
      rw [Real.log_exp, Real.log_mul (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hCardPos)).ne'
        (Real.exp_pos _).ne', Real.log_exp] at hLogLe
      have hDivT : (1 / (2 ^ m : ℝ)) * ∑ σ : Fin m → Bool, Z σ ≤
          Real.log (A.card : ℝ) / t + t * R ^ 2 / 2 := by
        have h1 := (le_div_iff₀ htPos).mpr (by linarith : ((1 / (2 ^ m : ℝ)) * ∑ σ, Z σ) * t ≤
          Real.log (A.card : ℝ) + t ^ 2 * R ^ 2 / 2)
        refine le_trans h1 (le_of_eq ?_)
        field_simp [htPos.ne']
      have hSimpT : Real.log (A.card : ℝ) / t + t * R ^ 2 / 2 =
          R * Real.sqrt (2 * Real.log (A.card : ℝ)) := by
        dsimp only [t]
        have hSq : Real.sqrt (2 * Real.log (A.card : ℝ)) ^ 2 = 2 * Real.log (A.card : ℝ) :=
          Real.sq_sqrt (by linarith)
        field_simp [hRPos.ne', hSqrtPos.ne']
        rw [show Real.log (A.card : ℝ) * 2 = 2 * Real.log (A.card : ℝ) by ring, hSq]
        ring
      rw [hSimpT] at hDivT
      rw [hPullM]
      exact div_le_div_of_nonneg_right hDivT hmPos.le

/-! ## 3. Symmetrization Infrastructure & Expected Uniform Generalization -/

/-- `0-1` classification loss for a Boolean hypothesis `h : X → Bool` on labeled pair `(x, y)`. -/
def zeroOneLoss {X : Type*} (h : X → Bool) (z : X × Bool) : ℝ :=
  if h z.1 = z.2 then 0 else 1

theorem zeroOneLoss_mem_Icc {X : Type*} (h : X → Bool) (z : X × Bool) :
    zeroOneLoss h z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold zeroOneLoss
  split_ifs <;> norm_num

/-- Finite nonempty supremum of measurable real functions is measurable. -/
theorem measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    (F : Finset ι) (hF : F.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ F, Measurable (f i)) :
    Measurable (fun x => F.sup' hF (fun i => f i x)) := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton i =>
      simpa using hf i (Finset.mem_singleton_self i)
  | cons i s his hs ih =>
      have hi : Measurable (f i) := hf i (Finset.mem_cons_self i s)
      have hsM : Measurable (fun x => s.sup' hs (fun j => f j x)) :=
        ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))
      have hEq : (fun x => (Finset.cons i s his).sup' (Finset.cons_nonempty his)
            (fun j => f j x)) = fun x => max (f i x) (s.sup' hs (fun j => f j x)) := by
        funext x
        exact Finset.sup'_cons hs (fun j => f j x)
      exact hEq ▸ hi.max hsM

/-- Empirical risk of a measurable function is measurable on `Fin m → Z`. -/
theorem measurable_empRisk {Z : Type*} [MeasurableSpace Z] {m : ℕ}
    {f : Z → ℝ} (hf : Measurable f) :
    Measurable (fun s : Fin m → Z => empRisk s f) := by
  unfold empRisk
  refine Measurable.div_const ?_ (m : ℝ)
  exact Finset.measurable_fun_sum Finset.univ fun i _ => hf.comp (measurable_pi_apply i)

/-- Expected empirical risk under `draws D m` equals population risk `risk D f` when `1 ≤ m`. -/
theorem integral_empRisk_eq_risk {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m) {f : Z → ℝ}
    (hf : Measurable f) (hb : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s, empRisk s f ∂(draws D m) = risk D f := by
  have hmPos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hIntCoord : ∀ i : Fin m, Integrable (fun s : Fin m → Z => f (s i)) (draws D m) := fun i =>
    Integrable.of_mem_Icc 0 1 (hf.comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun s => hb (s i))
  unfold empRisk
  rw [integral_div, integral_finsetSum Finset.univ (fun i _ => hIntCoord i)]
  have hEach : ∀ i : Fin m, ∫ s : Fin m → Z, f (s i) ∂(draws D m) = risk D f := by
    intro i
    simpa [draws, risk] using
      MeasureTheory.integral_comp_eval (μ := fun _ : Fin m => D) (i := i) hf.aestronglyMeasurable
  rw [Finset.sum_congr rfl fun i _ => hEach i]
  simp [nsmul_eq_mul, hmPos]

/-- Coordinate-wise swap involution on a pair of `m`-samples indexed by Rademacher signs `σ`. -/
noncomputable def piSwapEquiv {Z : Type*} [MeasurableSpace Z] {m : ℕ} (σ : Fin m → Bool) :
    (Fin m → Z × Z) ≃ᵐ (Fin m → Z × Z) where
  toFun w i := if σ i then w i else (w i).swap
  invFun w i := if σ i then w i else (w i).swap
  left_inv w := by
    funext i
    cases h : σ i <;> simp [h]
  right_inv w := by
    funext i
    cases h : σ i <;> simp [h]
  measurable_toFun := by
    refine measurable_pi_lambda _ fun i => ?_
    change Measurable (fun w : Fin m → Z × Z => if σ i = true then w i else (w i).swap)
    cases h : σ i
    · simpa only [Bool.false_eq_true, ↓reduceIte] using measurable_swap.comp (measurable_pi_apply i)
    · simpa only [↓reduceIte] using measurable_pi_apply i
  measurable_invFun := by
    refine measurable_pi_lambda _ fun i => ?_
    change Measurable (fun w : Fin m → Z × Z => if σ i = true then w i else (w i).swap)
    cases h : σ i
    · simpa only [Bool.false_eq_true, ↓reduceIte] using measurable_swap.comp (measurable_pi_apply i)
    · simpa only [↓reduceIte] using measurable_pi_apply i

/-- Measure-preserving coordinate-wise swap on `(Fin m → Z) × (Fin m → Z)`. -/
noncomputable def swapByEquiv {Z : Type*} [MeasurableSpace Z] {m : ℕ} (σ : Fin m → Bool) :
    ((Fin m → Z) × (Fin m → Z)) ≃ᵐ ((Fin m → Z) × (Fin m → Z)) :=
  ((MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin m)).symm.trans (piSwapEquiv σ)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin m))

theorem swapByEquiv_apply {Z : Type*} [MeasurableSpace Z] {m : ℕ} (σ : Fin m → Bool)
    (s s' : Fin m → Z) :
    swapByEquiv σ (s, s') =
      (fun i => if σ i then s i else s' i, fun i => if σ i then s' i else s i) := by
  ext i <;> cases h : σ i <;>
    simp [swapByEquiv, piSwapEquiv, MeasurableEquiv.arrowProdEquivProdArrow,
      Equiv.arrowProdEquivProdArrow, h]

theorem measurePreserving_swapByEquiv {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] {m : ℕ} (σ : Fin m → Bool) :
    MeasurePreserving (swapByEquiv σ) ((draws D m).prod (draws D m))
      ((draws D m).prod (draws D m)) := by
  have hArrow : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin m))
      (Measure.pi fun _ : Fin m => D.prod D) ((draws D m).prod (draws D m)) :=
    measurePreserving_arrowProdEquivProdArrow Z Z (Fin m) (fun _ => D) (fun _ => D)
  have hPi : MeasurePreserving (piSwapEquiv σ)
      (Measure.pi fun _ : Fin m => D.prod D) (Measure.pi fun _ : Fin m => D.prod D) := by
    refine measurePreserving_pi (fun _ : Fin m => D.prod D) (fun _ : Fin m => D.prod D)
      (f := fun i (p : Z × Z) => if σ i then p else p.swap) fun i => ?_
    cases h : σ i
    · simpa [h] using Measure.measurePreserving_swap (μ := D) (ν := D)
    · simpa [h] using MeasurePreserving.id (D.prod D)
  exact (hArrow.comp hPi).comp hArrow.symm

/-- Loss-vector image of `F` evaluated on an `m`-sample `s`. -/
noncomputable def lossImage {X : Type*} {m : ℕ} (F : Finset (X → Bool)) (s : Fin m → X × Bool) :
    Finset (Fin m → ℝ) :=
  F.image fun h i => zeroOneLoss h (s i)

/-- The number of distinct `0-1` loss vectors induced by `F ⊆ H` on `s` is at most
`(traceFamily H (Prod.fst ∘ s)).card`. -/
theorem lossImage_card_le_traceFamily {X : Type*} {m : ℕ} {H : Set (X → Bool)}
    (F : Finset (X → Bool)) (hFH : ∀ h ∈ F, h ∈ H) (s : Fin m → X × Bool) :
    (lossImage F s).card ≤ (traceFamily H (Prod.fst ∘ s)).card := by
  let fromTrace : Finset (Fin m) → (Fin m → ℝ) :=
    fun A i => if decide (i ∈ A) = (s i).2 then 0 else 1
  have hSub : lossImage F s ⊆ (traceFamily H (Prod.fst ∘ s)).image fromTrace := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨h, hhF, rfl⟩
    let A : Finset (Fin m) := Finset.univ.filter fun i => h (s i).1 = true
    have hA : A ∈ traceFamily H (Prod.fst ∘ s) := by
      rw [mem_traceFamily_iff]
      refine ⟨h, hFH h hhF, fun i => ?_⟩
      simp [A]
    refine Finset.mem_image.mpr ⟨A, hA, ?_⟩
    funext i
    dsimp only [fromTrace, zeroOneLoss]
    have hdec : decide (i ∈ A) = h (s i).1 := by
      cases hh : h (s i).1 <;> simp [A, hh]
    rw [hdec]
  exact le_trans (Finset.card_le_card hSub) Finset.card_image_le

/-- **VC Expected Uniform Generalization Bound (`vc_expected_uniform_generalization`):**
For `1 ≤ m`, probability law `D` on `X × Bool`, class `H` with `HasVCDimAtMost H d`, and any
finite nonempty measurable subfamily `F ⊆ H`, the expected uniform generalization gap satisfies
`E_S [ sup_{h ∈ F} (R(h) - R_S(h)) ] ≤ 2 √(2 log (∑_{k ≤ d} m.choose k) / m)`.

Finite/countable `F` with measurable losses is mathematically essential (on `ω₁`, the
countable-cocountable tail class has VC dimension `1` while its uncountable supremum fails
measurability and retains gap `1`). -/
theorem vc_expected_uniform_generalization {X : Type*} [MeasurableSpace (X × Bool)]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    {H : Set (X → Bool)} {d m : ℕ} (hm : 1 ≤ m) (hVC : HasVCDimAtMost H d)
    (F : Finset (X → Bool)) (hF : F.Nonempty)
    (hFH : ∀ h ∈ F, h ∈ H ∧ Measurable (zeroOneLoss h)) :
    ∫ s, F.sup' hF (fun h => risk D (zeroOneLoss h) - empRisk s (zeroOneLoss h)) ∂(draws D m) ≤
      2 * Real.sqrt (2 * Real.log (∑ k ∈ Finset.Iic d, m.choose k : ℕ) / m) := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  let P : Measure (Fin m → X × Bool) := draws D m
  let P2 : Measure ((Fin m → X × Bool) × (Fin m → X × Bool)) := P.prod P
  have hEmpRange : ∀ (h : X → Bool) (s : Fin m → X × Bool),
      empRisk s (zeroOneLoss h) ∈ Set.Icc (0 : ℝ) 1 := by
    intro h s
    unfold empRisk
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (zeroOneLoss_mem_Icc h (s i)).1) hmPos.le
    · rw [div_le_one hmPos]
      calc ∑ i : Fin m, zeroOneLoss h (s i)
          ≤ ∑ _i : Fin m, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => (zeroOneLoss_mem_Icc h (s i)).2
        _ = (m : ℝ) := by simp
  have hRiskRange : ∀ h ∈ F, risk D (zeroOneLoss h) ∈ Set.Icc (0 : ℝ) 1 := by
    intro h hh
    have hInt : Integrable (zeroOneLoss h) D :=
      Integrable.of_mem_Icc 0 1 (hFH h hh).2.aemeasurable
        (ae_of_all _ fun z => zeroOneLoss_mem_Icc h z)
    constructor
    · exact integral_nonneg fun z => (zeroOneLoss_mem_Icc h z).1
    · calc risk D (zeroOneLoss h)
          = ∫ z, zeroOneLoss h z ∂D := rfl
        _ ≤ ∫ _z, (1 : ℝ) ∂D :=
            integral_mono hInt (integrable_const 1) fun z => (zeroOneLoss_mem_Icc h z).2
        _ = 1 := by simp [integral_const]
  let gLHS : (Fin m → X × Bool) → ℝ :=
    fun s => F.sup' hF (fun h => risk D (zeroOneLoss h) - empRisk s (zeroOneLoss h))
  let gPair : ((Fin m → X × Bool) × (Fin m → X × Bool)) → ℝ :=
    fun p => F.sup' hF (fun h => empRisk p.2 (zeroOneLoss h) - empRisk p.1 (zeroOneLoss h))
  have hgLHS_meas : Measurable gLHS :=
    measurable_finset_sup' F hF _ fun h hh =>
      measurable_const.sub (measurable_empRisk (hFH h hh).2)
  have hgLHS_int : Integrable gLHS P := by
    refine Integrable.of_mem_Icc (-1) 1 hgLHS_meas.aemeasurable (ae_of_all _ fun s => ?_)
    constructor
    · obtain ⟨h₀, hh₀⟩ := hF
      have hle := Finset.le_sup' (fun h => risk D (zeroOneLoss h) - empRisk s (zeroOneLoss h)) hh₀
      linarith [(hRiskRange h₀ hh₀).1, (hEmpRange h₀ s).2]
    · refine Finset.sup'_le hF _ fun h hh => ?_
      linarith [(hRiskRange h hh).2, (hEmpRange h s).1]
  have hgPair_meas : Measurable gPair :=
    measurable_finset_sup' F hF _ fun h hh =>
      ((measurable_empRisk (hFH h hh).2).comp measurable_snd).sub
        ((measurable_empRisk (hFH h hh).2).comp measurable_fst)
  have hgPair_int : Integrable gPair P2 := by
    refine Integrable.of_mem_Icc (-1) 1 hgPair_meas.aemeasurable (ae_of_all _ fun p => ?_)
    constructor
    · obtain ⟨h₀, hh₀⟩ := hF
      have hle := Finset.le_sup'
        (fun h => empRisk p.2 (zeroOneLoss h) - empRisk p.1 (zeroOneLoss h)) hh₀
      linarith [(hEmpRange h₀ p.2).1, (hEmpRange h₀ p.1).2]
    · refine Finset.sup'_le hF _ fun h _ => ?_
      linarith [(hEmpRange h p.2).2, (hEmpRange h p.1).1]
  -- Step 1: Ghost-sample Jensen inequality `∫ gLHS dP ≤ ∫ gPair dP2`.
  have hStep1 : ∫ s, gLHS s ∂P ≤ ∫ p, gPair p ∂P2 := by
    rw [MeasureTheory.integral_prod gPair hgPair_int]
    refine integral_mono hgLHS_int hgPair_int.integral_prod_left fun s => ?_
    refine Finset.sup'_le hF _ fun h hh => ?_
    have hExp : risk D (zeroOneLoss h) - empRisk s (zeroOneLoss h) =
        ∫ s', (empRisk s' (zeroOneLoss h) - empRisk s (zeroOneLoss h)) ∂P := by
      have hIntS' : Integrable (fun s' => empRisk s' (zeroOneLoss h)) P :=
        Integrable.of_mem_Icc 0 1 (measurable_empRisk (hFH h hh).2).aemeasurable
          (ae_of_all _ fun s' => hEmpRange h s')
      rw [integral_sub hIntS' (integrable_const _),
        integral_empRisk_eq_risk D hm (hFH h hh).2 (zeroOneLoss_mem_Icc h),
        integral_const, probReal_univ, one_smul]
    rw [hExp]
    have hIntDiff : Integrable (fun s' => empRisk s' (zeroOneLoss h) - empRisk s (zeroOneLoss h)) P :=
      (Integrable.of_mem_Icc 0 1 (measurable_empRisk (hFH h hh).2).aemeasurable
        (ae_of_all _ fun s' => hEmpRange h s')).sub (integrable_const _)
    have hIntSlice : Integrable (fun s' => gPair (s, s')) P := by
      refine Integrable.of_mem_Icc (-1) 1
        (hgPair_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (ae_of_all _ fun s' => ?_)
      constructor
      · obtain ⟨h₀, hh₀⟩ := hF
        have hle := Finset.le_sup'
          (fun h' => empRisk s' (zeroOneLoss h') - empRisk s (zeroOneLoss h')) hh₀
        linarith [(hEmpRange h₀ s').1, (hEmpRange h₀ s).2]
      · refine Finset.sup'_le hF _ fun h' _ => ?_
        linarith [(hEmpRange h' s').2, (hEmpRange h' s).1]
    exact integral_mono hIntDiff hIntSlice fun s' =>
      Finset.le_sup' (fun h' => empRisk s' (zeroOneLoss h') - empRisk s (zeroOneLoss h')) hh
  -- Step 2: Symmetrization via measure-preserving coordinate swaps `swapByEquiv σ`.
  have hSwapEq : ∀ σ : Fin m → Bool, ∫ p, gPair p ∂P2 = ∫ p, gPair (swapByEquiv σ p) ∂P2 := by
    intro σ
    exact ((measurePreserving_swapByEquiv D σ).integral_comp' gPair).symm
  have hSwapInt : ∀ σ : Fin m → Bool, Integrable (fun p => gPair (swapByEquiv σ p)) P2 := by
    intro σ
    have hmp := measurePreserving_swapByEquiv D σ
    exact (hmp.integrable_comp_emb (swapByEquiv σ).measurableEmbedding).mpr hgPair_int
  let symIntegrand : ((Fin m → X × Bool) × (Fin m → X × Bool)) → ℝ :=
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
  -- Step 3: Pointwise Rademacher split + Massart + Sauer–Shelah.
  let bound : ℝ := 2 * Real.sqrt (2 * Real.log (∑ k ∈ Finset.Iic d, m.choose k : ℕ) / m)
  have hPointwise : ∀ p : (Fin m → X × Bool) × (Fin m → X × Bool),
      symIntegrand p ≤ bound := by
    intro p
    rcases p with ⟨s, s'⟩
    have hTerm : ∀ σ : Fin m → Bool,
        gPair (swapByEquiv σ (s, s')) ≤
          F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (σ i) * zeroOneLoss h (s' i)) / m) +
          F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (!(σ i)) * zeroOneLoss h (s i)) / m) := by
      intro σ
      rw [swapByEquiv_apply]
      refine Finset.sup'_le hF _ fun h hh => ?_
      have hSplitDiff :
          empRisk (fun i => if σ i then s' i else s i) (zeroOneLoss h) -
            empRisk (fun i => if σ i then s i else s' i) (zeroOneLoss h) =
          (∑ i : Fin m, rademacherSign (σ i) * zeroOneLoss h (s' i)) / m +
            (∑ i : Fin m, rademacherSign (!(σ i)) * zeroOneLoss h (s i)) / m := by
        unfold empRisk
        rw [← sub_div, ← add_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hσ : σ i <;> simp [rademacherSign, hσ] <;> ring
      rw [hSplitDiff]
      exact add_le_add
        (Finset.le_sup' (fun h' => (∑ i : Fin m, rademacherSign (σ i) * zeroOneLoss h' (s' i)) / m) hh)
        (Finset.le_sup' (fun h' => (∑ i : Fin m, rademacherSign (!(σ i)) * zeroOneLoss h' (s i)) / m) hh)
    have hAvgLe : symIntegrand (s, s') ≤
        empRademacher m (lossImage F s') (hF.image _) +
          empRademacher m (lossImage F s) (hF.image _) := by
      dsimp only [symIntegrand]
      have hSumLe :
          ∑ σ : Fin m → Bool, gPair (swapByEquiv σ (s, s')) ≤
            (∑ σ : Fin m → Bool,
              F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (σ i) * zeroOneLoss h (s' i)) / m)) +
            (∑ σ : Fin m → Bool,
              F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (!(σ i)) * zeroOneLoss h (s i)) / m)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun σ _ => hTerm σ
      have hFlip :
          ∑ σ : Fin m → Bool,
            F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (!(σ i)) * zeroOneLoss h (s i)) / m) =
          ∑ σ : Fin m → Bool,
            F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (σ i) * zeroOneLoss h (s i)) / m) :=
        (negSignEquiv m).sum_comp
          (fun σ => F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (σ i) * zeroOneLoss h (s i)) / m))
      rw [hFlip] at hSumLe
      have hImg : ∀ (u : Fin m → X × Bool) (σ : Fin m → Bool),
          F.sup' hF (fun h => (∑ i : Fin m, rademacherSign (σ i) * zeroOneLoss h (u i)) / m) =
          (lossImage F u).sup' (hF.image _)
            (fun a => (∑ i : Fin m, rademacherSign (σ i) * a i) / m) := by
        intro u σ
        unfold lossImage
        rw [Finset.sup'_image]
        rfl
      have hMul := mul_le_mul_of_nonneg_left hSumLe (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m : ℝ))
      rw [mul_add] at hMul
      refine le_trans hMul (le_of_eq ?_)
      unfold empRademacher
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun σ _ => hImg s' σ
      · congr 1; exact Finset.sum_congr rfl fun σ _ => hImg s σ
    have hEachRad : ∀ u : Fin m → X × Bool,
        empRademacher m (lossImage F u) (hF.image _) ≤
          Real.sqrt (2 * Real.log (∑ k ∈ Finset.Iic d, m.choose k : ℕ) / m) := by
      intro u
      have hNorm : ∀ a ∈ lossImage F u, ∑ i : Fin m, (a i) ^ 2 ≤ (Real.sqrt m) ^ 2 := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨h, _, rfl⟩
        rw [Real.sq_sqrt hmPos.le]
        calc ∑ i : Fin m, (zeroOneLoss h (u i)) ^ 2
            ≤ ∑ _i : Fin m, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hz := zeroOneLoss_mem_Icc h (u i)
              nlinarith [hz.1, hz.2]
          _ = (m : ℝ) := by simp
      have hMass := massart_finite_bound hm (lossImage F u) (hF.image _)
        (Real.sqrt_nonneg m) hNorm
      have hCardLe : ((lossImage F u).card : ℝ) ≤ (∑ k ∈ Finset.Iic d, m.choose k : ℕ) := by
        exact_mod_cast le_trans
          (lossImage_card_le_traceFamily F (fun h hh => (hFH h hh).1) u)
          (sauer_shelah_trace_card_le hVC (Prod.fst ∘ u))
      have hCardPos : (0 : ℝ) < ((lossImage F u).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.image _))
      have hLogLe : Real.log ((lossImage F u).card : ℝ) ≤
          Real.log ((∑ k ∈ Finset.Iic d, m.choose k : ℕ) : ℝ) :=
        Real.log_le_log hCardPos hCardLe
      have hStep : Real.sqrt m * Real.sqrt (2 * Real.log ((lossImage F u).card : ℝ)) / m ≤
          Real.sqrt m * Real.sqrt (2 * Real.log ((∑ k ∈ Finset.Iic d, m.choose k : ℕ) : ℝ)) / m :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg m))
          hmPos.le
      refine le_trans hMass (le_trans hStep (le_of_eq ?_))
      have hGrowthGe1 : (1 : ℝ) ≤ ((∑ k ∈ Finset.Iic d, m.choose k : ℕ) : ℝ) := by
        exact_mod_cast growth_sum_pos d m
      have hLogNN : 0 ≤ 2 * Real.log ((∑ k ∈ Finset.Iic d, m.choose k : ℕ) : ℝ) := by
        linarith [Real.log_nonneg hGrowthGe1]
      rw [Real.sqrt_div hLogNN]
      have hSqrtMPos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmPos
      have hSqrtSq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt hmPos.le
      field_simp [hSqrtMPos.ne', hmPos.ne']
      rw [sq, hSqrtSq, mul_comm]
    have h1 := hEachRad s'
    have h2 := hEachRad s
    dsimp only [bound]
    linarith
  have hSymInt : Integrable symIntegrand P2 :=
    (integrable_finsetSum Finset.univ (fun σ _ => hSwapInt σ)).const_mul _
  have hStep3 : ∫ p, symIntegrand p ∂P2 ≤ bound := by
    calc ∫ p, symIntegrand p ∂P2
        ≤ ∫ _p, bound ∂P2 := integral_mono hSymInt (integrable_const bound) hPointwise
      _ = bound := by simp [integral_const]
  exact le_trans hStep1 (le_trans (le_of_eq hStep2) hStep3)

/-! ## 4. High-Probability VC Uniform Convergence (`vc_uniform_error_le`) -/

/-- Two-sided Rademacher Hoeffding tail bound on `[-1, 1]`-bounded coordinates. -/
theorem rademacher_two_sided_chernoff {m : ℕ} (hm : 1 ≤ m) (δ : Fin m → ℝ)
    (hδ : ∀ i : Fin m, |δ i| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (1 / (2 ^ m : ℝ)) *
      ∑ σ : Fin m → Bool,
        (if t ≤ |(∑ i : Fin m, rademacherSign (σ i) * δ i) / m| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(m : ℝ) * t ^ 2 / 2) := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hOneSide : ∀ v : Fin m → ℝ, (∀ i : Fin m, |v i| ≤ 1) →
      (1 / (2 ^ m : ℝ)) *
        ∑ σ : Fin m → Bool,
          (if t * m ≤ ∑ i : Fin m, rademacherSign (σ i) * v i then (1 : ℝ) else 0) ≤
        Real.exp (-(m : ℝ) * t ^ 2 / 2) := by
    intro v hv
    have hSqSum : ∑ i : Fin m, (v i) ^ 2 ≤ (m : ℝ) := by
      calc ∑ i : Fin m, (v i) ^ 2
          ≤ ∑ _i : Fin m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := abs_le.mp (hv i)
            nlinarith [h1.1, h1.2]
        _ = (m : ℝ) := by simp
    have hIndLe : ∀ σ : Fin m → Bool,
        (if t * m ≤ ∑ i : Fin m, rademacherSign (σ i) * v i then (1 : ℝ) else 0) ≤
          Real.exp (-(t * (t * m))) *
            Real.exp (t * ∑ i : Fin m, rademacherSign (σ i) * v i) := by
      intro σ
      split_ifs with hge
      · rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have hmul := mul_le_mul_of_nonneg_left hge ht
        linarith
      · positivity
    calc
      (1 / (2 ^ m : ℝ)) *
          ∑ σ : Fin m → Bool,
            (if t * m ≤ ∑ i : Fin m, rademacherSign (σ i) * v i then (1 : ℝ) else 0)
          ≤ (1 / (2 ^ m : ℝ)) *
              ∑ σ : Fin m → Bool,
                Real.exp (-(t * (t * m))) *
                  Real.exp (t * ∑ i : Fin m, rademacherSign (σ i) * v i) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hIndLe σ) (by positivity)
      _ = Real.exp (-(t * (t * m))) *
            ((1 / (2 ^ m : ℝ)) *
              ∑ σ : Fin m → Bool, Real.exp (t * ∑ i : Fin m, rademacherSign (σ i) * v i)) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ Real.exp (-(t * (t * m))) * Real.exp (t ^ 2 * (∑ i : Fin m, (v i) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left (rademacher_mgf_le m v t) (Real.exp_pos _).le
      _ ≤ Real.exp (-(t * (t * m))) * Real.exp (t ^ 2 * m / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hSqSum (sq_nonneg t)) (by norm_num)))
              (Real.exp_pos _).le
      _ = Real.exp (-(m : ℝ) * t ^ 2 / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hUnion : ∀ σ : Fin m → Bool,
      (if t ≤ |(∑ i : Fin m, rademacherSign (σ i) * δ i) / m| then (1 : ℝ) else 0) ≤
        (if t * m ≤ ∑ i : Fin m, rademacherSign (σ i) * δ i then (1 : ℝ) else 0) +
        (if t * m ≤ ∑ i : Fin m, rademacherSign (σ i) * (-δ i) then (1 : ℝ) else 0) := by
    intro σ
    by_cases hAbs : t ≤ |(∑ i : Fin m, rademacherSign (σ i) * δ i) / m|
    · rw [if_pos hAbs]
      have hMul : t * m ≤ |∑ i : Fin m, rademacherSign (σ i) * δ i| := by
        rw [abs_div, abs_of_pos hmPos, le_div_iff₀ hmPos] at hAbs
        exact hAbs
      rcases le_abs.mp hMul with hPos | hNeg
      · rw [if_pos hPos]
        split_ifs <;> norm_num
      · have hNeg' : t * m ≤ ∑ i : Fin m, rademacherSign (σ i) * (-δ i) := by
          have : ∑ i : Fin m, rademacherSign (σ i) * (-δ i) =
              -(∑ i : Fin m, rademacherSign (σ i) * δ i) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          linarith
        rw [if_pos hNeg']
        split_ifs <;> norm_num
    · rw [if_neg hAbs]
      split_ifs <;> norm_num
  have hSumLe :
      (1 / (2 ^ m : ℝ)) *
        ∑ σ : Fin m → Bool,
          (if t ≤ |(∑ i : Fin m, rademacherSign (σ i) * δ i) / m| then (1 : ℝ) else 0) ≤
      ((1 / (2 ^ m : ℝ)) *
        ∑ σ : Fin m → Bool,
          (if t * m ≤ ∑ i : Fin m, rademacherSign (σ i) * δ i then (1 : ℝ) else 0)) +
      ((1 / (2 ^ m : ℝ)) *
        ∑ σ : Fin m → Bool,
          (if t * m ≤ ∑ i : Fin m, rademacherSign (σ i) * (-δ i) then (1 : ℝ) else 0)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hUnion σ) (by positivity)
  have hNegδ : ∀ i : Fin m, |-δ i| ≤ 1 := fun i => by rw [abs_neg]; exact hδ i
  linarith [hOneSide δ hδ, hOneSide (fun i => -δ i) hNegδ]

/-- Equivalence pooling two `m`-element index sets into `Fin (2 * m)`. -/
def poolEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)

/-- Pooled `2 * m`-sample concatenating `s` and `s'`. -/
def poolSample {Z : Type*} {m : ℕ} (s s' : Fin m → Z) : Fin (2 * m) → Z :=
  fun k => Sum.elim s s' ((poolEquiv m).symm k)

theorem poolSample_inl {Z : Type*} {m : ℕ} (s s' : Fin m → Z) (i : Fin m) :
    poolSample s s' (poolEquiv m (Sum.inl i)) = s i := by
  simp [poolSample]

theorem poolSample_inr {Z : Type*} {m : ℕ} (s s' : Fin m → Z) (i : Fin m) :
    poolSample s s' (poolEquiv m (Sum.inr i)) = s' i := by
  simp [poolSample]

/-- **Vapnik–Chervonenkis High-Probability Uniform Convergence (`vc_uniform_error_le`):**
Under `1 ≤ m`, `0 < ε`, `4 * exp (-m ε^2 / 2) ≤ 1`, `HasVCDimAtMost H d`, and finite nonempty
measurable `F ⊆ H`, the uniform deviation probability obeys
`(draws D m) {s | ∃ h ∈ F, |risk D (zeroOneLoss h) - empRisk s (zeroOneLoss h)| ≥ ε} ≤
  ENNReal.ofReal (4 * (∑ k ∈ Finset.Iic d, (2 * m).choose k : ℝ) * Real.exp (-(m : ℝ) * ε^2 / 8))`. -/
theorem vc_uniform_error_le {X : Type*} [MeasurableSpace (X × Bool)]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    {H : Set (X → Bool)} {d m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hLarge : 4 * Real.exp (-(m : ℝ) * ε ^ 2 / 2) ≤ 1)
    (hVC : HasVCDimAtMost H d)
    (F : Finset (X → Bool))
    (hFH : ∀ h ∈ F, h ∈ H ∧ Measurable (zeroOneLoss h)) :
    (draws D m) {s | ∃ h ∈ F, |risk D (zeroOneLoss h) - empRisk s (zeroOneLoss h)| ≥ ε} ≤
      ENNReal.ofReal
        (4 * ((∑ k ∈ Finset.Iic d, (2 * m).choose k : ℕ) : ℝ) *
          Real.exp (-(m : ℝ) * ε ^ 2 / 8)) := by
  let P : Measure (Fin m → X × Bool) := draws D m
  let P2 : Measure ((Fin m → X × Bool) × (Fin m → X × Bool)) := P.prod P
  let A : Set (Fin m → X × Bool) :=
    {s | ∃ h ∈ F, |risk D (zeroOneLoss h) - empRisk s (zeroOneLoss h)| ≥ ε}
  let B : Set ((Fin m → X × Bool) × (Fin m → X × Bool)) :=
    {p | ∃ h ∈ F, |empRisk p.1 (zeroOneLoss h) - empRisk p.2 (zeroOneLoss h)| ≥ ε / 2}
  have hA_meas : MeasurableSet A := by
    have hEq : A = ⋃ h ∈ F, {s | ε ≤ |risk D (zeroOneLoss h) - empRisk s (zeroOneLoss h)|} := by
      ext s
      simp [A]
    rw [hEq]
    refine Finset.measurableSet_biUnion F fun h hh => ?_
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_const.sub (measurable_empRisk (hFH h hh).2)))
  have hB_meas : MeasurableSet B := by
    have hEq : B = ⋃ h ∈ F,
        {p : (Fin m → X × Bool) × (Fin m → X × Bool) |
          ε / 2 ≤ |empRisk p.1 (zeroOneLoss h) - empRisk p.2 (zeroOneLoss h)|} := by
      ext p
      simp [B]
    rw [hEq]
    refine Finset.measurableSet_biUnion F fun h hh => ?_
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        (((measurable_empRisk (hFH h hh).2).comp measurable_fst).sub
          ((measurable_empRisk (hFH h hh).2).comp measurable_snd)))
  -- Step 1: Ghost-sample symmetrization `(1 / 2) * P.real A ≤ P2.real B`.
  have hSymLower : (1 / 2 : ℝ) * P.real A ≤ P2.real B := by
    have hSlice : ∀ s ∈ A, ENNReal.ofReal (1 / 2 : ℝ) ≤ P (Prod.mk s ⁻¹' B) := by
      intro s hs
      rcases hs with ⟨h, hhF, hdev⟩
      let E : Set (Fin m → X × Bool) :=
        {s' | ε / 2 ≤ |empRisk s' (zeroOneLoss h) - risk D (zeroOneLoss h)|}
      have hE_meas : MeasurableSet E :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((measurable_empRisk (hFH h hhF).2).sub measurable_const))
      have hSub : Eᶜ ⊆ Prod.mk s ⁻¹' B := by
        intro s' hs'
        have hlt : |empRisk s' (zeroOneLoss h) - risk D (zeroOneLoss h)| < ε / 2 :=
          lt_of_not_ge hs'
        refine ⟨h, hhF, ?_⟩
        change ε / 2 ≤ |empRisk s (zeroOneLoss h) - empRisk s' (zeroOneLoss h)|
        have htri : |risk D (zeroOneLoss h) - empRisk s (zeroOneLoss h)| ≤
            |risk D (zeroOneLoss h) - empRisk s' (zeroOneLoss h)| +
              |empRisk s' (zeroOneLoss h) - empRisk s (zeroOneLoss h)| :=
          abs_sub_le (risk D (zeroOneLoss h)) (empRisk s' (zeroOneLoss h)) (empRisk s (zeroOneLoss h))
        rw [abs_sub_comm (risk D (zeroOneLoss h)) (empRisk s' (zeroOneLoss h)),
          abs_sub_comm (empRisk s' (zeroOneLoss h)) (empRisk s (zeroOneLoss h))] at htri
        linarith
      have hHoeff := ProbabilisticLearning.Agnostic.error_le (m := m) D (zeroOneLoss h)
        (hFH h hhF).2 (zeroOneLoss_mem_Icc h) (by linarith : (0 : ℝ) ≤ ε / 2)
      have hExpEq : -2 * (m : ℝ) * (ε / 2) ^ 2 = -(m : ℝ) * ε ^ 2 / 2 := by ring
      rw [hExpEq] at hHoeff
      have hELeHalf : P.real E ≤ 1 / 2 := by
        change (draws D m).real E ≤ 1 / 2
        linarith
      have hCompGe : (1 / 2 : ℝ) ≤ P.real (Prod.mk s ⁻¹' B) := by
        have h1 : (1 / 2 : ℝ) ≤ P.real Eᶜ := by
          rw [probReal_compl_eq_one_sub hE_meas]
          linarith
        exact le_trans h1 (measureReal_mono hSub (measure_ne_top _ _))
      have hOfReal := ENNReal.ofReal_le_ofReal hCompGe
      rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)] at hOfReal
    have hENN : ENNReal.ofReal (1 / 2 : ℝ) * P A ≤ P2 B := by
      calc ENNReal.ofReal (1 / 2 : ℝ) * P A
          = ∫⁻ _s in A, ENNReal.ofReal (1 / 2 : ℝ) ∂P := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ s in A, P (Prod.mk s ⁻¹' B) ∂P := setLIntegral_mono_ae' hA_meas (ae_of_all _ hSlice)
        _ ≤ ∫⁻ s, P (Prod.mk s ⁻¹' B) ∂P := setLIntegral_le_lintegral A _
        _ = P2 B := (Measure.prod_apply hB_meas).symm
    have hToReal := ENNReal.toReal_mono (measure_ne_top P2 B) hENN
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hToReal
    exact hToReal
  -- Step 2: Double-sample Rademacher upper bound on `P2.real B`.
  let G2m : ℕ := ∑ k ∈ Finset.Iic d, (2 * m).choose k
  have hSymUpper : P2.real B ≤ 2 * (G2m : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
    have hMeasSwap : ∀ σ : Fin m → Bool, MeasurableSet ((swapByEquiv σ) ⁻¹' B) := fun σ =>
      (swapByEquiv σ).measurable hB_meas
    have hProbSwap : ∀ σ : Fin m → Bool, P2.real B = P2.real ((swapByEquiv σ) ⁻¹' B) := by
      intro σ
      have hEq := (measurePreserving_swapByEquiv D σ).measure_preimage hB_meas.nullMeasurableSet
      change (P2 B).toReal = (P2 ((swapByEquiv σ) ⁻¹' B)).toReal
      exact congrArg ENNReal.toReal hEq.symm
    have hIndInt : ∀ σ : Fin m → Bool,
        Integrable (fun p => ((swapByEquiv σ) ⁻¹' B).indicator (fun _ => (1 : ℝ)) p) P2 := by
      intro σ
      exact (integrable_const (1 : ℝ)).indicator (hMeasSwap σ)
    have hAvgEq : P2.real B =
        ∫ p, ((1 / (2 ^ m : ℝ)) *
          ∑ σ : Fin m → Bool, ((swapByEquiv σ) ⁻¹' B).indicator (fun _ => (1 : ℝ)) p) ∂P2 := by
      have hCard : (Fintype.card (Fin m → Bool) : ℝ) = (2 ^ m : ℝ) := by
        simp [Fintype.card_bool, Fintype.card_fin]
      have h2mPos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun σ _ => hIndInt σ)]
      have hEach : ∀ σ : Fin m → Bool,
          ∫ p, ((swapByEquiv σ) ⁻¹' B).indicator (fun _ => (1 : ℝ)) p ∂P2 = P2.real B := by
        intro σ
        rw [integral_indicator_const (1 : ℝ) (hMeasSwap σ), smul_eq_mul, mul_one, ← hProbSwap σ]
      rw [Finset.sum_congr rfl fun σ _ => hEach σ, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hCard]
      field_simp [h2mPos.ne']
    have hPointwise : ∀ p : (Fin m → X × Bool) × (Fin m → X × Bool),
        (1 / (2 ^ m : ℝ)) *
          ∑ σ : Fin m → Bool, ((swapByEquiv σ) ⁻¹' B).indicator (fun _ => (1 : ℝ)) p ≤
          2 * (G2m : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
      intro p
      rcases p with ⟨s, s'⟩
      let pooled := poolSample s s'
      let Gp : Finset (Fin (2 * m) → ℝ) := lossImage F pooled
      have hGpCard : (Gp.card : ℝ) ≤ (G2m : ℝ) := by
        exact_mod_cast le_trans
          (lossImage_card_le_traceFamily F (fun h hh => (hFH h hh).1) pooled)
          (sauer_shelah_trace_card_le hVC (Prod.fst ∘ pooled))
      let diffOf : (Fin (2 * m) → ℝ) → (Fin m → ℝ) :=
        fun v i => v (poolEquiv m (Sum.inl i)) - v (poolEquiv m (Sum.inr i))
      have hMemCover : ∀ σ : Fin m → Bool,
          ((swapByEquiv σ) ⁻¹' B).indicator (fun _ => (1 : ℝ)) (s, s') ≤
            ∑ v ∈ Gp,
              (if ε / 2 ≤ |(∑ i : Fin m, rademacherSign (σ i) * diffOf v i) / m|
                then (1 : ℝ) else 0) := by
        intro σ
        by_cases hMem : (s, s') ∈ (swapByEquiv σ) ⁻¹' B
        · rw [Set.indicator_of_mem hMem]
          have hB' : swapByEquiv σ (s, s') ∈ B := hMem
          rw [swapByEquiv_apply] at hB'
          rcases hB' with ⟨h, hhF, hdev⟩
          let v : Fin (2 * m) → ℝ := fun k => zeroOneLoss h (pooled k)
          have hvMem : v ∈ Gp := Finset.mem_image.mpr ⟨h, hhF, rfl⟩
          have hEqDiff :
              empRisk (fun i => if σ i then s i else s' i) (zeroOneLoss h) -
                empRisk (fun i => if σ i then s' i else s i) (zeroOneLoss h) =
              (∑ i : Fin m, rademacherSign (σ i) * diffOf v i) / m := by
            unfold empRisk
            rw [← sub_div, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have hl : v (poolEquiv m (Sum.inl i)) = zeroOneLoss h (s i) := by
              simp [v, pooled, poolSample_inl]
            have hr : v (poolEquiv m (Sum.inr i)) = zeroOneLoss h (s' i) := by
              simp [v, pooled, poolSample_inr]
            dsimp only [diffOf]
            rw [hl, hr]
            cases σ i <;> simp [rademacherSign]
          have hvGe : ε / 2 ≤ |(∑ i : Fin m, rademacherSign (σ i) * diffOf v i) / m| := by
            rw [← hEqDiff]
            exact hdev
          calc (1 : ℝ)
              = (if ε / 2 ≤ |(∑ i : Fin m, rademacherSign (σ i) * diffOf v i) / m|
                  then (1 : ℝ) else 0) := (if_pos hvGe).symm
            _ ≤ ∑ v' ∈ Gp,
                  (if ε / 2 ≤ |(∑ i : Fin m, rademacherSign (σ i) * diffOf v' i) / m|
                    then (1 : ℝ) else 0) :=
                Finset.single_le_sum
                  (f := fun v' =>
                    if ε / 2 ≤ |(∑ i : Fin m, rademacherSign (σ i) * diffOf v' i) / m|
                    then (1 : ℝ) else 0)
                  (fun _ _ => by dsimp only; split_ifs <;> norm_num) hvMem
        · rw [Set.indicator_of_notMem hMem]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hDiffBound : ∀ v ∈ Gp, ∀ i : Fin m, |diffOf v i| ≤ 1 := by
        intro v hv i
        rcases Finset.mem_image.mp hv with ⟨h, _, rfl⟩
        have h1 := zeroOneLoss_mem_Icc h (pooled (poolEquiv m (Sum.inl i)))
        have h2 := zeroOneLoss_mem_Icc h (pooled (poolEquiv m (Sum.inr i)))
        exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      calc
        (1 / (2 ^ m : ℝ)) *
            ∑ σ : Fin m → Bool, ((swapByEquiv σ) ⁻¹' B).indicator (fun _ => (1 : ℝ)) (s, s')
            ≤ (1 / (2 ^ m : ℝ)) *
                ∑ σ : Fin m → Bool, ∑ v ∈ Gp,
                  (if ε / 2 ≤ |(∑ i : Fin m, rademacherSign (σ i) * diffOf v i) / m|
                    then (1 : ℝ) else 0) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hMemCover σ) (by positivity)
        _ = ∑ v ∈ Gp, (1 / (2 ^ m : ℝ)) *
              ∑ σ : Fin m → Bool,
                (if ε / 2 ≤ |(∑ i : Fin m, rademacherSign (σ i) * diffOf v i) / m|
                  then (1 : ℝ) else 0) := by
              rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ _v ∈ Gp, 2 * Real.exp (-(m : ℝ) * (ε / 2) ^ 2 / 2) :=
              Finset.sum_le_sum fun v hv =>
                rademacher_two_sided_chernoff hm (diffOf v) (hDiffBound v hv) (by linarith)
        _ = (Gp.card : ℝ) * (2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              congr 2
              congr 1
              ring
        _ ≤ (G2m : ℝ) * (2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8)) :=
              mul_le_mul_of_nonneg_right hGpCard (by positivity)
        _ = 2 * (G2m : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by ring
    rw [hAvgEq]
    have hIntAvg : Integrable
        (fun p => (1 / (2 ^ m : ℝ)) *
          ∑ σ : Fin m → Bool, ((swapByEquiv σ) ⁻¹' B).indicator (fun _ => (1 : ℝ)) p) P2 :=
      (integrable_finsetSum Finset.univ (fun σ _ => hIndInt σ)).const_mul _
    calc ∫ p, ((1 / (2 ^ m : ℝ)) *
            ∑ σ : Fin m → Bool, ((swapByEquiv σ) ⁻¹' B).indicator (fun _ => (1 : ℝ)) p) ∂P2
        ≤ ∫ _p, (2 * (G2m : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 8)) ∂P2 :=
          integral_mono hIntAvg (integrable_const _) hPointwise
      _ = 2 * (G2m : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by simp [integral_const]
  have hRealBound : P.real A ≤ 4 * (G2m : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
    linarith
  have hOfReal := ENNReal.ofReal_le_ofReal hRealBound
  rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P A)] at hOfReal

/-! ## 5. Wall A — Unbounded VC Dimension & `Becoming.FreeMass.shattering_wall` Bridge -/

/-- **Wall A1 (`univ_not_finite_vcDim`):**
The unrestricted Boolean class `Set.univ : Set (ℕ → Bool)` has no finite VC dimension bound `d`. -/
theorem univ_not_finite_vcDim :
    ∀ d : ℕ, ¬ HasVCDimAtMost (Set.univ : Set (ℕ → Bool)) d := by
  intro d hVC
  let s : Fin (d + 1) → ℕ := fun i => i.val
  have hAll : traceFamily (Set.univ : Set (ℕ → Bool)) s = Finset.univ := by
    ext A
    simp only [mem_traceFamily_iff, Set.mem_univ, true_and, Finset.mem_univ, iff_true]
    refine ⟨fun n => decide (∃ i : Fin (d + 1), i.val = n ∧ i ∈ A), fun i => ?_⟩
    simp only [s, decide_eq_true_eq]
    constructor
    · intro hi
      exact ⟨i, rfl, hi⟩
    · rintro ⟨j, hj, hjA⟩
      have hEq : j = i := Fin.ext hj
      rwa [← hEq]
  have hShat : (traceFamily (Set.univ : Set (ℕ → Bool)) s).Shatters Finset.univ := by
    rw [hAll]
    exact Finset.univ_shatters
  have hCard : d + 1 ≤ (traceFamily (Set.univ : Set (ℕ → Bool)) s).vcDim := by
    simpa [Finset.card_univ, Fintype.card_fin] using hShat.card_le_vcDim
  have hLe := hVC (d + 1) s
  omega

/-- An injective `Fin n → X` sample converts to a `Becoming.Distinct` list via `List.ofFn`. -/
theorem distinct_ofFn_of_injective {X : Type} :
    ∀ {n : ℕ} {s : Fin n → X}, Function.Injective s → Becoming.Distinct (List.ofFn s)
  | 0, _, _ => trivial
  | n + 1, s, hinj => by
      rw [List.ofFn_succ]
      refine ⟨?_, distinct_ofFn_of_injective (fun i j hij => Fin.succ_injective n (hinj hij))⟩
      intro hmem
      rw [List.mem_ofFn] at hmem
      rcases hmem with ⟨i, hi⟩
      have h0 := hinj hi
      exact Fin.succ_ne_zero i h0

/-- **Wall A2 (`traceFamily_shatters_univ_to_freeMass_shattering_wall`):**
Whenever `H` shatters an injective `2 * m`-point sample `s : Fin (2 * m) → X`
(`(traceFamily H s).Shatters Finset.univ`), `Becoming.FreeMass.shattering_wall` applies directly
on `List.ofFn s`, furnishing a realizable target `f ∈ H` with mean risk at least `1/4` and
risk `≥ 1/8` on at least `1/7` of trial weight against every randomized learner. -/
theorem traceFamily_shatters_univ_to_freeMass_shattering_wall {X R : Type} [DecidableEq X]
    {H : Set (X → Bool)} {m : ℕ} {s : Fin (2 * m) → X}
    (hinj : Function.Injective s)
    (hShat : (traceFamily H s).Shatters Finset.univ)
    (coins : List R) (v : R → Nat) (coin_pos : 0 < Becoming.total coins v)
    (learn : R → List (X × Bool) → X → Bool) :
    ∃ f, f ∈ H ∧
      let xs := List.ofFn s
      let rows := Becoming.FreeMass.trials xs m coins
      let err := fun z : List (X × Unit) × R => Becoming.FreeMass.missCount xs (learn z.2) f z.1
      let W := xs.length ^ m * Becoming.total coins v
      0 < W ∧ xs.length * W ≤ 4 * Becoming.SurvivingDraws.weightedSum rows (fun z => v z.2) err ∧
      W ≤ 7 * Becoming.mass rows (fun z => v z.2) (fun z => decide (xs.length ≤ 8 * err z)) := by
  let xs : List X := List.ofFn s
  have hDist : Becoming.Distinct xs := distinct_ofFn_of_injective hinj
  have hLen : xs.length = 2 * m := List.length_ofFn
  have hTraceUniv : traceFamily H s = Finset.univ := Finset.shatters_univ.mp hShat
  have hShatFree : ∀ h : X → Bool, ∃ f, f ∈ H ∧ ∀ x ∈ xs, f x = h x := by
    intro h
    let A : Finset (Fin (2 * m)) := Finset.univ.filter fun i => h (s i) = true
    have hAmem : A ∈ traceFamily H s := by
      rw [hTraceUniv]
      exact Finset.mem_univ A
    rcases (mem_traceFamily_iff H s A).mp hAmem with ⟨f, hfH, hfAgree⟩
    refine ⟨f, hfH, fun x hx => ?_⟩
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    have hi : i ∈ A ↔ h (s i) = true := by simp [A]
    have hiff : f (s i) = true ↔ h (s i) = true := (hfAgree i).symm.trans hi
    cases hf : f (s i) <;> cases hh : h (s i) <;> simp_all
  exact Becoming.FreeMass.shattering_wall xs hDist m hLen (fun f => f ∈ H) hShatFree
    coins v coin_pos learn

/-- **Wall A3 (`infinite_vcDim_univ_hits_shattering_wall`):**
Joining `univ_not_finite_vcDim` with `Becoming.FreeMass.shattering_wall`: the unbounded-VC class
`Set.univ : Set (ℕ → Bool)` shatters `2 * m` distinct points for every `m : ℕ`, triggering the
`1/4` mean-risk and `1/7` tail-at-`1/8` no-free-lunch obstruction at every sample size `m`. -/
theorem infinite_vcDim_univ_hits_shattering_wall {R : Type} (m : ℕ)
    (coins : List R) (v : R → Nat) (coin_pos : 0 < Becoming.total coins v)
    (learn : R → List (ℕ × Bool) → ℕ → Bool) :
    (∀ d : ℕ, ¬ HasVCDimAtMost (Set.univ : Set (ℕ → Bool)) d) ∧
      ∃ f : ℕ → Bool,
        let xs := List.ofFn (fun i : Fin (2 * m) => i.val)
        let rows := Becoming.FreeMass.trials xs m coins
        let err := fun z : List (ℕ × Unit) × R => Becoming.FreeMass.missCount xs (learn z.2) f z.1
        let W := xs.length ^ m * Becoming.total coins v
        0 < W ∧ xs.length * W ≤ 4 * Becoming.SurvivingDraws.weightedSum rows (fun z => v z.2) err ∧
        W ≤ 7 * Becoming.mass rows (fun z => v z.2) (fun z => decide (xs.length ≤ 8 * err z)) := by
  let s : Fin (2 * m) → ℕ := fun i => i.val
  have hinj : Function.Injective s := fun _ _ h => Fin.ext h
  have hShat : (traceFamily (Set.univ : Set (ℕ → Bool)) s).Shatters Finset.univ := by
    have hAll : traceFamily (Set.univ : Set (ℕ → Bool)) s = Finset.univ := by
      ext A
      simp only [mem_traceFamily_iff, Set.mem_univ, true_and, Finset.mem_univ, iff_true]
      refine ⟨fun n => decide (∃ i : Fin (2 * m), i.val = n ∧ i ∈ A), fun i => ?_⟩
      simp only [s, decide_eq_true_eq]
      constructor
      · intro hi; exact ⟨i, rfl, hi⟩
      · rintro ⟨j, hj, hjA⟩; rwa [← Fin.ext hj]
    rw [hAll]
    exact Finset.univ_shatters
  obtain ⟨f, _, hWall⟩ :=
    traceFamily_shatters_univ_to_freeMass_shattering_wall hinj hShat coins v coin_pos learn
  exact ⟨univ_not_finite_vcDim, f, hWall⟩

end StatisticalLearningBounds.VCRademacher
