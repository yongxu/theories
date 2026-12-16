import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Deep Linear Network Layer Balance Conservation & Depth-2 Exponential Mode Separation (`StatisticalLearningBounds.DeepMatrixBalanceAndRank`)

Formalizes the Du–Hu–Lee (NeurIPS 2018) / Arora–Cohen–Golowich–Hazan (ICLR 2019) /
Saxe–McClelland–Ganguli (ICLR 2014) continuous-time implicit-bias laws for deep linear networks:

## Main Results

1. **Exact Layerwise Balance Conservation (`deepMat_layer_balance_deriv_zero`, `deepMat_layer_balance_conserved`):**
   - For a depth-`(L + 1)` linear network `P(t) = W_L(t) ⋯ W_0(t)` evolving under continuous-time
     gradient flow `dW_l/dt = -(above(l + 1)ᵀ G(t) below(l)ᵀ)` for any loss-gradient matrix `G(t)`,
     the inter-layer Gram imbalance `W_{l+1}(t)ᵀ W_{l+1}(t) - W_l(t) W_l(t)ᵀ` has zero time
     derivative at every `t` (`deepMat_layer_balance_deriv_zero`), and is therefore invariant for all
     times `t₁, t₂ : ℝ` (`deepMat_layer_balance_conserved`, integrated via `is_const_of_deriv_eq_zero`).

2. **Depth-2 Singular-Mode Logistic Trajectory & Exponential Separation (`deepMat_depth2_mode_exponential_separation`):**
   - Solves the exact balanced depth-2 gradient-flow mode ODE `σ'(t) = 2 σ(t) (s - σ(t))` on `ℝ`
     from `0 < σ(0) < s` via uniqueness (`exists_hasDerivAt_eq_slope` Gronwall argument) and closed-form
     logistic formula `s / (1 + ((s - σ₀) / σ₀) * exp(-2 s t))`.
   - For two singular values `s₁ > s₂ > 0`, proves exact exponential separation of mode odds ratios
     `(σ₁(t)/(s₁ - σ₁(t))) / (σ₂(t)/(s₂ - σ₂(t))) = C₀ * exp(2(s₁ - s₂)t) → +∞` and exponential
     decay of the residual ratio `(s₁ - σ₁(t)) / (s₂ - σ₂(t)) → 0` at rate `2(s₁ - s₂)`.
-/

namespace StatisticalLearningBounds.DeepMatrixBalanceAndRank

open Matrix
open scoped BigOperators Topology

/-! ## 1. Deep Linear Network Prefix/Suffix Products & Layer Balance Conservation -/

/-- Suffix matrix product `belowProd dims W t l = W_{l-1}(t) ⋯ W_0(t)` of shape
`dims l × dims 0`. -/
noncomputable def deepMat_belowProd (dims : ℕ → ℕ)
    (W : (l : ℕ) → ℝ → Matrix (Fin (dims (l + 1))) (Fin (dims l)) ℝ)
    (t : ℝ) : (l : ℕ) → Matrix (Fin (dims l)) (Fin (dims 0)) ℝ
  | 0 => 1
  | l + 1 => W l t * deepMat_belowProd dims W t l

/-- Prefix matrix product `aboveProd dims W L t l = W_L(t) ⋯ W_l(t)` of shape
`dims (L + 1) × dims l` (defined for `l ≤ L + 1`). -/
noncomputable def deepMat_aboveProd (dims : ℕ → ℕ)
    (W : (l : ℕ) → ℝ → Matrix (Fin (dims (l + 1))) (Fin (dims l)) ℝ)
    (L : ℕ) (t : ℝ) (l : ℕ) :
    Matrix (Fin (dims (L + 1))) (Fin (dims l)) ℝ :=
  if l ≤ L then
    deepMat_aboveProd dims W L t (l + 1) * W l t
  else if hEq : l = L + 1 then
    hEq ▸ (1 : Matrix (Fin (dims (L + 1))) (Fin (dims (L + 1))) ℝ)
  else
    0
termination_by L + 1 - l

/-- Unfolding lemma for `deepMat_aboveProd` when `l ≤ L`. -/
theorem deepMat_aboveProd_step (dims : ℕ → ℕ)
    (W : (l : ℕ) → ℝ → Matrix (Fin (dims (l + 1))) (Fin (dims l)) ℝ)
    (L : ℕ) (t : ℝ) {l : ℕ} (hl : l ≤ L) :
    deepMat_aboveProd dims W L t l = deepMat_aboveProd dims W L t (l + 1) * W l t := by
  rw [deepMat_aboveProd]
  exact if_pos hl

/-- Inter-layer Gram imbalance matrix `W_{l+1}(t)ᵀ W_{l+1}(t) - W_l(t) W_l(t)ᵀ` of shape
`dims (l + 1) × dims (l + 1)`. -/
noncomputable def deepMat_balanceMatrix (dims : ℕ → ℕ)
    (W : (l : ℕ) → ℝ → Matrix (Fin (dims (l + 1))) (Fin (dims l)) ℝ)
    (l : ℕ) (t : ℝ) : Matrix (Fin (dims (l + 1))) (Fin (dims (l + 1))) ℝ :=
  (W (l + 1) t)ᵀ * W (l + 1) t - W l t * (W l t)ᵀ

/-- Continuous-time gradient flow ODE at layer `l` and time `t`:
`dW_l/dt = - ((aboveProd (l + 1))ᵀ * G(t) * (belowProd l)ᵀ)`. -/
def deepMat_GradFlowAt (dims : ℕ → ℕ)
    (W : (l : ℕ) → ℝ → Matrix (Fin (dims (l + 1))) (Fin (dims l)) ℝ)
    (L : ℕ) (G : ℝ → Matrix (Fin (dims (L + 1))) (Fin (dims 0)) ℝ)
    (t : ℝ) (l : ℕ) : Prop :=
  ∀ (i : Fin (dims (l + 1))) (j : Fin (dims l)),
    HasDerivAt (fun s => W l s i j)
      (-(((deepMat_aboveProd dims W L t (l + 1))ᵀ * G t * (deepMat_belowProd dims W t l)ᵀ) i j)) t

/-- **Zero Derivative of Layerwise Balance (`deepMat_layer_balance_deriv_zero`):**
For any adjacent layers `l` and `l + 1` (`l + 1 ≤ L`) evolving under deep linear network gradient
flow at time `t`, every entry of `W_{l+1}ᵀ W_{l+1} - W_l W_lᵀ` has derivative `0` at `t`. -/
theorem deepMat_layer_balance_deriv_zero {dims : ℕ → ℕ}
    {W : (l : ℕ) → ℝ → Matrix (Fin (dims (l + 1))) (Fin (dims l)) ℝ}
    {L l : ℕ} {G : ℝ → Matrix (Fin (dims (L + 1))) (Fin (dims 0)) ℝ} {t : ℝ}
    (hl : l + 1 ≤ L)
    (hFlowL : deepMat_GradFlowAt dims W L G t l)
    (hFlowSucc : deepMat_GradFlowAt dims W L G t (l + 1)) :
    ∀ i j : Fin (dims (l + 1)),
      HasDerivAt (fun s => deepMat_balanceMatrix dims W l s i j) 0 t := by
  intro i j
  let A_l := deepMat_aboveProd dims W L t (l + 1)
  let A_succ := deepMat_aboveProd dims W L t (l + 2)
  let B_l := deepMat_belowProd dims W t l
  let B_succ := deepMat_belowProd dims W t (l + 1)
  let dW_l : Matrix (Fin (dims (l + 1))) (Fin (dims l)) ℝ := -(A_lᵀ * G t * B_lᵀ)
  let dW_succ : Matrix (Fin (dims (l + 2))) (Fin (dims (l + 1))) ℝ := -(A_succᵀ * G t * B_succᵀ)
  have hAboveEq : A_l = A_succ * W (l + 1) t :=
    deepMat_aboveProd_step dims W L t hl
  have hBelowEq : B_succ = W l t * B_l := rfl
  have hTerm1 : HasDerivAt (fun s => ((W (l + 1) s)ᵀ * W (l + 1) s) i j)
      ((dW_succᵀ * W (l + 1) t + (W (l + 1) t)ᵀ * dW_succ) i j) t := by
    have hSum : HasDerivAt
        (fun s => ∑ k : Fin (dims (l + 2)), W (l + 1) s k i * W (l + 1) s k j)
        (∑ k : Fin (dims (l + 2)),
          (dW_succ k i * W (l + 1) t k j + W (l + 1) t k i * dW_succ k j)) t := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      exact (hFlowSucc k i).mul (hFlowSucc k j)
    have hFunEq : (fun s => ((W (l + 1) s)ᵀ * W (l + 1) s) i j) =
        fun s => ∑ k : Fin (dims (l + 2)), W (l + 1) s k i * W (l + 1) s k j := by
      funext s
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have hDerEq : (dW_succᵀ * W (l + 1) t + (W (l + 1) t)ᵀ * dW_succ) i j =
        ∑ k : Fin (dims (l + 2)),
          (dW_succ k i * W (l + 1) t k j + W (l + 1) t k i * dW_succ k j) := by
      simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
    rw [hFunEq, hDerEq]
    exact hSum
  have hTerm2 : HasDerivAt (fun s => (W l s * (W l s)ᵀ) i j)
      ((dW_l * (W l t)ᵀ + W l t * dW_lᵀ) i j) t := by
    have hSum : HasDerivAt
        (fun s => ∑ k : Fin (dims l), W l s i k * W l s j k)
        (∑ k : Fin (dims l), (dW_l i k * W l t j k + W l t i k * dW_l j k)) t := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      exact (hFlowL i k).mul (hFlowL j k)
    have hFunEq : (fun s => (W l s * (W l s)ᵀ) i j) =
        fun s => ∑ k : Fin (dims l), W l s i k * W l s j k := by
      funext s
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have hDerEq : (dW_l * (W l t)ᵀ + W l t * dW_lᵀ) i j =
        ∑ k : Fin (dims l), (dW_l i k * W l t j k + W l t i k * dW_l j k) := by
      simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
    rw [hFunEq, hDerEq]
    exact hSum
  have hCancel1 : dW_succᵀ * W (l + 1) t = W l t * dW_lᵀ := by
    dsimp only [dW_succ, dW_l]
    rw [Matrix.transpose_neg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
    congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
    rw [hAboveEq, hBelowEq]
    simp only [Matrix.mul_assoc]
  have hCancel2 : (W (l + 1) t)ᵀ * dW_succ = dW_l * (W l t)ᵀ := by
    dsimp only [dW_succ, dW_l]
    rw [Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    rw [hAboveEq, hBelowEq, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hDiff : HasDerivAt (fun s => deepMat_balanceMatrix dims W l s i j)
      (((dW_succᵀ * W (l + 1) t + (W (l + 1) t)ᵀ * dW_succ) -
        (dW_l * (W l t)ᵀ + W l t * dW_lᵀ)) i j) t := by
    convert hTerm1.sub hTerm2 using 1
  have hZeroMat : (dW_succᵀ * W (l + 1) t + (W (l + 1) t)ᵀ * dW_succ) -
      (dW_l * (W l t)ᵀ + W l t * dW_lᵀ) = 0 := by
    rw [hCancel1, hCancel2, add_comm (W l t * dW_lᵀ) (dW_l * (W l t)ᵀ), sub_self]
  rw [hZeroMat] at hDiff
  exact hDiff

/-- **Layerwise Balance Conservation (`deepMat_layer_balance_conserved`):**
Integrating `deepMat_layer_balance_deriv_zero` via `is_const_of_deriv_eq_zero`, the balance
matrix `W_{l+1}(t)ᵀ W_{l+1}(t) - W_l(t) W_l(t)ᵀ` is identically conserved across all `t₁, t₂ : ℝ`. -/
theorem deepMat_layer_balance_conserved {dims : ℕ → ℕ}
    {W : (l : ℕ) → ℝ → Matrix (Fin (dims (l + 1))) (Fin (dims l)) ℝ}
    {L l : ℕ} {G : ℝ → Matrix (Fin (dims (L + 1))) (Fin (dims 0)) ℝ}
    (hl : l + 1 ≤ L)
    (hFlowL : ∀ t : ℝ, deepMat_GradFlowAt dims W L G t l)
    (hFlowSucc : ∀ t : ℝ, deepMat_GradFlowAt dims W L G t (l + 1))
    (t₁ t₂ : ℝ) :
    deepMat_balanceMatrix dims W l t₁ = deepMat_balanceMatrix dims W l t₂ := by
  ext i j
  have hDiff : Differentiable ℝ (fun t => deepMat_balanceMatrix dims W l t i j) :=
    fun t => (deepMat_layer_balance_deriv_zero hl (hFlowL t) (hFlowSucc t) i j).differentiableAt
  have hDerivZero : ∀ t : ℝ, deriv (fun s => deepMat_balanceMatrix dims W l s i j) t = 0 :=
    fun t => (deepMat_layer_balance_deriv_zero hl (hFlowL t) (hFlowSucc t) i j).deriv
  exact is_const_of_deriv_eq_zero hDiff hDerivZero t₁ t₂

/-! ## 2. Depth-2 Singular-Mode Logistic Trajectory & Exponential Separation -/

/-- Closed-form logistic trajectory `s / (1 + ((s - σ₀) / σ₀) * exp(-2 * s * t))`. -/
noncomputable def deepMat_logisticSol (s σ₀ t : ℝ) : ℝ :=
  s / (1 + ((s - σ₀) / σ₀) * Real.exp (-2 * s * t))

/-- Exact properties of `deepMat_logisticSol`: initial value, open bounds `(0, s)`, and ODE. -/
theorem deepMat_logisticSol_props {s σ₀ : ℝ} (hs : 0 < s) (h0Pos : 0 < σ₀) (h0Lt : σ₀ < s) :
    deepMat_logisticSol s σ₀ 0 = σ₀ ∧
    (∀ t : ℝ, 0 < deepMat_logisticSol s σ₀ t ∧ deepMat_logisticSol s σ₀ t < s) ∧
    (∀ t : ℝ, HasDerivAt (deepMat_logisticSol s σ₀)
      (2 * deepMat_logisticSol s σ₀ t * (s - deepMat_logisticSol s σ₀ t)) t) := by
  let c : ℝ := (s - σ₀) / σ₀
  have hcPos : 0 < c := div_pos (sub_pos.mpr h0Lt) h0Pos
  have hInit : deepMat_logisticSol s σ₀ 0 = σ₀ := by
    unfold deepMat_logisticSol
    simp only [mul_zero, Real.exp_zero, mul_one]
    field_simp [h0Pos.ne', hs.ne']
    ring
  have hBounds : ∀ t : ℝ, 0 < deepMat_logisticSol s σ₀ t ∧ deepMat_logisticSol s σ₀ t < s := by
    intro t
    have hDenGtOne : 1 < 1 + c * Real.exp (-2 * s * t) := by
      have hPos : 0 < c * Real.exp (-2 * s * t) := mul_pos hcPos (Real.exp_pos _)
      linarith
    have hDenPos : 0 < 1 + c * Real.exp (-2 * s * t) := by linarith
    refine ⟨div_pos hs hDenPos, ?_⟩
    exact (div_lt_iff₀ hDenPos).mpr (by nlinarith)
  have hODE : ∀ t : ℝ, HasDerivAt (deepMat_logisticSol s σ₀)
      (2 * deepMat_logisticSol s σ₀ t * (s - deepMat_logisticSol s σ₀ t)) t := by
    intro t
    let den : ℝ → ℝ := fun u => 1 + c * Real.exp (-2 * s * u)
    have hDenPos : 0 < den t := by
      have := mul_pos hcPos (Real.exp_pos (-2 * s * t))
      dsimp only [den]
      linarith
    have hExpDeriv : HasDerivAt (fun u => Real.exp (-2 * s * u)) (-2 * s * Real.exp (-2 * s * t)) t := by
      have hLin : HasDerivAt (fun u => -2 * s * u) (-2 * s) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * s)
      convert hLin.exp using 1
      ring
    have hDenDeriv : HasDerivAt den (c * (-2 * s * Real.exp (-2 * s * t))) t :=
      (hExpDeriv.const_mul c).const_add 1
    have hQuot := (hasDerivAt_const t s).div hDenDeriv hDenPos.ne'
    convert hQuot using 1
    unfold deepMat_logisticSol
    dsimp only [c, den]
    have hDenVal : 1 + (s - σ₀) / σ₀ * Real.exp (-2 * s * t) = den t := rfl
    rw [hDenVal]
    have hSub : s - s / den t = s * ((den t - 1) / den t) := by
      field_simp [hDenPos.ne']
    have hDenSub : den t - 1 = (s - σ₀) / σ₀ * Real.exp (-2 * s * t) := by
      dsimp only [den, c]
      ring
    rw [hSub, hDenSub]
    field_simp [hDenPos.ne']
    ring
  exact ⟨hInit, hBounds, hODE⟩

/-- Uniqueness of the logistic ODE `σ'(t) = 2 * σ(t) * (s - σ(t))` on all of `ℝ` via a
Mean-Value-Theorem Gronwall argument (`exists_hasDerivAt_eq_slope`). -/
theorem deepMat_logistic_eq_sol {s : ℝ} (hs : 0 < s) {σ : ℝ → ℝ}
    (h0Pos : 0 < σ 0) (h0Lt : σ 0 < s)
    (hODE : ∀ t : ℝ, HasDerivAt σ (2 * σ t * (s - σ t)) t) :
    ∀ t : ℝ, σ t = deepMat_logisticSol s (σ 0) t := by
  obtain ⟨hInit, _, hSolODE⟩ := deepMat_logisticSol_props hs h0Pos h0Lt
  let sol := deepMat_logisticSol s (σ 0)
  let D : ℝ → ℝ := fun t => σ t - sol t
  have hD0 : D 0 = 0 := by simp [D, sol, hInit]
  have hDDeriv : ∀ t : ℝ, HasDerivAt D (2 * (s - σ t - sol t) * D t) t := by
    intro t
    convert (hODE t).sub (hSolODE t) using 1
    dsimp only [D]
    ring
  have hDCont : Continuous D := continuous_iff_continuousAt.mpr fun t => (hDDeriv t).continuousAt
  have hCoefCont : Continuous (fun t => |2 * (s - σ t - sol t)|) := by
    have hσCont : Continuous σ := continuous_iff_continuousAt.mpr fun t => (hODE t).continuousAt
    have hSolCont : Continuous sol := continuous_iff_continuousAt.mpr fun t => (hSolODE t).continuousAt
    exact (((continuous_const.sub hσCont).sub hSolCont).const_mul 2).abs
  intro t
  rcases lt_trichotomy t 0 with htNeg | rfl | htPos
  · -- Case `t < 0`: Gronwall on `[t, 0]` with `exp(2 * M * u)`
    obtain ⟨M0, hM0⟩ := (isCompact_Icc.image hCoefCont).bddAbove
    let M : ℝ := max M0 0
    have hBound : ∀ u ∈ Set.Icc t 0, |2 * (s - σ u - sol u)| ≤ M := fun u hu =>
      le_trans (hM0 ⟨u, hu, rfl⟩) (le_max_left M0 0)
    let F : ℝ → ℝ := fun u => D u ^ 2 * Real.exp (2 * M * u)
    let F' : ℝ → ℝ := fun u =>
      (4 * (s - σ u - sol u) + 2 * M) * D u ^ 2 * Real.exp (2 * M * u)
    have hFDeriv : ∀ u : ℝ, HasDerivAt F (F' u) u := by
      intro u
      have hSq : HasDerivAt (fun x => D x ^ 2) (2 * D u * (2 * (s - σ u - sol u) * D u)) u := by
        convert (hDDeriv u).pow 2 using 1
        ring
      have hLin : HasDerivAt (fun x => 2 * M * x) (2 * M) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * M)
      have hExp : HasDerivAt (fun x => Real.exp (2 * M * x)) (2 * M * Real.exp (2 * M * u)) u := by
        convert hLin.exp using 1
        ring
      convert hSq.mul hExp using 1
      dsimp only [F']
      ring
    have hF0 : F 0 = 0 := by simp [F, hD0]
    have hFNonneg : 0 ≤ F t := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hFCont : ContinuousOn F (Set.Icc t 0) :=
      fun u _ => (hFDeriv u).continuousAt.continuousWithinAt
    obtain ⟨c, hcMem, hcSlope⟩ := exists_hasDerivAt_eq_slope F F' htNeg hFCont
      (fun u _ => hFDeriv u)
    have hF'c : 0 ≤ F' c := by
      dsimp only [F']
      have hcIcc : c ∈ Set.Icc t 0 := ⟨hcMem.1.le, hcMem.2.le⟩
      have hBnd := (abs_le.mp (hBound c hcIcc)).1
      have hCoef : 0 ≤ 4 * (s - σ c - sol c) + 2 * M := by linarith
      exact mul_nonneg (mul_nonneg hCoef (sq_nonneg _)) (Real.exp_pos _).le
    have hFtLeZero : F t ≤ 0 := by
      have hNum : 0 ≤ (F 0 - F t) / (0 - t) := by rw [← hcSlope]; exact hF'c
      have hPos : 0 < 0 - t := sub_pos.mpr htNeg
      have hSub : 0 ≤ F 0 - F t := by
        rw [← div_mul_cancel₀ (F 0 - F t) hPos.ne']
        exact mul_nonneg hNum hPos.le
      linarith [hF0]
    have hFtZero : F t = 0 := le_antisymm hFtLeZero hFNonneg
    have hDtZero : D t = 0 := by
      rcases mul_eq_zero.mp hFtZero with hSq | hExp
      · exact sq_eq_zero_iff.mp hSq
      · exact absurd hExp (Real.exp_pos _).ne'
    exact sub_eq_zero.mp hDtZero
  · exact hInit.symm
  · -- Case `0 < t`: Gronwall on `[0, t]` with `exp(-2 * M * u)`
    obtain ⟨M0, hM0⟩ := (isCompact_Icc.image hCoefCont).bddAbove
    let M : ℝ := max M0 0
    have hBound : ∀ u ∈ Set.Icc 0 t, |2 * (s - σ u - sol u)| ≤ M := fun u hu =>
      le_trans (hM0 ⟨u, hu, rfl⟩) (le_max_left M0 0)
    let E : ℝ → ℝ := fun u => D u ^ 2 * Real.exp (-2 * M * u)
    let E' : ℝ → ℝ := fun u =>
      (4 * (s - σ u - sol u) - 2 * M) * D u ^ 2 * Real.exp (-2 * M * u)
    have hEDeriv : ∀ u : ℝ, HasDerivAt E (E' u) u := by
      intro u
      have hSq : HasDerivAt (fun x => D x ^ 2) (2 * D u * (2 * (s - σ u - sol u) * D u)) u := by
        convert (hDDeriv u).pow 2 using 1
        ring
      have hLin : HasDerivAt (fun x => -2 * M * x) (-2 * M) u := by
        simpa using (hasDerivAt_id u).const_mul (-2 * M)
      have hExp : HasDerivAt (fun x => Real.exp (-2 * M * x)) (-2 * M * Real.exp (-2 * M * u)) u := by
        convert hLin.exp using 1
        ring
      convert hSq.mul hExp using 1
      dsimp only [E']
      ring
    have hE0 : E 0 = 0 := by simp [E, hD0]
    have hENonneg : 0 ≤ E t := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hECont : ContinuousOn E (Set.Icc 0 t) :=
      fun u _ => (hEDeriv u).continuousAt.continuousWithinAt
    obtain ⟨c, hcMem, hcSlope⟩ := exists_hasDerivAt_eq_slope E E' htPos hECont
      (fun u _ => hEDeriv u)
    have hE'c : E' c ≤ 0 := by
      dsimp only [E']
      have hcIcc : c ∈ Set.Icc 0 t := ⟨hcMem.1.le, hcMem.2.le⟩
      have hBnd := (abs_le.mp (hBound c hcIcc)).2
      have hCoef : 4 * (s - σ c - sol c) - 2 * M ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hCoef (sq_nonneg _)) (Real.exp_pos _).le
    have hEtLeZero : E t ≤ 0 := by
      have hNum : (E t - E 0) / (t - 0) ≤ 0 := by rw [← hcSlope]; exact hE'c
      rw [sub_zero] at hNum
      have hSub : E t - E 0 ≤ 0 := by
        rw [← div_mul_cancel₀ (E t - E 0) htPos.ne']
        exact mul_nonpos_of_nonpos_of_nonneg hNum htPos.le
      linarith [hE0]
    have hEtZero : E t = 0 := le_antisymm hEtLeZero hENonneg
    have hDtZero : D t = 0 := by
      rcases mul_eq_zero.mp hEtZero with hSq | hExp
      · exact sq_eq_zero_iff.mp hSq
      · exact absurd hExp (Real.exp_pos _).ne'
    exact sub_eq_zero.mp hDtZero

/-- Exact odds ratio formula for a logistic trajectory via `is_const_of_deriv_eq_zero`. -/
theorem deepMat_logistic_odds_formula {s : ℝ} (hs : 0 < s) {σ : ℝ → ℝ}
    (h0Pos : 0 < σ 0) (h0Lt : σ 0 < s)
    (hODE : ∀ t : ℝ, HasDerivAt σ (2 * σ t * (s - σ t)) t) :
    ∀ t : ℝ, σ t / (s - σ t) = (σ 0 / (s - σ 0)) * Real.exp (2 * s * t) := by
  have hSol := deepMat_logistic_eq_sol hs h0Pos h0Lt hODE
  obtain ⟨_, hBounds, _⟩ := deepMat_logisticSol_props hs h0Pos h0Lt
  have hInBounds : ∀ t : ℝ, 0 < σ t ∧ σ t < s := fun t => by rw [hSol t]; exact hBounds t
  let f : ℝ → ℝ := fun t => (σ t / (s - σ t)) * Real.exp (-2 * s * t)
  have hfDerivZero : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hSubNe : s - σ t ≠ 0 := (sub_pos.mpr (hInBounds t).2).ne'
    have hSubDeriv : HasDerivAt (fun u => s - σ u) (-(2 * σ t * (s - σ t))) t := by
      simpa using (hasDerivAt_const t s).sub (hODE t)
    have hQ : HasDerivAt (fun u => σ u / (s - σ u))
        ((2 * σ t * (s - σ t) * (s - σ t) - σ t * (-(2 * σ t * (s - σ t)))) / (s - σ t) ^ 2) t :=
      (hODE t).div hSubDeriv hSubNe
    have hQSimp : HasDerivAt (fun u => σ u / (s - σ u)) (2 * s * (σ t / (s - σ t))) t := by
      convert hQ using 1
      field_simp [hSubNe]
      ring
    have hLinExp : HasDerivAt (fun u => -2 * s * u) (-2 * s) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * s)
    have hExp : HasDerivAt (fun u => Real.exp (-2 * s * u)) (-2 * s * Real.exp (-2 * s * t)) t := by
      convert hLinExp.exp using 1
      ring
    convert hQSimp.mul hExp using 1
    ring
  have hfConst : ∀ t : ℝ, f t = f 0 := fun t =>
    is_const_of_deriv_eq_zero (fun u => (hfDerivZero u).differentiableAt)
      (fun u => (hfDerivZero u).deriv) t 0
  intro t
  have hEq := hfConst t
  dsimp only [f] at hEq
  simp only [mul_zero, Real.exp_zero, mul_one] at hEq
  calc σ t / (s - σ t)
      = (σ t / (s - σ t) * Real.exp (-2 * s * t)) * Real.exp (2 * s * t) := by
        rw [mul_assoc, ← Real.exp_add, show -2 * s * t + 2 * s * t = 0 by ring, Real.exp_zero, mul_one]
    _ = (σ 0 / (s - σ 0)) * Real.exp (2 * s * t) := by rw [hEq]

/-- **Depth-2 Mode Exponential Separation (`deepMat_depth2_mode_exponential_separation`):**
For two singular modes `s₁ > s₂ > 0` following the balanced depth-2 logistic ODE `σ'(t) = 2 σ (s - σ)`
with `0 < σ₁(0) < s₁` and `0 < σ₂(0) < s₂`:
1. The odds ratio `(σ₁(t)/(s₁ - σ₁(t))) / (σ₂(t)/(s₂ - σ₂(t)))` grows exactly as `exp(2(s₁ - s₂)t)`,
2. That odds ratio diverges to `+∞`, and
3. The residual ratio `(s₁ - σ₁(t)) / (s₂ - σ₂(t))` vanishes exponentially (`→ 0`). -/
theorem deepMat_depth2_mode_exponential_separation {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hs₁₂ : s₂ < s₁)
    {σ₁ σ₂ : ℝ → ℝ}
    (h1Pos : 0 < σ₁ 0) (h1Lt : σ₁ 0 < s₁)
    (h2Pos : 0 < σ₂ 0) (h2Lt : σ₂ 0 < s₂)
    (hODE1 : ∀ t : ℝ, HasDerivAt σ₁ (2 * σ₁ t * (s₁ - σ₁ t)) t)
    (hODE2 : ∀ t : ℝ, HasDerivAt σ₂ (2 * σ₂ t * (s₂ - σ₂ t)) t) :
    (∀ t : ℝ, (σ₁ t / (s₁ - σ₁ t)) / (σ₂ t / (s₂ - σ₂ t)) =
      ((σ₁ 0 / (s₁ - σ₁ 0)) / (σ₂ 0 / (s₂ - σ₂ 0))) * Real.exp (2 * (s₁ - s₂) * t)) ∧
    Filter.Tendsto (fun t => (σ₁ t / (s₁ - σ₁ t)) / (σ₂ t / (s₂ - σ₂ t)))
      Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun t => (s₁ - σ₁ t) / (s₂ - σ₂ t)) Filter.atTop (𝓝 0) := by
  have hs₁ : 0 < s₁ := lt_trans hs₂ hs₁₂
  have hOdds1 := deepMat_logistic_odds_formula hs₁ h1Pos h1Lt hODE1
  have hOdds2 := deepMat_logistic_odds_formula hs₂ h2Pos h2Lt hODE2
  have hSol1 := deepMat_logistic_eq_sol hs₁ h1Pos h1Lt hODE1
  have hSol2 := deepMat_logistic_eq_sol hs₂ h2Pos h2Lt hODE2
  obtain ⟨_, hB1, _⟩ := deepMat_logisticSol_props hs₁ h1Pos h1Lt
  obtain ⟨_, hB2, _⟩ := deepMat_logisticSol_props hs₂ h2Pos h2Lt
  have hIn1 : ∀ t, 0 < σ₁ t ∧ σ₁ t < s₁ := fun t => by rw [hSol1 t]; exact hB1 t
  have hIn2 : ∀ t, 0 < σ₂ t ∧ σ₂ t < s₂ := fun t => by rw [hSol2 t]; exact hB2 t
  have hGapPos : 0 < 2 * (s₁ - s₂) := by linarith
  have hRatio : ∀ t : ℝ, (σ₁ t / (s₁ - σ₁ t)) / (σ₂ t / (s₂ - σ₂ t)) =
      ((σ₁ 0 / (s₁ - σ₁ 0)) / (σ₂ 0 / (s₂ - σ₂ 0))) * Real.exp (2 * (s₁ - s₂) * t) := by
    intro t
    rw [hOdds1 t, hOdds2 t]
    have hExpSub : Real.exp (2 * s₁ * t) / Real.exp (2 * s₂ * t) = Real.exp (2 * (s₁ - s₂) * t) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [← hExpSub]
    ring
  have hC0Pos : 0 < (σ₁ 0 / (s₁ - σ₁ 0)) / (σ₂ 0 / (s₂ - σ₂ 0)) :=
    div_pos (div_pos h1Pos (sub_pos.mpr h1Lt)) (div_pos h2Pos (sub_pos.mpr h2Lt))
  have hOddsTop : Filter.Tendsto (fun t => (σ₁ t / (s₁ - σ₁ t)) / (σ₂ t / (s₂ - σ₂ t)))
      Filter.atTop Filter.atTop := by
    have hEqFun : (fun t => (σ₁ t / (s₁ - σ₁ t)) / (σ₂ t / (s₂ - σ₂ t))) =
        fun t => ((σ₁ 0 / (s₁ - σ₁ 0)) / (σ₂ 0 / (s₂ - σ₂ 0))) * Real.exp (2 * (s₁ - s₂) * t) :=
      funext hRatio
    rw [hEqFun]
    have hArgTop : Filter.Tendsto (fun t : ℝ => 2 * (s₁ - s₂) * t) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hGapPos Filter.tendsto_id
    exact Filter.Tendsto.const_mul_atTop hC0Pos (Real.tendsto_exp_atTop.comp hArgTop)
  have hResZero : Filter.Tendsto (fun t => (s₁ - σ₁ t) / (s₂ - σ₂ t)) Filter.atTop (𝓝 0) := by
    let c₁ : ℝ := (s₁ - σ₁ 0) / σ₁ 0
    let c₂ : ℝ := (s₂ - σ₂ 0) / σ₂ 0
    have hc1Pos : 0 < c₁ := div_pos (sub_pos.mpr h1Lt) h1Pos
    have hc2Pos : 0 < c₂ := div_pos (sub_pos.mpr h2Lt) h2Pos
    have hUpperTend : Filter.Tendsto
        (fun t : ℝ => ((s₁ * c₁ * (1 + c₂)) / (s₂ * c₂)) * Real.exp (-(2 * (s₁ - s₂) * t)))
        Filter.atTop (𝓝 0) := by
      have hArgTop : Filter.Tendsto (fun t : ℝ => 2 * (s₁ - s₂) * t) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hGapPos Filter.tendsto_id
      have hNegBot : Filter.Tendsto (fun t : ℝ => -(2 * (s₁ - s₂) * t)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atBot_iff.mpr hArgTop
      have hExpZero : Filter.Tendsto (fun t : ℝ => Real.exp (-(2 * (s₁ - s₂) * t)))
          Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hNegBot
      simpa using hExpZero.const_mul ((s₁ * c₁ * (1 + c₂)) / (s₂ * c₂))
    have hNonnegEv : ∀ᶠ t : ℝ in Filter.atTop, 0 ≤ (s₁ - σ₁ t) / (s₂ - σ₂ t) :=
      Filter.Eventually.of_forall fun t =>
        div_nonneg (sub_nonneg.mpr (hIn1 t).2.le) (sub_nonneg.mpr (hIn2 t).2.le)
    have hUpperEv : ∀ᶠ t : ℝ in Filter.atTop,
        (s₁ - σ₁ t) / (s₂ - σ₂ t) ≤
          ((s₁ * c₁ * (1 + c₂)) / (s₂ * c₂)) * Real.exp (-(2 * (s₁ - s₂) * t)) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht0
      have hSub1 : s₁ - σ₁ t = s₁ * c₁ * Real.exp (-2 * s₁ * t) / (1 + c₁ * Real.exp (-2 * s₁ * t)) := by
        rw [hSol1 t]
        unfold deepMat_logisticSol
        have hDenPos : 0 < 1 + c₁ * Real.exp (-2 * s₁ * t) := by positivity
        change s₁ - s₁ / (1 + c₁ * Real.exp (-2 * s₁ * t)) =
          s₁ * c₁ * Real.exp (-2 * s₁ * t) / (1 + c₁ * Real.exp (-2 * s₁ * t))
        field_simp [hDenPos.ne']
        ring
      have hSub2 : s₂ - σ₂ t = s₂ * c₂ * Real.exp (-2 * s₂ * t) / (1 + c₂ * Real.exp (-2 * s₂ * t)) := by
        rw [hSol2 t]
        unfold deepMat_logisticSol
        have hDenPos : 0 < 1 + c₂ * Real.exp (-2 * s₂ * t) := by positivity
        change s₂ - s₂ / (1 + c₂ * Real.exp (-2 * s₂ * t)) =
          s₂ * c₂ * Real.exp (-2 * s₂ * t) / (1 + c₂ * Real.exp (-2 * s₂ * t))
        field_simp [hDenPos.ne']
        ring
      have hSub1Le : s₁ - σ₁ t ≤ s₁ * c₁ * Real.exp (-2 * s₁ * t) := by
        rw [hSub1]
        have hDenGe : 1 ≤ 1 + c₁ * Real.exp (-2 * s₁ * t) := by
          have : 0 ≤ c₁ * Real.exp (-2 * s₁ * t) := mul_nonneg hc1Pos.le (Real.exp_pos _).le
          linarith
        exact div_le_self (by positivity) hDenGe
      have hExp2LeOne : Real.exp (-2 * s₂ * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      have hDen2Le : 1 + c₂ * Real.exp (-2 * s₂ * t) ≤ 1 + c₂ := by
        nlinarith
      have hDen2Pos : 0 < 1 + c₂ * Real.exp (-2 * s₂ * t) := by positivity
      have hSub2Ge : (s₂ * c₂ / (1 + c₂)) * Real.exp (-2 * s₂ * t) ≤ s₂ - σ₂ t := by
        rw [hSub2]
        have h1 : (s₂ * c₂ * Real.exp (-2 * s₂ * t)) / (1 + c₂) ≤
            (s₂ * c₂ * Real.exp (-2 * s₂ * t)) / (1 + c₂ * Real.exp (-2 * s₂ * t)) :=
          div_le_div_of_nonneg_left (by positivity) hDen2Pos hDen2Le
        have hEqL : (s₂ * c₂ / (1 + c₂)) * Real.exp (-2 * s₂ * t) =
            (s₂ * c₂ * Real.exp (-2 * s₂ * t)) / (1 + c₂) := by ring
        rw [hEqL]
        exact h1
      have hSub2LowPos : 0 < (s₂ * c₂ / (1 + c₂)) * Real.exp (-2 * s₂ * t) := by positivity
      calc (s₁ - σ₁ t) / (s₂ - σ₂ t)
          ≤ (s₁ * c₁ * Real.exp (-2 * s₁ * t)) /
              ((s₂ * c₂ / (1 + c₂)) * Real.exp (-2 * s₂ * t)) :=
            div_le_div₀ (by positivity) hSub1Le hSub2LowPos hSub2Ge
        _ = ((s₁ * c₁ * (1 + c₂)) / (s₂ * c₂)) * Real.exp (-(2 * (s₁ - s₂) * t)) := by
            have hExpEq : Real.exp (-2 * s₁ * t) / Real.exp (-2 * s₂ * t) =
                Real.exp (-(2 * (s₁ - s₂) * t)) := by
              rw [← Real.exp_sub]
              congr 1
              ring
            rw [← hExpEq]
            field_simp [hs₂.ne', hc2Pos.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTend hNonnegEv hUpperEv
  exact ⟨hRatio, hOddsTop, hResZero⟩

end StatisticalLearningBounds.DeepMatrixBalanceAndRank
