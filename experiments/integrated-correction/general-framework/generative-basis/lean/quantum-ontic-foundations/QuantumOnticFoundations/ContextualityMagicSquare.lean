import Becoming.Context
import Becoming.Gluing
import Becoming.LinearGluing
import Becoming.Quantum
import QuantumOperatorLayer
import OperationalSpace.Models.QuantumL3
import CausalSpaceProjection.SituationalDiscrimination

/-!
# Peres–Mermin Magic Square Contextuality (`QuantumOnticFoundations.ContextualityMagicSquare`)

Module 2 of `QuantumOnticFoundations` (`CFP6` — *Seeing the Way / Beyond Copenhagen Ontic
Foundations*). Lifts the `0`-axiom `Becoming.Square` Mermin–Peres magic square (`Becoming.Context`,
`Becoming.Gluing`, `Becoming.LinearGluing`, `Becoming.Quantum`) into the complex $4 \times 4$
operator algebra (`QuantumOperatorLayer`, `OperationalSpace.Models.QuantumL3`) and the
projection fiber-split framework (`CausalSpaceProjection.SituationalDiscrimination`,
`ProjectionAudit`), proving:

1. **Complex Hermitian Involution Lift (`msObs`, `msObs_isHermitian`, `msObs_sq_eq_one`,
   `msObs_row_commute`, `msObs_col_commute`, `msObs_line_product`):**
   Each of the nine two-qubit Pauli observables `Becoming.Square.obs c` lifts to a complex
   $4 \times 4$ Hermitian involution (`msObs c * msObs c = 1`), commuting pairwise along every row
   and column, with rows `0, 1, 2` and columns `0, 1` multiplying to `+1` and column `2` to `-1`.
2. **State-Independent Quantum Expectation $= 6$ (`msContextProd`, `peresMerminQuantumScore`,
   `peres_mermin_state_independent_six`):**
   On EVERY `DensityState (Fin 4)` (pure or mixed), the signed sum of the six context product
   expectations equals `6` identically.
3. **Noncontextual Classical Ceiling $\le 4$ & Direct `Becoming.Gluing` / `Becoming.LinearGluing`
   Bridge (`peres_mermin_no_noncontextual_assignment`, `peres_mermin_noncontextual_le_four`,
   `peres_mermin_list_mixture_le_four`, `peres_mermin_convex_mixture_le_four`,
   `magicSquare_linearGluing_not_glues`):**
   Every noncontextual `±1` assignment maps directly into `Becoming.Square.paritySystem`, where
   `Becoming.Square.lines_contradict`, `Becoming.ParitySystem.met_le`, and
   `Becoming.Square.mixture_le` force at most `5` of `6` context equations to hold (`score ≤ 4`),
   so every finite convex mixture scores `≤ 4 < 6`. Instantiates
   `Becoming.Square.paritySystem.toLinear` with `Becoming.LinearSystem.contradicts_not_glues` at
   `0` axioms whenever both `X.within = Becoming.Square.paritySystem.toLinear.within` and
   `X.Respects Becoming.Square.paritySystem.toLinear.support s`.
4. **Operational Situationality & 5-of-6 Boundary Wall (`peres_mermin_five_contexts_satisfiable`,
   `magicSquareFiveContextSplit`, `peres_mermin_operational_situational_split`):**
   Dropping ANY single line `d` admits an explicit `±1` assignment satisfying all `5` remaining
   contexts (`score = 4`), yielding a `CausalSpaceProjection.OperationalSituationSplit` /
   `ProjectionAudit.Situational` witness where the 5 remaining signed line triple-product
   expectations match identically while the 6th context splits classical (`≤ 4`) vs. quantum (`= 6`).
-/

namespace QuantumOnticFoundations

open scoped Matrix BigOperators
open QuantumOperatorLayer OperationalSpace.Models.QuantumL3
open CausalSpaceProjection ProjectionAudit

/-! ## Section 1: Lifting `Becoming.Square` Observables to Complex `4 × 4` Matrices -/

/-- Lift an integer `4 × 4` matrix from `Becoming.Square.Mat4` to `Matrix (Fin 4) (Fin 4) ℂ`. -/
def mat4ToComplex (A : Becoming.Square.Mat4) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => (A i j : ℂ)

theorem mat4ToComplex_one :
    mat4ToComplex Becoming.Square.Mat4.one = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  simp only [mat4ToComplex, Becoming.Square.Mat4.one, Matrix.one_apply]
  split_ifs <;> simp

theorem mat4ToComplex_neg (A : Becoming.Square.Mat4) :
    mat4ToComplex (Becoming.Square.Mat4.neg A) = -mat4ToComplex A := by
  ext i j
  simp [mat4ToComplex, Becoming.Square.Mat4.neg]

theorem mat4ToComplex_mul (A B : Becoming.Square.Mat4) :
    mat4ToComplex (Becoming.Square.Mat4.mul A B) = mat4ToComplex A * mat4ToComplex B := by
  ext i j
  simp only [mat4ToComplex, Becoming.Square.Mat4.mul, Matrix.mul_apply, Fin.sum_univ_four,
    Becoming.Square.q₀, Becoming.Square.q₁, Becoming.Square.q₂, Becoming.Square.q₃]
  push_cast
  ring

theorem mat4ToComplex_of_same {A B : Becoming.Square.Mat4}
    (h : Becoming.Square.Mat4.Same A B) :
    mat4ToComplex A = mat4ToComplex B := by
  ext i j
  exact congrArg Int.cast (h i j)

/-- Complex `4 × 4` observable at cell `c` of the Peres–Mermin magic square, lifted directly from
`Becoming.Square.obs`. -/
def msObs (c : Becoming.Square.Cell) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => (Becoming.Square.obs c i j : ℂ)

theorem msObs_eq_mat4ToComplex (c : Becoming.Square.Cell) :
    msObs c = mat4ToComplex (Becoming.Square.obs c) :=
  rfl

theorem msObs_int_symm : ∀ (i j : Fin 3) (a b : Fin 4),
    Becoming.Square.obs (i, j) a b = Becoming.Square.obs (i, j) b a := by
  decide

/-- Every magic-square observable is Hermitian (`(msObs c)ᴴ = msObs c`). -/
theorem msObs_isHermitian (c : Becoming.Square.Cell) : IsHermitian (msObs c) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, msObs, star_intCast]
  exact congrArg Int.cast (msObs_int_symm c.1 c.2 b a)

/-- Every magic-square observable is an involution (`msObs c * msObs c = 1`), via
`Becoming.Square.obs_sq`. -/
theorem msObs_sq_eq_one (c : Becoming.Square.Cell) : msObs c * msObs c = 1 := by
  rw [msObs_eq_mat4ToComplex, ← mat4ToComplex_mul,
    mat4ToComplex_of_same (Becoming.Square.obs_sq c.1 c.2), mat4ToComplex_one]

/-- Combined Hermitian involution certificate for `msObs c`. -/
theorem msObs_involution (c : Becoming.Square.Cell) :
    IsHermitian (msObs c) ∧ msObs c * msObs c = 1 :=
  ⟨msObs_isHermitian c, msObs_sq_eq_one c⟩

/-- Row observables commute pairwise, via `Becoming.Square.row_commute`. -/
theorem msObs_row_commute (i j j' : Fin 3) :
    msObs (i, j) * msObs (i, j') = msObs (i, j') * msObs (i, j) := by
  rw [msObs_eq_mat4ToComplex, msObs_eq_mat4ToComplex, ← mat4ToComplex_mul, ← mat4ToComplex_mul,
    mat4ToComplex_of_same (Becoming.Square.row_commute i j j')]

/-- Column observables commute pairwise, via `Becoming.Square.column_commute`. -/
theorem msObs_col_commute (j i i' : Fin 3) :
    msObs (i, j) * msObs (i', j) = msObs (i', j) * msObs (i, j) := by
  rw [msObs_eq_mat4ToComplex, msObs_eq_mat4ToComplex, ← mat4ToComplex_mul, ← mat4ToComplex_mul,
    mat4ToComplex_of_same (Becoming.Square.column_commute j i i')]

/-- Every row multiplies to `+1`, via `Becoming.Square.row_product`. -/
theorem msObs_row_product (i : Fin 3) :
    msObs (i, Becoming.Square.i0) * msObs (i, Becoming.Square.i1) *
      msObs (i, Becoming.Square.i2) = 1 := by
  rw [msObs_eq_mat4ToComplex, msObs_eq_mat4ToComplex, msObs_eq_mat4ToComplex,
    ← mat4ToComplex_mul, ← mat4ToComplex_mul]
  change mat4ToComplex (Becoming.Square.rowProduct i) = 1
  rw [mat4ToComplex_of_same (Becoming.Square.row_product i), mat4ToComplex_one]

/-- Columns `0` and `1` multiply to `+1`, and column `2` multiplies to `-1`, via
`Becoming.Square.column_product`. -/
theorem msObs_col_product (j : Fin 3) :
    msObs (Becoming.Square.i0, j) * msObs (Becoming.Square.i1, j) *
      msObs (Becoming.Square.i2, j) =
      if Nat.beq j.val 2 then (-1 : Matrix (Fin 4) (Fin 4) ℂ) else 1 := by
  rw [msObs_eq_mat4ToComplex, msObs_eq_mat4ToComplex, msObs_eq_mat4ToComplex,
    ← mat4ToComplex_mul, ← mat4ToComplex_mul]
  change mat4ToComplex (Becoming.Square.columnProduct j) = _
  rw [mat4ToComplex_of_same (Becoming.Square.column_product j)]
  by_cases h2 : Nat.beq j.val 2 = true
  · simp [h2, mat4ToComplex_neg, mat4ToComplex_one]
  · simp [h2, mat4ToComplex_one]

/-- Rows `0, 1, 2` and columns `0, 1` multiply to `+1`, and column `2` multiplies to `-1`. -/
theorem msObs_line_product :
    (∀ i : Fin 3, msObs (i, 0) * msObs (i, 1) * msObs (i, 2) = 1) ∧
    (∀ j : Fin 3, msObs (0, j) * msObs (1, j) * msObs (2, j) =
      if Nat.beq j.val 2 then (-1 : Matrix (Fin 4) (Fin 4) ℂ) else 1) :=
  ⟨fun i => msObs_row_product i, fun j => msObs_col_product j⟩

/-! ## Section 2: State-Independent Quantum Expectation `= 6` -/

/-- Product observable of row `i`. -/
noncomputable def msRowProd (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  msObs (i, Becoming.Square.i0) * msObs (i, Becoming.Square.i1) * msObs (i, Becoming.Square.i2)

/-- Product observable of column `j`. -/
noncomputable def msColProd (j : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  msObs (Becoming.Square.i0, j) * msObs (Becoming.Square.i1, j) * msObs (Becoming.Square.i2, j)

/-- The six context product observables indexed by `Becoming.Square.Line`. -/
noncomputable def msContextProd : Becoming.Square.Line → Matrix (Fin 4) (Fin 4) ℂ
  | .row i => msRowProd i
  | .column j => msColProd j

theorem msContextProd_eq_mat4ToComplex (l : Becoming.Square.Line) :
    msContextProd l = mat4ToComplex (Becoming.Square.lineProduct l) := by
  cases l with
  | row i =>
    simp [msContextProd, msRowProd, Becoming.Square.lineProduct, Becoming.Square.at_,
      msObs_eq_mat4ToComplex, mat4ToComplex_mul]
  | column j =>
    simp [msContextProd, msColProd, Becoming.Square.lineProduct, Becoming.Square.at_,
      msObs_eq_mat4ToComplex, mat4ToComplex_mul]

/-- Every context product observable equals `+1` on rows `0, 1, 2` and columns `0, 1`, and `-1`
on column `2`, via `Becoming.Square.line_product`. -/
theorem msContextProd_eq_signed_one (l : Becoming.Square.Line) :
    msContextProd l = if Becoming.Square.odd l then (-1 : Matrix (Fin 4) (Fin 4) ℂ) else 1 := by
  rw [msContextProd_eq_mat4ToComplex, mat4ToComplex_of_same (Becoming.Square.line_product l)]
  cases ho : Becoming.Square.odd l
  · simp [mat4ToComplex_one]
  · simp [mat4ToComplex_neg, mat4ToComplex_one]

theorem msContextProd_isHermitian (l : Becoming.Square.Line) :
    IsHermitian (msContextProd l) := by
  rw [msContextProd_eq_signed_one]
  cases Becoming.Square.odd l
  · exact isHermitian_one
  · exact isHermitian_one.neg

theorem msContextProd_sq_eq_one (l : Becoming.Square.Line) :
    msContextProd l * msContextProd l = 1 := by
  rw [msContextProd_eq_signed_one]
  cases Becoming.Square.odd l <;> simp

/-- Operational sign (`+1` on rows `0, 1, 2` and columns `0, 1`; `-1` on column `2`). -/
def msLineSign (l : Becoming.Square.Line) : ℝ :=
  if Becoming.Square.odd l then -1 else 1

/-- Peres–Mermin quantum score for any two-qubit density state `ρ : DensityState (Fin 4)`:
the signed sum of the six commuting-context product expectations. -/
noncomputable def peresMerminQuantumScore (ρ : DensityState (Fin 4)) : ℝ :=
  (Becoming.Square.lines.map fun l => msLineSign l * (msContextProd l * ρ.mat).trace.re).sum

theorem peresMerminQuantumScore_eq_explicit (ρ : DensityState (Fin 4)) :
    peresMerminQuantumScore ρ =
      (msContextProd (.row Becoming.Square.i0) * ρ.mat).trace.re +
      (msContextProd (.row Becoming.Square.i1) * ρ.mat).trace.re +
      (msContextProd (.row Becoming.Square.i2) * ρ.mat).trace.re +
      (msContextProd (.column Becoming.Square.i0) * ρ.mat).trace.re +
      (msContextProd (.column Becoming.Square.i1) * ρ.mat).trace.re -
      (msContextProd (.column Becoming.Square.i2) * ρ.mat).trace.re := by
  simp only [peresMerminQuantumScore, Becoming.Square.lines, msLineSign, Becoming.Square.odd,
    Becoming.Square.i0, Becoming.Square.i1, Becoming.Square.i2, List.map, List.sum_cons,
    List.sum_nil]
  norm_num
  ring

theorem quantum_context_term_eq_one (ρ : DensityState (Fin 4)) (l : Becoming.Square.Line) :
    msLineSign l * (msContextProd l * ρ.mat).trace.re = 1 := by
  rw [msContextProd_eq_signed_one]
  unfold msLineSign
  cases Becoming.Square.odd l
  · simp [ρ.trace_re]
  · simp [Matrix.trace_neg, Complex.neg_re, ρ.trace_re]

/-- **State-Independent Peres–Mermin Quantum Expectation (`peres_mermin_state_independent_six`):**
For EVERY two-qubit density state `ρ : DensityState (Fin 4)` (pure or mixed),
`peresMerminQuantumScore ρ = 6`. -/
theorem peres_mermin_state_independent_six (ρ : DensityState (Fin 4)) :
    peresMerminQuantumScore ρ = 6 := by
  unfold peresMerminQuantumScore
  simp only [Becoming.Square.lines, List.map, List.sum_cons, List.sum_nil,
    quantum_context_term_eq_one]
  norm_num

/-! ## Section 3: Noncontextual Classical Ceiling `≤ 4` & `Becoming.Gluing` / `LinearGluing` Bridge -/

/-- A noncontextual `±1` value assignment to the nine cells of the magic square. -/
def IsSignAssignment (v : Becoming.Square.Cell → Int) : Prop :=
  ∀ c : Becoming.Square.Cell, v c = 1 ∨ v c = -1

/-- Map a `±1` assignment to a `Bool` assignment (`true` represents `-1`) for `Becoming.Gluing`. -/
def assignmentToBool (v : Becoming.Square.Cell → Int) (c : Becoming.Square.Cell) : Bool :=
  decide (v c = -1)

/-- Classical product of a noncontextual `±1` assignment along line `l`. -/
def classicalLineProd (v : Becoming.Square.Cell → Int) (l : Becoming.Square.Line) : Int :=
  v (Becoming.Square.at_ l Becoming.Square.i0) *
  v (Becoming.Square.at_ l Becoming.Square.i1) *
  v (Becoming.Square.at_ l Becoming.Square.i2)

/-- Peres–Mermin classical score of a noncontextual assignment `v`: the signed sum of its six
line products. -/
def peresMerminClassicalScore (v : Becoming.Square.Cell → Int) : ℝ :=
  (Becoming.Square.lines.map fun l => msLineSign l * (classicalLineProd v l : ℝ)).sum

theorem sign_assignmentToBool {v : Becoming.Square.Cell → Int} (hv : IsSignAssignment v)
    (c : Becoming.Square.Cell) :
    v c = Becoming.Square.sign (assignmentToBool v c) := by
  unfold assignmentToBool Becoming.Square.sign
  rcases hv c with h1 | hm1
  · simp [h1]
  · simp [hm1]

theorem classicalLineProd_eq_sign_parity {v : Becoming.Square.Cell → Int}
    (hv : IsSignAssignment v) (l : Becoming.Square.Line) :
    classicalLineProd v l =
      Becoming.Square.sign (Becoming.Square.parity
        (assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i0))
        (assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i1))
        (assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i2))) := by
  unfold classicalLineProd
  rw [sign_assignmentToBool hv, sign_assignmentToBool hv, sign_assignmentToBool hv]
  cases assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i0) <;>
  cases assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i1) <;>
  cases assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i2) <;>
  rfl

theorem paritySystem_met_eq_true_iff_support (l : Becoming.Square.Line)
    (b : Becoming.Square.Cell → Bool) :
    Becoming.Square.paritySystem.met l b = true ↔ Becoming.Square.support l b := by
  rw [← Becoming.Square.support_iff l b]
  unfold Becoming.ParitySystem.met Becoming.ParitySystem.support
  cases Becoming.Square.paritySystem.value l b <;> cases Becoming.Square.paritySystem.odd l <;>
    simp [Becoming.addParity]

theorem classicalLineTerm_eq_cond {v : Becoming.Square.Cell → Int}
    (hv : IsSignAssignment v) (l : Becoming.Square.Line) :
    msLineSign l * (classicalLineProd v l : ℝ) =
      if Becoming.Square.paritySystem.met l (assignmentToBool v) then 1 else -1 := by
  rw [classicalLineProd_eq_sign_parity hv l]
  have hiff := paritySystem_met_eq_true_iff_support l (assignmentToBool v)
  unfold Becoming.Square.support at hiff
  unfold msLineSign Becoming.Square.sign
  cases hm : Becoming.Square.paritySystem.met l (assignmentToBool v)
  · have hne : Becoming.Square.parity
        (assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i0))
        (assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i1))
        (assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i2)) ≠
        Becoming.Square.odd l := by
      intro heq
      have ht := hiff.mpr heq
      rw [hm] at ht
      exact Bool.false_ne_true ht
    cases hp : Becoming.Square.parity
        (assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i0))
        (assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i1))
        (assignmentToBool v (Becoming.Square.at_ l Becoming.Square.i2)) <;>
    cases ho : Becoming.Square.odd l
    · exact absurd (hp.trans ho.symm) hne
    · simp
    · simp
    · exact absurd (hp.trans ho.symm) hne
  · have heq := hiff.mp hm
    rw [heq]
    cases Becoming.Square.odd l <;> simp

theorem list_sum_ite_one_neg_one {α : Type} (p : α → Bool) : ∀ ks : List α,
    (ks.map fun k => if p k then (1 : ℝ) else -1).sum =
      2 * (Becoming.total ks (fun k => cond (p k) 1 0) : ℝ) - (ks.length : ℝ)
  | [] => by simp [Becoming.total]
  | k :: ks => by
    have ih := list_sum_ite_one_neg_one p ks
    simp only [List.map_cons, List.sum_cons, Becoming.total, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    cases p k
    · simp only [Bool.false_eq_true, ↓reduceIte, cond_false, Nat.cast_zero, zero_add]
      linarith
    · simp only [↓reduceIte, cond_true, Nat.cast_one]
      linarith

theorem peresMerminClassicalScore_eq_met_count {v : Becoming.Square.Cell → Int}
    (hv : IsSignAssignment v) :
    peresMerminClassicalScore v =
      2 * (Becoming.total Becoming.Square.lines
        (fun l => cond (Becoming.Square.paritySystem.met l (assignmentToBool v)) 1 0) : ℝ) - 6 := by
  unfold peresMerminClassicalScore
  have hmap : (Becoming.Square.lines.map fun l => msLineSign l * (classicalLineProd v l : ℝ)) =
      Becoming.Square.lines.map fun l =>
        if Becoming.Square.paritySystem.met l (assignmentToBool v) then (1 : ℝ) else -1 :=
    List.map_congr_left fun l _ => classicalLineTerm_eq_cond hv l
  rw [hmap, list_sum_ite_one_neg_one]
  simp [Becoming.Square.lines]

/-- **Noncontextual Classical Ceiling (`peres_mermin_noncontextual_le_four`):**
Every noncontextual `±1` assignment satisfies `peresMerminClassicalScore v ≤ 4`, derived directly
from `Becoming.ParitySystem.met_le Becoming.Square.lines_contradict`. -/
theorem peres_mermin_noncontextual_le_four (v : Becoming.Square.Cell → Int)
    (hv : IsSignAssignment v) :
    peresMerminClassicalScore v ≤ 4 := by
  rw [peresMerminClassicalScore_eq_met_count hv]
  have hmet : Becoming.total Becoming.Square.lines
      (fun l => cond (Becoming.Square.paritySystem.met l (assignmentToBool v)) 1 0) + 1 ≤
      Becoming.Square.lines.length :=
    Becoming.ParitySystem.met_le Becoming.Square.lines_contradict (assignmentToBool v)
  have hlen : Becoming.Square.lines.length = 6 := rfl
  have hle5 : Becoming.total Becoming.Square.lines
      (fun l => cond (Becoming.Square.paritySystem.met l (assignmentToBool v)) 1 0) ≤ 5 := by
    omega
  have hreal : (Becoming.total Becoming.Square.lines
      (fun l => cond (Becoming.Square.paritySystem.met l (assignmentToBool v)) 1 0) : ℝ) ≤ 5 := by
    exact_mod_cast hle5
  linarith

/-- **No Noncontextual Assignment Realizes the Magic Square (`peres_mermin_no_noncontextual_assignment`):**
No `±1` assignment satisfies all six context product equations, and none achieves score `6`. -/
theorem peres_mermin_no_noncontextual_assignment :
    (¬ ∃ v : Becoming.Square.Cell → Int, IsSignAssignment v ∧
      ∀ l : Becoming.Square.Line, msLineSign l * (classicalLineProd v l : ℝ) = 1) ∧
    (∀ v : Becoming.Square.Cell → Int, IsSignAssignment v → peresMerminClassicalScore v ≠ 6) := by
  constructor
  · rintro ⟨v, hv, hall⟩
    have hscore : peresMerminClassicalScore v = 6 := by
      unfold peresMerminClassicalScore
      have hmap : (Becoming.Square.lines.map fun l => msLineSign l * (classicalLineProd v l : ℝ)) =
          Becoming.Square.lines.map fun _ => (1 : ℝ) :=
        List.map_congr_left fun l _ => hall l
      rw [hmap]
      simp [Becoming.Square.lines]
      norm_num
    linarith [peres_mermin_noncontextual_le_four v hv]
  · intro v hv h6
    linarith [peres_mermin_noncontextual_le_four v hv]

/-- **List-Mixture Classical Bound via `Becoming.Square.mixture_le`
(`peres_mermin_list_mixture_le_four`):**
Every nonempty finite list mixture of noncontextual `±1` assignments satisfies the `≤ 4` average
classical score ceiling directly via `Becoming.Square.mixture_le`. -/
theorem peres_mermin_list_mixture_le_four (mix : List (Becoming.Square.Cell → Int))
    (hne : mix ≠ []) (hsign : ∀ v ∈ mix, IsSignAssignment v) :
    (mix.map peresMerminClassicalScore).sum / (mix.length : ℝ) ≤ 4 := by
  have hmix := Becoming.Square.mixture_le (mix.map assignmentToBool)
  have hsum_eq : (mix.map peresMerminClassicalScore).sum =
      2 * (Becoming.total (mix.map assignmentToBool)
        (fun b => Becoming.total Becoming.Square.lines
          (fun l => cond (Becoming.Square.paritySystem.met l b) 1 0)) : ℝ) -
      6 * (mix.length : ℝ) := by
    clear hmix hne
    induction mix with
    | nil => simp [Becoming.total]
    | cons v vs ih =>
      have hv : IsSignAssignment v := hsign v (List.mem_cons_self)
      have hvs : ∀ u ∈ vs, IsSignAssignment u := fun u hu => hsign u (List.mem_cons_of_mem v hu)
      have ih' := ih hvs
      simp only [List.map_cons, List.sum_cons, Becoming.total, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      rw [peresMerminClassicalScore_eq_met_count hv]
      push_cast at ih' ⊢
      linarith
  have hlen_pos : (0 : ℝ) < (mix.length : ℝ) := by
    exact_mod_cast List.length_pos_of_ne_nil hne
  have hnat : Becoming.total (mix.map assignmentToBool)
      (fun b => Becoming.total Becoming.Square.lines
        (fun l => cond (Becoming.Square.paritySystem.met l b) 1 0)) + mix.length ≤
      6 * mix.length := by
    have htotal_const : Becoming.total (mix.map assignmentToBool) (fun _ => 6) = 6 * mix.length := by
      clear hmix hsum_eq hne hlen_pos hsign
      induction mix with
      | nil => simp [Becoming.total]
      | cons _ vs ih =>
        simp only [List.map_cons, Becoming.total, List.length_cons] at ih ⊢
        omega
    simpa [List.length_map, htotal_const] using hmix
  have hreal : (Becoming.total (mix.map assignmentToBool)
      (fun b => Becoming.total Becoming.Square.lines
        (fun l => cond (Becoming.Square.paritySystem.met l b) 1 0)) : ℝ) +
      (mix.length : ℝ) ≤ 6 * (mix.length : ℝ) := by
    exact_mod_cast hnat
  rw [div_le_iff₀ hlen_pos, hsum_eq]
  linarith

/-- **Convex-Mixture Classical Ceiling (`peres_mermin_convex_mixture_le_four`):**
Every finite convex mixture of noncontextual `±1` assignments scores `≤ 4 < 6`, strictly below the
state-independent quantum score `peresMerminQuantumScore ρ = 6`. -/
theorem peres_mermin_convex_mixture_le_four {κ : Type*} [Fintype κ]
    (w : κ → ℝ) (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    (v : κ → Becoming.Square.Cell → Int) (hv : ∀ k, IsSignAssignment (v k))
    (ρ : DensityState (Fin 4)) :
    ∑ k, w k * peresMerminClassicalScore (v k) ≤ 4 ∧
    ∑ k, w k * peresMerminClassicalScore (v k) < peresMerminQuantumScore ρ := by
  have hle : ∑ k, w k * peresMerminClassicalScore (v k) ≤ 4 := by
    calc
      ∑ k, w k * peresMerminClassicalScore (v k)
          ≤ ∑ k, w k * 4 := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (peres_mermin_noncontextual_le_four (v k) (hv k))
          (hw_nonneg k)
      _ = (∑ k, w k) * 4 := (Finset.sum_mul Finset.univ w 4).symm
      _ = 4 := by rw [hw_sum, one_mul]
  refine ⟨hle, ?_⟩
  rw [peres_mermin_state_independent_six ρ]
  linarith

/-- **Direct `Becoming.LinearGluing` Bridge (`magicSquare_linearGluing_not_glues`, `0` axioms):**
Any contextual realization respecting `Becoming.Square.paritySystem.toLinear` cannot glue, proved
directly via `Becoming.LinearSystem.contradicts_not_glues` with `0` axioms. -/
theorem magicSquare_linearGluing_not_glues {σ : Type}
    {X : Becoming.Contextual σ Becoming.Square.Line Becoming.Square.Cell Bool}
    (same : X.within = Becoming.Square.paritySystem.toLinear.within)
    {s : σ} (respects : X.Respects Becoming.Square.paritySystem.toLinear.support s) :
    ¬ X.Glues s :=
  Becoming.LinearSystem.contradicts_not_glues
    (Becoming.ParitySystem.toLinear_contradicts Becoming.Square.lines_contradict)
    same respects

/-- Concrete contextual world induced by `Becoming.Square.inLine`, respecting
`Becoming.Square.paritySystem.toLinear.support`. -/
def magicSquareLineWitness :
    Becoming.Contextual Unit Becoming.Square.Line Becoming.Square.Cell Bool where
  within := Becoming.Square.paritySystem.toLinear.within
  shows := fun _ l c => Becoming.Square.inLine l c

/-- The concrete `Becoming.Square.inLine` contextual world cannot glue (`0` axioms). -/
theorem magicSquare_indexed_world_not_glues : ¬ magicSquareLineWitness.Glues () :=
  magicSquare_linearGluing_not_glues rfl fun l =>
    (Becoming.Square.paritySystem.toLinear_support l (Becoming.Square.inLine l)).mpr
      ((Becoming.Square.support_iff l (Becoming.Square.inLine l)).mpr
        (Becoming.Square.inLine_support l))

/-! ## Section 4: Operational Situationality & 5-of-6 Boundary Wall -/

/-- Explicit Boolean assignment satisfying all 5 contexts other than the dropped line `d`. -/
def fiveContextBoolAssignment (d : Becoming.Square.Line) (c : Becoming.Square.Cell) : Bool :=
  match d with
  | .row i =>
    Nat.beq c.1.val i.val && Nat.beq c.2.val 2
  | .column j =>
    if Nat.beq j.val 2 then false
    else Nat.beq c.1.val 0 && (Nat.beq c.2.val j.val || Nat.beq c.2.val 2)

/-- Explicit noncontextual `±1` assignment satisfying all 5 contexts other than `d`. -/
def fiveContextAssignment (d : Becoming.Square.Line) (c : Becoming.Square.Cell) : Int :=
  Becoming.Square.sign (fiveContextBoolAssignment d c)

theorem fiveContextAssignment_isSign (d : Becoming.Square.Line) :
    IsSignAssignment (fiveContextAssignment d) := by
  intro c
  unfold fiveContextAssignment Becoming.Square.sign
  cases fiveContextBoolAssignment d c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Boolean equality on `Becoming.Square.Line` (avoids `DecidableEq` typeclass synthesis). -/
def lineEq : Becoming.Square.Line → Becoming.Square.Line → Bool
  | .row i, .row i' => Nat.beq i.val i'.val
  | .column j, .column j' => Nat.beq j.val j'.val
  | _, _ => false

theorem lineEq_eq_true_iff (l d : Becoming.Square.Line) :
    lineEq l d = true ↔ l = d := by
  cases l <;> cases d
  · simp only [lineEq, Nat.beq_eq, Becoming.Square.Line.row.injEq, Fin.ext_iff]
  · simp [lineEq]
  · simp [lineEq]
  · simp only [lineEq, Nat.beq_eq, Becoming.Square.Line.column.injEq, Fin.ext_iff]

theorem fiveContextBoolAssignment_support_all :
    ∀ d l : Becoming.Square.Line, l ≠ d →
      Becoming.Square.support l (fiveContextBoolAssignment d) := by
  intro d l hne
  cases d with
  | row i =>
    cases l with
    | row i' =>
      have hi : i' ≠ i := fun h => hne (congrArg Becoming.Square.Line.row h)
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hi
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hi
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hi
    | column j' =>
      fin_cases i <;> fin_cases j' <;> rfl
  | column j =>
    cases l with
    | row i' =>
      fin_cases j <;> fin_cases i' <;> rfl
    | column j' =>
      have hj : j' ≠ j := fun h => hne (congrArg Becoming.Square.Line.column h)
      fin_cases j <;> fin_cases j'
      · exact absurd rfl hj
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hj
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hj

theorem fiveContextBoolAssignment_fails_dropped :
    ∀ d : Becoming.Square.Line, ¬ Becoming.Square.support d (fiveContextBoolAssignment d) := by
  intro d
  cases d with
  | row i =>
    fin_cases i <;> (dsimp [Becoming.Square.support]; decide)
  | column j =>
    fin_cases j <;> (dsimp [Becoming.Square.support]; decide)

theorem assignmentToBool_fiveContextAssignment (d : Becoming.Square.Line) :
    assignmentToBool (fiveContextAssignment d) = fiveContextBoolAssignment d := by
  funext c
  unfold assignmentToBool fiveContextAssignment Becoming.Square.sign
  cases fiveContextBoolAssignment d c <;> rfl

/-- **5-of-6 Boundary Wall (`peres_mermin_five_contexts_satisfiable`):**
For EVERY dropped line `d : Becoming.Square.Line`, the explicit `±1` assignment
`fiveContextAssignment d` satisfies all 5 remaining context equations (`l ≠ d`) and saturates
the classical ceiling `peresMerminClassicalScore (fiveContextAssignment d) = 4`. -/
theorem peres_mermin_five_contexts_satisfiable (d : Becoming.Square.Line) :
    IsSignAssignment (fiveContextAssignment d) ∧
    (∀ l : Becoming.Square.Line, l ≠ d →
      msLineSign l * (classicalLineProd (fiveContextAssignment d) l : ℝ) = 1) ∧
    peresMerminClassicalScore (fiveContextAssignment d) = 4 := by
  have hv := fiveContextAssignment_isSign d
  have hterm : ∀ l : Becoming.Square.Line,
      msLineSign l * (classicalLineProd (fiveContextAssignment d) l : ℝ) =
        if lineEq l d then -1 else 1 := by
    intro l
    rw [classicalLineTerm_eq_cond hv l, assignmentToBool_fiveContextAssignment]
    have hmet := paritySystem_met_eq_true_iff_support l (fiveContextBoolAssignment d)
    cases hle : lineEq l d
    · have hne : l ≠ d := fun heq => by
        have ht : lineEq l d = true := (lineEq_eq_true_iff l d).mpr heq
        rw [hle] at ht
        exact Bool.false_ne_true ht
      have hsup := fiveContextBoolAssignment_support_all d l hne
      have hm : Becoming.Square.paritySystem.met l (fiveContextBoolAssignment d) = true :=
        hmet.mpr hsup
      simp [hm]
    · have heq : l = d := (lineEq_eq_true_iff l d).mp hle
      subst heq
      have hnsup := fiveContextBoolAssignment_fails_dropped l
      have hnf : Becoming.Square.paritySystem.met l (fiveContextBoolAssignment l) = false := by
        cases hm : Becoming.Square.paritySystem.met l (fiveContextBoolAssignment l)
        · rfl
        · exact absurd (hmet.mp hm) hnsup
      simp [hnf]
  have hscore : peresMerminClassicalScore (fiveContextAssignment d) = 4 := by
    unfold peresMerminClassicalScore
    have hmap : (Becoming.Square.lines.map fun l =>
          msLineSign l * (classicalLineProd (fiveContextAssignment d) l : ℝ)) =
        Becoming.Square.lines.map fun l => if lineEq l d then (-1 : ℝ) else 1 :=
      List.map_congr_left fun l _ => hterm l
    rw [hmap]
    cases d with
    | row i =>
      fin_cases i <;>
        simp [Becoming.Square.lines, lineEq, Becoming.Square.i0, Becoming.Square.i1,
          Becoming.Square.i2] <;>
        norm_num
    | column j =>
      fin_cases j <;>
        simp [Becoming.Square.lines, lineEq, Becoming.Square.i0, Becoming.Square.i1,
          Becoming.Square.i2] <;>
        norm_num
  refine ⟨hv, fun l hne => ?_, hscore⟩
  have hfalse : lineEq l d = false := by
    cases hle : lineEq l d
    · rfl
    · exact absurd ((lineEq_eq_true_iff l d).mp hle) hne
  rw [hterm l, hfalse]
  simp

theorem fiveContextAssignment_fails_dropped_line (d : Becoming.Square.Line) :
    msLineSign d * (classicalLineProd (fiveContextAssignment d) d : ℝ) = -1 := by
  have hv := fiveContextAssignment_isSign d
  rw [classicalLineTerm_eq_cond hv d, assignmentToBool_fiveContextAssignment]
  have hmet := paritySystem_met_eq_true_iff_support d (fiveContextBoolAssignment d)
  have hnsup := fiveContextBoolAssignment_fails_dropped d
  have hnf : Becoming.Square.paritySystem.met d (fiveContextBoolAssignment d) = false := by
    cases hm : Becoming.Square.paritySystem.met d (fiveContextBoolAssignment d)
    · rfl
    · exact absurd (hmet.mp hm) hnsup
  simp [hnf]

set_option genSizeOfSpec false in
/-- Operational magic-square realization: either any two-qubit quantum state `ρ` or any
noncontextual `±1` assignment `v`. -/
inductive MagicSquareModel where
  | quantum (ρ : DensityState (Fin 4))
  | noncontextual (v : Becoming.Square.Cell → Int) (hv : IsSignAssignment v)

/-- Signed context-product expectation on line `l` for a `MagicSquareModel`. -/
noncomputable def msModelLineExpectation : MagicSquareModel → Becoming.Square.Line → ℝ
  | .quantum ρ, l => msLineSign l * (msContextProd l * ρ.mat).trace.re
  | .noncontextual v _, l => msLineSign l * (classicalLineProd v l : ℝ)

/-- Total 6-context Peres–Mermin score of a `MagicSquareModel`. -/
noncomputable def msModelScore : MagicSquareModel → ℝ
  | .quantum ρ => peresMerminQuantumScore ρ
  | .noncontextual v _ => peresMerminClassicalScore v

/-- Explicit `CausalSpaceProjection.OperationalSituationSplit` witnessing 5-of-6 context
agreement (`coarse`) between quantum state `ρ` and noncontextual table `fiveContextAssignment d`,
while the 6th context and full Peres–Mermin score (`wide`) split `= 6` vs. `≤ 4`. -/
noncomputable def magicSquareFiveContextSplit (d : Becoming.Square.Line)
    (ρ : DensityState (Fin 4)) :
    OperationalSituationSplit MagicSquareModel ({ l : Becoming.Square.Line // l ≠ d } → ℝ) ℝ where
  coarse := fun m l => msModelLineExpectation m l.1
  wide := msModelScore
  target := fun m => msModelScore m = 6
  left := .quantum ρ
  right := .noncontextual (fiveContextAssignment d) (fiveContextAssignment_isSign d)
  coarse_eq := by
    funext l
    dsimp only [msModelLineExpectation]
    rw [quantum_context_term_eq_one ρ l.1,
      (peres_mermin_five_contexts_satisfiable d).2.1 l.1 l.2]
  target_left := peres_mermin_state_independent_six ρ
  not_target_right := by
    dsimp only [msModelScore]
    exact (peres_mermin_no_noncontextual_assignment).2
      (fiveContextAssignment d) (fiveContextAssignment_isSign d)
  wide_ne := by
    dsimp only [msModelScore]
    rw [peres_mermin_state_independent_six ρ,
      (peres_mermin_five_contexts_satisfiable d).2.2]
    norm_num

/-- **Operational Situationality of the Magic Square (`peres_mermin_operational_situational_split`):**
On ANY 5 of the 6 contexts (`l ≠ d`), the signed triple-product expectation of `ρ` agrees
identically with that of `fiveContextAssignment d`, rendering `msModelScore = 6`
`ProjectionAudit.Situational` and `¬ VerbalInvariant` relative to the 5-context expectation map. -/
theorem peres_mermin_operational_situational_split (d : Becoming.Square.Line)
    (ρ : DensityState (Fin 4)) :
    let S := magicSquareFiveContextSplit d ρ
    Situational S.coarse S.target ∧
    ¬ VerbalInvariant S.coarse S.target ∧
    (S.coarse S.left, S.wide S.left) ≠ (S.coarse S.right, S.wide S.right) := by
  have hSplit := operationalSplit_refutes_coarse_and_widening_separates
    (magicSquareFiveContextSplit d ρ) (fun _ => True)
  exact ⟨hSplit.1, hSplit.2.1, hSplit.2.2.2⟩

/-- **Refutation of Every 5-Context-Only Classifier (`peres_mermin_refutes_five_context_classifier`):**
No classifier `cert` reading only the 5 contexts `l ≠ d` can be both sound and complete for
achieving the quantum score `6`, while the classical table stays `≤ 4` and quantum achieves `6`. -/
theorem peres_mermin_refutes_five_context_classifier (d : Becoming.Square.Line)
    (ρ : DensityState (Fin 4))
    (cert : ({ l : Becoming.Square.Line // l ≠ d } → ℝ) → Prop) :
    let S := magicSquareFiveContextSplit d ρ
    ¬ ((∀ x, S.target x → cert (S.coarse x)) ∧ (∀ x, cert (S.coarse x) → S.target x)) ∧
    msModelScore S.right ≤ 4 ∧
    msModelScore S.left = 6 := by
  have hSplit := operationalSplit_refutes_coarse_and_widening_separates
    (magicSquareFiveContextSplit d ρ) cert
  refine ⟨hSplit.2.2.1, ?_, ?_⟩
  · exact peres_mermin_noncontextual_le_four (fiveContextAssignment d)
      (fiveContextAssignment_isSign d)
  · exact peres_mermin_state_independent_six ρ

end QuantumOnticFoundations
