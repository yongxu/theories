import OperationalSpace.Models.QuantumL3
import Mathlib.Analysis.Matrix.Order

/-!
# Layer joins, lane B: a joint table exactly where a sharp reading commutes

Row LJ, 30 November 2026. On the quantum base-norm space `quantumBaseNormSpace n`, two binary
effects built from matrices have a joint table (`OperationalSpace.JointEffectCompatible`) exactly
where the matrices commute, as soon as one of the two is sharp (a Hermitian idempotent). With both
sharp this is `sharp_joint_iff_commute`. Every effect on `quantumBaseNormSpace n` is
`effectOfMatrix` of its Riesz matrix (`effect_eq_effectOfMatrix`), so with one sharp the iff
holds for any effect on the other side (`sharp_effect_joint_iff_commute_all`).

The hard direction turns a joint table of positive functionals into positive semidefinite
matrices by `jointEffectCompatible_iff_psd_table` (in `OperationalSpace.Models.QuantumL3`) and then
uses the matrix core `below_sharp_absorbed`: `0 ≤ G` and `0 ≤ R - G` with `R` a Hermitian
idempotent give `G * R = G` and `R * G = G`. The easy direction specializes the product table of
`commuting_effects_joint`. `projZ0_mul_projXPlus_ne` is the non-commuting
Pauli pair; the Pauli statement itself is `l3_pauli_not_joint_effect_compatible` in `QuantumL3`.
-/

namespace LayerJoins

open scoped Matrix BigOperators
open OperationalSpace
open OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer

/-! ## Section 1: Sharp matrices are effect matrices -/

/-- A Hermitian idempotent matrix is positive semidefinite. -/
theorem sharp_isPosSemidef {n : Type*} [Fintype n] {P : Matrix n n ℂ}
    (hP : IsHermitian P) (hPP : P * P = P) : IsPosSemidef P := by
  have h := IsPosSemidef.gram P
  rwa [hP.eq, hPP] at h

/-- If `P * P = P` then `(1 - P) * (1 - P) = 1 - P`. -/
theorem one_sub_idempotent {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hPP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, hPP, sub_self, sub_zero]

/-- For a Hermitian idempotent `P`, the complement `1 - P` is positive semidefinite. -/
theorem sharp_one_sub_isPosSemidef {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : IsHermitian P) (hPP : P * P = P) : IsPosSemidef (1 - P) :=
  sharp_isPosSemidef (isHermitian_one.sub hP) (one_sub_idempotent hPP)

/-! ## Section 2: The matrix core -/

/-- Two positive semidefinite matrices that sum to zero: the first is zero. By the traces and
`IsPosSemidef.trace_eq_zero_iff`. -/
theorem psd_eq_zero_of_add_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ} (hM : IsPosSemidef M) (hN : IsPosSemidef N) (h : M + N = 0) :
    M = 0 := by
  have hM0 := hM.trace_nonneg
  have hN0 := hN.trace_nonneg
  have hsum : M.trace.re + N.trace.re = 0 := by
    rw [← Complex.add_re, ← Matrix.trace_add, h, Matrix.trace_zero, Complex.zero_re]
  exact hM.trace_eq_zero_iff.mp (by linarith)

/-- `Kᴴ * K = 0` gives `K = 0`. -/
theorem eq_zero_of_conjTranspose_mul_self {m k : Type*} [Fintype m]
    {K : Matrix m k ℂ} (h : Kᴴ * K = 0) : K = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  have hjj := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.zero_apply] at hjj
  have hre := congrArg Complex.re hjj
  rw [Complex.re_sum, Complex.zero_re] at hre
  have hterm : ∀ x : m, (Kᴴ j x * K x j).re = (K x j).re * (K x j).re + (K x j).im * (K x j).im :=
    fun x => by
      rw [Matrix.conjTranspose_apply]
      change ((starRingEnd ℂ) (K x j) * K x j).re = _
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
  have hnonneg : ∀ x ∈ (Finset.univ : Finset m), 0 ≤ (Kᴴ j x * K x j).re := fun x _ => by
    rw [hterm x]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre i (Finset.mem_univ i)
  rw [hterm i] at hzero
  have hr : (K i j).re * (K i j).re = 0 := by
    nlinarith [mul_self_nonneg (K i j).re, mul_self_nonneg (K i j).im]
  have him : (K i j).im * (K i j).im = 0 := by
    nlinarith [mul_self_nonneg (K i j).re, mul_self_nonneg (K i j).im]
  exact Complex.ext (by simpa using mul_self_eq_zero.mp hr) (by simpa using mul_self_eq_zero.mp him)

/-- A positive semidefinite `M` with `Sᴴ * M * S = 0` has `M * S = 0`. -/
theorem psd_mul_eq_zero_of_conj_eq_zero {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) (S : Matrix n m ℂ) (h : Sᴴ * M * S = 0) :
    M * S = 0 := by
  obtain ⟨L, rfl⟩ := hM.exists_gram
  have hK : (Lᴴ * S)ᴴ * (Lᴴ * S) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Sᴴ * L * (Lᴴ * S) = Sᴴ * (L * Lᴴ) * S := by simp only [Matrix.mul_assoc]
      _ = 0 := h
  rw [Matrix.mul_assoc, eq_zero_of_conjTranspose_mul_self hK, Matrix.mul_zero]

/-- **Matrix core (`below_sharp_absorbed`).** For `R` Hermitian with `R * R = R`, and `X` with
`X` and `R - X` positive semidefinite: `X * R = X` and `R * X = X`. -/
theorem below_sharp_absorbed {n : Type*} [Fintype n] [DecidableEq n] {R X : Matrix n n ℂ}
    (hR : IsHermitian R) (hRR : R * R = R) (hX : IsPosSemidef X) (hRX : IsPosSemidef (R - X)) :
    X * R = X ∧ R * X = X := by
  have hSh : (1 - R)ᴴ = 1 - R := (isHermitian_one.sub hR).eq
  have hSR : (1 - R) * R = 0 := by rw [sub_mul, one_mul, hRR, sub_self]
  have hsplit : X + (R - X) = R := by simp
  have hsum : (1 - R)ᴴ * X * (1 - R) + (1 - R)ᴴ * (R - X) * (1 - R) = 0 := by
    rw [← add_mul, ← mul_add, hsplit, hSh, hSR, Matrix.zero_mul]
  have h0 : (1 - R)ᴴ * X * (1 - R) = 0 :=
    psd_eq_zero_of_add_eq_zero (hX.conj (1 - R)) (hRX.conj (1 - R)) hsum
  have hXS : X * (1 - R) = 0 := psd_mul_eq_zero_of_conj_eq_zero hX (1 - R) h0
  have hSX : (1 - R) * X = 0 := by
    have hc := congrArg Matrix.conjTranspose hXS
    rwa [Matrix.conjTranspose_mul, hSh, hX.1.eq, Matrix.conjTranspose_zero] at hc
  refine ⟨?_, ?_⟩
  · rw [mul_sub, mul_one, sub_eq_zero] at hXS
    exact hXS.symm
  · rw [sub_mul, one_mul, sub_eq_zero] at hSX
    exact hSX.symm

/-- **Matrix-level hard direction.** Let `Q` be Hermitian with `Q * Q = Q`, and let `G` be a
table of four positive semidefinite matrices with `G (true, true) + G (true, false) = E`,
`G (true, true) + G (false, true) = Q` and `G (true, false) + G (false, false) = 1 - Q`.
Then `E * Q = Q * E` (both equal `G (true, true)`). -/
theorem commute_of_table_sharp_right {n : Type*} [Fintype n] [DecidableEq n]
    {E Q : Matrix n n ℂ} (hQ : IsHermitian Q) (hQQ : Q * Q = Q)
    (G : Bool × Bool → Matrix n n ℂ) (hG : ∀ ab, IsPosSemidef (G ab))
    (hE1 : G (true, true) + G (true, false) = E)
    (hQ1 : G (true, true) + G (false, true) = Q)
    (hQ0 : G (true, false) + G (false, false) = 1 - Q) :
    E * Q = Q * E := by
  have hA : Q - G (true, true) = G (false, true) := by rw [← hQ1]; simp
  have hB : (1 - Q) - G (true, false) = G (false, false) := by rw [← hQ0]; simp
  obtain ⟨hAQ, hQA⟩ := below_sharp_absorbed hQ hQQ (hG (true, true))
    (by rw [hA]; exact hG (false, true))
  obtain ⟨hBR, hRB⟩ := below_sharp_absorbed (isHermitian_one.sub hQ) (one_sub_idempotent hQQ)
    (hG (true, false)) (by rw [hB]; exact hG (false, false))
  rw [mul_sub, mul_one, sub_eq_self] at hBR
  rw [sub_mul, one_mul, sub_eq_self] at hRB
  rw [← hE1, add_mul, mul_add, hAQ, hQA, hBR, hRB]

/-! ## Section 3: The commuting table -/

/-- The four matrices `Q E Q`, `(1 - Q) E (1 - Q)`, `Q (1 - E) Q`, `(1 - Q) (1 - E) (1 - Q)`,
indexed by (`E`-outcome, `Q`-outcome). -/
noncomputable def sharpTable {n : Type*} [Fintype n] [DecidableEq n] (E Q : Matrix n n ℂ) :
    Bool × Bool → Matrix n n ℂ
  | (true, true) => Q * E * Q
  | (true, false) => (1 - Q) * E * (1 - Q)
  | (false, true) => Q * (1 - E) * Q
  | (false, false) => (1 - Q) * (1 - E) * (1 - Q)

/-- `R * A * R` is positive semidefinite for `R` Hermitian and `A` positive semidefinite. -/
theorem conj_hermitian_isPosSemidef {n : Type*} [Fintype n] {R A : Matrix n n ℂ}
    (hR : IsHermitian R) (hA : IsPosSemidef A) : IsPosSemidef (R * A * R) := by
  have h := hA.conj R
  rwa [hR.eq] at h

/-- Every entry of `sharpTable E Q` is positive semidefinite when `E`, `1 - E` are positive
semidefinite and `Q` is Hermitian. -/
theorem sharpTable_isPosSemidef {n : Type*} [Fintype n] [DecidableEq n] {E Q : Matrix n n ℂ}
    (hE : IsPosSemidef E) (h1E : IsPosSemidef (1 - E)) (hQ : IsHermitian Q) (ab : Bool × Bool) :
    IsPosSemidef (sharpTable E Q ab) := by
  rcases ab with ⟨a, b⟩
  cases a <;> cases b
  · exact conj_hermitian_isPosSemidef (isHermitian_one.sub hQ) h1E
  · exact conj_hermitian_isPosSemidef hQ h1E
  · exact conj_hermitian_isPosSemidef (isHermitian_one.sub hQ) hE
  · exact conj_hermitian_isPosSemidef hQ hE

/-- For `R * R = R` and `A * R = R * A`: `R * A * R + (1 - R) * A * (1 - R) = A`. -/
theorem pinch_of_commute {n : Type*} [Fintype n] [DecidableEq n] {R A : Matrix n n ℂ}
    (hRR : R * R = R) (hc : A * R = R * A) :
    R * A * R + (1 - R) * A * (1 - R) = A := by
  have h1 : R * A * R = A * R := by rw [← hc, Matrix.mul_assoc, hRR]
  have h2 : (1 - R) * A * (1 - R) = A - A * R := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, h1]
    rw [← hc, sub_self, sub_zero]
  rw [h1, h2]
  simp

/-- For `R * R = R`: `R * A * R + R * (1 - A) * R = R`. -/
theorem sandwich_split {n : Type*} [Fintype n] [DecidableEq n] {R A : Matrix n n ℂ}
    (hRR : R * R = R) : R * A * R + R * (1 - A) * R = R := by
  have hsplit : A + (1 - A) = 1 := by simp
  rw [← add_mul, ← mul_add, hsplit, mul_one, hRR]

/-- The Riesz matrix of an effect on `quantumBaseNormSpace n` is positive semidefinite. -/
theorem rieszHerm_effect_isPosSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) : IsPosSemidef (rieszHerm e.form) :=
  rieszHerm_psd_of_nonneg fun _ hX => e.nonneg_on_pos hX

/-- `1` minus the Riesz matrix of an effect on `quantumBaseNormSpace n` is positive
semidefinite. -/
theorem one_sub_rieszHerm_effect_isPosSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) : IsPosSemidef (1 - rieszHerm e.form) :=
  rieszHerm_unit_sub e.form ▸ rieszHerm_psd_of_nonneg fun X hX => by
    rw [LinearMap.sub_apply]
    linarith [e.le_unit_on_pos hX]

/-- Four positive semidefinite matrices `G ab` whose sums along each outcome are the Riesz
matrices `rieszHerm e.form`, `1 - rieszHerm e.form`, `rieszHerm f.form`, `1 - rieszHerm f.form`
give a joint table of `e` and `f`: the backward half of `jointEffectCompatible_iff_psd_table`. -/
theorem joint_of_psd_table {n : Type*} [Fintype n] [DecidableEq n]
    (e f : Effect (quantumBaseNormSpace n)) (G : Bool × Bool → Matrix n n ℂ)
    (hG : ∀ ab, IsPosSemidef (G ab))
    (he1 : G (true, true) + G (true, false) = rieszHerm e.form)
    (he0 : G (false, true) + G (false, false) = 1 - rieszHerm e.form)
    (hf1 : G (true, true) + G (false, true) = rieszHerm f.form)
    (hf0 : G (true, false) + G (false, false) = 1 - rieszHerm f.form) :
    JointEffectCompatible (quantumBaseNormSpace n) e f :=
  (jointEffectCompatible_iff_psd_table e f).mpr ⟨G, hG, he1, he0, hf1, hf0⟩

open scoped MatrixOrder ComplexOrder in
private theorem psd_mul_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : IsPosSemidef A) (hB : IsPosSemidef B) (hc : Commute A B) :
    IsPosSemidef (A * B) := by
  have nonneg {M : Matrix n n ℂ} (h : IsPosSemidef M) : 0 ≤ M := by
    obtain ⟨L, rfl⟩ := h.exists_gram
    exact (Matrix.posSemidef_self_mul_conjTranspose L).nonneg
  have hp := Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg (nonneg hA) (nonneg hB) hc)
  exact ⟨hp.isHermitian, fun v => (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg v)).1⟩

/-- Two effects with commuting Riesz matrices admit a joint table in any finite dimension.
Each cell is the product of the two corresponding outcome matrices. -/
theorem commuting_effects_joint {n : Type*} [Fintype n] [DecidableEq n]
    {e f : Effect (quantumBaseNormSpace n)} (hc : Commute (rieszHerm e.form) (rieszHerm f.form)) :
    JointEffectCompatible (quantumBaseNormSpace n) e f := by
  let outcome (g : Effect (quantumBaseNormSpace n)) (b : Bool) :=
    cond b (rieszHerm g.form) (1 - rieszHerm g.form)
  have pos g b : IsPosSemidef (outcome g b) := by
    cases b
    · exact one_sub_rieszHerm_effect_isPosSemidef g
    · exact rieszHerm_effect_isPosSemidef g
  have comm a b : Commute (outcome e a) (outcome f b) := by
    cases a <;> cases b <;> simp only [outcome, cond_false, cond_true] <;>
      simp [Commute.sub_left, Commute.sub_right, hc]
  refine joint_of_psd_table e f (fun ab => outcome e ab.1 * outcome f ab.2)
    (fun ab => psd_mul_of_commute (pos e _) (pos f _) (comm _ _)) ?_ ?_ ?_ ?_ <;>
    simp [outcome, ← mul_add, ← add_mul]

set_option linter.unusedVariables false in -- Keep the sharp specialization’s original signature.
/-- Commuting effect matrices have a joint table, in particular when the right matrix is sharp. -/
theorem joint_of_commute_sharp_right {n : Type*} [Fintype n] [DecidableEq n]
    {E Q : Matrix n n ℂ} (hE : IsPosSemidef E) (h1E : IsPosSemidef (1 - E))
    (hQ0 : IsPosSemidef Q) (hQ1 : IsPosSemidef (1 - Q)) (hQQ : Q * Q = Q)
    (hc : E * Q = Q * E) :
    JointEffectCompatible (quantumBaseNormSpace n)
      (effectOfMatrix E hE h1E) (effectOfMatrix Q hQ0 hQ1) := by
  apply commuting_effects_joint
  simpa only [rieszHerm_effectOfMatrix] using (show Commute E Q from hc)

/-! ## Section 4: Hard direction and the iff -/

/-- **Hard direction.** For an effect matrix `E` and a Hermitian `Q` with `Q * Q = Q` (any
positivity proofs `hQ0`, `hQ1`), a joint table of the two effects on `quantumBaseNormSpace n`
gives `E * Q = Q * E`. The table's functionals become positive semidefinite matrices by
`jointEffectCompatible_iff_psd_table`; then `commute_of_table_sharp_right`. -/
theorem commute_of_joint_sharp_right {n : Type*} [Fintype n] [DecidableEq n]
    {E Q : Matrix n n ℂ} (hE : IsPosSemidef E) (h1E : IsPosSemidef (1 - E))
    (hQ0 : IsPosSemidef Q) (hQ1 : IsPosSemidef (1 - Q)) (hQQ : Q * Q = Q)
    (h : JointEffectCompatible (quantumBaseNormSpace n)
      (effectOfMatrix E hE h1E) (effectOfMatrix Q hQ0 hQ1)) :
    E * Q = Q * E := by
  obtain ⟨G, hG, he1, -, hf1, hf0⟩ := (jointEffectCompatible_iff_psd_table _ _).mp h
  rw [rieszHerm_effectOfMatrix] at he1 hf1 hf0
  exact commute_of_table_sharp_right hQ0.1 hQQ G hG he1 hf1 hf0

/-- **One sharp reading (`sharp_effect_joint_iff_commute`).** For `P` Hermitian with `P * P = P`
and any effect matrix `E` (`0 ≤ E`, `0 ≤ 1 - E`), on `quantumBaseNormSpace n` (finite `n`):
the binary effects of `P` and `E` have a joint table iff `P * E = E * P`. -/
theorem sharp_effect_joint_iff_commute {n : Type*} [Fintype n] [DecidableEq n]
    {P E : Matrix n n ℂ} (hP : IsHermitian P) (hPP : P * P = P)
    (hE : IsPosSemidef E) (h1E : IsPosSemidef (1 - E)) :
    JointEffectCompatible (quantumBaseNormSpace n)
      (effectOfMatrix P (sharp_isPosSemidef hP hPP) (sharp_one_sub_isPosSemidef hP hPP))
      (effectOfMatrix E hE h1E) ↔ P * E = E * P := by
  constructor
  · intro h
    exact (commute_of_joint_sharp_right hE h1E _ _ hPP (jointEffectCompatible_symm h)).symm
  · intro hc
    exact jointEffectCompatible_symm (joint_of_commute_sharp_right hE h1E _ _ hPP hc.symm)

/-- **Headline (`sharp_joint_iff_commute`).** For `P Q : Matrix n n ℂ` (finite `n`), each
Hermitian and idempotent: the binary effects of `P` and `Q` on `quantumBaseNormSpace n` have a
joint table (`JointEffectCompatible`) iff `P * Q = Q * P`. A case of
`sharp_effect_joint_iff_commute`. -/
theorem sharp_joint_iff_commute {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : IsHermitian P) (hPP : P * P = P)
    (hQ : IsHermitian Q) (hQQ : Q * Q = Q) :
    JointEffectCompatible (quantumBaseNormSpace n)
      (effectOfMatrix P (sharp_isPosSemidef hP hPP) (sharp_one_sub_isPosSemidef hP hPP))
      (effectOfMatrix Q (sharp_isPosSemidef hQ hQQ) (sharp_one_sub_isPosSemidef hQ hQQ)) ↔
      P * Q = Q * P :=
  sharp_effect_joint_iff_commute hP hPP _ _

/-! ## Section 5: Every effect is an effect matrix -/

/-- Every effect `e` on `quantumBaseNormSpace n` equals `effectOfMatrix` of its Riesz matrix
`rieszHerm e.form`. -/
theorem effect_eq_effectOfMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) :
    e = effectOfMatrix (rieszHerm e.form) (rieszHerm_effect_isPosSemidef e)
      (one_sub_rieszHerm_effect_isPosSemidef e) := by
  apply Effect.ext
  ext X
  exact rieszHerm_eval e.form X

/-- **One sharp reading, any effect (`sharp_effect_joint_iff_commute_all`).** For `P` Hermitian
with `P * P = P` and any effect `e` on `quantumBaseNormSpace n` (finite `n`): the binary effect of
`P` and `e` have a joint table iff `P` commutes with `rieszHerm e.form`, the matrix representing
`e`. -/
theorem sharp_effect_joint_iff_commute_all {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsHermitian P) (hPP : P * P = P)
    (e : Effect (quantumBaseNormSpace n)) :
    JointEffectCompatible (quantumBaseNormSpace n)
      (effectOfMatrix P (sharp_isPosSemidef hP hPP) (sharp_one_sub_isPosSemidef hP hPP)) e ↔
      P * rieszHerm e.form = rieszHerm e.form * P := by
  have h := sharp_effect_joint_iff_commute hP hPP (rieszHerm_effect_isPosSemidef e)
    (one_sub_rieszHerm_effect_isPosSemidef e)
  rw [← effect_eq_effectOfMatrix e] at h
  exact h

/-! ## Section 6: The non-commuting Pauli pair -/

/-- `|0⟩⟨0|` and `|+⟩⟨+|` do not commute (their `(0, 1)` entries differ: `1/2` and `0`). -/
theorem projZ0_mul_projXPlus_ne : projZ0 * projXPlus ≠ projXPlus * projZ0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, projZ0, projXPlus] at h01

end LayerJoins

#print axioms LayerJoins.below_sharp_absorbed
#print axioms LayerJoins.sharp_effect_joint_iff_commute
#print axioms LayerJoins.sharp_joint_iff_commute
#print axioms LayerJoins.sharp_effect_joint_iff_commute_all

#print axioms LayerJoins.commuting_effects_joint
