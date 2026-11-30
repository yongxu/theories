import OperationalSpace.Models.QuantumL3

/-!
# Layer joins, lane B: a joint table exactly where a sharp reading commutes

Row LJ, 30 November 2026. On the quantum base-norm space `quantumBaseNormSpace n`, two binary
effects built from matrices have a joint table (`OperationalSpace.JointEffectCompatible`) exactly
where the matrices commute, as soon as one of the two is sharp (a Hermitian idempotent). With both
sharp this is `sharp_joint_iff_commute`. Every effect on `quantumBaseNormSpace n` is
`effectOfMatrix` of its Riesz matrix (`effect_eq_effectOfMatrix`), so with one sharp the iff
holds for any effect on the other side (`sharp_effect_joint_iff_commute_all`).

`pauli_break_is_case` has the same statement as the landed theorem
`l3_pauli_not_joint_effect_compatible`, here obtained as a call of `sharp_joint_iff_commute`. The
landed theorem is untouched and is still proved through `pauli_xz_no_joint_povm`; making it a call
of the theorem here is a change to the landed modules and is not done in this file.

The hard direction turns a joint table of positive functionals into positive semidefinite
matrices by `rieszHerm` (as in `l3_pauli_not_joint_effect_compatible`) and then uses the matrix
core `below_sharp_absorbed`: `0 ≤ G` and `0 ≤ R - G` with `R` a Hermitian idempotent give
`G * R = G` and `R * G = G`.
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

/-- The trace functional `X ↦ Re Tr (M * X)` on `HermMat n`. -/
noncomputable def traceForm {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    HermMat n →ₗ[ℝ] ℝ where
  toFun X := (M * X.1).trace.re
  map_add' X Y := by
    change (M * (X.1 + Y.1)).trace.re = (M * X.1).trace.re + (M * Y.1).trace.re
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' r X := by
    change (M * (r • X).1).trace.re = r * (M * X.1).trace.re
    rw [herm_smul_val, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Two trace functionals add as their matrices do. -/
theorem traceForm_add_apply {n : Type*} [Fintype n] (M N : Matrix n n ℂ) (X : HermMat n) :
    traceForm M X + traceForm N X = traceForm (M + N) X := by
  change (M * X.1).trace.re + (N * X.1).trace.re = ((M + N) * X.1).trace.re
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]

/-- `Re Tr ((1 - M) X) = Re Tr X - Re Tr (M X)`. -/
theorem traceForm_one_sub_apply {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (X : HermMat n) :
    traceForm (1 - M) X = X.1.trace.re - traceForm M X := by
  change ((1 - M) * X.1).trace.re = X.1.trace.re - (M * X.1).trace.re
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]

/-- **Easy direction.** For an effect matrix `E` (`0 ≤ E`, `0 ≤ 1 - E`) and a Hermitian `Q` with
`Q * Q = Q` (with any positivity proofs `hQ0`, `hQ1`), `E * Q = Q * E` gives a joint table:
`sharpTable E Q` read through `traceForm`. -/
theorem joint_of_commute_sharp_right {n : Type*} [Fintype n] [DecidableEq n]
    {E Q : Matrix n n ℂ} (hE : IsPosSemidef E) (h1E : IsPosSemidef (1 - E))
    (hQ0 : IsPosSemidef Q) (hQ1 : IsPosSemidef (1 - Q)) (hQQ : Q * Q = Q)
    (hc : E * Q = Q * E) :
    JointEffectCompatible (quantumBaseNormSpace n)
      (effectOfMatrix E hE h1E) (effectOfMatrix Q hQ0 hQ1) := by
  have hc' : (1 - E) * Q = Q * (1 - E) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  refine ⟨fun ab => traceForm (sharpTable E Q ab),
    fun ab x hx => (sharpTable_isPosSemidef hE h1E hQ0.1 ab).trace_mul_nonneg hx,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · change traceForm (sharpTable E Q (true, true)) x + traceForm (sharpTable E Q (true, false)) x =
      traceForm E x
    rw [traceForm_add_apply]
    change traceForm (Q * E * Q + (1 - Q) * E * (1 - Q)) x = traceForm E x
    rw [pinch_of_commute hQQ hc]
  · change traceForm (sharpTable E Q (false, true)) x +
        traceForm (sharpTable E Q (false, false)) x = x.1.trace.re - traceForm E x
    rw [traceForm_add_apply]
    change traceForm (Q * (1 - E) * Q + (1 - Q) * (1 - E) * (1 - Q)) x =
      x.1.trace.re - traceForm E x
    rw [pinch_of_commute hQQ hc', traceForm_one_sub_apply]
  · change traceForm (sharpTable E Q (true, true)) x + traceForm (sharpTable E Q (false, true)) x =
      traceForm Q x
    rw [traceForm_add_apply]
    change traceForm (Q * E * Q + Q * (1 - E) * Q) x = traceForm Q x
    rw [sandwich_split hQQ]
  · change traceForm (sharpTable E Q (true, false)) x +
        traceForm (sharpTable E Q (false, false)) x = x.1.trace.re - traceForm Q x
    rw [traceForm_add_apply]
    change traceForm ((1 - Q) * E * (1 - Q) + (1 - Q) * (1 - E) * (1 - Q)) x =
      x.1.trace.re - traceForm Q x
    rw [sandwich_split (one_sub_idempotent hQQ), traceForm_one_sub_apply]

/-! ## Section 4: Hard direction and the iff -/

/-- **Hard direction.** For an effect matrix `E` and a Hermitian `Q` with `Q * Q = Q` (any
positivity proofs `hQ0`, `hQ1`), a joint table of the two effects on `quantumBaseNormSpace n`
gives `E * Q = Q * E`. The table's functionals become positive semidefinite matrices by
`rieszHerm_psd_of_nonneg` and `rieszHerm_eq_of_trace_re`; then `commute_of_table_sharp_right`. -/
theorem commute_of_joint_sharp_right {n : Type*} [Fintype n] [DecidableEq n]
    {E Q : Matrix n n ℂ} (hE : IsPosSemidef E) (h1E : IsPosSemidef (1 - E))
    (hQ0 : IsPosSemidef Q) (hQ1 : IsPosSemidef (1 - Q)) (hQQ : Q * Q = Q)
    (h : JointEffectCompatible (quantumBaseNormSpace n)
      (effectOfMatrix E hE h1E) (effectOfMatrix Q hQ0 hQ1)) :
    E * Q = Q * E := by
  rcases h with ⟨g, hpos, he1, _, hf1, hf0⟩
  refine commute_of_table_sharp_right hQ0.1 hQQ (fun ab => rieszHerm (g ab))
    (fun ab => rieszHerm_psd_of_nonneg (hpos ab)) ?_ ?_ ?_
  · rw [← rieszHerm_add]
    exact rieszHerm_eq_of_trace_re (g (true, true) + g (true, false)) hE.1 fun X => he1 X
  · rw [← rieszHerm_add]
    exact rieszHerm_eq_of_trace_re (g (true, true) + g (false, true)) hQ0.1 fun X => hf1 X
  · rw [← rieszHerm_add]
    refine rieszHerm_eq_of_trace_re (g (true, false) + g (false, false))
      (isHermitian_one.sub hQ0.1) fun X => ?_
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
    exact hf0 X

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

/-- The Riesz matrix of an effect on `quantumBaseNormSpace n` is positive semidefinite. -/
theorem rieszHerm_effect_isPosSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) : IsPosSemidef (rieszHerm e.form) :=
  rieszHerm_psd_of_nonneg fun _ hX => e.nonneg_on_pos hX

/-- `1` minus the Riesz matrix of an effect on `quantumBaseNormSpace n` is positive
semidefinite. -/
theorem one_sub_rieszHerm_effect_isPosSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) : IsPosSemidef (1 - rieszHerm e.form) := by
  have hpos : IsPosSemidef (rieszHerm ((quantumBaseNormSpace n).unit - e.form)) :=
    rieszHerm_psd_of_nonneg fun X hX => by
      rw [LinearMap.sub_apply]
      linarith [e.le_unit_on_pos hX]
  have heq : rieszHerm ((quantumBaseNormSpace n).unit - e.form) = 1 - rieszHerm e.form :=
    rieszHerm_eq_of_trace_re _ (isHermitian_one.sub (rieszHerm_isHermitian _)) fun X => by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, ← rieszHerm_eval,
        LinearMap.sub_apply]
      rfl
  rwa [heq] at hpos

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

/-! ## Section 6: The Pauli statement as a case -/

/-- `|0⟩⟨0|` and `|+⟩⟨+|` do not commute (their `(0, 1)` entries differ: `1/2` and `0`). -/
theorem projZ0_mul_projXPlus_ne : projZ0 * projXPlus ≠ projXPlus * projZ0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, projZ0, projXPlus] at h01

/-- **The Pauli statement as a case (`pauli_break_is_case`).** `¬ JointEffectCompatible` for
`projZ0Effect` and `projXPlusEffect` on `quantumBaseNormSpace (Fin 2)`: the same statement as the
landed `l3_pauli_not_joint_effect_compatible`, here obtained as a call of
`sharp_joint_iff_commute` with `projZ0_mul_projXPlus_ne`. The landed theorem is untouched (still
proved through `pauli_xz_no_joint_povm`); making it a call of this one is a change to the landed
modules and is not done in this file. -/
theorem pauli_break_is_case :
    ¬ JointEffectCompatible (quantumBaseNormSpace (Fin 2)) projZ0Effect projXPlusEffect := by
  have hZ : IsStarProjection projZ0 := pauliZProj_isOrthoProjFamily.1 true
  have hX : IsStarProjection projXPlus := pauliXProj_isOrthoProjFamily.1 true
  intro h
  exact projZ0_mul_projXPlus_ne
    ((sharp_joint_iff_commute (isHermitian_of_starProjection hZ) hZ.isIdempotentElem
      (isHermitian_of_starProjection hX) hX.isIdempotentElem).mp h)

end LayerJoins

#print axioms LayerJoins.below_sharp_absorbed
#print axioms LayerJoins.sharp_effect_joint_iff_commute
#print axioms LayerJoins.sharp_joint_iff_commute
#print axioms LayerJoins.sharp_effect_joint_iff_commute_all
#print axioms LayerJoins.pauli_break_is_case
