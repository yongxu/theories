import LayerJoins.SharpCompatibility
import LayerJoins.PauliCompatibility
import LayerJoins.DiagonalImage

/-!
# Layer joins, further round: pairwise compatibility and the diagonal effects

Row LJ, 30 November 2026. On the quantum base-norm space `quantumBaseNormSpace n` (finite `n`),
relative to the computational basis:

* `diagonal_effects_joint`: two effects whose Riesz matrices are diagonal have a joint table
  (`OperationalSpace.JointEffectCompatible`).
* `joint_with_basis_iff_diagonal`: an effect has a joint table with every basis projector effect
  `basisEffect i` iff its Riesz matrix is diagonal. A call of `sharp_effect_joint_iff_commute_all`
  and `commute_basisProj_iff_offDiag_zero`.
* `family_with_basis_pairwise_iff_diagonal`: a family of effects containing every `basisEffect i`
  is pairwise jointly compatible iff each of its members has a diagonal Riesz matrix.
* `all_pairs_joint_iff_subsingleton`: every pair of effects on `quantumBaseNormSpace n` has a joint
  table iff `n` has at most one element.
* `unsharp_joint_without_commuting`: on `Fin 2`, two effects with a joint table whose Riesz
  matrices do not commute: a joint table does not give commutation without sharpness, and an effect
  with a joint table with an unsharp diagonal effect need not be diagonal.
-/

namespace LayerJoins

open scoped Matrix BigOperators
open OperationalSpace
open OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer

/-! ## Section 1: Basis projector effects and diagonal effects -/

/-- `basisProj i` is the diagonal matrix of the real 0/1 function `k ↦ if k = i then 1 else 0`. -/
theorem basisProj_eq_diagonal_real {n : Type*} [DecidableEq n] (i : n) :
    basisProj i = Matrix.diagonal fun k => (((if k = i then 1 else 0 : ℝ)) : ℂ) := by
  unfold basisProj
  congr 1
  funext k
  split_ifs <;> simp

/-- `basisProj i` is Hermitian. -/
theorem basisProj_isHermitian {n : Type*} [DecidableEq n] (i : n) :
    IsHermitian (basisProj i) := by
  rw [basisProj_eq_diagonal_real]
  exact isHermitian_diagonal_real _

/-- `basisProj i * basisProj i = basisProj i`. -/
theorem basisProj_mul_self {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    basisProj i * basisProj i = basisProj i := by
  unfold basisProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  split_ifs <;> simp

/-- The binary effect of the basis projector `basisProj i` on `quantumBaseNormSpace n`. -/
noncomputable def basisEffect {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    Effect (quantumBaseNormSpace n) :=
  effectOfMatrix (basisProj i)
    (sharp_isPosSemidef (basisProj_isHermitian i) (basisProj_mul_self i))
    (sharp_one_sub_isPosSemidef (basisProj_isHermitian i) (basisProj_mul_self i))

/-- An effect on `quantumBaseNormSpace n` is diagonal when its Riesz matrix `rieszHerm e.form`
has zero off-diagonal entries. -/
def IsDiagonalEffect {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) : Prop :=
  ∀ i j, i ≠ j → rieszHerm e.form i j = 0

/-- The Riesz matrix of `basisEffect i` is `basisProj i`. -/
theorem rieszHerm_basisEffect {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    rieszHerm (basisEffect i).form = basisProj i :=
  rieszHerm_effectOfMatrix _ _ _

/-- Every `basisEffect i` is diagonal. -/
theorem basisEffect_isDiagonal {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    IsDiagonalEffect (basisEffect i) := by
  intro j k hjk
  rw [rieszHerm_basisEffect]
  exact Matrix.diagonal_apply_ne _ hjk

/-! ## Section 3: Two diagonal effects have a joint table -/

/-- The real diagonal entries of the Riesz matrix of an effect. -/
noncomputable def effectDiag {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) (i : n) : ℝ :=
  (rieszHerm e.form i i).re

/-- `0 ≤ effectDiag e i`: a diagonal entry of the positive semidefinite `rieszHerm e.form`
(`rieszHerm_effect_isPosSemidef`, `IsPosSemidef.diag_nonneg`). -/
theorem effectDiag_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) (i : n) : 0 ≤ effectDiag e i :=
  (rieszHerm_effect_isPosSemidef e).diag_nonneg i

/-- `effectDiag e i ≤ 1`: `1 - effectDiag e i` is a diagonal entry of the positive semidefinite
`1 - rieszHerm e.form` (`one_sub_rieszHerm_effect_isPosSemidef`, `IsPosSemidef.diag_nonneg`). -/
theorem effectDiag_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) (i : n) : effectDiag e i ≤ 1 := by
  have h := (one_sub_rieszHerm_effect_isPosSemidef e).diag_nonneg i
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
  unfold effectDiag
  linarith

/-- A diagonal effect's Riesz matrix is the diagonal matrix of its real diagonal entries. -/
theorem rieszHerm_eq_diagonal_of_isDiagonal {n : Type*} [Fintype n] [DecidableEq n]
    {e : Effect (quantumBaseNormSpace n)} (he : IsDiagonalEffect e) :
    rieszHerm e.form = Matrix.diagonal fun i => (effectDiag e i : ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact Complex.ext (by simp [effectDiag])
      (by simp [(rieszHerm_isHermitian e.form).diag_im_zero i])
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact he i j hij

/-- `1 - diagonal a = diagonal (1 - a)` for a real `a`. -/
theorem one_sub_diagonal_real {n : Type*} [DecidableEq n] (a : n → ℝ) :
    (1 : Matrix n n ℂ) - Matrix.diagonal (fun i => (a i : ℂ)) =
      Matrix.diagonal fun i => ((1 - a i : ℝ) : ℂ) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  congr 1
  funext i
  push_cast
  rfl

/-- `cond c x (1 - x)` lies in `[0, 1]` when `x` does; only nonnegativity is returned. -/
theorem cond_one_sub_nonneg (c : Bool) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ cond c x (1 - x) := by
  cases c
  · exact sub_nonneg.mpr h1
  · exact h0

/-- The diagonal table of two real diagonals `a`, `b`: entry `ab` is the diagonal matrix with
entries `a_i b_i`, `a_i (1 - b_i)`, `(1 - a_i) b_i`, `(1 - a_i)(1 - b_i)` for
`ab = (true, true), (true, false), (false, true), (false, false)`. -/
noncomputable def diagTable {n : Type*} [DecidableEq n] (a b : n → ℝ) (ab : Bool × Bool) :
    Matrix n n ℂ :=
  Matrix.diagonal fun i => ((cond ab.1 (a i) (1 - a i) * cond ab.2 (b i) (1 - b i) : ℝ) : ℂ)

/-- With `a`, `b` valued in `[0, 1]`, every entry of `diagTable a b` is positive semidefinite
(`IsPosSemidef.diagonal`). -/
theorem diagTable_isPosSemidef {n : Type*} [Fintype n] [DecidableEq n] {a b : n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (ab : Bool × Bool) : IsPosSemidef (diagTable a b ab) :=
  IsPosSemidef.diagonal fun i =>
    mul_nonneg (cond_one_sub_nonneg ab.1 (ha0 i) (ha1 i)) (cond_one_sub_nonneg ab.2 (hb0 i) (hb1 i))

/-- Two real diagonal matrices add as their entries do. -/
theorem diagonal_real_add {n : Type*} [DecidableEq n] (x y : n → ℝ) :
    Matrix.diagonal (fun i => (x i : ℂ)) + Matrix.diagonal (fun i => (y i : ℂ)) =
      Matrix.diagonal fun i => ((x i + y i : ℝ) : ℂ) := by
  rw [Matrix.diagonal_add]
  congr 1
  funext i
  push_cast
  rfl

/-- Two effects with diagonal Riesz matrices admit a joint table because the matrices commute. -/
theorem diagonal_effects_joint {n : Type*} [Fintype n] [DecidableEq n]
    {e f : Effect (quantumBaseNormSpace n)} (he : IsDiagonalEffect e) (hf : IsDiagonalEffect f) :
    JointEffectCompatible (quantumBaseNormSpace n) e f := by
  apply commuting_effects_joint
  rw [rieszHerm_eq_diagonal_of_isDiagonal he, rieszHerm_eq_diagonal_of_isDiagonal hf]
  show _ * _ = _ * _
  simp only [Matrix.diagonal_mul_diagonal, mul_comm]

/-! ## Section 4: Joint with every basis projector exactly when diagonal -/

/-- **`joint_with_basis_iff_diagonal`.** For every effect `e` on `quantumBaseNormSpace n` (finite
`n`): `e` has a joint table with every basis projector effect `basisEffect i` iff `e` is diagonal.
A call of `sharp_effect_joint_iff_commute_all` (at each `basisProj i`) and
`commute_basisProj_iff_offDiag_zero`. -/
theorem joint_with_basis_iff_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) :
    (∀ i, JointEffectCompatible (quantumBaseNormSpace n) (basisEffect i) e) ↔
      IsDiagonalEffect e :=
  (forall_congr' fun i =>
    (sharp_effect_joint_iff_commute_all (basisProj_isHermitian i) (basisProj_mul_self i) e).trans
      eq_comm).trans
    (commute_basisProj_iff_offDiag_zero (rieszHerm e.form))

/-- **`family_with_basis_pairwise_iff_diagonal`.** For a family `F` of effects on
`quantumBaseNormSpace n` (finite `n`) that contains every `basisEffect i` (each of which is
diagonal, `basisEffect_isDiagonal`): every pair of members of `F` has a joint table iff every
member of `F` is diagonal. Forward by `joint_with_basis_iff_diagonal`, backward by
`diagonal_effects_joint`; the backward direction uses no premise on `F`. -/
theorem family_with_basis_pairwise_iff_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (F : Set (Effect (quantumBaseNormSpace n))) (hF : ∀ i, basisEffect i ∈ F) :
    (∀ e ∈ F, ∀ f ∈ F, JointEffectCompatible (quantumBaseNormSpace n) e f) ↔
      ∀ e ∈ F, IsDiagonalEffect e := by
  constructor
  · intro h e he
    exact (joint_with_basis_iff_diagonal e).mp fun i => h _ (hF i) e he
  · intro h e he f hf
    exact diagonal_effects_joint (h e he) (h f hf)

/-! ## Section 5: All pairs joint exactly on at most one point -/

/-- The vector `e_i + e_j`. -/
noncomputable def pairVec {n : Type*} [DecidableEq n] (i j : n) : n → ℂ :=
  Pi.single i 1 + Pi.single j 1

/-- `star (e_i + e_j) = e_i + e_j`. -/
theorem star_pairVec {n : Type*} [DecidableEq n] (i j : n) : star (pairVec i j) = pairVec i j := by
  funext k
  rw [Pi.star_apply]
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [pairVec, Pi.single_apply, hi, hj]

/-- For `i ≠ j`: `(e_i + e_j) ⬝ᵥ (e_i + e_j) = 2`. -/
theorem pairVec_dot_self {n : Type*} [Fintype n] [DecidableEq n] {i j : n} (hij : i ≠ j) :
    ∑ m, pairVec i j m * pairVec i j m = 2 := by
  change pairVec i j ⬝ᵥ pairVec i j = 2
  rw [pairVec, dotProduct_add, dotProduct_single, dotProduct_single]
  norm_num [Pi.single_apply, hij, Ne.symm hij]

/-- The projector onto `(e_i + e_j)/√2`: `(1/2) (e_i + e_j)(e_i + e_j)ᵀ`, entries `1/2` on the
`{i, j}` block and `0` elsewhere. -/
noncomputable def pairProj {n : Type*} [DecidableEq n] (i j : n) : Matrix n n ℂ :=
  ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec (pairVec i j) (pairVec i j)

/-- `pairProj i j` is Hermitian. -/
theorem pairProj_isHermitian {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    IsHermitian (pairProj i j) := by
  have h := vecMulVec_self_isPosSemidef (pairVec i j)
  rw [star_pairVec] at h
  exact h.1.smul_real (1 / 2)

/-- For `i ≠ j`: `pairProj i j * pairProj i j = pairProj i j`. -/
theorem pairProj_mul_self {n : Type*} [Fintype n] [DecidableEq n] {i j : n} (hij : i ≠ j) :
    pairProj i j * pairProj i j = pairProj i j := by
  ext k l
  simp only [pairProj, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  trans (((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * (pairVec i j k * pairVec i j l)) *
    ∑ m, pairVec i j m * pairVec i j m
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  · rw [pairVec_dot_self hij]
    push_cast
    ring

/-- For `i ≠ j`: the `(i, j)` entry of `pairProj i j` is not zero. -/
theorem pairProj_apply_ne_zero {n : Type*} [DecidableEq n] {i j : n} (hij : i ≠ j) :
    pairProj i j i j ≠ 0 := by
  simp [pairProj, pairVec, Matrix.vecMulVec_apply, hij, Ne.symm hij]

/-- **`all_pairs_joint_iff_subsingleton`.** For a finite type `n` with decidable equality: every
pair of effects on `quantumBaseNormSpace n` has a joint table iff `n` has at most one element.
Forward: for `i ≠ j`, the effect of the Hermitian idempotent `pairProj i j` would be jointly
compatible with every `basisEffect k`, hence diagonal by `joint_with_basis_iff_diagonal`, but its
`(i, j)` entry is not zero. Backward: on a subsingleton every effect is diagonal; then
`diagonal_effects_joint`. -/
theorem all_pairs_joint_iff_subsingleton {n : Type*} [Fintype n] [DecidableEq n] :
    (∀ e f : Effect (quantumBaseNormSpace n), JointEffectCompatible (quantumBaseNormSpace n) e f) ↔
      Subsingleton n := by
  constructor
  · intro h
    refine ⟨fun i j => ?_⟩
    by_contra hij
    have hdiag := (joint_with_basis_iff_diagonal (effectOfMatrix (pairProj i j)
      (sharp_isPosSemidef (pairProj_isHermitian i j) (pairProj_mul_self hij))
      (sharp_one_sub_isPosSemidef (pairProj_isHermitian i j) (pairProj_mul_self hij)))).mp
      fun k => h _ _
    have hij0 := hdiag i j hij
    rw [rieszHerm_effectOfMatrix] at hij0
    exact pairProj_apply_ne_zero hij hij0
  · intro hsub e f
    have hd : ∀ g : Effect (quantumBaseNormSpace n), IsDiagonalEffect g :=
      fun g i j hij => absurd (Subsingleton.elim i j) hij
    exact diagonal_effects_joint (hd e) (hd f)

/-! ## Section 6: Unsharp effects can be joint without commuting -/

/-- `E = (1/2)(1 + (1/2) X)` on `Fin 2`. -/
noncomputable def unsharpX : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (1 / 2 : ℂ) • pauliX)

/-- `F = (1/2)(1 + (1/2) Z)` on `Fin 2`. -/
noncomputable def unsharpZ : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (1 / 2 : ℂ) • pauliZ)

/-- The table `G (s, t) = (1/4)(1 ± (1/2) X ± (1/2) Z)`, signs `boolSign s`, `boolSign t`. -/
noncomputable def unsharpTable (ab : Bool × Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 4 : ℂ) • (1 + (boolSign ab.1 * (1 / 2)) • pauliX + (boolSign ab.2 * (1 / 2)) • pauliZ)

/-- Every entry of `unsharpTable` is positive semidefinite: its entries are `p = (1 ± 1/2)/4`,
`r = (1 ∓ 1/2)/4`, `q = ±1/8`, with `q² = 1/64 ≤ 3/64 = p r`. -/
theorem unsharpTable_isPosSemidef (ab : Bool × Bool) : IsPosSemidef (unsharpTable ab) := by
  simpa [unsharpTable, unsharpTableAt] using
    unsharpTableAt_isPosSemidef (η := 1 / 2) (by norm_num) ab

/-- `G (true, true) + G (true, false) = E`. -/
theorem unsharpTable_x_one :
    unsharpTable (true, true) + unsharpTable (true, false) = unsharpX := by
  simpa [unsharpTable, unsharpTableAt, unsharpMatrix, unsharpX] using unsharpTableAt_row (1 / 2) true

/-- `G (false, true) + G (false, false) = 1 - E`. -/
theorem unsharpTable_x_zero :
    unsharpTable (false, true) + unsharpTable (false, false) = 1 - unsharpX := by
  simpa [unsharpTable, unsharpTableAt, unsharpMatrix, unsharpX] using unsharpTableAt_row (1 / 2) false

/-- `G (true, true) + G (false, true) = F`. -/
theorem unsharpTable_z_one :
    unsharpTable (true, true) + unsharpTable (false, true) = unsharpZ := by
  simpa [unsharpTable, unsharpTableAt, unsharpMatrix, unsharpZ] using unsharpTableAt_col (1 / 2) true

/-- `G (true, false) + G (false, false) = 1 - F`. -/
theorem unsharpTable_z_zero :
    unsharpTable (true, false) + unsharpTable (false, false) = 1 - unsharpZ := by
  simpa [unsharpTable, unsharpTableAt, unsharpMatrix, unsharpZ] using unsharpTableAt_col (1 / 2) false

/-- `E` is positive semidefinite (a sum of two table entries). -/
theorem unsharpX_isPosSemidef : IsPosSemidef unsharpX := by
  rw [← unsharpTable_x_one]
  exact (unsharpTable_isPosSemidef _).add (unsharpTable_isPosSemidef _)

/-- `1 - E` is positive semidefinite (a sum of two table entries). -/
theorem one_sub_unsharpX_isPosSemidef : IsPosSemidef (1 - unsharpX) := by
  rw [← unsharpTable_x_zero]
  exact (unsharpTable_isPosSemidef _).add (unsharpTable_isPosSemidef _)

/-- `F` is positive semidefinite (a sum of two table entries). -/
theorem unsharpZ_isPosSemidef : IsPosSemidef unsharpZ := by
  rw [← unsharpTable_z_one]
  exact (unsharpTable_isPosSemidef _).add (unsharpTable_isPosSemidef _)

/-- `1 - F` is positive semidefinite (a sum of two table entries). -/
theorem one_sub_unsharpZ_isPosSemidef : IsPosSemidef (1 - unsharpZ) := by
  rw [← unsharpTable_z_zero]
  exact (unsharpTable_isPosSemidef _).add (unsharpTable_isPosSemidef _)

/-- `E * F ≠ F * E`: their `(0, 1)` entries are `1/16` and `3/16`. -/
theorem unsharpX_mul_unsharpZ_ne : unsharpX * unsharpZ ≠ unsharpZ * unsharpX := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, unsharpX, unsharpZ, pauliX, pauliZ] at h01

/-- **`unsharp_joint_without_commuting`.** On `quantumBaseNormSpace (Fin 2)` there are two
effects with a joint table whose Riesz matrices do not commute: the effects of
`E = (1/2)(1 + (1/2) X)` and `F = (1/2)(1 + (1/2) Z)`, with the table
`G (±, ±) = (1/4)(1 ± (1/2) X ± (1/2) Z)`. -/
theorem unsharp_joint_without_commuting :
    ∃ e f : Effect (quantumBaseNormSpace (Fin 2)),
      JointEffectCompatible (quantumBaseNormSpace (Fin 2)) e f ∧
        rieszHerm e.form * rieszHerm f.form ≠ rieszHerm f.form * rieszHerm e.form := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine ⟨_, _, (unsharp_xz_joint_iff (1 / 2) h0 h1).mpr (by norm_num), ?_⟩
  simpa [unsharpEffect, rieszHerm_effectOfMatrix, unsharpMatrix, unsharpX, unsharpZ] using
    unsharpX_mul_unsharpZ_ne

end LayerJoins

#print axioms LayerJoins.diagonal_effects_joint
#print axioms LayerJoins.joint_with_basis_iff_diagonal
#print axioms LayerJoins.family_with_basis_pairwise_iff_diagonal
#print axioms LayerJoins.all_pairs_joint_iff_subsingleton
#print axioms LayerJoins.unsharp_joint_without_commuting
