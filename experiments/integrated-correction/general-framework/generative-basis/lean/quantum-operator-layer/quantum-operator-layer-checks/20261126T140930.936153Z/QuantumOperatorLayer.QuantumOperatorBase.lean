import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Finite-Dimensional Complex Operator Algebra Foundations (`QuantumOperatorBase`)

AI-written (`Worker M2a`, 26 November 2026). Shared foundation for `QuantumOperatorLayer`
(`IncompatibleObservables`, `SubalgebraBoundary`, `BellBlindness`, `PetzRecovery`, and
`QuantumCommutativeBridge`), compiled with Lean `v4.30.0-rc2` strictly against the verified
prebuilt Mathlib `.olean` whitelist (without `Matrix.PosDef`, `Matrix.Spectrum`, or `CFC`).

Contents:
1. `IsHermitian`, `IsUnitary`, `IsOrthoProjFamily`, `IsPosSemidef`, `IsPosDef` on finite types.
2. Polarization, finite-dimensional Cholesky/Gram factorization (`IsPosSemidef.exists_gram`),
   `IsPosSemidef.kronecker`, `IsPosSemidef.trace_mul_nonneg`, `IsPosDef.invertible`, and the
   Schur-complement block PSD criterion (`fromBlocks_isPosSemidef_iff_schur`).
3. `DensityState`, `SpectralWitness`, `PosSpectralWitness`, and `KrausChannel` (including
   composition, adjoint, and block-positivity preservation).
4. Hermitian split trace norm `traceNormSplit` and `traceDist` with triangle inequality,
   definiteness, universal CPTP data processing, spectral evaluation, and operator-norm duality.
-/

namespace QuantumOperatorLayer

open scoped Matrix Kronecker BigOperators

/-! ## Section 1: Hermitian Matrices, Quadratic Forms, and Unitary/Projection Families -/

/-- A square complex matrix is Hermitian if `Aᴴ = A`. -/
def IsHermitian {n : Type*} (A : Matrix n n ℂ) : Prop :=
  Aᴴ = A

theorem IsHermitian.eq {n : Type*} {A : Matrix n n ℂ} (hA : IsHermitian A) : Aᴴ = A :=
  hA

theorem IsHermitian.apply_conj {n : Type*} {A : Matrix n n ℂ} (hA : IsHermitian A) (i j : n) :
    A j i = star (A i j) := by
  have h := congrFun (congrFun hA j) i
  simpa [Matrix.conjTranspose_apply] using h.symm

theorem isHermitian_zero {n : Type*} : IsHermitian (0 : Matrix n n ℂ) := by
  simp [IsHermitian]

theorem isHermitian_one {n : Type*} [DecidableEq n] : IsHermitian (1 : Matrix n n ℂ) := by
  simp [IsHermitian]

theorem IsHermitian.add {n : Type*} {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) : IsHermitian (A + B) := by
  simp [IsHermitian, Matrix.conjTranspose_add, hA.eq, hB.eq]

theorem IsHermitian.sub {n : Type*} {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) : IsHermitian (A - B) := by
  simp [IsHermitian, Matrix.conjTranspose_sub, hA.eq, hB.eq]

theorem IsHermitian.neg {n : Type*} {A : Matrix n n ℂ}
    (hA : IsHermitian A) : IsHermitian (-A) := by
  simp [IsHermitian, Matrix.conjTranspose_neg, hA.eq]

theorem IsHermitian.smul_real {n : Type*} (r : ℝ) {A : Matrix n n ℂ}
    (hA : IsHermitian A) : IsHermitian ((r : ℂ) • A) := by
  simp [IsHermitian, Matrix.conjTranspose_smul, hA.eq]

theorem IsHermitian.sum {n ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, IsHermitian (f i)) : IsHermitian (∑ i ∈ s, f i) := by
  unfold IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hf i hi).eq

theorem IsHermitian.conj {m n : Type*} [Fintype m] (A : Matrix m n ℂ) {M : Matrix m m ℂ}
    (hM : IsHermitian M) : IsHermitian (Aᴴ * M * A) := by
  simp [IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc, hM.eq]

theorem IsHermitian.conj_right {m n : Type*} [Fintype m] (B : Matrix n m ℂ) {M : Matrix m m ℂ}
    (hM : IsHermitian M) : IsHermitian (B * M * Bᴴ) := by
  simp [IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc, hM.eq]

theorem isHermitian_conjTranspose_mul_self {m n : Type*} [Fintype m] (L : Matrix m n ℂ) :
    IsHermitian (Lᴴ * L) := by
  simp [IsHermitian, Matrix.conjTranspose_mul]

theorem isHermitian_mul_conjTranspose_self {m n : Type*} [Fintype n] (L : Matrix m n ℂ) :
    IsHermitian (L * Lᴴ) := by
  simp [IsHermitian, Matrix.conjTranspose_mul]

theorem isHermitian_diagonal_real {n : Type*} [DecidableEq n] (d : n → ℝ) :
    IsHermitian (Matrix.diagonal fun i => (d i : ℂ)) := by
  simp [IsHermitian, Matrix.diagonal_conjTranspose]

theorem isHermitian_kronecker {m n : Type*} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) : IsHermitian (A ⊗ₖ B) := by
  unfold IsHermitian
  rw [Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

theorem IsHermitian.fromBlocks {l m : Type*} {A : Matrix l l ℂ} {B : Matrix l m ℂ}
    {C : Matrix m l ℂ} {D : Matrix m m ℂ}
    (hA : IsHermitian A) (hD : IsHermitian D) (hCB : C = Bᴴ) :
    IsHermitian (Matrix.fromBlocks A B C D) := by
  unfold IsHermitian
  rw [Matrix.fromBlocks_conjTranspose, hA.eq, hD.eq, hCB, Matrix.conjTranspose_conjTranspose]

theorem IsHermitian.fromBlocks_self {l m : Type*} {A : Matrix l l ℂ} {B : Matrix l m ℂ}
    {D : Matrix m m ℂ} (hA : IsHermitian A) (hD : IsHermitian D) :
    IsHermitian (Matrix.fromBlocks A B Bᴴ D) :=
  hA.fromBlocks hD rfl

theorem quadForm_conj {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (M : Matrix m m ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((Aᴴ * M * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    Matrix.mulVec_mulVec]

theorem IsHermitian.quadForm_im_zero {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : IsHermitian A) (v : n → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have hstar : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    calc
      star (star v ⬝ᵥ (A *ᵥ v)) = star (A *ᵥ v) ⬝ᵥ v := by
        rw [Matrix.star_dotProduct, star_star]
      _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = (star v ᵥ* A) ⬝ᵥ v := by rw [hA.eq]
      _ = star v ⬝ᵥ (A *ᵥ v) := (Matrix.dotProduct_mulVec (star v) A v).symm
  exact Complex.conj_eq_iff_im.mp hstar

theorem IsHermitian.diag_im_zero {n : Type*} {A : Matrix n n ℂ}
    (hA : IsHermitian A) (i : n) : (A i i).im = 0 := by
  have hstar : star (A i i) = A i i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) i
  exact Complex.conj_eq_iff_im.mp hstar

theorem IsHermitian.trace_im_zero {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : IsHermitian A) : A.trace.im = 0 := by
  have hstar : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  exact Complex.conj_eq_iff_im.mp hstar

theorem IsHermitian.trace_re_eq {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : IsHermitian A) : (A.trace.re : ℂ) = A.trace :=
  Complex.ext rfl (by simp [hA.trace_im_zero])

theorem IsHermitian.eq_zero_of_quadForm_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A)
    (hquad : ∀ v : n → ℂ, (star v ⬝ᵥ (A *ᵥ v)).re = 0) : A = 0 := by
  have hzero : ∀ v : n → ℂ, star v ⬝ᵥ (A *ᵥ v) = 0 := fun v =>
    Complex.ext (hquad v) (hA.quadForm_im_zero v)
  have hdiag : ∀ i : n, A i i = 0 := fun i => by
    have h := hzero (Pi.single i (1 : ℂ))
    simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using h
  ext i j
  have h1 := hzero ((Pi.single i (1 : ℂ) : n → ℂ) + Pi.single j 1)
  have h2 := hzero ((Pi.single i (1 : ℂ) : n → ℂ) + Complex.I • Pi.single j 1)
  have hs1 : star ((Pi.single i (1 : ℂ) : n → ℂ) + Pi.single j 1) =
      Pi.single i 1 + Pi.single j 1 := by
    ext k; simp [Pi.single_apply]
  have hs2 : star ((Pi.single i (1 : ℂ) : n → ℂ) + Complex.I • Pi.single j 1) =
      Pi.single i 1 + (-Complex.I) • Pi.single j 1 := by
    ext k; simp [Pi.single_apply]; split_ifs <;> simp
  rw [hs1, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct] at h1
  rw [hs2, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    add_dotProduct] at h2
  simp only [dotProduct_smul, smul_dotProduct, Matrix.mulVec_single, smul_eq_mul,
    MulOpposite.op_one, one_smul] at h1 h2
  have hcol : ∀ a b : n, (Pi.single a (1 : ℂ) : n → ℂ) ⬝ᵥ A.col b = A a b := fun a b => by
    simp [dotProduct, Pi.single_apply]
  rw [hcol i i, hcol j i, hcol i j, hcol j j, hdiag i, hdiag j] at h1 h2
  have hsum : A j i + A i j = 0 := by
    simpa [zero_add, add_zero] using h1
  have hdiff : (-Complex.I) * A j i + Complex.I * A i j = 0 := by
    simpa [mul_zero, zero_add, add_zero, neg_mul] using h2
  have hI : Complex.I * (A i j + A j i) + ((-Complex.I) * A j i + Complex.I * A i j) = 0 := by
    rw [add_comm (A i j) (A j i), hsum, mul_zero, zero_add, hdiff]
  have h2I : (2 * Complex.I) * A i j = 0 := by linear_combination hI
  have h2Ine : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
  exact (mul_eq_zero.mp h2I).resolve_left h2Ine

theorem IsHermitian.ext_quadForm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : IsHermitian A) (hB : IsHermitian B)
    (hquad : ∀ v : n → ℂ, (star v ⬝ᵥ (A *ᵥ v)).re = (star v ⬝ᵥ (B *ᵥ v)).re) : A = B := by
  have hsub : A - B = 0 := (hA.sub hB).eq_zero_of_quadForm_eq_zero fun v => by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_eq_zero]
    exact hquad v
  exact sub_eq_zero.mp hsub

/-- Unitary matrix predicate (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`). -/
def IsUnitary {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

theorem isUnitary_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsUnitary (1 : Matrix n n ℂ) := by
  simp [IsUnitary]

theorem IsUnitary.conjTranspose {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : IsUnitary U) : IsUnitary Uᴴ :=
  ⟨by simpa using hU.2, by simpa using hU.1⟩

theorem IsUnitary.mulVec_ne_zero {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : IsUnitary U) {v : n → ℂ} (hv : v ≠ 0) : U *ᵥ v ≠ 0 := by
  intro h
  apply hv
  calc
    v = (1 : Matrix n n ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (Uᴴ * U) *ᵥ v := by rw [hU.1]
    _ = Uᴴ *ᵥ (U *ᵥ v) := (Matrix.mulVec_mulVec v Uᴴ U).symm
    _ = Uᴴ *ᵥ 0 := by rw [h]
    _ = 0 := Matrix.mulVec_zero Uᴴ

/-- A finite complete family of mutually orthogonal star projections. -/
def IsOrthoProjFamily {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (P : κ → Matrix n n ℂ) : Prop :=
  (∀ k, IsStarProjection (P k)) ∧ (∑ k, P k = 1) ∧ (∀ j k, j ≠ k → P j * P k = 0)

theorem isHermitian_of_starProjection {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsStarProjection P) : IsHermitian P :=
  hP.isSelfAdjoint

/-! ## Section 2: Positive Semidefinite & Positive Definite Matrices -/

/-- A square complex matrix is positive semidefinite if it is Hermitian and has nonnegative
real quadratic form `0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re` for all `v : n → ℂ`. -/
def IsPosSemidef {n : Type*} [Fintype n] (M : Matrix n n ℂ) : Prop :=
  IsHermitian M ∧ ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re

/-- A square complex matrix is positive definite if it is Hermitian and has strictly positive
real quadratic form `0 < (star v ⬝ᵥ (M *ᵥ v)).re` for all nonzero `v : n → ℂ`. -/
def IsPosDef {n : Type*} [Fintype n] (M : Matrix n n ℂ) : Prop :=
  IsHermitian M ∧ ∀ v : n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re

theorem IsPosDef.psd {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : IsPosDef M) :
    IsPosSemidef M := by
  refine ⟨hM.1, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · exact le_of_lt (hM.2 v hv)

theorem isPosSemidef_zero {n : Type*} [Fintype n] : IsPosSemidef (0 : Matrix n n ℂ) :=
  ⟨isHermitian_zero, fun v => by simp⟩

theorem isPosSemidef_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsPosSemidef (1 : Matrix n n ℂ) := by
  refine ⟨isHermitian_one, fun v => ?_⟩
  simp only [Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ ((starRingEnd ℂ) (v i) * v i).re
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg (v i).re, mul_self_nonneg (v i).im]

theorem isPosDef_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsPosDef (1 : Matrix n n ℂ) := by
  refine ⟨isHermitian_one, fun v hv => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  simp only [Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · change 0 ≤ ((starRingEnd ℂ) (v i) * v i).re
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_self_nonneg (v i).re, mul_self_nonneg (v i).im]
  · change 0 < ((starRingEnd ℂ) (v i₀) * v i₀).re
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hri : (v i₀).re ≠ 0 ∨ (v i₀).im ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hi₀ (Complex.ext hboth.1 hboth.2)
    rcases hri with hr | hi
    · nlinarith [mul_self_pos.mpr hr, mul_self_nonneg (v i₀).im]
    · nlinarith [mul_self_nonneg (v i₀).re, mul_self_pos.mpr hi]

theorem IsPosSemidef.add {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : IsPosSemidef A) (hB : IsPosSemidef B) : IsPosSemidef (A + B) := by
  refine ⟨hA.1.add hB.1, fun v => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  exact add_nonneg (hA.2 v) (hB.2 v)

theorem IsPosSemidef.smul_nonneg {n : Type*} [Fintype n] {r : ℝ} (hr : 0 ≤ r)
    {A : Matrix n n ℂ} (hA : IsPosSemidef A) : IsPosSemidef ((r : ℂ) • A) := by
  refine ⟨hA.1.smul_real r, fun v => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_nonneg hr (hA.2 v)

theorem IsPosSemidef.sum {n ι : Type*} [Fintype n] (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, IsPosSemidef (f i)) : IsPosSemidef (∑ i ∈ s, f i) := by
  refine ⟨IsHermitian.sum s f fun i hi => (hf i hi).1, fun v => ?_⟩
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun i hi => (hf i hi).2 v

theorem IsPosSemidef.gram {m n : Type*} [Fintype m] [Fintype n] (L : Matrix m n ℂ) :
    IsPosSemidef (Lᴴ * L) := by
  refine ⟨isHermitian_conjTranspose_mul_self L, fun v => ?_⟩
  have hq : star v ⬝ᵥ ((Lᴴ * L) *ᵥ v) = star (L *ᵥ v) ⬝ᵥ (L *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [hq, dotProduct, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ ((starRingEnd ℂ) ((L *ᵥ v) i) * (L *ᵥ v) i).re
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg ((L *ᵥ v) i).re, mul_self_nonneg ((L *ᵥ v) i).im]

theorem IsPosSemidef.gram_left {m n : Type*} [Fintype m] [Fintype n] (L : Matrix m n ℂ) :
    IsPosSemidef (L * Lᴴ) := by
  have h := IsPosSemidef.gram Lᴴ
  simpa [Matrix.conjTranspose_conjTranspose] using h

theorem isPosSemidef_of_starProjection {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsStarProjection P) : IsPosSemidef P := by
  have hEq : Pᴴ * P = P := by
    rw [(isHermitian_of_starProjection hP).eq]
    exact hP.isIdempotentElem
  rw [← hEq]
  exact IsPosSemidef.gram P

theorem IsPosSemidef.conj {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) {M : Matrix m m ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef (Aᴴ * M * A) := by
  refine ⟨hM.1.conj A, fun v => ?_⟩
  rw [quadForm_conj]
  exact hM.2 (A *ᵥ v)

theorem IsPosSemidef.conj_right {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix n m ℂ) {M : Matrix m m ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef (B * M * Bᴴ) := by
  simpa [Matrix.conjTranspose_conjTranspose] using hM.conj Bᴴ

theorem IsPosSemidef.diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsPosSemidef (Matrix.diagonal fun i => (d i : ℂ)) := by
  refine ⟨isHermitian_diagonal_real d, fun v => ?_⟩
  simp only [Matrix.mulVec_diagonal, dotProduct, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h : (star (v i) * ((d i : ℂ) * v i)).re =
      d i * ((v i).re * (v i).re + (v i).im * (v i).im) := by
    simp [Complex.mul_re]; ring
  change 0 ≤ (star (v i) * ((d i : ℂ) * v i)).re
  rw [h]
  exact mul_nonneg (hd i) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem IsPosDef.diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    IsPosDef (Matrix.diagonal fun i => (d i : ℂ)) := by
  refine ⟨isHermitian_diagonal_real d, fun v hv => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  simp only [Matrix.mulVec_diagonal, dotProduct, Complex.re_sum]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have h : (star (v i) * ((d i : ℂ) * v i)).re =
        d i * ((v i).re * (v i).re + (v i).im * (v i).im) := by
      simp [Complex.mul_re]; ring
    change 0 ≤ (star (v i) * ((d i : ℂ) * v i)).re
    rw [h]
    exact mul_nonneg (le_of_lt (hd i)) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  · have h : (star (v i₀) * ((d i₀ : ℂ) * v i₀)).re =
        d i₀ * ((v i₀).re * (v i₀).re + (v i₀).im * (v i₀).im) := by
      simp [Complex.mul_re]; ring
    change 0 < (star (v i₀) * ((d i₀ : ℂ) * v i₀)).re
    rw [h]
    have hri : (v i₀).re ≠ 0 ∨ (v i₀).im ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hi₀ (Complex.ext hboth.1 hboth.2)
    have hpos : 0 < (v i₀).re * (v i₀).re + (v i₀).im * (v i₀).im := by
      rcases hri with hr | hi
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hi)
    exact mul_pos (hd i₀) hpos

theorem IsPosSemidef.diag_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) (i : n) : 0 ≤ (M i i).re := by
  simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using hM.2 (Pi.single i 1)

theorem IsPosDef.diag_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) (i : n) : 0 < (M i i).re := by
  have hne : (Pi.single i (1 : ℂ) : n → ℂ) ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp at hi
  simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using hM.2 (Pi.single i 1) hne

theorem IsPosSemidef.trace_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) : 0 ≤ M.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => hM.diag_nonneg i

theorem IsPosDef.trace_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) : 0 < M.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact Finset.sum_pos' (fun i _ => hM.psd.diag_nonneg i) ⟨i₀, Finset.mem_univ i₀, hM.diag_pos i₀⟩

theorem IsPosSemidef.apply_eq_zero_of_diag_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) {i : n} (hii : (M i i).re = 0) (j : n) :
    M i j = 0 ∧ M j i = 0 := by
  by_cases hij : i = j
  · subst hij
    have hz : M i i = 0 := Complex.ext hii (hM.1.diag_im_zero i)
    exact ⟨hz, hz⟩
  · have hMii : M i i = 0 := Complex.ext hii (hM.1.diag_im_zero i)
    have hMji : M j i = star (M i j) := hM.1.apply_conj i j
    have hcol : ∀ a b : n, (Pi.single a (1 : ℂ) : n → ℂ) ⬝ᵥ M.col b = M a b := fun a b => by
      simp [dotProduct, Pi.single_apply]
    have hre_eval : ∀ t : ℝ, 0 ≤ 2 * t * (M i j).re + (M j j).re := fun t => by
      let v : n → ℂ := (t : ℂ) • (Pi.single i (1 : ℂ) : n → ℂ) + Pi.single j 1
      have hq := hM.2 v
      have hstar : star v = (t : ℂ) • Pi.single i 1 + Pi.single j 1 := by
        ext k; simp [v, Pi.single_apply]; split_ifs <;> simp
      have hval : star v ⬝ᵥ (M *ᵥ v) =
          (t : ℂ) * (t : ℂ) * M i i + (t : ℂ) * M i j + (t : ℂ) * M j i + M j j := by
        rw [hstar]
        dsimp [v]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          add_dotProduct]
        simp only [dotProduct_smul, smul_dotProduct, Matrix.mulVec_single,
          MulOpposite.op_one, one_smul, hcol, Complex.real_smul]
        ring
      rw [hval, hMii, mul_zero, zero_add] at hq
      have hcalc : ((t : ℂ) * M i j + (t : ℂ) * M j i + M j j).re =
          2 * t * (M i j).re + (M j j).re := by
        rw [hMji]
        simp [Complex.add_re, Complex.mul_re]
        ring
      linarith [hq, hcalc]
    have him_eval : ∀ t : ℝ, 0 ≤ 2 * t * (M i j).im + (M j j).re := fun t => by
      let v : n → ℂ := (t : ℂ) • (Complex.I • (Pi.single i (1 : ℂ) : n → ℂ)) + Pi.single j 1
      have hq := hM.2 v
      have hstar : star v = (-(t : ℂ) * Complex.I) • Pi.single i 1 + Pi.single j 1 := by
        ext k; simp [v, Pi.single_apply]; split_ifs <;> simp [mul_comm]
      have hval : star v ⬝ᵥ (M *ᵥ v) =
          (t : ℂ) * (t : ℂ) * M i i + (t : ℂ) * Complex.I * M j i -
            (t : ℂ) * Complex.I * M i j + M j j := by
        rw [hstar]
        dsimp [v]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
          add_dotProduct, add_dotProduct]
        simp only [dotProduct_smul, smul_dotProduct, Matrix.mulVec_single,
          MulOpposite.op_one, one_smul, hcol, Complex.real_smul]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hval, hMii, mul_zero, zero_add] at hq
      have hcalc : ((t : ℂ) * Complex.I * M j i - (t : ℂ) * Complex.I * M i j + M j j).re =
          2 * t * (M i j).im + (M j j).re := by
        rw [hMji]
        simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
        ring
      linarith [hq, hcalc]
    have hre : (M i j).re = 0 := by
      by_contra hne
      have hbad := hre_eval (-((M j j).re + 1) / (2 * (M i j).re))
      have h2 : 2 * (-((M j j).re + 1) / (2 * (M i j).re)) * (M i j).re = -((M j j).re + 1) := by
        field_simp
      linarith
    have him : (M i j).im = 0 := by
      by_contra hne
      have hbad := him_eval (-((M j j).re + 1) / (2 * (M i j).im))
      have h2 : 2 * (-((M j j).re + 1) / (2 * (M i j).im)) * (M i j).im = -((M j j).re + 1) := by
        field_simp
      linarith
    have hz : M i j = 0 := Complex.ext hre him
    refine ⟨hz, ?_⟩
    rw [hMji, hz, star_zero]

theorem IsPosSemidef.trace_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) : M.trace.re = 0 ↔ M = 0 := by
  constructor
  · intro htr
    rw [Matrix.trace, Complex.re_sum] at htr
    have hdiag : ∀ i ∈ Finset.univ, (M i i).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hM.diag_nonneg i).mp htr
    ext i j
    exact (hM.apply_eq_zero_of_diag_zero (hdiag i (Finset.mem_univ i)) j).1
  · intro hzero
    subst hzero
    simp

theorem IsPosSemidef.eq_zero_of_trace_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) (htr : M.trace = 0) : M = 0 :=
  hM.trace_eq_zero_iff.mp (by rw [htr]; simp)

theorem IsPosSemidef.exists_gram_fin :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℂ), IsPosSemidef M →
      ∃ L : Matrix (Fin k) (Fin k) ℂ, M = L * Lᴴ
  | 0, M, _ => ⟨0, by ext i; exact Fin.elim0 i⟩
  | k + 1, M, hM => by
    let d : ℝ := (M 0 0).re
    have hd_nonneg : 0 ≤ d := hM.diag_nonneg 0
    have hM00 : M 0 0 = (d : ℂ) := Complex.ext rfl (hM.1.diag_im_zero 0)
    by_cases hd0 : d = 0
    · have hrowcol : ∀ j : Fin (k + 1), M 0 j = 0 ∧ M j 0 = 0 :=
        hM.apply_eq_zero_of_diag_zero hd0
      let M' : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => M i.succ j.succ
      have hM' : IsPosSemidef M' := by
        refine ⟨?_, fun w => ?_⟩
        · ext i j
          simpa [M', Matrix.conjTranspose_apply] using (hM.1.apply_conj j.succ i.succ).symm
        · let v : Fin (k + 1) → ℂ := Fin.cons 0 w
          have hv : star v ⬝ᵥ (M *ᵥ v) = star w ⬝ᵥ (M' *ᵥ w) := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, v, Pi.star_apply,
              Fin.cons_zero, Fin.cons_succ, star_zero, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(hrowcol i.succ).2, zero_mul, zero_add]
            rfl
          rw [← hv]
          exact hM.2 v
      obtain ⟨L', hL'⟩ := IsPosSemidef.exists_gram_fin k M' hM'
      let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
        Matrix.of fun a b => Fin.cases 0 (fun i => Fin.cases 0 (fun j => L' i j) b) a
      refine ⟨L, ?_⟩
      ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) b) a
      · refine Fin.cases ?_ (fun j => ?_) b
        · simp [L, (hrowcol 0).1]
        · simp [L, (hrowcol j.succ).1]
      · simp [L, (hrowcol i.succ).2]
      · have hL'ij : M' i j = (L' * L'ᴴ) i j := congrFun (congrFun hL' i) j
        simpa [L, M', Matrix.mul_apply, Matrix.conjTranspose_apply] using hL'ij
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      let u : Fin k → ℂ := fun i => M i.succ 0
      have hM0s : ∀ j : Fin k, M 0 j.succ = star (u j) := fun j => hM.1.apply_conj j.succ 0
      let S : Matrix (Fin k) (Fin k) ℂ :=
        Matrix.of fun i j => M i.succ j.succ - u i * star (u j) / (d : ℂ)
      have hS : IsPosSemidef S := by
        refine ⟨?_, fun w => ?_⟩
        · ext i j
          simp only [S, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_div₀,
            star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
          rw [← Complex.star_def, (hM.1.apply_conj j.succ i.succ).symm]
        · let s : ℂ := ∑ j : Fin k, star (u j) * w j
          let α : ℂ := -(s / (d : ℂ))
          let v : Fin (k + 1) → ℂ := Fin.cons α w
          have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hd_pos)
          have hrow0 : M 0 0 * α + ∑ j : Fin k, M 0 j.succ * w j = 0 := by
            rw [hM00]
            have hs_eq : ∑ j : Fin k, M 0 j.succ * w j = s :=
              Finset.sum_congr rfl fun j _ => by rw [hM0s j]
            rw [hs_eq]
            dsimp [α]
            field_simp
            ring
          have hquad_eq : star v ⬝ᵥ (M *ᵥ v) = star w ⬝ᵥ (S *ᵥ w) := by
            have hLHS : star v ⬝ᵥ (M *ᵥ v) =
                star α * (M 0 0 * α + ∑ j : Fin k, M 0 j.succ * w j) +
                  ∑ i : Fin k, star (w i) * (u i * α + ∑ j : Fin k, M i.succ j.succ * w j) := by
              simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, v, Fin.cons_zero,
                Fin.cons_succ, u]
              rfl
            rw [hLHS, hrow0, mul_zero, zero_add]
            have hRHS : star w ⬝ᵥ (S *ᵥ w) =
                (∑ i : Fin k, star (w i) * ∑ j : Fin k, M i.succ j.succ * w j) -
                  (∑ i : Fin k, star (w i) * u i) * s / (d : ℂ) := by
              simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply]
              calc
                ∑ i : Fin k, star (w i) *
                    ∑ j : Fin k, (M i.succ j.succ - u i * star (u j) / (d : ℂ)) * w j
                    = ∑ i : Fin k, (star (w i) * ∑ j : Fin k, M i.succ j.succ * w j -
                        star (w i) * u i * s / (d : ℂ)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
                  congr 1
                  simp_rw [div_mul_eq_mul_div, mul_assoc, ← Finset.sum_div, ← Finset.mul_sum]
                  exact mul_div_assoc' _ _ _
                _ = (∑ i : Fin k, star (w i) * ∑ j : Fin k, M i.succ j.succ * w j) -
                      (∑ i : Fin k, star (w i) * u i) * s / (d : ℂ) := by
                  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
            rw [hRHS]
            calc
              ∑ i : Fin k, star (w i) * (u i * α + ∑ j : Fin k, M i.succ j.succ * w j)
                  = (∑ i : Fin k, star (w i) * ∑ j : Fin k, M i.succ j.succ * w j) +
                      (∑ i : Fin k, star (w i) * u i) * α := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
                rw [add_comm]
              _ = (∑ i : Fin k, star (w i) * ∑ j : Fin k, M i.succ j.succ * w j) -
                    (∑ i : Fin k, star (w i) * u i) * s / (d : ℂ) := by
                dsimp [α]
                ring
          rw [← hquad_eq]
          exact hM.2 v
      obtain ⟨L', hL'⟩ := IsPosSemidef.exists_gram_fin k S hS
      let r : ℝ := Real.sqrt d
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      have hr_sq : (r : ℂ) * (r : ℂ) = (d : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_nonneg]
      let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
        Matrix.of fun a b =>
          Fin.cases (Fin.cases (r : ℂ) (fun _ => 0) b)
            (fun i => Fin.cases (u i / (r : ℂ)) (fun j => L' i j) b) a
      refine ⟨L, ?_⟩
      ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) b) a
      · refine Fin.cases ?_ (fun j => ?_) b
        · simp [L, hM00, hr_sq]
        · simp [L, hM0s j]
          field_simp [hrC]
      · simp [L, u]
        field_simp [hrC]
      · have hL'ij : S i j = (L' * L'ᴴ) i j := congrFun (congrFun hL' i) j
        simp only [L, Matrix.of_apply, Matrix.conjTranspose_apply, Fin.cases_succ, Fin.cases_zero]
        have hsum_L' : ∑ x : Fin k, L' i x * star (L' j x) = S i j := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hL'ij.symm
        rw [hsum_L']
        simp only [S, Matrix.of_apply, star_div₀, Complex.star_def, Complex.conj_ofReal]
        calc
          M i.succ j.succ = u i * star (u j) / (d : ℂ) +
              (M i.succ j.succ - u i * star (u j) / (d : ℂ)) := by ring
          _ = u i / (r : ℂ) * (star (u j) / (r : ℂ)) +
              (M i.succ j.succ - u i * star (u j) / (d : ℂ)) := by
            congr 1
            rw [div_mul_div_comm, hr_sq]

/-- Finite-dimensional Cholesky/Gram factorization: every PSD matrix factors as `L * Lᴴ`. -/
theorem IsPosSemidef.exists_gram {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) :
    ∃ L : Matrix n n ℂ, M = L * Lᴴ := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let Mf : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := Matrix.reindex e e M
  have hMf : IsPosSemidef Mf := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      simp only [Mf, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact (hM.1.apply_conj (e.symm j) (e.symm i)).symm
    · let w : n → ℂ := fun x => v (e x)
      have hq : star v ⬝ᵥ (Mf *ᵥ v) = star w ⬝ᵥ (M *ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Mf, Matrix.reindex_apply,
          Matrix.submatrix_apply, w]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Equiv.symm_apply_apply]
        congr 1
        rw [← Equiv.sum_comp e]
        simp
      rw [hq]
      exact hM.2 w
  obtain ⟨Lf, hLf⟩ := IsPosSemidef.exists_gram_fin (Fintype.card n) Mf hMf
  refine ⟨Matrix.reindex e.symm e.symm Lf, ?_⟩
  have hcomp : Matrix.reindex e.symm e.symm Lf * (Matrix.reindex e.symm e.symm Lf)ᴴ =
      Matrix.reindex e.symm e.symm (Lf * Lfᴴ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm]
    rw [← Equiv.sum_comp e]
  rw [hcomp, ← hLf]
  ext i j
  simp [Mf]

theorem IsPosSemidef.kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : IsPosSemidef A) (hB : IsPosSemidef B) :
    IsPosSemidef (A ⊗ₖ B) := by
  obtain ⟨L, rfl⟩ := hA.exists_gram
  obtain ⟨R, rfl⟩ := hB.exists_gram
  rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  exact IsPosSemidef.gram_left (L ⊗ₖ R)

theorem IsPosSemidef.trace_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : IsPosSemidef A) (hB : IsPosSemidef B) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨L, rfl⟩ := hA.exists_gram
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm L (Lᴴ * B)]
  exact (hB.conj L).trace_nonneg

theorem IsPosSemidef.trace_mul_im_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : IsPosSemidef A) (hB : IsPosSemidef B) :
    (A * B).trace.im = 0 := by
  obtain ⟨L, rfl⟩ := hA.exists_gram
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm L (Lᴴ * B)]
  exact (hB.conj L).1.trace_im_zero

theorem IsPosSemidef.one_add_of_one_sub_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) (hBound : IsPosSemidef (1 - A * A)) :
    IsPosSemidef (1 + A) := by
  refine ⟨isHermitian_one.add hA, fun v => ?_⟩
  let u : n → ℂ := A *ᵥ v
  have hu_norm : star u ⬝ᵥ u = star v ⬝ᵥ ((A * A) *ᵥ v) := by
    calc
      star u ⬝ᵥ u = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := rfl
      _ = (star v ᵥ* Aᴴ) ⬝ᵥ (A *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Aᴴ *ᵥ (A *ᵥ v)) := (Matrix.dotProduct_mulVec (star v) Aᴴ (A *ᵥ v)).symm
      _ = star v ⬝ᵥ ((A * A) *ᵥ v) := by rw [hA.eq, Matrix.mulVec_mulVec]
  have h1 : 0 ≤ (star v ⬝ᵥ v).re - (star u ⬝ᵥ u).re := by
    have hq := hBound.2 v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at hq
    rw [← hu_norm] at hq
    exact hq
  have hsq : 0 ≤ (star (v + u) ⬝ᵥ (v + u)).re := by
    have h := isPosSemidef_one.2 (v + u)
    simpa [Matrix.one_mulVec] using h
  have huv_conj : star u ⬝ᵥ v = star (star v ⬝ᵥ u) := Matrix.star_dotProduct u v
  have hexp : (star (v + u) ⬝ᵥ (v + u)).re =
      (star v ⬝ᵥ v).re + 2 * (star v ⬝ᵥ u).re + (star u ⬝ᵥ u).re := by
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      huv_conj, Complex.add_re, Complex.add_re, Complex.add_re,
      Complex.star_def, Complex.conj_re]
    ring
  have hsum : 0 ≤ 2 * ((star v ⬝ᵥ v).re + (star v ⬝ᵥ u).re) := by linarith
  have hle : 0 ≤ (star v ⬝ᵥ v).re + (star v ⬝ᵥ u).re := by linarith
  simpa [u, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Complex.add_re] using hle

theorem IsPosSemidef.one_sub_of_one_sub_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) (hBound : IsPosSemidef (1 - A * A)) :
    IsPosSemidef (1 - A) := by
  have hNeg : IsHermitian (-A) := hA.neg
  have hNegBound : IsPosSemidef (1 - (-A) * (-A)) := by simpa using hBound
  simpa [sub_eq_add_neg] using IsPosSemidef.one_add_of_one_sub_sq hNeg hNegBound

theorem IsPosSemidef.abs_trace_mul_le_trace {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsPosSemidef P)
    {A : Matrix n n ℂ} (hA : IsHermitian A) (hBound : IsPosSemidef (1 - A * A)) :
    |(A * P).trace.re| ≤ P.trace.re := by
  have h1p := (IsPosSemidef.one_add_of_one_sub_sq hA hBound).trace_mul_nonneg hP
  have h1m := (IsPosSemidef.one_sub_of_one_sub_sq hA hBound).trace_mul_nonneg hP
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, Complex.add_re] at h1p
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h1m
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem IsPosDef.det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := hM.2 v hv
  rw [hMv, dotProduct_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem IsPosDef.isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM.det_ne_zero)

/-- Constructive `Invertible M` witness from `IsPosDef M`. -/
@[implicit_reducible]
noncomputable def IsPosDef.invertible {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) : Invertible M :=
  Classical.choice hM.isUnit.nonempty_invertible

theorem IsPosDef.inv_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) : IsPosDef M⁻¹ := by
  letI := hM.invertible
  refine ⟨?_, fun v hv => ?_⟩
  · unfold IsHermitian
    rw [Matrix.conjTranspose_nonsing_inv, hM.1.eq]
  · let w : n → ℂ := M⁻¹ *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro hw
      apply hv
      calc
        v = (M * M⁻¹) *ᵥ v := by simp
        _ = M *ᵥ w := (Matrix.mulVec_mulVec v M M⁻¹).symm
        _ = M *ᵥ 0 := by rw [hw]
        _ = 0 := Matrix.mulVec_zero M
    have hMw : M *ᵥ w = v := by
      calc
        M *ᵥ w = (M * M⁻¹) *ᵥ v := Matrix.mulVec_mulVec v M M⁻¹
        _ = v := by simp
    have hq : star v ⬝ᵥ (M⁻¹ *ᵥ v) = star w ⬝ᵥ (M *ᵥ w) := by
      calc
        star v ⬝ᵥ (M⁻¹ *ᵥ v) = star (M *ᵥ w) ⬝ᵥ w := by rw [hMw]
        _ = (star w ᵥ* Mᴴ) ⬝ᵥ w := by rw [Matrix.star_mulVec]
        _ = star w ⬝ᵥ (Mᴴ *ᵥ w) := (Matrix.dotProduct_mulVec (star w) Mᴴ w).symm
        _ = star w ⬝ᵥ (M *ᵥ w) := by rw [hM.1.eq]
    rw [hq]
    exact hM.2 w hw_ne

/-! ## Section 3: Block Positivity and Schur-Complement Criterion -/

theorem IsPosSemidef.fromBlocks_diag {l m : Type*} [Fintype l] [Fintype m]
    {A : Matrix l l ℂ} {D : Matrix m m ℂ}
    (hA : IsPosSemidef A) (hD : IsPosSemidef D) :
    IsPosSemidef (Matrix.fromBlocks A 0 0 D) := by
  refine ⟨hA.1.fromBlocks hD.1 (by simp), fun v => ?_⟩
  have hv : (Matrix.fromBlocks A (0 : Matrix l m ℂ) 0 D) *ᵥ v =
      Sum.elim (A *ᵥ (v ∘ Sum.inl)) (D *ᵥ (v ∘ Sum.inr)) := by
    ext x
    rcases x with i | j
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hv, Matrix.dotProduct_block]
  simp only [Complex.add_re]
  have hinl : ((star v) ∘ Sum.inl) ⬝ᵥ ((Sum.elim (A *ᵥ (v ∘ Sum.inl)) (D *ᵥ (v ∘ Sum.inr))) ∘ Sum.inl) =
      star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) := rfl
  have hinr : ((star v) ∘ Sum.inr) ⬝ᵥ ((Sum.elim (A *ᵥ (v ∘ Sum.inl)) (D *ᵥ (v ∘ Sum.inr))) ∘ Sum.inr) =
      star (v ∘ Sum.inr) ⬝ᵥ (D *ᵥ (v ∘ Sum.inr)) := rfl
  rw [hinl, hinr]
  exact add_nonneg (hA.2 (v ∘ Sum.inl)) (hD.2 (v ∘ Sum.inr))

theorem IsPosSemidef.toBlocks₁₁ {l m : Type*} [Fintype l] [Fintype m]
    {M : Matrix (l ⊕ m) (l ⊕ m) ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef M.toBlocks₁₁ := by
  refine ⟨?_, fun w => ?_⟩
  · ext i j; simpa [Matrix.toBlocks₁₁, Matrix.conjTranspose_apply] using
      (hM.1.apply_conj (Sum.inl j) (Sum.inl i)).symm
  · let v : l ⊕ m → ℂ := Sum.elim w 0
    have hq : star v ⬝ᵥ (M *ᵥ v) = star w ⬝ᵥ (M.toBlocks₁₁ *ᵥ w) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, v, Matrix.toBlocks₁₁]
    rw [← hq]
    exact hM.2 v

theorem IsPosSemidef.toBlocks₂₂ {l m : Type*} [Fintype l] [Fintype m]
    {M : Matrix (l ⊕ m) (l ⊕ m) ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef M.toBlocks₂₂ := by
  refine ⟨?_, fun w => ?_⟩
  · ext i j; simpa [Matrix.toBlocks₂₂, Matrix.conjTranspose_apply] using
      (hM.1.apply_conj (Sum.inr j) (Sum.inr i)).symm
  · let v : l ⊕ m → ℂ := Sum.elim 0 w
    have hq : star v ⬝ᵥ (M *ᵥ v) = star w ⬝ᵥ (M.toBlocks₂₂ *ᵥ w) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, v, Matrix.toBlocks₂₂]
    rw [← hq]
    exact hM.2 v

/-- Schur-complement criterion for 2×2 block positive semidefiniteness (using `fromBlocks_eq_of_invertible₂₂`). -/
theorem fromBlocks_isPosSemidef_iff_schur {l m : Type*} [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] {A : Matrix l l ℂ} {B : Matrix l m ℂ} {D : Matrix m m ℂ}
    (hD : IsPosDef D) :
    IsPosSemidef (Matrix.fromBlocks A B Bᴴ D) ↔ IsPosSemidef (A - B * D⁻¹ * Bᴴ) := by
  letI := hD.invertible
  let L : Matrix (l ⊕ m) (l ⊕ m) ℂ := Matrix.fromBlocks 1 (B * ⅟D) 0 1
  let Linv : Matrix (l ⊕ m) (l ⊕ m) ℂ := Matrix.fromBlocks 1 (-(B * ⅟D)) 0 1
  have hL_conj : (Matrix.fromBlocks (1 : Matrix l l ℂ) 0 (⅟D * Bᴴ) 1) = Lᴴ := by
    dsimp [L]
    rw [Matrix.fromBlocks_conjTranspose]
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hD.1.eq]
  have hLDU : Matrix.fromBlocks A B Bᴴ D =
      L * Matrix.fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D * Lᴴ := by
    rw [← Matrix.invOf_eq_nonsing_inv (A := D), ← hL_conj]
    exact Matrix.fromBlocks_eq_of_invertible₂₂ A B Bᴴ D
  have hLinv_mul : Linv * L = 1 := by
    dsimp [Linv, L]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hLinv_schur : Matrix.fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D =
      Linv * Matrix.fromBlocks A B Bᴴ D * Linvᴴ := by
    calc
      Matrix.fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D
          = 1 * Matrix.fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D * 1ᴴ := by simp
      _ = (Linv * L) * Matrix.fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D * (Linv * L)ᴴ := by
          rw [hLinv_mul]
      _ = Linv * (L * Matrix.fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D * Lᴴ) * Linvᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = Linv * Matrix.fromBlocks A B Bᴴ D * Linvᴴ := by rw [← hLDU]
  constructor
  · intro hBlock
    have hDiag : IsPosSemidef (Matrix.fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D) := by
      rw [hLinv_schur]
      exact hBlock.conj_right Linv
    simpa using hDiag.toBlocks₁₁
  · intro hSchur
    rw [hLDU]
    exact (IsPosSemidef.fromBlocks_diag hSchur hD.psd).conj_right L

theorem fromBlocks_schur_factor_isPosSemidef {l m : Type*} [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (B : Matrix l m ℂ) {D : Matrix m m ℂ} (hD : IsPosDef D) :
    IsPosSemidef (Matrix.fromBlocks (B * D⁻¹ * Bᴴ) B Bᴴ D) := by
  rw [fromBlocks_isPosSemidef_iff_schur hD, sub_self]
  exact isPosSemidef_zero

/-! ## Section 4: Density States, Spectral Witnesses, and CPTP Kraus Channels -/

/-- A normalized quantum density operator on finite `n`. -/
structure DensityState (n : Type*) [Fintype n] [DecidableEq n] where
  mat : Matrix n n ℂ
  psd : IsPosSemidef mat
  trace_one : mat.trace = 1

theorem DensityState.ext {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : DensityState n} (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ; cases σ; simp only [DensityState.mk.injEq]; exact h

theorem DensityState.isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) : IsHermitian ρ.mat :=
  ρ.psd.1

theorem DensityState.trace_re {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) : ρ.mat.trace.re = 1 := by
  rw [ρ.trace_one]; simp

theorem DensityState.sub_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) : IsHermitian (ρ.mat - σ.mat) :=
  ρ.isHermitian.sub σ.isHermitian

/-- Pure density state `|v⟩⟨v|` from a unit vector `star v ⬝ᵥ v = 1`. -/
noncomputable def DensityState.pure {n : Type*} [Fintype n] [DecidableEq n]
    (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) : DensityState n where
  mat := Matrix.vecMulVec v (star v)
  psd := by
    refine ⟨?_, fun w => ?_⟩
    · simp [IsHermitian, Matrix.conjTranspose_vecMulVec]
    · have hq : star w ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ w) =
          (star w ⬝ᵥ v) * (star v ⬝ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
        calc
          ∑ i, star (w i) * ∑ j, v i * star (v j) * w j
              = ∑ i, (star (w i) * v i) * ∑ j, star (v j) * w j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          _ = (∑ i, star (w i) * v i) * (∑ j, star (v j) * w j) := by
            rw [Finset.sum_mul]
      have hconj : star w ⬝ᵥ v = star (star v ⬝ᵥ w) := Matrix.star_dotProduct w v
      rw [hq, hconj]
      change 0 ≤ ((starRingEnd ℂ) (star v ⬝ᵥ w) * (star v ⬝ᵥ w)).re
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [mul_self_nonneg (star v ⬝ᵥ w).re, mul_self_nonneg (star v ⬝ᵥ w).im]
  trace_one := by
    rw [Matrix.trace_vecMulVec]
    simpa [dotProduct, mul_comm] using hv

theorem DensityState.pure_mul_trace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    (A * (DensityState.pure v hv).mat).trace = star v ⬝ᵥ (A *ᵥ v) := by
  simp only [DensityState.pure, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  calc
    ∑ i, ∑ j, A i j * (v j * star (v i))
        = ∑ i, star (v i) * ∑ j, A i j * v j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring

/-- Maximally mixed density state `I / |n|` on a nonempty finite carrier. -/
noncomputable def DensityState.maxMixed (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    DensityState n where
  mat := ((1 / (Fintype.card n : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ)
  psd := isPosSemidef_one.smul_nonneg (by positivity)
  trace_one := by
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    field_simp [hc]

/-- Product density state `ρ ⊗ₖ σ`. -/
noncomputable def DensityState.kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState m) (σ : DensityState n) :
    DensityState (m × n) where
  mat := ρ.mat ⊗ₖ σ.mat
  psd := ρ.psd.kronecker σ.psd
  trace_one := by
    rw [Matrix.trace_kronecker, ρ.trace_one, σ.trace_one, mul_one]

/-- Finite convex mixture of density states. -/
noncomputable def DensityState.mix {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (w : κ → ℝ) (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    (ρ : κ → DensityState n) : DensityState n where
  mat := ∑ k, (w k : ℂ) • (ρ k).mat
  psd := IsPosSemidef.sum Finset.univ _ fun k _ => (ρ k).psd.smul_nonneg (hw_nonneg k)
  trace_one := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, smul_eq_mul, fun k => (ρ k).trace_one, mul_one,
      ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one]

/-- Explicit unitary spectral diagonalization witness `A = U * diag(eigs) * Uᴴ`. -/
structure SpectralWitness {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) where
  U : Matrix n n ℂ
  unitary : IsUnitary U
  eigs : n → ℝ
  decomp : A = U * Matrix.diagonal (fun i => (eigs i : ℂ)) * Uᴴ

/-- Explicit strictly positive spectral diagonalization witness. -/
structure PosSpectralWitness {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    extends SpectralWitness A where
  pos : ∀ i, 0 < eigs i

noncomputable def SpectralWitness.funcApply {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (w : SpectralWitness A) (f : ℝ → ℝ) : Matrix n n ℂ :=
  w.U * Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) * w.Uᴴ

theorem SpectralWitness.funcApply_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (f : ℝ → ℝ) :
    IsHermitian (w.funcApply f) :=
  (isHermitian_diagonal_real (fun i => f (w.eigs i))).conj_right w.U

theorem SpectralWitness.isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsHermitian A := by
  rw [w.decomp]
  exact (isHermitian_diagonal_real w.eigs).conj_right w.U

theorem SpectralWitness.funcApply_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) {f : ℝ → ℝ} (hf : ∀ i, 0 ≤ f (w.eigs i)) :
    IsPosSemidef (w.funcApply f) :=
  (IsPosSemidef.diagonal hf).conj_right w.U

theorem SpectralWitness.funcApply_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) {f : ℝ → ℝ} (hf : ∀ i, 0 < f (w.eigs i)) :
    IsPosDef (w.funcApply f) := by
  refine ⟨w.funcApply_isHermitian f, fun v hv => ?_⟩
  rw [SpectralWitness.funcApply]
  have hq : star v ⬝ᵥ ((w.U * Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) * w.Uᴴ) *ᵥ v) =
      star (w.Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) *ᵥ (w.Uᴴ *ᵥ v)) := by
    have h := quadForm_conj w.Uᴴ (Matrix.diagonal (fun i => (f (w.eigs i) : ℂ))) v
    simpa [Matrix.conjTranspose_conjTranspose] using h
  rw [hq]
  exact (IsPosDef.diagonal hf).2 (w.Uᴴ *ᵥ v) (w.unitary.conjTranspose.mulVec_ne_zero hv)

theorem SpectralWitness.funcApply_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (f g : ℝ → ℝ) :
    w.funcApply f * w.funcApply g = w.funcApply (fun x => f x * g x) := by
  simp only [SpectralWitness.funcApply]
  calc
    w.U * Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) * w.Uᴴ *
        (w.U * Matrix.diagonal (fun i => (g (w.eigs i) : ℂ)) * w.Uᴴ)
        = w.U * (Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) * (w.Uᴴ * w.U) *
            Matrix.diagonal (fun i => (g (w.eigs i) : ℂ))) * w.Uᴴ := by
      simp only [Matrix.mul_assoc]
    _ = w.U * (Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) *
          Matrix.diagonal (fun i => (g (w.eigs i) : ℂ))) * w.Uᴴ := by
      rw [w.unitary.1, Matrix.mul_one]
    _ = w.U * Matrix.diagonal (fun i => ((f (w.eigs i) * g (w.eigs i) : ℝ) : ℂ)) * w.Uᴴ := by
      rw [Matrix.diagonal_mul_diagonal]
      simp [Complex.ofReal_mul]

theorem SpectralWitness.funcApply_id {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : w.funcApply id = A :=
  w.decomp.symm

theorem SpectralWitness.funcApply_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : w.funcApply (fun _ => 1) = 1 := by
  simp [SpectralWitness.funcApply, w.unitary.2]

theorem SpectralWitness.trace_funcApply {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (f : ℝ → ℝ) :
    (w.funcApply f).trace = ∑ i, (f (w.eigs i) : ℂ) := by
  rw [SpectralWitness.funcApply, Matrix.mul_assoc, Matrix.trace_mul_comm w.U _,
    Matrix.mul_assoc, w.unitary.1, Matrix.mul_one, Matrix.trace_diagonal]

/-- Sign involution `U * diag(sign(eigs)) * Uᴴ` associated with a `SpectralWitness`. -/
noncomputable def SpectralWitness.signInvolution {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : Matrix n n ℂ :=
  w.funcApply (fun x => if 0 ≤ x then 1 else -1)

theorem SpectralWitness.signInvolution_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsHermitian w.signInvolution :=
  w.funcApply_isHermitian _

theorem SpectralWitness.signInvolution_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : w.signInvolution * w.signInvolution = 1 := by
  rw [SpectralWitness.signInvolution, w.funcApply_mul]
  have h1 : (fun x : ℝ => (if 0 ≤ x then (1 : ℝ) else -1) * (if 0 ≤ x then 1 else -1)) =
      fun _ => 1 := by
    ext x; split_ifs <;> ring
  rw [h1, w.funcApply_one]

theorem PosSpectralWitness.isPosDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : IsPosDef A := by
  rw [← w.toSpectralWitness.funcApply_id]
  exact w.toSpectralWitness.funcApply_posDef w.pos

noncomputable def PosSpectralWitness.sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : Matrix n n ℂ :=
  w.toSpectralWitness.funcApply Real.sqrt

noncomputable def PosSpectralWitness.invSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : Matrix n n ℂ :=
  w.toSpectralWitness.funcApply (fun x => (Real.sqrt x)⁻¹)

theorem PosSpectralWitness.sqrt_isPosDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : IsPosDef w.sqrt :=
  w.toSpectralWitness.funcApply_posDef fun i => Real.sqrt_pos.mpr (w.pos i)

theorem PosSpectralWitness.invSqrt_isPosDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : IsPosDef w.invSqrt :=
  w.toSpectralWitness.funcApply_posDef fun i => inv_pos.mpr (Real.sqrt_pos.mpr (w.pos i))

theorem PosSpectralWitness.sqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : w.sqrt * w.sqrt = A := by
  rw [PosSpectralWitness.sqrt, w.toSpectralWitness.funcApply_mul]
  calc
    w.toSpectralWitness.funcApply (fun x => Real.sqrt x * Real.sqrt x)
        = w.toSpectralWitness.funcApply id := by
      simp only [SpectralWitness.funcApply]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, id_eq, Complex.ofReal_inj]
        exact Real.mul_self_sqrt (le_of_lt (w.pos i))
      · simp [Matrix.diagonal_apply_ne _ hij]
    _ = A := w.toSpectralWitness.funcApply_id

theorem PosSpectralWitness.invSqrt_mul_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : w.invSqrt * w.sqrt = 1 := by
  rw [PosSpectralWitness.invSqrt, PosSpectralWitness.sqrt, w.toSpectralWitness.funcApply_mul]
  calc
    w.toSpectralWitness.funcApply (fun x => (Real.sqrt x)⁻¹ * Real.sqrt x)
        = w.toSpectralWitness.funcApply (fun _ => 1) := by
      simp only [SpectralWitness.funcApply]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        have hne : Real.sqrt (w.eigs i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (w.pos i))
        simp only [Matrix.diagonal_apply_eq, Complex.ofReal_one, Complex.ofReal_eq_one]
        exact inv_mul_cancel₀ hne
      · simp [Matrix.diagonal_apply_ne _ hij]
    _ = 1 := w.toSpectralWitness.funcApply_one

theorem PosSpectralWitness.sqrt_mul_invSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : w.sqrt * w.invSqrt = 1 := by
  rw [PosSpectralWitness.sqrt, PosSpectralWitness.invSqrt, w.toSpectralWitness.funcApply_mul]
  calc
    w.toSpectralWitness.funcApply (fun x => Real.sqrt x * (Real.sqrt x)⁻¹)
        = w.toSpectralWitness.funcApply (fun _ => 1) := by
      simp only [SpectralWitness.funcApply]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        have hne : Real.sqrt (w.eigs i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (w.pos i))
        simp only [Matrix.diagonal_apply_eq, Complex.ofReal_one, Complex.ofReal_eq_one]
        exact mul_inv_cancel₀ hne
      · simp [Matrix.diagonal_apply_ne _ hij]
    _ = 1 := w.toSpectralWitness.funcApply_one

theorem PosSpectralWitness.invSqrt_mul_self_mul_invSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : w.invSqrt * A * w.invSqrt = 1 := by
  calc
    w.invSqrt * A * w.invSqrt
        = w.invSqrt * (w.sqrt * w.sqrt) * w.invSqrt := by rw [w.sqrt_sq]
    _ = (w.invSqrt * w.sqrt) * (w.sqrt * w.invSqrt) := by simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [w.invSqrt_mul_sqrt, w.sqrt_mul_invSqrt]
    _ = 1 := by simp

theorem PosSpectralWitness.inv_eq_funcApply {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) :
    A⁻¹ = w.toSpectralWitness.funcApply (fun x => x⁻¹) := by
  letI := w.isPosDef.invertible
  apply Matrix.inv_eq_left_inv
  calc
    w.toSpectralWitness.funcApply (fun x => x⁻¹) * A
        = w.toSpectralWitness.funcApply (fun x => x⁻¹) * w.toSpectralWitness.funcApply id := by
      rw [w.toSpectralWitness.funcApply_id]
    _ = w.toSpectralWitness.funcApply (fun x => x⁻¹ * id x) := w.toSpectralWitness.funcApply_mul _ _
    _ = w.toSpectralWitness.funcApply (fun _ => 1) := by
      simp only [SpectralWitness.funcApply]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        have hne : w.eigs i ≠ 0 := ne_of_gt (w.pos i)
        simp only [Matrix.diagonal_apply_eq, id_eq, Complex.ofReal_one, Complex.ofReal_eq_one]
        exact inv_mul_cancel₀ hne
      · simp [Matrix.diagonal_apply_ne _ hij]
    _ = 1 := w.toSpectralWitness.funcApply_one

theorem PosSpectralWitness.invSqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : w.invSqrt * w.invSqrt = A⁻¹ := by
  rw [PosSpectralWitness.invSqrt, w.toSpectralWitness.funcApply_mul, w.inv_eq_funcApply]
  simp only [SpectralWitness.funcApply]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_inj]
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (w.pos i))]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Finite-dimensional CPTP channel given by Kraus operators `kraus : ι → Matrix n m ℂ`
with trace-preservation `∑ k, (kraus k)ᴴ * kraus k = 1`. -/
structure KrausChannel (ι m n : Type*) [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] where
  kraus : ι → Matrix n m ℂ
  tp : ∑ k, (kraus k)ᴴ * kraus k = 1

abbrev KrausChannel.K {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) : ι → Matrix n m ℂ :=
  Φ.kraus

noncomputable def KrausChannel.apply {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (X : Matrix m m ℂ) : Matrix n n ℂ :=
  ∑ k, Φ.kraus k * X * (Φ.kraus k)ᴴ

noncomputable def KrausChannel.adjoint {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (Y : Matrix n n ℂ) : Matrix m m ℂ :=
  ∑ k, (Φ.kraus k)ᴴ * Y * Φ.kraus k

theorem KrausChannel.apply_zero {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) : Φ.apply 0 = 0 := by
  simp [KrausChannel.apply]

theorem KrausChannel.apply_add {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (X Y : Matrix m m ℂ) :
    Φ.apply (X + Y) = Φ.apply X + Φ.apply Y := by
  simp [KrausChannel.apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem KrausChannel.apply_sub {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (X Y : Matrix m m ℂ) :
    Φ.apply (X - Y) = Φ.apply X - Φ.apply Y := by
  simp [KrausChannel.apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem KrausChannel.apply_smul {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (c : ℂ) (X : Matrix m m ℂ) :
    Φ.apply (c • X) = c • Φ.apply X := by
  simp [KrausChannel.apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem KrausChannel.apply_isHermitian {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) {X : Matrix m m ℂ}
    (hX : IsHermitian X) : IsHermitian (Φ.apply X) :=
  IsHermitian.sum Finset.univ _ fun k _ => hX.conj_right (Φ.kraus k)

theorem KrausChannel.apply_psd {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) {X : Matrix m m ℂ}
    (hX : IsPosSemidef X) : IsPosSemidef (Φ.apply X) :=
  IsPosSemidef.sum Finset.univ _ fun k _ => hX.conj_right (Φ.kraus k)

theorem KrausChannel.apply_trace {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (X : Matrix m m ℂ) :
    (Φ.apply X).trace = X.trace := by
  rw [KrausChannel.apply, Matrix.trace_sum]
  calc
    ∑ k, (Φ.kraus k * X * (Φ.kraus k)ᴴ).trace
        = ∑ k, ((Φ.kraus k)ᴴ * Φ.kraus k * X).trace := by
      refine Finset.sum_congr rfl fun k _ => ?_
      calc
        (Φ.kraus k * X * (Φ.kraus k)ᴴ).trace
            = (Φ.kraus k * (X * (Φ.kraus k)ᴴ)).trace := by rw [Matrix.mul_assoc]
        _ = (X * (Φ.kraus k)ᴴ * Φ.kraus k).trace := Matrix.trace_mul_comm _ _
        _ = (X * ((Φ.kraus k)ᴴ * Φ.kraus k)).trace := by rw [Matrix.mul_assoc]
        _ = ((Φ.kraus k)ᴴ * Φ.kraus k * X).trace := Matrix.trace_mul_comm _ _
    _ = ((∑ k, (Φ.kraus k)ᴴ * Φ.kraus k) * X).trace := by
      rw [← Matrix.trace_sum, ← Finset.sum_mul]
    _ = X.trace := by rw [Φ.tp, Matrix.one_mul]

noncomputable def KrausChannel.applyDensity {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (ρ : DensityState m) :
    DensityState n where
  mat := Φ.apply ρ.mat
  psd := Φ.apply_psd ρ.psd
  trace_one := by rw [Φ.apply_trace, ρ.trace_one]

theorem KrausChannel.adjoint_isHermitian {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) {Y : Matrix n n ℂ}
    (hY : IsHermitian Y) : IsHermitian (Φ.adjoint Y) :=
  IsHermitian.sum Finset.univ _ fun k _ => hY.conj (Φ.kraus k)

theorem KrausChannel.adjoint_psd {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) {Y : Matrix n n ℂ}
    (hY : IsPosSemidef Y) : IsPosSemidef (Φ.adjoint Y) :=
  IsPosSemidef.sum Finset.univ _ fun k _ => hY.conj (Φ.kraus k)

theorem KrausChannel.adjoint_one {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) : Φ.adjoint 1 = 1 := by
  simp [KrausChannel.adjoint, Φ.tp]

theorem KrausChannel.trace_adjoint_eq {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n)
    (Y : Matrix n n ℂ) (X : Matrix m m ℂ) :
    (Φ.adjoint Y * X).trace = (Y * Φ.apply X).trace := by
  simp only [KrausChannel.adjoint, KrausChannel.apply, Finset.sum_mul, Finset.mul_sum,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    ((Φ.kraus k)ᴴ * Y * Φ.kraus k * X).trace
        = ((Φ.kraus k)ᴴ * (Y * (Φ.kraus k * X))).trace := by simp only [Matrix.mul_assoc]
    _ = (Y * (Φ.kraus k * X) * (Φ.kraus k)ᴴ).trace := Matrix.trace_mul_comm _ _
    _ = (Y * (Φ.kraus k * X * (Φ.kraus k)ᴴ)).trace := by simp only [Matrix.mul_assoc]

theorem KrausChannel.trace_mul_adjoint_eq {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n)
    (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    (X * Φ.adjoint Y).trace = (Φ.apply X * Y).trace := by
  rw [Matrix.trace_mul_comm, Φ.trace_adjoint_eq, Matrix.trace_mul_comm]

noncomputable def KrausChannel.id (m : Type*) [Fintype m] [DecidableEq m] : KrausChannel Unit m m where
  kraus _ := 1
  tp := by simp

theorem KrausChannel.id_apply {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    (KrausChannel.id m).apply X = X := by
  simp [KrausChannel.id, KrausChannel.apply]

noncomputable def KrausChannel.comp {ι ι' m n p : Type*} [Fintype ι] [Fintype ι']
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (Ψ : KrausChannel ι' n p) (Φ : KrausChannel ι m n) : KrausChannel (ι' × ι) m p where
  kraus jk := Ψ.kraus jk.1 * Φ.kraus jk.2
  tp := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ j : ι', ∑ k : ι, (Ψ.kraus j * Φ.kraus k)ᴴ * (Ψ.kraus j * Φ.kraus k)
          = ∑ k : ι, ∑ j : ι', (Φ.kraus k)ᴴ * ((Ψ.kraus j)ᴴ * Ψ.kraus j) * Φ.kraus k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = ∑ k : ι, (Φ.kraus k)ᴴ * (∑ j : ι', (Ψ.kraus j)ᴴ * Ψ.kraus j) * Φ.kraus k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        symm
        rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ k : ι, (Φ.kraus k)ᴴ * Φ.kraus k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Ψ.tp, Matrix.mul_one]
      _ = 1 := Φ.tp

theorem KrausChannel.comp_apply {ι ι' m n p : Type*} [Fintype ι] [Fintype ι']
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (Ψ : KrausChannel ι' n p) (Φ : KrausChannel ι m n) (X : Matrix m m ℂ) :
    (Ψ.comp Φ).apply X = Ψ.apply (Φ.apply X) := by
  simp only [KrausChannel.comp, KrausChannel.apply, Fintype.sum_prod_type]
  calc
    ∑ j : ι', ∑ k : ι, (Ψ.kraus j * Φ.kraus k) * X * (Ψ.kraus j * Φ.kraus k)ᴴ
        = ∑ j : ι', ∑ k : ι, Ψ.kraus j * (Φ.kraus k * X * (Φ.kraus k)ᴴ) * (Ψ.kraus j)ᴴ := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = ∑ j : ι', Ψ.kraus j * (∑ k : ι, Φ.kraus k * X * (Φ.kraus k)ᴴ) * (Ψ.kraus j)ᴴ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      symm
      rw [Matrix.mul_sum, Matrix.sum_mul]

/-- Every Kraus channel preserves block positive semidefiniteness on 2×2 block matrices. -/
theorem KrausChannel.apply_fromBlocks_isPosSemidef {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {A B C D : Matrix m m ℂ}
    (hBlock : IsPosSemidef (Matrix.fromBlocks A B C D)) :
    IsPosSemidef (Matrix.fromBlocks (Φ.apply A) (Φ.apply B) (Φ.apply C) (Φ.apply D)) := by
  have hsum : Matrix.fromBlocks (Φ.apply A) (Φ.apply B) (Φ.apply C) (Φ.apply D) =
      ∑ k : ι, (Matrix.fromBlocks (Φ.kraus k) 0 0 (Φ.kraus k)) * Matrix.fromBlocks A B C D *
        (Matrix.fromBlocks (Φ.kraus k) 0 0 (Φ.kraus k))ᴴ := by
    have hterm : ∀ k : ι,
        (Matrix.fromBlocks (Φ.kraus k) 0 0 (Φ.kraus k)) * Matrix.fromBlocks A B C D *
          (Matrix.fromBlocks (Φ.kraus k) 0 0 (Φ.kraus k))ᴴ =
        Matrix.fromBlocks (Φ.kraus k * A * (Φ.kraus k)ᴴ) (Φ.kraus k * B * (Φ.kraus k)ᴴ)
          (Φ.kraus k * C * (Φ.kraus k)ᴴ) (Φ.kraus k * D * (Φ.kraus k)ᴴ) := fun k => by
      rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp [Matrix.mul_assoc]
    simp_rw [hterm]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [KrausChannel.apply, Matrix.sum_apply]
  rw [hsum]
  exact IsPosSemidef.sum Finset.univ _ fun k _ =>
    hBlock.conj_right (Matrix.fromBlocks (Φ.kraus k) 0 0 (Φ.kraus k))

/-! ## Section 5: Hermitian Split Trace Norm & Trace Distance -/

/-- Hermitian split trace norm `sInf { (Tr P).re + (Tr Q).re | P, Q PSD, X = P - Q }`.
Intended for Hermitian matrices `(hX : IsHermitian X)`. -/
noncomputable def traceNormSplit {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : ℝ :=
  sInf { r : ℝ | ∃ P Q : Matrix n n ℂ,
    IsPosSemidef P ∧ IsPosSemidef Q ∧ X = P - Q ∧ r = P.trace.re + Q.trace.re }

theorem traceNormSplit_bddBelow {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) :
    BddBelow { r : ℝ | ∃ P Q : Matrix n n ℂ,
      IsPosSemidef P ∧ IsPosSemidef Q ∧ X = P - Q ∧ r = P.trace.re + Q.trace.re } := by
  refine ⟨0, ?_⟩
  rintro r ⟨P, Q, hP, hQ, _, rfl⟩
  exact add_nonneg hP.trace_nonneg hQ.trace_nonneg

theorem traceNormSplit_nonempty {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : IsHermitian X) :
    { r : ℝ | ∃ P Q : Matrix n n ℂ,
      IsPosSemidef P ∧ IsPosSemidef Q ∧ X = P - Q ∧ r = P.trace.re + Q.trace.re }.Nonempty := by
  let c : ℝ := ∑ i : n, ∑ j : n, ‖X i j‖
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  let Q : Matrix n n ℂ := (c : ℂ) • (1 : Matrix n n ℂ)
  let P : Matrix n n ℂ := Q + X
  have hQ : IsPosSemidef Q := isPosSemidef_one.smul_nonneg hc
  have hP : IsPosSemidef P := by
    refine ⟨hQ.1.add hX, fun v => ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hQv : (star v ⬝ᵥ (Q *ᵥ v)).re = c * ∑ k : n, ‖v k‖ ^ 2 := by
      simp only [Q, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Complex.re_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((starRingEnd ℂ) (v k) * ((c : ℂ) * v k)).re = c * ‖v k‖ ^ 2
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hXv_bound : ‖star v ⬝ᵥ (X *ᵥ v)‖ ≤ c * ∑ k : n, ‖v k‖ ^ 2 := by
      calc
        ‖star v ⬝ᵥ (X *ᵥ v)‖ = ‖∑ i : n, star (v i) * ∑ j : n, X i j * v j‖ := rfl
        _ ≤ ∑ i : n, ‖star (v i) * ∑ j : n, X i j * v j‖ := norm_sum_le _ _
        _ = ∑ i : n, ‖v i‖ * ‖∑ j : n, X i j * v j‖ := by
          refine Finset.sum_congr rfl fun i _ => by simp
        _ ≤ ∑ i : n, ‖v i‖ * ∑ j : n, ‖X i j‖ * ‖v j‖ := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
        _ = ∑ i : n, ∑ j : n, ‖X i j‖ * (‖v i‖ * ‖v j‖) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i : n, ∑ j : n, ‖X i j‖ * (∑ k : n, ‖v k‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hi : ‖v i‖ ^ 2 ≤ ∑ k : n, ‖v k‖ ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg (‖v k‖)) (Finset.mem_univ i)
          have hj : ‖v j‖ ^ 2 ≤ ∑ k : n, ‖v k‖ ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg (‖v k‖)) (Finset.mem_univ j)
          have h2 : 2 * ‖v i‖ * ‖v j‖ ≤ ‖v i‖ ^ 2 + ‖v j‖ ^ 2 := two_mul_le_add_sq ‖v i‖ ‖v j‖
          linarith
        _ = c * ∑ k : n, ‖v k‖ ^ 2 := by
          simp_rw [← Finset.sum_mul, c]
    have hre_le : -(c * ∑ k : n, ‖v k‖ ^ 2) ≤ (star v ⬝ᵥ (X *ᵥ v)).re := by
      have h1 : |(star v ⬝ᵥ (X *ᵥ v)).re| ≤ ‖star v ⬝ᵥ (X *ᵥ v)‖ := Complex.abs_re_le_norm _
      linarith [neg_abs_le (star v ⬝ᵥ (X *ᵥ v)).re]
    linarith [hQv, hre_le]
  exact ⟨P.trace.re + Q.trace.re, P, Q, hP, hQ, by simp [P], rfl⟩

theorem traceNormSplit_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : 0 ≤ traceNormSplit X := by
  by_cases hne :
      { r : ℝ | ∃ P Q : Matrix n n ℂ,
        IsPosSemidef P ∧ IsPosSemidef Q ∧ X = P - Q ∧ r = P.trace.re + Q.trace.re }.Nonempty
  · exact le_csInf hne fun r ⟨P, Q, hP, hQ, _, hr⟩ => by
      rw [hr]
      exact add_nonneg hP.trace_nonneg hQ.trace_nonneg
  · rw [traceNormSplit, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem traceNormSplit_le_of_split {n : Type*} [Fintype n] [DecidableEq n]
    {X P Q : Matrix n n ℂ} (hP : IsPosSemidef P) (hQ : IsPosSemidef Q) (hEq : X = P - Q) :
    traceNormSplit X ≤ P.trace.re + Q.trace.re :=
  csInf_le (traceNormSplit_bddBelow X) ⟨P, Q, hP, hQ, hEq, rfl⟩

theorem traceNormSplit_zero {n : Type*} [Fintype n] [DecidableEq n] :
    traceNormSplit (0 : Matrix n n ℂ) = 0 := by
  apply le_antisymm _ (traceNormSplit_nonneg 0)
  have h := traceNormSplit_le_of_split (isPosSemidef_zero (n := n)) isPosSemidef_zero (sub_zero 0).symm
  simpa using h

theorem traceNormSplit_neg {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    traceNormSplit (-X) = traceNormSplit X := by
  unfold traceNormSplit
  congr 1
  ext r
  constructor <;> rintro ⟨P, Q, hP, hQ, hEq, hr⟩
  · refine ⟨Q, P, hQ, hP, ?_, ?_⟩
    · rw [← neg_neg X, hEq, neg_sub]
    · linarith
  · refine ⟨Q, P, hQ, hP, ?_, ?_⟩
    · rw [hEq, neg_sub]
    · linarith

theorem traceNormSplit_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℂ} (hX : IsHermitian X) (hY : IsHermitian Y) :
    traceNormSplit (X + Y) ≤ traceNormSplit X + traceNormSplit Y := by
  have h1 : ∀ r₁ ∈ { r : ℝ | ∃ P Q : Matrix n n ℂ,
      IsPosSemidef P ∧ IsPosSemidef Q ∧ X = P - Q ∧ r = P.trace.re + Q.trace.re },
      traceNormSplit (X + Y) - traceNormSplit Y ≤ r₁ := by
    rintro r₁ ⟨P₁, Q₁, hP₁, hQ₁, hEq₁, rfl⟩
    have h2 : ∀ r₂ ∈ { r : ℝ | ∃ P Q : Matrix n n ℂ,
        IsPosSemidef P ∧ IsPosSemidef Q ∧ Y = P - Q ∧ r = P.trace.re + Q.trace.re },
        traceNormSplit (X + Y) - (P₁.trace.re + Q₁.trace.re) ≤ r₂ := by
      rintro r₂ ⟨P₂, Q₂, hP₂, hQ₂, hEq₂, rfl⟩
      have hle : traceNormSplit (X + Y) ≤
          (P₁ + P₂).trace.re + (Q₁ + Q₂).trace.re :=
        traceNormSplit_le_of_split (hP₁.add hP₂) (hQ₁.add hQ₂) (by rw [hEq₁, hEq₂]; abel)
      rw [Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re] at hle
      linarith
    have hleY : traceNormSplit (X + Y) - (P₁.trace.re + Q₁.trace.re) ≤ traceNormSplit Y :=
      le_csInf (traceNormSplit_nonempty hY) h2
    linarith
  have hleX : traceNormSplit (X + Y) - traceNormSplit Y ≤ traceNormSplit X :=
    le_csInf (traceNormSplit_nonempty hX) h1
  linarith

theorem traceNormSplit_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℂ} (hX : IsHermitian X) (hY : IsHermitian Y) :
    traceNormSplit (X - Y) ≤ traceNormSplit X + traceNormSplit Y := by
  rw [sub_eq_add_neg, ← traceNormSplit_neg Y]
  exact traceNormSplit_add_le hX hY.neg

theorem traceNormSplit_le_abs_trace_of_pos_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A X : Matrix n n ℂ} (hA : IsHermitian A) (hBound : IsPosSemidef (1 - A * A))
    (hX : IsHermitian X) :
    |(A * X).trace.re| ≤ traceNormSplit X := by
  refine le_csInf (traceNormSplit_nonempty hX) ?_
  rintro r ⟨P, Q, hP, hQ, hEq, rfl⟩
  have hAP := hP.abs_trace_mul_le_trace hA hBound
  have hAQ := hQ.abs_trace_mul_le_trace hA hBound
  rw [hEq, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  exact (abs_sub _ _).trans (add_le_add hAP hAQ)

theorem traceNormSplit_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : IsHermitian X) :
    traceNormSplit X = 0 ↔ X = 0 := by
  constructor
  · intro hzero
    apply hX.eq_zero_of_quadForm_eq_zero
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < (star v ⬝ᵥ v).re := by
        have h := isPosDef_one.2 v hv
        simpa [Matrix.one_mulVec] using h
      let norm_v : ℝ := Real.sqrt (star v ⬝ᵥ v).re
      have hnorm_pos : 0 < norm_v := Real.sqrt_pos.mpr hv_pos
      let inv_norm : ℂ := ((norm_v⁻¹ : ℝ) : ℂ)
      let u : n → ℂ := inv_norm • v
      have hu_norm : star u ⬝ᵥ u = 1 := by
        have hstar : star u = inv_norm • star v := by
          ext i; simp [u, inv_norm]
        have him0 : (star v ⬝ᵥ v).im = 0 := by
          simpa [Matrix.one_mulVec] using (isHermitian_one (n := n)).quadForm_im_zero v
        have hre : ((star v ⬝ᵥ v).re : ℂ) = star v ⬝ᵥ v := Complex.ext rfl him0.symm
        calc
          star u ⬝ᵥ u = inv_norm * inv_norm * (star v ⬝ᵥ v) := by
            rw [hstar, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            ring
          _ = ((norm_v⁻¹ * norm_v⁻¹ * (star v ⬝ᵥ v).re : ℝ) : ℂ) := by
            rw [← hre]
            dsimp [inv_norm]
            simp [Complex.ofReal_mul]
          _ = 1 := by
            have hsq : norm_v * norm_v = (star v ⬝ᵥ v).re :=
              Real.mul_self_sqrt (le_of_lt hv_pos)
            have hinv : norm_v⁻¹ * norm_v⁻¹ * (norm_v * norm_v) = 1 := by
              field_simp [ne_of_gt hnorm_pos]
            rw [← hsq, hinv, Complex.ofReal_one]
      let A : Matrix n n ℂ := Matrix.vecMulVec u (star u)
      have hA_herm : IsHermitian A := by
        simp [A, IsHermitian, Matrix.conjTranspose_vecMulVec]
      have hA_idem : A * A = A := by
        ext i j
        simp only [A, Matrix.mul_apply, Matrix.vecMulVec_apply]
        have hsum : ∑ k, star (u k) * u k = 1 := by simpa [dotProduct] using hu_norm
        calc
          ∑ k, u i * star (u k) * (u k * star (u j))
              = u i * (∑ k, star (u k) * u k) * star (u j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          _ = u i * 1 * star (u j) := by rw [hsum]
          _ = u i * star (u j) := by ring
      have hA_bound : IsPosSemidef (1 - A * A) := by
        have hEq : 1 - A * A = (1 - A)ᴴ * (1 - A) := by
          rw [hA_idem, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA_herm.eq,
            Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul, hA_idem, sub_self, sub_zero]
        rw [hEq]
        exact IsPosSemidef.gram (1 - A)
      have hAX_le : |(A * X).trace.re| ≤ traceNormSplit X :=
        traceNormSplit_le_abs_trace_of_pos_bound hA_herm hA_bound hX
      rw [hzero] at hAX_le
      have hAX_zero : (A * X).trace.re = 0 := abs_nonpos_iff.mp hAX_le
      have htr_u : (A * X).trace = star u ⬝ᵥ (X *ᵥ u) := by
        rw [Matrix.trace_mul_comm]
        exact DensityState.pure_mul_trace X u hu_norm
      have hu_quad : (star u ⬝ᵥ (X *ᵥ u)).re = 0 := by rw [← htr_u, hAX_zero]
      have hv_eq : v = (norm_v : ℂ) • u := by
        change v = (norm_v : ℂ) • (inv_norm • v)
        rw [smul_smul]
        dsimp [inv_norm]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hnorm_pos),
          Complex.ofReal_one, one_smul]
      rw [hv_eq]
      have hstar_v : star ((norm_v : ℂ) • u) = (norm_v : ℂ) • star u := by
        ext i; simp
      rw [hstar_v, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hu_quad, mul_zero, mul_zero]
  · intro hzero
    subst hzero
    exact traceNormSplit_zero

/-- Universal CPTP data-processing inequality for `traceNormSplit` on Hermitian operators. -/
theorem traceNormSplit_data_processing {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {X : Matrix m m ℂ} (hX : IsHermitian X) :
    traceNormSplit (Φ.apply X) ≤ traceNormSplit X := by
  refine le_csInf (traceNormSplit_nonempty hX) ?_
  rintro r ⟨P, Q, hP, hQ, hEq, rfl⟩
  have hle : traceNormSplit (Φ.apply X) ≤ (Φ.apply P).trace.re + (Φ.apply Q).trace.re :=
    traceNormSplit_le_of_split (Φ.apply_psd hP) (Φ.apply_psd hQ) (by rw [hEq, Φ.apply_sub])
  simpa [Φ.apply_trace] using hle

/-- Exact evaluation of `traceNormSplit` for any Hermitian matrix with a `SpectralWitness`. -/
theorem spectral_traceNormSplit {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (w : SpectralWitness X) :
    traceNormSplit X = ∑ i : n, |w.eigs i| := by
  apply le_antisymm
  · let P : Matrix n n ℂ := w.funcApply (fun x => max x 0)
    let Q : Matrix n n ℂ := w.funcApply (fun x => max (-x) 0)
    have hP : IsPosSemidef P := w.funcApply_psd fun i => le_max_right _ _
    have hQ : IsPosSemidef Q := w.funcApply_psd fun i => le_max_right _ _
    have hEq : X = P - Q := by
      rw [← w.funcApply_id]
      simp only [P, Q, SpectralWitness.funcApply, ← Matrix.mul_sub, ← Matrix.sub_mul]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, id_eq, ← Complex.ofReal_sub,
          Complex.ofReal_inj]
        exact (max_zero_sub_max_neg_zero_eq_self (w.eigs i)).symm
      · simp [Matrix.diagonal_apply_ne _ hij]
    have htr : P.trace.re + Q.trace.re = ∑ i : n, |w.eigs i| := by
      rw [w.trace_funcApply, w.trace_funcApply, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.ofReal_re]
      exact max_zero_add_max_neg_zero_eq_abs_self (w.eigs i)
    rw [← htr]
    exact traceNormSplit_le_of_split hP hQ hEq
  · let J : Matrix n n ℂ := w.signInvolution
    have hJ_herm : IsHermitian J := w.signInvolution_isHermitian
    have hJ_bound : IsPosSemidef (1 - J * J) := by
      rw [w.signInvolution_sq, sub_self]
      exact isPosSemidef_zero
    have hle : |(J * X).trace.re| ≤ traceNormSplit X :=
      traceNormSplit_le_abs_trace_of_pos_bound hJ_herm hJ_bound w.isHermitian
    have hJX : J * X = w.funcApply abs := by
      calc
        J * X = w.funcApply (fun x => if 0 ≤ x then 1 else -1) * w.funcApply id := by
          rw [w.funcApply_id]; rfl
        _ = w.funcApply (fun x => (if 0 ≤ x then 1 else -1) * id x) := w.funcApply_mul _ _
        _ = w.funcApply abs := by
          simp only [SpectralWitness.funcApply]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, id_eq, Complex.ofReal_inj]
            by_cases h : 0 ≤ w.eigs i
            · simp [h, abs_of_nonneg h]
            · simp [h, abs_of_neg (lt_of_not_ge h)]
          · simp [Matrix.diagonal_apply_ne _ hij]
    have htr : (J * X).trace.re = ∑ i : n, |w.eigs i| := by
      rw [hJX, w.trace_funcApply, Complex.re_sum]
      simp
    have hnonneg : 0 ≤ ∑ i : n, |w.eigs i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [htr, abs_of_nonneg hnonneg] at hle
    exact hle

/-- Quantum trace distance `(1 / 2) * ‖ρ - σ‖₁` between density states. -/
noncomputable def traceDist {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) : ℝ :=
  (1 / 2 : ℝ) * traceNormSplit (ρ.mat - σ.mat)

theorem traceDist_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) : 0 ≤ traceDist ρ σ :=
  mul_nonneg (by norm_num) (traceNormSplit_nonneg _)

theorem traceDist_self {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) : traceDist ρ ρ = 0 := by
  simp [traceDist, traceNormSplit_zero]

theorem traceDist_symm {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) : traceDist ρ σ = traceDist σ ρ := by
  rw [traceDist, traceDist, ← traceNormSplit_neg (ρ.mat - σ.mat), neg_sub]

theorem traceDist_triangle {n : Type*} [Fintype n] [DecidableEq n]
    (ρ τ σ : DensityState n) : traceDist ρ σ ≤ traceDist ρ τ + traceDist τ σ := by
  simp only [traceDist]
  have hsub : ρ.mat - σ.mat = (ρ.mat - τ.mat) + (τ.mat - σ.mat) := by abel
  have hle := traceNormSplit_add_le (ρ.sub_isHermitian τ) (τ.sub_isHermitian σ)
  rw [← hsub] at hle
  linarith

theorem traceDist_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) : traceDist ρ σ = 0 ↔ ρ = σ := by
  simp only [traceDist, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [traceNormSplit_eq_zero_iff (ρ.sub_isHermitian σ), sub_eq_zero]
  exact ⟨DensityState.ext, fun h => by rw [h]⟩

theorem traceDist_data_processing {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m) :
    traceDist (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ traceDist ρ σ := by
  simp only [traceDist, KrausChannel.applyDensity, ← Φ.apply_sub]
  exact mul_le_mul_of_nonneg_left (traceNormSplit_data_processing Φ (ρ.sub_isHermitian σ)) (by norm_num)

theorem abs_trace_mul_sub_le_traceNormSplit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) (hBound : IsPosSemidef (1 - A * A))
    (ρ σ : DensityState n) :
    |(A * (ρ.mat - σ.mat)).trace.re| ≤ traceNormSplit (ρ.mat - σ.mat) :=
  traceNormSplit_le_abs_trace_of_pos_bound hA hBound (ρ.sub_isHermitian σ)

end QuantumOperatorLayer
