import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Finite-Dimensional Complex Operator Algebra Foundations (`QuantumOperatorBase`)

`Worker M2a`, 26 November 2026 (upgraded with native Mathlib `Matrix.IsHermitian`,
`Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.unitaryGroup`, `Matrix.IsHermitian.spectral_theorem`,
and `MatrixOrder` bridges). Shared foundation for `QuantumOperatorLayer`
(`IncompatibleObservables`, `SubalgebraBoundary`, `BellBlindness`, `PetzRecovery`, and
`QuantumCommutativeBridge`), compiled with Lean `v4.30.0-rc2`.

Contents:
1. `IsHermitian`, `IsUnitary`, `IsOrthoProjFamily`, `IsPosSemidef`, `IsPosDef` on finite types,
   with Mathlib bridges (`isHermitian_iff_mathlib`, `isUnitary_iff_mem_unitaryGroup`,
   `isPosSemidef_iff_mathlib`, `isPosDef_iff_mathlib`).
2. Finite-dimensional Gram factorization (`IsPosSemidef.exists_gram`),
   `IsPosSemidef.kronecker`, `IsPosSemidef.trace_mul_nonneg`, `IsPosDef.invertible`, and the
   Schur-complement block PSD criterion (`fromBlocks_isPosSemidef_iff_schur`).
3. `DensityState`, `SpectralWitness`, `SpectralWitness.ofHermitian`, `PosSpectralWitness`, and
   `KrausChannel` (including composition, adjoint, and block-positivity preservation).
4. Hermitian split trace norm `traceNormSplit` and `traceDist` with triangle inequality,
   definiteness, universal CPTP data processing, spectral evaluation, and operator-norm duality.
-/

namespace QuantumOperatorLayer

open scoped Matrix Kronecker BigOperators ComplexOrder

/-! ## Section 1: Hermitian Matrices, Quadratic Forms, and Unitary/Projection Families -/

/-- A square complex matrix is Hermitian if `Aᴴ = A`. -/
def IsHermitian {n : Type*} (A : Matrix n n ℂ) : Prop :=
  Aᴴ = A

theorem isHermitian_iff_mathlib {n : Type*} {A : Matrix n n ℂ} :
    IsHermitian A ↔ Matrix.IsHermitian A :=
  Iff.rfl

theorem IsHermitian.eq {n : Type*} {A : Matrix n n ℂ} (hA : IsHermitian A) : Aᴴ = A :=
  hA

theorem IsHermitian.apply_conj {n : Type*} {A : Matrix n n ℂ} (hA : IsHermitian A) (i j : n) :
    A j i = star (A i j) :=
  (Matrix.IsHermitian.apply hA j i).symm

theorem isHermitian_zero {n : Type*} : IsHermitian (0 : Matrix n n ℂ) :=
  Matrix.isHermitian_zero

theorem isHermitian_one {n : Type*} [DecidableEq n] : IsHermitian (1 : Matrix n n ℂ) :=
  Matrix.isHermitian_one

theorem IsHermitian.add {n : Type*} {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) : IsHermitian (A + B) :=
  Matrix.IsHermitian.add hA hB

theorem IsHermitian.sub {n : Type*} {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) : IsHermitian (A - B) :=
  Matrix.IsHermitian.sub hA hB

theorem IsHermitian.neg {n : Type*} {A : Matrix n n ℂ}
    (hA : IsHermitian A) : IsHermitian (-A) :=
  Matrix.IsHermitian.neg hA

theorem IsHermitian.smul_real {n : Type*} (r : ℝ) {A : Matrix n n ℂ}
    (hA : IsHermitian A) : IsHermitian ((r : ℂ) • A) :=
  Matrix.IsHermitian.smul hA (isSelfAdjoint_iff.mpr (Complex.conj_ofReal r))

theorem IsHermitian.sum {n ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, IsHermitian (f i)) : IsHermitian (∑ i ∈ s, f i) :=
  isSelfAdjoint_sum s hf

theorem IsHermitian.conj {m n : Type*} [Fintype m] (A : Matrix m n ℂ) {M : Matrix m m ℂ}
    (hM : IsHermitian M) : IsHermitian (Aᴴ * M * A) :=
  Matrix.isHermitian_conjTranspose_mul_mul A hM

theorem IsHermitian.conj_right {m n : Type*} [Fintype m] (B : Matrix n m ℂ) {M : Matrix m m ℂ}
    (hM : IsHermitian M) : IsHermitian (B * M * Bᴴ) :=
  Matrix.isHermitian_mul_mul_conjTranspose B hM

theorem isHermitian_conjTranspose_mul_self {m n : Type*} [Fintype m] (L : Matrix m n ℂ) :
    IsHermitian (Lᴴ * L) :=
  Matrix.isHermitian_conjTranspose_mul_self L

theorem isHermitian_mul_conjTranspose_self {m n : Type*} [Fintype n] (L : Matrix m n ℂ) :
    IsHermitian (L * Lᴴ) :=
  Matrix.isHermitian_mul_conjTranspose_self L

theorem isHermitian_diagonal_real {n : Type*} [DecidableEq n] (d : n → ℝ) :
    IsHermitian (Matrix.diagonal fun i => (d i : ℂ)) :=
  Matrix.isHermitian_diagonal_of_self_adjoint _
    (isSelfAdjoint_iff.mpr (funext fun i => Complex.conj_ofReal (d i)))

theorem isHermitian_kronecker {m n : Type*} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) : IsHermitian (A ⊗ₖ B) := by
  rw [IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

theorem IsHermitian.fromBlocks {l m : Type*} {A : Matrix l l ℂ} {B : Matrix l m ℂ}
    {C : Matrix m l ℂ} {D : Matrix m m ℂ}
    (hA : IsHermitian A) (hD : IsHermitian D) (hCB : C = Bᴴ) :
    IsHermitian (Matrix.fromBlocks A B C D) :=
  Matrix.IsHermitian.fromBlocks hA hCB.symm hD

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
    (hA : IsHermitian A) (i : n) : (A i i).im = 0 :=
  Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.apply hA i i)

theorem IsHermitian.trace_im_zero {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : IsHermitian A) : A.trace.im = 0 :=
  Complex.conj_eq_iff_im.mp (by rw [← Complex.star_def, ← Matrix.trace_conjTranspose, hA.eq])

theorem IsHermitian.trace_re_eq {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : IsHermitian A) : (A.trace.re : ℂ) = A.trace :=
  Complex.ext rfl (by simp [hA.trace_im_zero])

theorem IsHermitian.eq_zero_of_quadForm_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A)
    (hquad : ∀ v : n → ℂ, (star v ⬝ᵥ (A *ᵥ v)).re = 0) : A = 0 :=
  (Matrix.IsHermitian.eigenvalues_eq_zero_iff hA).mp <| funext fun i => by
    rw [Matrix.IsHermitian.eigenvalues_eq hA i]
    exact hquad _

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

theorem isUnitary_iff_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) : IsUnitary U ↔ U ∈ Matrix.unitaryGroup n ℂ := by
  simp [IsUnitary, Unitary.mem_iff, Matrix.star_eq_conjTranspose]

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

theorem isPosSemidef_iff_mathlib {n : Type*} [Fintype n] {M : Matrix n n ℂ} :
    IsPosSemidef M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hHerm, hq⟩
    exact ⟨hHerm, fun v => Complex.nonneg_iff.mpr ⟨hq v, (hHerm.quadForm_im_zero v).symm⟩⟩
  · rintro ⟨hHerm, hq⟩
    exact ⟨hHerm, fun v => (Complex.nonneg_iff.mp (hq v)).1⟩

theorem isPosDef_iff_mathlib {n : Type*} [Fintype n] {M : Matrix n n ℂ} :
    IsPosDef M ↔ M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hHerm, hq⟩
    exact ⟨hHerm, fun v hv => Complex.pos_iff.mpr ⟨hq v hv, (hHerm.quadForm_im_zero v).symm⟩⟩
  · rintro ⟨hHerm, hq⟩
    exact ⟨hHerm, fun v hv => (Complex.pos_iff.mp (hq hv)).1⟩

theorem IsPosDef.psd {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : IsPosDef M) :
    IsPosSemidef M :=
  isPosSemidef_iff_mathlib.mpr (isPosDef_iff_mathlib.mp hM).posSemidef

theorem isPosSemidef_zero {n : Type*} [Fintype n] : IsPosSemidef (0 : Matrix n n ℂ) :=
  isPosSemidef_iff_mathlib.mpr Matrix.PosSemidef.zero

theorem isPosSemidef_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsPosSemidef (1 : Matrix n n ℂ) :=
  isPosSemidef_iff_mathlib.mpr Matrix.PosSemidef.one

theorem isPosDef_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsPosDef (1 : Matrix n n ℂ) :=
  isPosDef_iff_mathlib.mpr Matrix.PosDef.one

theorem IsPosSemidef.add {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : IsPosSemidef A) (hB : IsPosSemidef B) : IsPosSemidef (A + B) :=
  isPosSemidef_iff_mathlib.mpr
    ((isPosSemidef_iff_mathlib.mp hA).add (isPosSemidef_iff_mathlib.mp hB))

theorem IsPosSemidef.smul_nonneg {n : Type*} [Fintype n] {r : ℝ} (hr : 0 ≤ r)
    {A : Matrix n n ℂ} (hA : IsPosSemidef A) : IsPosSemidef ((r : ℂ) • A) :=
  isPosSemidef_iff_mathlib.mpr
    ((isPosSemidef_iff_mathlib.mp hA).smul (Complex.zero_le_real.mpr hr))

theorem IsPosSemidef.sum {n ι : Type*} [Fintype n] (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, IsPosSemidef (f i)) : IsPosSemidef (∑ i ∈ s, f i) :=
  isPosSemidef_iff_mathlib.mpr
    (Matrix.posSemidef_sum s fun i hi => isPosSemidef_iff_mathlib.mp (hf i hi))

theorem IsPosSemidef.gram {m n : Type*} [Fintype m] [Fintype n] (L : Matrix m n ℂ) :
    IsPosSemidef (Lᴴ * L) :=
  isPosSemidef_iff_mathlib.mpr (Matrix.posSemidef_conjTranspose_mul_self L)

theorem IsPosSemidef.gram_left {m n : Type*} [Fintype m] [Fintype n] (L : Matrix m n ℂ) :
    IsPosSemidef (L * Lᴴ) :=
  isPosSemidef_iff_mathlib.mpr (Matrix.posSemidef_self_mul_conjTranspose L)

theorem isPosSemidef_of_starProjection {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsStarProjection P) : IsPosSemidef P := by
  have hEq : Pᴴ * P = P := by
    rw [(isHermitian_of_starProjection hP).eq]
    exact hP.isIdempotentElem
  rw [← hEq]
  exact IsPosSemidef.gram P

theorem IsPosSemidef.conj {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) {M : Matrix m m ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef (Aᴴ * M * A) :=
  isPosSemidef_iff_mathlib.mpr ((isPosSemidef_iff_mathlib.mp hM).conjTranspose_mul_mul_same A)

theorem IsPosSemidef.conj_right {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix n m ℂ) {M : Matrix m m ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef (B * M * Bᴴ) :=
  isPosSemidef_iff_mathlib.mpr ((isPosSemidef_iff_mathlib.mp hM).mul_mul_conjTranspose_same B)

theorem IsPosSemidef.diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsPosSemidef (Matrix.diagonal fun i => (d i : ℂ)) :=
  isPosSemidef_iff_mathlib.mpr
    (Matrix.PosSemidef.diagonal (Pi.le_def.mpr fun i => Complex.zero_le_real.mpr (hd i)))

theorem IsPosDef.diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    IsPosDef (Matrix.diagonal fun i => (d i : ℂ)) :=
  isPosDef_iff_mathlib.mpr
    (Matrix.PosDef.diagonal fun i => Complex.zero_lt_real.mpr (hd i))

theorem IsPosSemidef.diag_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) (i : n) : 0 ≤ (M i i).re :=
  (Complex.nonneg_iff.mp (isPosSemidef_iff_mathlib.mp hM).diag_nonneg).1

theorem IsPosDef.diag_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) (i : n) : 0 < (M i i).re :=
  (Complex.pos_iff.mp (isPosDef_iff_mathlib.mp hM).diag_pos).1

theorem IsPosSemidef.trace_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) : 0 ≤ M.trace.re :=
  (Complex.nonneg_iff.mp (isPosSemidef_iff_mathlib.mp hM).trace_nonneg).1

theorem IsPosDef.trace_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) : 0 < M.trace.re :=
  (Complex.pos_iff.mp (isPosDef_iff_mathlib.mp hM).trace_pos).1

theorem IsPosSemidef.apply_eq_zero_of_diag_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) {i : n} (hii : (M i i).re = 0) (j : n) :
    M i j = 0 ∧ M j i = 0 := by
  have hMii : M i i = 0 := Complex.ext hii (hM.1.diag_im_zero i)
  have hq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single i 1) = 0 := by
    simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using hMii
  have hcol : M *ᵥ Pi.single i (1 : ℂ) = 0 :=
    ((isPosSemidef_iff_mathlib.mp hM).dotProduct_mulVec_zero_iff _).mp hq
  have hji : M j i = 0 := by
    simpa [Matrix.mulVec_single] using congrFun hcol j
  refine ⟨?_, hji⟩
  rw [hM.1.apply_conj j i, hji, star_zero]

theorem IsPosSemidef.trace_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) : M.trace.re = 0 ↔ M = 0 := by
  have htr : M.trace.re = 0 ↔ M.trace = 0 :=
    ⟨fun h => Complex.ext h hM.1.trace_im_zero, fun h => by rw [h]; rfl⟩
  exact htr.trans (isPosSemidef_iff_mathlib.mp hM).trace_eq_zero_iff

theorem IsPosSemidef.eq_zero_of_trace_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) (htr : M.trace = 0) : M = 0 :=
  (isPosSemidef_iff_mathlib.mp hM).trace_eq_zero_iff.mp htr

section MatrixOrderGram
open scoped MatrixOrder in
/-- Finite-dimensional Cholesky/Gram factorization: every PSD matrix factors as `L * Lᴴ`. -/
theorem IsPosSemidef.exists_gram {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosSemidef M) :
    ∃ L : Matrix n n ℂ, M = L * Lᴴ := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp
    (isPosSemidef_iff_mathlib.mp hM).nonneg
  exact ⟨L, by simpa [Matrix.star_eq_conjTranspose] using hL⟩
end MatrixOrderGram

theorem IsPosSemidef.exists_gram_fin (k : ℕ) (M : Matrix (Fin k) (Fin k) ℂ)
    (hM : IsPosSemidef M) : ∃ L : Matrix (Fin k) (Fin k) ℂ, M = L * Lᴴ :=
  hM.exists_gram

theorem IsPosSemidef.kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : IsPosSemidef A) (hB : IsPosSemidef B) :
    IsPosSemidef (A ⊗ₖ B) :=
  isPosSemidef_iff_mathlib.mpr
    ((isPosSemidef_iff_mathlib.mp hA).kronecker (isPosSemidef_iff_mathlib.mp hB))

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
  have h1 : (1 + A)ᴴ * (1 + A) + (1 - A * A) = (2 : ℂ) • (1 + A) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA.eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hEq : 1 + A = ((1 / 2 : ℝ) : ℂ) • ((1 + A)ᴴ * (1 + A) + (1 - A * A)) := by
    rw [h1, smul_smul]
    norm_num
  rw [hEq]
  exact ((IsPosSemidef.gram (1 + A)).add hBound).smul_nonneg (by norm_num)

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

theorem IsPosDef.isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) : IsUnit M :=
  (isPosDef_iff_mathlib.mp hM).isUnit

theorem IsPosDef.det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) : M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero

/-- Constructive `Invertible M` witness from `IsPosDef M`. -/
@[implicit_reducible]
noncomputable def IsPosDef.invertible {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) : Invertible M :=
  Classical.choice hM.isUnit.nonempty_invertible

theorem IsPosDef.inv_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsPosDef M) : IsPosDef M⁻¹ :=
  isPosDef_iff_mathlib.mpr (isPosDef_iff_mathlib.mp hM).inv

/-! ## Section 3: Block Positivity and Schur-Complement Criterion -/

theorem IsPosSemidef.fromBlocks_diag {l m : Type*} [Fintype l] [Fintype m]
    {A : Matrix l l ℂ} {D : Matrix m m ℂ}
    (hA : IsPosSemidef A) (hD : IsPosSemidef D) :
    IsPosSemidef (Matrix.fromBlocks A 0 0 D) := by
  classical
  obtain ⟨L, rfl⟩ := hA.exists_gram
  obtain ⟨R, rfl⟩ := hD.exists_gram
  have hEq : Matrix.fromBlocks (L * Lᴴ) (0 : Matrix l m ℂ) 0 (R * Rᴴ) =
      Matrix.fromBlocks L (0 : Matrix l m ℂ) 0 R *
        (Matrix.fromBlocks L (0 : Matrix l m ℂ) 0 R)ᴴ := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
    simp
  rw [hEq]
  exact IsPosSemidef.gram_left _

theorem IsPosSemidef.toBlocks₁₁ {l m : Type*} [Fintype l] [Fintype m]
    {M : Matrix (l ⊕ m) (l ⊕ m) ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef M.toBlocks₁₁ :=
  isPosSemidef_iff_mathlib.mpr ((isPosSemidef_iff_mathlib.mp hM).submatrix Sum.inl)

theorem IsPosSemidef.toBlocks₂₂ {l m : Type*} [Fintype l] [Fintype m]
    {M : Matrix (l ⊕ m) (l ⊕ m) ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef M.toBlocks₂₂ :=
  isPosSemidef_iff_mathlib.mpr ((isPosSemidef_iff_mathlib.mp hM).submatrix Sum.inr)

/-- Schur-complement criterion for 2×2 block positive semidefiniteness (using `Matrix.PosDef.fromBlocks₂₂`). -/
theorem fromBlocks_isPosSemidef_iff_schur {l m : Type*} [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] {A : Matrix l l ℂ} {B : Matrix l m ℂ} {D : Matrix m m ℂ}
    (hD : IsPosDef D) :
    IsPosSemidef (Matrix.fromBlocks A B Bᴴ D) ↔ IsPosSemidef (A - B * D⁻¹ * Bᴴ) := by
  letI := hD.invertible
  simp only [isPosSemidef_iff_mathlib]
  exact Matrix.PosDef.fromBlocks₂₂ A B (isPosDef_iff_mathlib.mp hD)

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
  psd := isPosSemidef_iff_mathlib.mpr (Matrix.posSemidef_vecMulVec_self_star v)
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

/-- Canonical `SpectralWitness` of a Hermitian matrix via Mathlib's `spectral_theorem`. -/
noncomputable def SpectralWitness.ofHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) : SpectralWitness A where
  U := (Matrix.IsHermitian.eigenvectorUnitary hA : Matrix n n ℂ)
  unitary := (isUnitary_iff_mem_unitaryGroup _).mpr (Matrix.IsHermitian.eigenvectorUnitary hA).2
  eigs := Matrix.IsHermitian.eigenvalues hA
  decomp := by
    have h := Matrix.IsHermitian.spectral_theorem hA
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    simpa [Function.comp_def] using h

noncomputable def SpectralWitness.funcApply {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (w : SpectralWitness A) (f : ℝ → ℝ) : Matrix n n ℂ :=
  w.U * Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) * w.Uᴴ

theorem SpectralWitness.funcApply_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) {f g : ℝ → ℝ}
    (h : ∀ i, f (w.eigs i) = g (w.eigs i)) : w.funcApply f = w.funcApply g := by
  simp only [SpectralWitness.funcApply, h]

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
  rw [PosSpectralWitness.sqrt, w.toSpectralWitness.funcApply_mul,
    w.toSpectralWitness.funcApply_congr (g := id) fun i => Real.mul_self_sqrt (le_of_lt (w.pos i)),
    w.toSpectralWitness.funcApply_id]

theorem PosSpectralWitness.invSqrt_mul_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : w.invSqrt * w.sqrt = 1 := by
  rw [PosSpectralWitness.invSqrt, PosSpectralWitness.sqrt, w.toSpectralWitness.funcApply_mul,
    w.toSpectralWitness.funcApply_congr (g := fun _ => 1) fun i =>
      inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (w.pos i))),
    w.toSpectralWitness.funcApply_one]

theorem PosSpectralWitness.sqrt_mul_invSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : w.sqrt * w.invSqrt = 1 := by
  rw [PosSpectralWitness.sqrt, PosSpectralWitness.invSqrt, w.toSpectralWitness.funcApply_mul,
    w.toSpectralWitness.funcApply_congr (g := fun _ => 1) fun i =>
      mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (w.pos i))),
    w.toSpectralWitness.funcApply_one]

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
    _ = w.toSpectralWitness.funcApply (fun _ => 1) :=
      w.toSpectralWitness.funcApply_congr fun i => inv_mul_cancel₀ (ne_of_gt (w.pos i))
    _ = 1 := w.toSpectralWitness.funcApply_one

theorem PosSpectralWitness.invSqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : w.invSqrt * w.invSqrt = A⁻¹ := by
  rw [PosSpectralWitness.invSqrt, w.toSpectralWitness.funcApply_mul, w.inv_eq_funcApply]
  exact w.toSpectralWitness.funcApply_congr fun i => by
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (w.pos i))]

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
  let w := SpectralWitness.ofHermitian hX
  let P : Matrix n n ℂ := w.funcApply (fun x => max x 0)
  let Q : Matrix n n ℂ := w.funcApply (fun x => max (-x) 0)
  refine ⟨P.trace.re + Q.trace.re, P, Q, w.funcApply_psd fun _ => le_max_right _ _,
    w.funcApply_psd fun _ => le_max_right _ _, ?_, rfl⟩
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
        _ = w.funcApply abs := w.funcApply_congr fun i => by
          by_cases h : 0 ≤ w.eigs i
          · simp [h, abs_of_nonneg h]
          · simp [h, abs_of_neg (lt_of_not_ge h)]
    have htr : (J * X).trace.re = ∑ i : n, |w.eigs i| := by
      rw [hJX, w.trace_funcApply, Complex.re_sum]
      simp
    have hnonneg : 0 ≤ ∑ i : n, |w.eigs i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [htr, abs_of_nonneg hnonneg] at hle
    exact hle

theorem traceNormSplit_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : IsHermitian X) :
    traceNormSplit X = 0 ↔ X = 0 := by
  constructor
  · intro hzero
    let w := SpectralWitness.ofHermitian hX
    have hsum : ∑ i : n, |w.eigs i| = 0 := by
      rw [← spectral_traceNormSplit w, hzero]
    have heigs : ∀ i : n, w.eigs i = 0 := fun i =>
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg _).mp hsum i
        (Finset.mem_univ i))
    rw [w.decomp]
    simp only [heigs, Complex.ofReal_zero, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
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
