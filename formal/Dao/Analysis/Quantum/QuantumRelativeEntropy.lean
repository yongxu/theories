import Dao.Analysis.Probability.Divergences
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite quantum relative entropy under a common Kraus channel

On positive semidefinite matrices with `ker σ ⊆ ker ρ`, the Umegaki relative entropy
`Re Tr(ρ log ρ - ρ log σ)` cannot increase when a single trace-preserving Kraus
channel acts on both inputs. The channel preserves the kernel inclusion even if
the output reference is singular. The formula uses `Real.log 0 = 0` and is not an
extended-real divergence on unsupported pairs.

The proof adapts the archived `UmegakiDPI/Core.lean` and the finite Kraus definitions
from `QuantumOperatorLayer/QuantumOperatorBase.lean`. The spectral overlap laws give
a direct reduction of nonnegativity and the zero case to classical KL. The channel
inequality requires a separate argument. For each `t > 0` we maximize a quadratic
objective over matrices. Pulling the output optimizer back by the adjoint
and using Kadison–Schwarz bounds the output maximum by the input maximum. After
after subtracting `Tr(ρ)/(1+t)`, which is unchanged by the channel, these maxima are the
derivatives of functions that start at zero and tend to the two entropies.

**Main theorem.** `umegakiRelEntDpiKraus`: for positive semidefinite matrices with
`ker σ ⊆ ker ρ`, a trace-preserving Kraus channel cannot increase the Umegaki relative entropy.
-/

namespace Dao.Analysis.Quantum.QuantumRelativeEntropy

open scoped Matrix BigOperators ComplexOrder
open Filter Topology
open Dao.Analysis.Probability.Divergences

/-! ## Finite states and channels -/

/-- A normalized quantum density operator on finite `n`. -/
@[ext]
structure DensityState (n : Type*) [Fintype n] [DecidableEq n] where
  mat : Matrix n n ℂ
  psd : mat.PosSemidef
  traceOne : mat.trace = 1

/-- Finite-dimensional CPTP channel given by Kraus operators `kraus : ι → Matrix n m ℂ`
with trace-preservation `∑ k, (kraus k)ᴴ * kraus k = 1`. -/
structure KrausChannel (ι m n : Type*) [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] where
  kraus : ι → Matrix n m ℂ
  tp : ∑ k, (kraus k)ᴴ * kraus k = 1

noncomputable def KrausChannel.apply {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (X : Matrix m m ℂ) : Matrix n n ℂ :=
  ∑ k, Φ.kraus k * X * (Φ.kraus k)ᴴ

noncomputable def KrausChannel.adjoint {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (Y : Matrix n n ℂ) : Matrix m m ℂ :=
  ∑ k, (Φ.kraus k)ᴴ * Y * Φ.kraus k

theorem KrausChannel.applyPsd {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) {X : Matrix m m ℂ}
    (hX : X.PosSemidef) : (Φ.apply X).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ => hX.mul_mul_conjTranspose_same (Φ.kraus k)

theorem KrausChannel.adjointOne {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) : Φ.adjoint 1 = 1 := by
  simp [KrausChannel.adjoint, Φ.tp]

theorem KrausChannel.traceAdjointEq {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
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

theorem KrausChannel.applyTrace {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (X : Matrix m m ℂ) :
    (Φ.apply X).trace = X.trace := by
  simpa only [Φ.adjointOne, Matrix.one_mul] using (Φ.traceAdjointEq 1 X).symm

noncomputable def KrausChannel.applyDensity {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (ρ : DensityState m) :
    DensityState n where
  mat := Φ.apply ρ.mat
  psd := Φ.applyPsd ρ.psd
  traceOne := by rw [Φ.applyTrace, ρ.traceOne]

namespace KrausChannel

theorem adjointConjTranspose {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (Y : Matrix n n ℂ) :
    (Φ.adjoint Y)ᴴ = Φ.adjoint Yᴴ := by
  simp [KrausChannel.adjoint, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Kadison–Schwarz follows by writing the difference as a sum of Gram matrices. -/
theorem kadisonSchwarz {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (Y : Matrix n n ℂ) :
    (Φ.adjoint (Yᴴ * Y) - (Φ.adjoint Y)ᴴ * Φ.adjoint Y).PosSemidef := by
  let X := Φ.adjoint Y
  let L := fun k => Y * Φ.kraus k - Φ.kraus k * X
  have expand (k : ι) : (L k)ᴴ * L k =
      (Φ.kraus k)ᴴ * (Yᴴ * Y) * Φ.kraus k -
      ((Φ.kraus k)ᴴ * Yᴴ * Φ.kraus k) * X -
      Xᴴ * ((Φ.kraus k)ᴴ * Y * Φ.kraus k) +
      Xᴴ * ((Φ.kraus k)ᴴ * Φ.kraus k) * X := by
    simp only [L, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have gram : (∑ k, (L k)ᴴ * L k).PosSemidef :=
    Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_conjTranspose_mul_self (L k)
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Φ.tp, Matrix.mul_one] at gram
  change (Φ.adjoint (Yᴴ * Y) - Φ.adjoint Yᴴ * X - Xᴴ * X + Xᴴ * X).PosSemidef at gram
  rwa [sub_add_cancel, ← Φ.adjointConjTranspose] at gram

open scoped MatrixOrder in
/-- The expectation of a positive effect on any positive, possibly subnormalized, state. -/
private theorem traceMulNonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hA.nonneg
  rw [hL, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hB.conjTranspose_mul_mul_same L).trace_nonneg).1

open scoped MatrixOrder in
/-- An effect reads a mass between zero and the trace, also before normalization. -/
theorem readBounds {n : Type*} [Fintype n] [DecidableEq n]
    {X M : Matrix n n ℂ} (hX : X.PosSemidef)
    (hM : M ∈ Set.Icc 0 1) : 0 ≤ (M * X).trace.re ∧ (M * X).trace.re ≤ X.trace.re := by
  have h := traceMulNonneg (Matrix.le_iff.mp hM.2) hX
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
  exact ⟨traceMulNonneg (Matrix.nonneg_iff_posSemidef.mp hM.1) hX, sub_nonneg.mp h⟩

theorem traceKadisonSchwarzLeft {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {σ : Matrix m m ℂ} (hσ : σ.PosSemidef) (Y : Matrix n n ℂ) :
    (((Φ.adjoint Y)ᴴ * Φ.adjoint Y * σ).trace).re ≤ ((Yᴴ * Y * Φ.apply σ).trace).re := by
  have h := traceMulNonneg (Φ.kadisonSchwarz Y) hσ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Φ.traceAdjointEq] at h
  exact sub_nonneg.mp h

theorem traceKadisonSchwarzRight {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (Y : Matrix n n ℂ) :
    ((Φ.adjoint Y * (Φ.adjoint Y)ᴴ * ρ).trace).re ≤ ((Y * Yᴴ * Φ.apply ρ).trace).re := by
  simpa only [← Φ.adjointConjTranspose, Matrix.conjTranspose_conjTranspose] using
    Φ.traceKadisonSchwarzLeft hρ Yᴴ

end KrausChannel

/-- For positive semidefinite matrices, `supp ρ ⊆ supp σ` means `ker σ ⊆ ker ρ`. -/
def SupportLe {n : Type*} [Fintype n] (ρ σ : Matrix n n ℂ) : Prop :=
  ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

theorem supportLeOfPosDef {n : Type*} [Fintype n] (ρ : Matrix n n ℂ)
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) : SupportLe ρ σ := by
  intro v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  · have h := hσ.dotProduct_mulVec_pos hv0
    rw [hv, dotProduct_zero] at h
    exact (lt_irrefl _ h).elim

/-- Each summand of the reference output is positive, so a vector killed by their sum
is killed by each term. Only the reference needs positivity here. -/
theorem supportLeKrausApply {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {ρ σ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) (hsupp : SupportLe ρ σ) :
    SupportLe (Φ.apply ρ) (Φ.apply σ) := by
  intro v hv
  have hz := (Φ.applyPsd hσ).dotProduct_mulVec_zero_iff v |>.mpr hv
  simp only [KrausChannel.apply, Matrix.sum_mulVec, dotProduct_sum, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec] at hz
  have hsum : ∑ k, star ((Φ.kraus k)ᴴ *ᵥ v) ⬝ᵥ (σ *ᵥ ((Φ.kraus k)ᴴ *ᵥ v)) = 0 := by
    simpa only [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose] using hz
  rw [KrausChannel.apply, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => hσ.dotProduct_mulVec_nonneg ((Φ.kraus l)ᴴ *ᵥ v))).mp hsum k hk
  have hρ := hsupp _ ((hσ.dotProduct_mulVec_zero_iff _).mp hk0)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hρ, Matrix.mulVec_zero]

/-! ## Spectral formula -/

/-- Explicit unitary spectral diagonalization witness `A = U * diag(eigs) * Uᴴ`. -/
structure SpectralWitness {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) where
  U : Matrix n n ℂ
  unitary : Uᴴ * U = 1 ∧ U * Uᴴ = 1
  eigs : n → ℝ
  decomp : A = U * Matrix.diagonal (fun i => (eigs i : ℂ)) * Uᴴ

/-- Canonical `SpectralWitness` of a Hermitian matrix via Mathlib's `spectral_theorem`. -/
noncomputable def spectralWitnessOfHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : Matrix.IsHermitian A) : SpectralWitness A where
  U := (Matrix.IsHermitian.eigenvectorUnitary hA : Matrix n n ℂ)
  unitary := by
    refine ⟨?_, ?_⟩
    · exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.IsHermitian.eigenvectorUnitary hA).prop
    · exact Matrix.mem_unitaryGroup_iff.mp (Matrix.IsHermitian.eigenvectorUnitary hA).prop
  eigs := Matrix.IsHermitian.eigenvalues hA
  decomp := by
    have hs := Matrix.IsHermitian.spectral_theorem hA
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs

noncomputable def SpectralWitness.funcApply {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (w : SpectralWitness A) (f : ℝ → ℝ) : Matrix n n ℂ :=
  w.U * Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) * w.Uᴴ

theorem SpectralWitness.funcApplyMul {n : Type*} [Fintype n] [DecidableEq n]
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

theorem SpectralWitness.funcApplyId {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : w.funcApply id = A :=
  w.decomp.symm

theorem SpectralWitness.traceFuncApply {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (f : ℝ → ℝ) :
    (w.funcApply f).trace = ∑ i, (f (w.eigs i) : ℂ) := by
  rw [SpectralWitness.funcApply, Matrix.mul_assoc, Matrix.trace_mul_comm w.U _,
    Matrix.mul_assoc, w.unitary.1, Matrix.mul_one, Matrix.trace_diagonal]

theorem complexNormSqEqMulStar (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]

namespace SpectralWitness

theorem funcApplyEqOfEq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w₁ w₂ : SpectralWitness A) (f : ℝ → ℝ) :
    w₁.funcApply f = w₂.funcApply f := by
  let W : Matrix n n ℂ := w₁.Uᴴ * w₂.U
  have hD : Matrix.diagonal (fun i => (w₁.eigs i : ℂ)) * W =
      W * Matrix.diagonal (fun j => (w₂.eigs j : ℂ)) := by
    calc
      Matrix.diagonal (fun i => (w₁.eigs i : ℂ)) * W
          = (w₁.Uᴴ * w₁.U) * Matrix.diagonal (fun i => (w₁.eigs i : ℂ)) * (w₁.Uᴴ * w₂.U) := by
        rw [w₁.unitary.1, Matrix.one_mul]
      _ = w₁.Uᴴ * (w₁.U * Matrix.diagonal (fun i => (w₁.eigs i : ℂ)) * w₁.Uᴴ) * w₂.U := by
        simp only [Matrix.mul_assoc]
      _ = w₁.Uᴴ * A * w₂.U := by
        congr 1; congr 1; exact w₁.decomp.symm
      _ = w₁.Uᴴ * (w₂.U * Matrix.diagonal (fun j => (w₂.eigs j : ℂ)) * w₂.Uᴴ) * w₂.U := by
        congr 1; congr 1; exact w₂.decomp
      _ = (w₁.Uᴴ * w₂.U) * Matrix.diagonal (fun j => (w₂.eigs j : ℂ)) * (w₂.Uᴴ * w₂.U) := by
        simp only [Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun j => (w₂.eigs j : ℂ)) := by
        rw [w₂.unitary.1, Matrix.mul_one]
  have hDf : Matrix.diagonal (fun i => (f (w₁.eigs i) : ℂ)) * W =
      W * Matrix.diagonal (fun j => (f (w₂.eigs j) : ℂ)) := by
    ext i j
    have hij := congrArg (fun M : Matrix n n ℂ => M i j) hD
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hW : W i j = 0
    · simp [hW]
    · rw [mul_comm (W i j)] at hij
      have hlam : (w₁.eigs i : ℂ) = (w₂.eigs j : ℂ) := mul_right_cancel₀ hW hij
      have hreal : w₁.eigs i = w₂.eigs j := Complex.ofReal_inj.mp hlam
      rw [hreal, mul_comm]
  calc
    w₁.funcApply f
        = w₁.U * Matrix.diagonal (fun i => (f (w₁.eigs i) : ℂ)) * w₁.Uᴴ := rfl
    _ = w₁.U * Matrix.diagonal (fun i => (f (w₁.eigs i) : ℂ)) * (w₁.Uᴴ * (w₂.U * w₂.Uᴴ)) := by
      rw [w₂.unitary.2, Matrix.mul_one]
    _ = w₁.U * ((Matrix.diagonal (fun i => (f (w₁.eigs i) : ℂ)) * W) * w₂.Uᴴ) := by
      simp only [W, Matrix.mul_assoc]
    _ = w₁.U * ((W * Matrix.diagonal (fun j => (f (w₂.eigs j) : ℂ))) * w₂.Uᴴ) := by rw [hDf]
    _ = (w₁.U * w₁.Uᴴ) * w₂.U * Matrix.diagonal (fun j => (f (w₂.eigs j) : ℂ)) * w₂.Uᴴ := by
      simp only [W, Matrix.mul_assoc]
    _ = w₂.funcApply f := by
      rw [w₁.unitary.2, Matrix.one_mul]; rfl

theorem leftEigen {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) :
    w.Uᴴ * A = Matrix.diagonal (fun i => (w.eigs i : ℂ)) * w.Uᴴ := by
  conv_lhs => rhs; rw [w.decomp]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w.unitary.1, Matrix.one_mul]

theorem rightEigen {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) :
    A * w.U = w.U * Matrix.diagonal (fun i => (w.eigs i : ℂ)) := by
  conv_lhs => lhs; rw [w.decomp]
  rw [Matrix.mul_assoc, w.unitary.1, Matrix.mul_one]

theorem eigsNonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : A.PosSemidef) (i : n) :
    0 ≤ w.eigs i := by
  have hdiag := hA.conjTranspose_mul_mul_same w.U
  rw [w.leftEigen, Matrix.mul_assoc, w.unitary.1, Matrix.mul_one] at hdiag
  exact Complex.zero_le_real.mp (by simpa using (hdiag.diag_nonneg (i := i)))

theorem unitaryOverlapRowSum {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (wA : SpectralWitness A) (wB : SpectralWitness B) (i : n) :
    ∑ j, ‖(wA.Uᴴ * wB.U) i j‖ ^ 2 = 1 := by
  let W : Matrix n n ℂ := wA.Uᴴ * wB.U
  have hWW : W * Wᴴ = 1 := by
    calc
      W * Wᴴ = (wA.Uᴴ * wB.U) * (wB.Uᴴ * wA.U) := by
        simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = wA.Uᴴ * (wB.U * wB.Uᴴ) * wA.U := by simp only [Matrix.mul_assoc]
      _ = wA.Uᴴ * wA.U := by rw [wB.unitary.2, Matrix.mul_one]
      _ = 1 := wA.unitary.1
  have hii := congrArg (fun M : Matrix n n ℂ => (M i i).re) hWW
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hii
  refine hii ▸ Finset.sum_congr rfl fun j _ => ?_
  have hre := congrArg Complex.re (complexNormSqEqMulStar (W i j)).symm
  rw [Complex.ofReal_re] at hre
  simpa [Matrix.conjTranspose_apply] using hre.symm

theorem unitaryOverlapColSum {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (wA : SpectralWitness A) (wB : SpectralWitness B) (j : n) :
    ∑ i, ‖(wA.Uᴴ * wB.U) i j‖ ^ 2 = 1 := by
  let W : Matrix n n ℂ := wA.Uᴴ * wB.U
  have hWW : Wᴴ * W = 1 := by
    calc
      Wᴴ * W = (wB.Uᴴ * wA.U) * (wA.Uᴴ * wB.U) := by
        simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = wB.Uᴴ * (wA.U * wA.Uᴴ) * wB.U := by simp only [Matrix.mul_assoc]
      _ = wB.Uᴴ * wB.U := by rw [wA.unitary.2, Matrix.mul_one]
      _ = 1 := wB.unitary.1
  have hjj := congrArg (fun M : Matrix n n ℂ => (M j j).re) hWW
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hjj
  refine hjj ▸ Finset.sum_congr rfl fun i _ => ?_
  have hre := congrArg Complex.re (complexNormSqEqMulStar (W i j)).symm
  rw [Complex.ofReal_re] at hre
  simpa [Matrix.conjTranspose_apply, mul_comm] using hre.symm

end SpectralWitness

section SpectralCalculus

/-- Canonical spectral functional calculus `matFunc hA f` for any Hermitian matrix. -/
noncomputable def matFunc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : Matrix.IsHermitian A) (f : ℝ → ℝ) : Matrix n n ℂ :=
  (spectralWitnessOfHermitian hA).funcApply f

theorem matFuncEqSpectralWitness {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : Matrix.IsHermitian A) (w : SpectralWitness A) (f : ℝ → ℝ) :
    matFunc hA f = w.funcApply f :=
  SpectralWitness.funcApplyEqOfEq (spectralWitnessOfHermitian hA) w f

/-- Matrix logarithm on Hermitian matrices via Mathlib's totalized `Real.log` applied on the
spectrum (`Real.log 0 = 0`, `Real.log (-x) = Real.log x`). Agrees with the standard Hermitian
logarithm on `Matrix.PosDef` operators and on the support of any PSD pair satisfying `SupportLe`. -/
noncomputable def matLog {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : Matrix.IsHermitian A) : Matrix n n ℂ :=
  matFunc hA Real.log

end SpectralCalculus

/-! ## Umegaki relative entropy -/

section RelEntDef

/-- Finite-valued Umegaki quantum relative entropy functional on Hermitian matrices:
`Re Tr(ρ log ρ - ρ log σ)` using `matLog` (`Real.log 0 = 0`). Matches standard Umegaki relative
entropy identically on supported PSD pairs (`SupportLe ρ σ`, see `umegakiRelEntMatSpectral` and
 `eigPosOfOverlap`). -/
noncomputable def umegakiRelEntMat {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : Matrix.IsHermitian ρ) (hσ : Matrix.IsHermitian σ) : ℝ :=
  ((ρ * matLog hρ).trace - (ρ * matLog hσ).trace).re

/-- Umegaki quantum relative entropy `D(ρ ‖ σ)` between density states (matching standard Umegaki
entropy on `SupportLe ρ.mat σ.mat`). -/
noncomputable def umegakiRelEnt {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) : ℝ :=
  umegakiRelEntMat ρ.psd.1 σ.psd.1

theorem traceSpectralFuncApplyRe {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) (f : ℝ → ℝ) :
    (ρ * wσ.funcApply f).trace.re =
      ∑ i, ∑ j, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * (wρ.eigs i * f (wσ.eigs j)) := by
  let W : Matrix n n ℂ := wρ.Uᴴ * wσ.U
  have htr : (ρ * wσ.funcApply f).trace =
      (Matrix.diagonal (fun i => (wρ.eigs i : ℂ)) * W *
        Matrix.diagonal (fun j => (f (wσ.eigs j) : ℂ)) * Wᴴ).trace := by
    calc
      (ρ * wσ.funcApply f).trace
          = ((wρ.U * Matrix.diagonal (fun i => (wρ.eigs i : ℂ)) * wρ.Uᴴ) *
              (wσ.U * Matrix.diagonal (fun j => (f (wσ.eigs j) : ℂ)) * wσ.Uᴴ)).trace := by
        congr 1; congr 1; exact wρ.decomp
      _ = (wρ.U * (Matrix.diagonal (fun i => (wρ.eigs i : ℂ)) * W *
            Matrix.diagonal (fun j => (f (wσ.eigs j) : ℂ)) * wσ.Uᴴ)).trace := by
        simp only [W, Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (wρ.eigs i : ℂ)) * W *
            Matrix.diagonal (fun j => (f (wσ.eigs j) : ℂ)) * (wσ.Uᴴ * wρ.U)).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (wρ.eigs i : ℂ)) * W *
            Matrix.diagonal (fun j => (f (wσ.eigs j) : ℂ)) * Wᴴ).trace := by
        simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmul : ((Matrix.diagonal (fun i => (wρ.eigs i : ℂ)) * W *
        Matrix.diagonal (fun j => (f (wσ.eigs j) : ℂ)) * Wᴴ) i i).re =
      ∑ j, ‖W i j‖ ^ 2 * (wρ.eigs i * f (wσ.eigs j)) := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hterm : (wρ.eigs i : ℂ) * W i j * (f (wσ.eigs j) : ℂ) * Wᴴ j i =
        (wρ.eigs i : ℂ) * (f (wσ.eigs j) : ℂ) * (W i j * star (W i j)) := by
      simp [Matrix.conjTranspose_apply]; ring
    rw [hterm, ← complexNormSqEqMulStar, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  exact hmul

theorem umegakiRelEntMatSpectral {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : Matrix.IsHermitian ρ) (hσ : Matrix.IsHermitian σ)
    (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) :
    umegakiRelEntMat hρ hσ =
      ∑ i, ∑ j, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 *
        (wρ.eigs i * Real.log (wρ.eigs i) - wρ.eigs i * Real.log (wσ.eigs j)) := by
  have h1 : (ρ * matLog hρ).trace.re =
      ∑ i, ∑ j, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * (wρ.eigs i * Real.log (wρ.eigs i)) := by
    have hlog := matFuncEqSpectralWitness hρ wρ Real.log
    change (ρ * matFunc hρ Real.log).trace.re = _
    rw [hlog]
    have hdiag : (ρ * wρ.funcApply Real.log).trace.re = ∑ i, wρ.eigs i * Real.log (wρ.eigs i) := by
      have hm : ρ * wρ.funcApply Real.log = wρ.funcApply (fun x => x * Real.log x) := by
        calc
          ρ * wρ.funcApply Real.log = wρ.funcApply id * wρ.funcApply Real.log := by
            congr 1; exact wρ.funcApplyId.symm
          _ = wρ.funcApply (fun x => id x * Real.log x) := wρ.funcApplyMul id Real.log
          _ = wρ.funcApply (fun x => x * Real.log x) := rfl
      rw [hm, wρ.traceFuncApply, Complex.re_sum]
      simp
    rw [hdiag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, wρ.unitaryOverlapRowSum wσ i, one_mul]
  have h2 : (ρ * matLog hσ).trace.re =
      ∑ i, ∑ j, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * (wρ.eigs i * Real.log (wσ.eigs j)) := by
    have hlog := matFuncEqSpectralWitness hσ wσ Real.log
    change (ρ * matFunc hσ Real.log).trace.re = _
    rw [hlog]
    exact traceSpectralFuncApplyRe wρ wσ Real.log
  rw [umegakiRelEntMat, Complex.sub_re, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem umegakiRelEntSelf {n : Type*} [Fintype n] [DecidableEq n] (ρ : DensityState n) :
    umegakiRelEnt ρ ρ = 0 := by
  simp [umegakiRelEnt, umegakiRelEntMat]

end RelEntDef

/-- A positive eigenvalue of ρ cannot overlap a zero eigenvalue of σ under kernel inclusion. -/
theorem eigPosOfOverlap {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (hsupp : SupportLe ρ σ) (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ)
    {i j : n} (hi : 0 < wρ.eigs i) (hW : (wρ.Uᴴ * wσ.U) i j ≠ 0) :
    0 < wσ.eigs j := by
  by_contra hle
  have hμ : wσ.eigs j = 0 := le_antisymm (not_lt.mp hle) (wσ.eigsNonneg hσ j)
  have hz : σ *ᵥ wσ.U.col j = 0 := by
    funext k
    change (σ * wσ.U) k j = 0
    rw [wσ.rightEigen, Matrix.mul_diagonal, hμ, Complex.ofReal_zero, mul_zero]
  have hzero := congrFun (congrArg (Matrix.mulVec wρ.Uᴴ) (hsupp _ hz)) i
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, wρ.leftEigen, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal] at hzero
  exact hW ((mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr hi.ne'))

/-! ## Classical KL and quantum relative entropy

For diagonal states in the same basis, both the support condition and the
real-valued expression agree exactly with the finite probability definitions.
For general states the two overlap laws below are Nussbaum–Szkoła distributions.
They depend on both eigenbases. The representation does not provide a common
measurement channel that produces the pair of laws.
-/

section Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Embed a finite probability law in the diagonal algebra. -/
noncomputable def diagonalState (p : FinDist n) : DensityState n where
  mat := Matrix.diagonal fun i => (p.w i : ℂ)
  psd := Matrix.PosSemidef.diagonal (Pi.le_def.mpr fun i => Complex.zero_le_real.mpr (p.nonneg i))
  traceOne := by rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, p.sumEqOne, Complex.ofReal_one]

theorem supportLeDiagonalIff (p q : FinDist n) :
    SupportLe (diagonalState p).mat (diagonalState q).mat ↔ AbsCont p q := by
  constructor
  · intro h i hi
    have hz : (diagonalState q).mat *ᵥ Pi.single i 1 = 0 := by
      funext j
      by_cases hij : j = i
      · simp [diagonalState, Matrix.mulVec_diagonal, hij, hi]
      · simp [diagonalState, Matrix.mulVec_diagonal, hij]
    simpa [diagonalState, Matrix.mulVec_diagonal] using congrFun (h _ hz) i
  · intro h v hv
    funext i
    have hi := congrFun hv i
    simp only [diagonalState, Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero,
      Complex.ofReal_eq_zero] at hi ⊢
    exact hi.imp (h i) id

private noncomputable def diagonalWitness (p : FinDist n) :
    SpectralWitness (diagonalState p).mat where
  U := 1
  unitary := by simp
  eigs := p.w
  decomp := by simp [diagonalState]

/-- This identity of real formulas even holds off support. Their shared finite
value then need not represent the extended-real relative entropy. -/
theorem umegakiRelEntDiagonal (p q : FinDist n) :
    umegakiRelEnt (diagonalState p) (diagonalState q) = klDiv p q := by
  rw [umegakiRelEnt, umegakiRelEntMatSpectral _ _ (diagonalWitness p) (diagonalWitness q)]
  unfold klDiv klDivFinset
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [diagonalWitness, mul_sub]
  · intro j _ hji
    simp [diagonalWitness, Ne.symm hji]
  · simp

variable (ρ σ : DensityState n) (wρ : SpectralWitness ρ.mat) (wσ : SpectralWitness σ.mat)

theorem sumEigsEqOne : ∑ i, wρ.eigs i = 1 := by
  have h := wρ.traceFuncApply id
  rw [wρ.funcApplyId, ρ.traceOne] at h
  simpa [Complex.re_sum] using (congrArg Complex.re h).symm

/-- First law on eigenvector pairs, with row marginal equal to the spectrum of ρ. -/
noncomputable def overlapLawLeft : FinDist (n × n) where
  w ij := ‖(wρ.Uᴴ * wσ.U) ij.1 ij.2‖ ^ 2 * wρ.eigs ij.1
  nonneg ij := mul_nonneg (sq_nonneg _) (wρ.eigsNonneg ρ.psd ij.1)
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul, wρ.unitaryOverlapRowSum wσ, one_mul]
    exact sumEigsEqOne ρ wρ

/-- Second law on the same pairs, with column marginal equal to the spectrum of σ. -/
noncomputable def overlapLawRight : FinDist (n × n) where
  w ij := ‖(wρ.Uᴴ * wσ.U) ij.1 ij.2‖ ^ 2 * wσ.eigs ij.2
  nonneg ij := mul_nonneg (sq_nonneg _) (wσ.eigsNonneg σ.psd ij.2)
  sumEqOne := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, wρ.unitaryOverlapColSum wσ, one_mul]
    exact sumEigsEqOne σ wσ

theorem overlapLawAbsCont (hsupp : SupportLe ρ.mat σ.mat) :
    AbsCont (overlapLawLeft ρ σ wρ wσ) (overlapLawRight ρ σ wρ wσ) := by
  rintro ⟨i, j⟩ h
  simp only [overlapLawLeft, overlapLawRight, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at h ⊢
  by_cases hW : (wρ.Uᴴ * wσ.U) i j = 0
  · exact Or.inl hW
  · right
    by_contra hi
    exact (eigPosOfOverlap σ.psd hsupp wρ wσ
      (lt_of_le_of_ne (wρ.eigsNonneg ρ.psd i) (Ne.symm hi)) hW).ne' (h.resolve_left hW)

/-- For the overlap laws even the boundary of finite relative entropy is exact. -/
theorem overlapLawAbsContIff :
    AbsCont (overlapLawLeft ρ σ wρ wσ) (overlapLawRight ρ σ wρ wσ) ↔
      SupportLe ρ.mat σ.mat := by
  refine ⟨?_, overlapLawAbsCont ρ σ wρ wσ⟩
  intro h v hv
  have hμ (j : n) : wσ.eigs j = 0 ∨ (wσ.Uᴴ *ᵥ v) j = 0 := by
    have hz := congrFun (congrArg (Matrix.mulVec wσ.Uᴴ) hv) j
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, wσ.leftEigen, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hz
    exact hz
  have hρ : wρ.Uᴴ *ᵥ (ρ.mat *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, wρ.leftEigen, ← Matrix.mulVec_mulVec]
    have hu : wρ.Uᴴ *ᵥ v = (wρ.Uᴴ * wσ.U) *ᵥ (wσ.Uᴴ *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, wσ.unitary.2, Matrix.mul_one]
    rw [hu]
    funext i
    rw [Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Finset.mul_sum, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases hμ j with hj | hj
    · have hij := h (i, j) (by simp [overlapLawRight, hj])
      simp only [overlapLawLeft, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hij
      rcases hij with hw | hi
      · simp [hw]
      · simp [hi]
    · simp [hj]
  have hz := congrArg (Matrix.mulVec wρ.U) hρ
  rwa [Matrix.mulVec_mulVec _ wρ.U wρ.Uᴴ, wρ.unitary.2, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hz

/-- For any eigenbases, the common overlap factor cancels in the log ratio on support. -/
theorem umegakiRelEntEqKlDiv (hsupp : SupportLe ρ.mat σ.mat) :
    umegakiRelEnt ρ σ = klDiv (overlapLawLeft ρ σ wρ wσ) (overlapLawRight ρ σ wρ wσ) := by
  rw [umegakiRelEnt, umegakiRelEntMatSpectral _ _ wρ wσ, klDiv, klDivFinset,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [overlapLawLeft, overlapLawRight]
  by_cases hW : (wρ.Uᴴ * wσ.U) i j = 0
  · simp [hW]
  by_cases hi : wρ.eigs i = 0
  · simp [hi]
  have hj := eigPosOfOverlap σ.psd hsupp wρ wσ
    (lt_of_le_of_ne (wρ.eigsNonneg ρ.psd i) (Ne.symm hi)) hW
  have hw2 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hW)
  rw [Real.log_mul hw2 hi, Real.log_mul hw2 hj.ne']
  ring

theorem umegakiRelEntNonneg (hsupp : SupportLe ρ.mat σ.mat) : 0 ≤ umegakiRelEnt ρ σ := by
  let a := spectralWitnessOfHermitian ρ.psd.1
  let b := spectralWitnessOfHermitian σ.psd.1
  rw [umegakiRelEntEqKlDiv ρ σ a b hsupp]
  exact klDivNonneg _ _ (overlapLawAbsCont ρ σ a b hsupp)

/-- Equality of the overlap weights forces equal eigenvalues at every nonzero
overlap. In mixed eigenbases these are exactly the entries needed to identify
the original matrices, even in the presence of repeated eigenvalues. -/
theorem umegakiRelEntEqZeroIff (hsupp : SupportLe ρ.mat σ.mat) :
    umegakiRelEnt ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun h => ?_, fun e => e ▸ umegakiRelEntSelf ρ⟩
  let a := spectralWitnessOfHermitian ρ.psd.1
  let b := spectralWitnessOfHermitian σ.psd.1
  rw [umegakiRelEntEqKlDiv ρ σ a b hsupp,
    klDivEqZeroIff _ _ (overlapLawAbsCont ρ σ a b hsupp)] at h
  have he : a.Uᴴ * ρ.mat * b.U = a.Uᴴ * σ.mat * b.U := by
    rw [a.leftEigen, Matrix.mul_assoc, Matrix.mul_assoc a.Uᴴ, b.rightEigen,
      ← Matrix.mul_assoc a.Uᴴ]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hw : (a.Uᴴ * b.U) i j = 0
    · simp [hw]
    have hij := congrArg (fun p => FinDist.w p (i, j)) h
    have heig : a.eigs i = b.eigs j := mul_left_cancel₀
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)) hij
    rw [heig, mul_comm]
  apply DensityState.ext
  have recover (X : Matrix n n ℂ) : a.U * (a.Uᴴ * X * b.U) * b.Uᴴ = X := by
    rw [Matrix.mul_assoc a.Uᴴ, ← Matrix.mul_assoc a.U, a.unitary.2, Matrix.one_mul,
      Matrix.mul_assoc, b.unitary.2, Matrix.mul_one]
  exact (recover ρ.mat).symm.trans ((congrArg (fun X => a.U * X * b.Uᴴ) he).trans
    (recover σ.mat))

end Classical

/-! ## Variational resolvent and pointwise contraction -/

section VariationalResolvent

/-- Spectral resolvent form `F_t(ρ, σ) = ∑ i j, ‖W i j‖^2 * λ_i^2 / (μ_j + t * λ_i)`
over positive denominators. -/
noncomputable def resolventForm {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) (t : ℝ) : ℝ :=
  ∑ i : n, ∑ j : n,
    if 0 < wσ.eigs j + t * wρ.eigs i then
      ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * (wρ.eigs i) ^ 2 / (wσ.eigs j + t * wρ.eigs i)
    else 0

/-- Variational objective `2 Re Tr(Xᴴ ρ) - Re Tr(Xᴴ X σ) - t Re Tr(X Xᴴ ρ)`. -/
noncomputable def variationalObj {n : Type*} [Fintype n]
    (ρ σ X : Matrix n n ℂ) (t : ℝ) : ℝ :=
  2 * (Xᴴ * ρ).trace.re - (Xᴴ * X * σ).trace.re - t * (X * Xᴴ * ρ).trace.re

theorem variationalObjSpectral {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ)
    (X : Matrix n n ℂ) (t : ℝ) :
    variationalObj ρ σ X t =
      ∑ i : n, ∑ j : n,
        (2 * wρ.eigs i * (star ((wρ.Uᴴ * X * wσ.U) i j) * (wρ.Uᴴ * wσ.U) i j).re -
          (wσ.eigs j + t * wρ.eigs i) * ‖(wρ.Uᴴ * X * wσ.U) i j‖ ^ 2) := by
  let U := wρ.U
  let V := wσ.U
  let W : Matrix n n ℂ := Uᴴ * V
  let Z : Matrix n n ℂ := Uᴴ * X * V
  let Dρ : Matrix n n ℂ := Matrix.diagonal (fun i => (wρ.eigs i : ℂ))
  let Dσ : Matrix n n ℂ := Matrix.diagonal (fun j => (wσ.eigs j : ℂ))
  have hX_eq : X = U * Z * Vᴴ := by
    calc
      X = (U * Uᴴ) * X * (V * Vᴴ) := by rw [wρ.unitary.2, wσ.unitary.2, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * X * V) * Vᴴ := by simp only [Matrix.mul_assoc]
  have hXh_eq : Xᴴ = V * Zᴴ * Uᴴ := by
    rw [hX_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have h1 : (Xᴴ * ρ).trace.re = ∑ i : n, ∑ j : n, wρ.eigs i * (star (Z i j) * W i j).re := by
    have htr : (Xᴴ * ρ).trace = (Zᴴ * Dρ * W).trace := by
      calc
        (Xᴴ * ρ).trace = ((V * Zᴴ * Uᴴ) * ρ).trace := by congr 1; rw [hXh_eq]
        _ = ((V * Zᴴ * Uᴴ) * (U * Dρ * Uᴴ)).trace := by
          congr 2; exact wρ.decomp
        _ = (V * (Zᴴ * (Uᴴ * U) * Dρ * Uᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (V * (Zᴴ * Dρ * Uᴴ)).trace := by
          have hUU : Uᴴ * U = 1 := wρ.unitary.1
          rw [hUU, Matrix.mul_one]
        _ = (Zᴴ * Dρ * Uᴴ * V).trace := Matrix.trace_mul_comm V _
        _ = (Zᴴ * Dρ * W).trace := by simp only [W, Matrix.mul_assoc]
    rw [htr, Matrix.trace]
    simp only [Matrix.diag_apply]
    have hmul : ∀ j, ((Zᴴ * Dρ * W) j j) = ∑ i : n, (wρ.eigs i : ℂ) * (star (Z i j) * W i j) := fun j => by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Dρ]
      rw [Matrix.mul_diagonal]
      simp [Matrix.conjTranspose_apply]; ring
    simp_rw [hmul, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _
  have h2 : (Xᴴ * X * σ).trace.re = ∑ i : n, ∑ j : n, wσ.eigs j * ‖Z i j‖ ^ 2 := by
    have hXX : Xᴴ * X = (V * Zᴴ * Uᴴ) * (U * Z * Vᴴ) := congrArg₂ (· * ·) hXh_eq hX_eq
    have htr : (Xᴴ * X * σ).trace = (Zᴴ * Z * Dσ).trace := by
      calc
        (Xᴴ * X * σ).trace = ((V * Zᴴ * Uᴴ) * (U * Z * Vᴴ) * σ).trace := by rw [hXX]
        _ = ((V * Zᴴ * Uᴴ) * (U * Z * Vᴴ) * (V * Dσ * Vᴴ)).trace := by
          congr 2; exact wσ.decomp
        _ = (V * (Zᴴ * (Uᴴ * U) * Z * (Vᴴ * V) * Dσ * Vᴴ)).trace := by
          simp only [Matrix.mul_assoc]
        _ = (V * (Zᴴ * Z * Dσ * Vᴴ)).trace := by
          have hUU : Uᴴ * U = 1 := wρ.unitary.1
          have hVV : Vᴴ * V = 1 := wσ.unitary.1
          rw [hUU, hVV, Matrix.mul_one, Matrix.mul_one]
        _ = (Zᴴ * Z * Dσ * Vᴴ * V).trace := Matrix.trace_mul_comm V _
        _ = (Zᴴ * Z * Dσ).trace := by
          have hVV : Vᴴ * V = 1 := wσ.unitary.1
          simp only [Matrix.mul_assoc, hVV, Matrix.mul_one]
    rw [htr, Matrix.trace]
    simp only [Matrix.diag_apply, Complex.re_sum]
    dsimp only [Dσ]
    simp_rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hZ : Zᴴ j i * Z i j * (wσ.eigs j : ℂ) = (wσ.eigs j : ℂ) * (Z i j * star (Z i j)) := by
      simp [Matrix.conjTranspose_apply]; ring
    rw [hZ, ← complexNormSqEqMulStar, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h3 : (X * Xᴴ * ρ).trace.re = ∑ i : n, ∑ j : n, wρ.eigs i * ‖Z i j‖ ^ 2 := by
    have hXX : X * Xᴴ = (U * Z * Vᴴ) * (V * Zᴴ * Uᴴ) := congrArg₂ (· * ·) hX_eq hXh_eq
    have htr : (X * Xᴴ * ρ).trace = (Z * Zᴴ * Dρ).trace := by
      calc
        (X * Xᴴ * ρ).trace = ((U * Z * Vᴴ) * (V * Zᴴ * Uᴴ) * ρ).trace := by rw [hXX]
        _ = ((U * Z * Vᴴ) * (V * Zᴴ * Uᴴ) * (U * Dρ * Uᴴ)).trace := by
          congr 2; exact wρ.decomp
        _ = (U * (Z * (Vᴴ * V) * Zᴴ * (Uᴴ * U) * Dρ * Uᴴ)).trace := by
          simp only [Matrix.mul_assoc]
        _ = (U * (Z * Zᴴ * Dρ * Uᴴ)).trace := by
          have hUU : Uᴴ * U = 1 := wρ.unitary.1
          have hVV : Vᴴ * V = 1 := wσ.unitary.1
          rw [hVV, hUU, Matrix.mul_one, Matrix.mul_one]
        _ = (Z * Zᴴ * Dρ * Uᴴ * U).trace := Matrix.trace_mul_comm U _
        _ = (Z * Zᴴ * Dρ).trace := by
          have hUU : Uᴴ * U = 1 := wρ.unitary.1
          simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [htr, Matrix.trace]
    simp only [Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Dρ]
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hZ : Z i j * Zᴴ j i * (wρ.eigs i : ℂ) = (wρ.eigs i : ℂ) * (Z i j * star (Z i j)) := by
      simp [Matrix.conjTranspose_apply]; ring
    rw [hZ, ← complexNormSqEqMulStar, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [variationalObj, h1, h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem variationalObjLeResolventForm {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) (X : Matrix n n ℂ) {t : ℝ} (ht : 0 < t) :
    variationalObj ρ σ X t ≤ resolventForm wρ wσ t := by
  rw [variationalObjSpectral wρ wσ X t]
  unfold resolventForm
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  set lam := wρ.eigs i
  set mu := wσ.eigs j
  set a := mu + t * lam
  set w := (wρ.Uᴴ * wσ.U) i j
  set z := (wρ.Uᴴ * X * wσ.U) i j
  have hlam : 0 ≤ lam := wρ.eigsNonneg hρ i
  have hmu : 0 ≤ mu := wσ.eigsNonneg hσ j
  have ha_nonneg : 0 ≤ a := add_nonneg hmu (mul_nonneg (le_of_lt ht) hlam)
  by_cases ha : 0 < a
  · rw [if_pos ha]
    have hsq : 0 ≤ a * ‖z - ((lam / a : ℝ) : ℂ) * w‖ ^ 2 :=
      mul_nonneg (le_of_lt ha) (sq_nonneg _)
    have hexpand : a * ‖z - ((lam / a : ℝ) : ℂ) * w‖ ^ 2 =
        ‖w‖ ^ 2 * lam ^ 2 / a - (2 * lam * (star z * w).re - a * ‖z‖ ^ 2) := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have hnorm_expand : ∀ (u v : ℂ), ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (star u * v).re := by
        intro u v
        have hre := congrArg Complex.re (complexNormSqEqMulStar (u - v))
        have hre1 := congrArg Complex.re (complexNormSqEqMulStar u)
        have hre2 := congrArg Complex.re (complexNormSqEqMulStar v)
        rw [Complex.ofReal_re] at hre hre1 hre2
        have hsub : (u - v) * star (u - v) = u * star u + v * star v - (u * star v + star u * v) := by
          simp only [star_sub]; ring
        rw [hre, hsub, Complex.sub_re, Complex.add_re, Complex.add_re, ← hre1, ← hre2]
        have hconj : (u * star v).re = (star u * v).re := by
          have hs : star (u * star v) = star u * v := by simp [star_mul, mul_comm]
          rw [← Complex.conj_re (u * star v)]
          change (star (u * star v)).re = _
          rw [hs]
        linarith
      rw [hnorm_expand]
      have hnv : ‖((lam / a : ℝ) : ℂ) * w‖ ^ 2 = (lam / a) ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hdot : (star z * (((lam / a : ℝ) : ℂ) * w)).re = (lam / a) * (star z * w).re := by
        have : star z * (((lam / a : ℝ) : ℂ) * w) = ((lam / a : ℝ) : ℂ) * (star z * w) := by ring
        rw [this, Complex.re_ofReal_mul]
      rw [hnv, hdot]
      field_simp [ha_ne]
      ring
    linarith
  · rw [if_neg ha]
    have ha0 : a = 0 := le_antisymm (not_lt.mp ha) ha_nonneg
    have hlam0 : lam = 0 := by nlinarith
    simp [ha0, hlam0]

theorem existsVariationalObjEqResolventForm {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) (t : ℝ) :
    ∃ X : Matrix n n ℂ, variationalObj ρ σ X t = resolventForm wρ wσ t := by
  let Z : Matrix n n ℂ := Matrix.of fun i j =>
    if 0 < wσ.eigs j + t * wρ.eigs i then
      ((wρ.eigs i / (wσ.eigs j + t * wρ.eigs i) : ℝ) : ℂ) * (wρ.Uᴴ * wσ.U) i j
    else 0
  let X : Matrix n n ℂ := wρ.U * Z * wσ.Uᴴ
  refine ⟨X, ?_⟩
  have hZ : wρ.Uᴴ * X * wσ.U = Z := by
    calc
      wρ.Uᴴ * (wρ.U * Z * wσ.Uᴴ) * wσ.U
          = (wρ.Uᴴ * wρ.U) * Z * (wσ.Uᴴ * wσ.U) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [wρ.unitary.1, wσ.unitary.1, Matrix.one_mul, Matrix.mul_one]
  rw [variationalObjSpectral wρ wσ X t, hZ]
  unfold resolventForm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases ha : 0 < wσ.eigs j + t * wρ.eigs i
  · rw [if_pos ha]
    simp only [Z, Matrix.of_apply, if_pos ha]
    set a := wσ.eigs j + t * wρ.eigs i
    set lam := wρ.eigs i
    set w := (wρ.Uᴴ * wσ.U) i j
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hdot : (star (((lam / a : ℝ) : ℂ) * w) * w).re = (lam / a) * ‖w‖ ^ 2 := by
      have hs : star (((lam / a : ℝ) : ℂ) * w) * w = ((lam / a : ℝ) : ℂ) * (w * star w) := by
        simp [star_mul]; ring
      rw [hs, ← complexNormSqEqMulStar, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hnorm : ‖((lam / a : ℝ) : ℂ) * w‖ ^ 2 = (lam / a) ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hdot, hnorm]
    field_simp [ha_ne]
    ring
  · rw [if_neg ha]
    simp [Z, if_neg ha]

/-- **Pointwise resolvent DPI:** `F_t(Φ(ρ), Φ(σ)) ≤ F_t(ρ, σ)` for all `t > 0`. -/
theorem resolventFormDpiKraus {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ)
    (wρ' : SpectralWitness (Φ.apply ρ)) (wσ' : SpectralWitness (Φ.apply σ))
    {t : ℝ} (ht : 0 < t) :
    resolventForm wρ' wσ' t ≤ resolventForm wρ wσ t := by
  obtain ⟨Y, hY⟩ := existsVariationalObjEqResolventForm wρ' wσ' t
  let X : Matrix m m ℂ := Φ.adjoint Y
  have h1 : (Xᴴ * ρ).trace.re = (Yᴴ * Φ.apply ρ).trace.re := by
    rw [show Xᴴ = Φ.adjoint Yᴴ from Φ.adjointConjTranspose Y, Φ.traceAdjointEq]
  have h2 : (Xᴴ * X * σ).trace.re ≤ (Yᴴ * Y * Φ.apply σ).trace.re :=
    Φ.traceKadisonSchwarzLeft hσ Y
  have h3 : (X * Xᴴ * ρ).trace.re ≤ (Y * Yᴴ * Φ.apply ρ).trace.re :=
    Φ.traceKadisonSchwarzRight hρ Y
  have hobj_le : variationalObj (Φ.apply ρ) (Φ.apply σ) Y t ≤ variationalObj ρ σ X t := by
    unfold variationalObj
    have ht3 : t * (X * Xᴴ * ρ).trace.re ≤ t * (Y * Yᴴ * Φ.apply ρ).trace.re :=
      mul_le_mul_of_nonneg_left h3 (le_of_lt ht)
    linarith
  calc
    resolventForm wρ' wσ' t = variationalObj (Φ.apply ρ) (Φ.apply σ) Y t := hY.symm
    _ ≤ variationalObj ρ σ X t := hobj_le
    _ ≤ resolventForm wρ wσ t := variationalObjLeResolventForm hρ hσ wρ wσ X ht

end VariationalResolvent

/-! ## Integral limit and data processing -/

section IntegralLimit

theorem tendstoLogRatioLimit (c lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) :
    Tendsto (fun R => c * (lam * (Real.log (mu + R * lam) - Real.log mu - Real.log (1 + R))))
      atTop (nhds (c * (lam * Real.log lam - lam * Real.log mu))) := by
  have hrew : ∀ᶠ R in atTop,
      Real.log (mu + R * lam) - Real.log mu - Real.log (1 + R) =
        Real.log ((mu * R⁻¹ + lam) / (R⁻¹ + 1)) - Real.log mu := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hpos1 : 0 < mu + R * lam := by positivity
    have hpos2 : 0 < 1 + R := by positivity
    have hratio : (mu + R * lam) / (1 + R) = (mu * R⁻¹ + lam) / (R⁻¹ + 1) := by
      field_simp [hR_ne]
    rw [sub_right_comm, ← Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2), hratio]
  have hinv : Tendsto (fun R : ℝ => R⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun R : ℝ => mu * R⁻¹ + lam) atTop (nhds (mu * 0 + lam)) :=
    (tendsto_const_nhds.mul hinv).add tendsto_const_nhds
  have hden : Tendsto (fun R : ℝ => R⁻¹ + 1) atTop (nhds (0 + 1)) :=
    hinv.add tendsto_const_nhds
  have hlim_ratio : Tendsto (fun R => (mu * R⁻¹ + lam) / (R⁻¹ + 1)) atTop (nhds lam) := by
    have hdiv := hnum.div hden (by norm_num)
    rwa [mul_zero, zero_add, zero_add, div_one] at hdiv
  have hlim_log : Tendsto (fun R => Real.log ((mu * R⁻¹ + lam) / (R⁻¹ + 1)) - Real.log mu) atTop
      (nhds (Real.log lam - Real.log mu)) :=
    (hlim_ratio.log (ne_of_gt hlam)).sub tendsto_const_nhds
  have hlim_ev : Tendsto (fun R => Real.log (mu + R * lam) - Real.log mu - Real.log (1 + R)) atTop
      (nhds (Real.log lam - Real.log mu)) :=
    hlim_log.congr' (hrew.mono fun R h => h.symm)
  have hmul : Tendsto (fun R => c * (lam * (Real.log (mu + R * lam) - Real.log mu - Real.log (1 + R))))
      atTop (nhds (c * (lam * (Real.log lam - Real.log mu)))) :=
    (hlim_ev.const_mul lam).const_mul c
  rwa [← mul_sub]

/-- For PSD pairs with `SupportLe ρ σ`, `G` is continuous on `[0, ∞)`, starts at zero,
has derivative `F_t(ρ, σ) - Tr(ρ)/(1+t)` for `t > 0` and tends to `D(ρ ‖ σ)` at infinity. -/
noncomputable def antiderivG {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) (R : ℝ) : ℝ :=
  ∑ i : n, ∑ j : n,
    if 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0 then
      ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 *
        (wρ.eigs i * (Real.log (wσ.eigs j + R * wρ.eigs i) - Real.log (wσ.eigs j) - Real.log (1 + R)))
    else 0

theorem antiderivGZero {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) :
    antiderivG wρ wσ 0 = 0 := by
  unfold antiderivG
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs <;> simp

theorem traceReSpectral {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) :
    ρ.trace.re = ∑ i : n, ∑ j : n,
      if 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0 then
        ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * wρ.eigs i
      else 0 := by
  have htr : ρ.trace.re = ∑ i : n, wρ.eigs i := by
    calc
      ρ.trace.re = (wρ.funcApply id).trace.re := by conv_lhs => rw [← wρ.funcApplyId]
      _ = ∑ i : n, wρ.eigs i := by rw [wρ.traceFuncApply, Complex.re_sum]; simp
  rw [htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 0 < wρ.eigs i
  · calc
      wρ.eigs i = (∑ j : n, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2) * wρ.eigs i := by
        rw [wρ.unitaryOverlapRowSum wσ i, one_mul]
      _ = ∑ j : n, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * wρ.eigs i := Finset.sum_mul _ _ _
      _ = ∑ j : n, if 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0 then
            ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * wρ.eigs i else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hW : (wρ.Uᴴ * wσ.U) i j = 0
        · simp [hi, hW]
        · simp [hi, hW]
  · have hi0 : wρ.eigs i = 0 := le_antisymm (not_lt.mp hi) (wρ.eigsNonneg hρ i)
    simp [hi0]

theorem continuousOnAntiderivG {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (hsupp : SupportLe ρ σ) (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) :
    ContinuousOn (fun R => antiderivG wρ wσ R) (Set.Ici 0) := by
  unfold antiderivG
  refine continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ => ?_
  by_cases hcond : 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0
  · have hi := hcond.1
    have hW := hcond.2
    simp only [if_pos hcond]
    have hμ : 0 < wσ.eigs j := eigPosOfOverlap hσ hsupp wρ wσ hi hW
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
    refine (ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_const) ?_)
    · refine ContinuousOn.log (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        fun R hR => ?_
      have hR0 : 0 ≤ R := hR
      exact ne_of_gt (add_pos_of_pos_of_nonneg hμ (mul_nonneg hR0 (le_of_lt hi)))
    · refine ContinuousOn.log (continuousOn_const.add continuousOn_id) fun R hR => ?_
      have hR0 : 0 ≤ R := hR
      linarith
  · simp only [if_neg hcond]
    exact continuousOn_const

theorem hasDerivAtAntiderivG {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : SupportLe ρ σ) (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun R => antiderivG wρ wσ R) (resolventForm wρ wσ t - ρ.trace.re / (1 + t)) t := by
  have hdiff : resolventForm wρ wσ t - ρ.trace.re / (1 + t) =
      ∑ i : n, ∑ j : n,
        if 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0 then
          ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 *
            (wρ.eigs i * (wρ.eigs i / (wσ.eigs j + t * wρ.eigs i) - (1 + t)⁻¹))
        else 0 := by
    have hres : resolventForm wρ wσ t = ∑ i : n, ∑ j : n,
        if 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0 then
          ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * (wρ.eigs i * (wρ.eigs i / (wσ.eigs j + t * wρ.eigs i)))
        else 0 := by
      unfold resolventForm
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hcond : 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0
      · have hi := hcond.1
        have hW := hcond.2
        have hμ : 0 < wσ.eigs j := eigPosOfOverlap hσ hsupp wρ wσ hi hW
        have hpos : 0 < wσ.eigs j + t * wρ.eigs i := by positivity
        rw [if_pos hpos, if_pos hcond]; ring
      · rw [if_neg hcond]
        rcases not_and_or.mp hcond with hni | hW0
        · have hi0 : wρ.eigs i = 0 := le_antisymm (not_lt.mp hni) (wρ.eigsNonneg hρ i)
          split_ifs <;> simp [hi0]
        · have hW : (wρ.Uᴴ * wσ.U) i j = 0 := not_ne_iff.mp hW0
          split_ifs <;> simp [hW]
    rw [hres, traceReSpectral hρ wρ wσ, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp [div_eq_mul_inv]; ring
    · simp
  rw [hdiff]
  unfold antiderivG
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  by_cases hcond : 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0
  · have hi := hcond.1
    have hW := hcond.2
    simp only [if_pos hcond]
    have hμ : 0 < wσ.eigs j := eigPosOfOverlap hσ hsupp wρ wσ hi hW
    have ha_ne : wσ.eigs j + t * wρ.eigs i ≠ 0 := by positivity
    have h1t_ne : 1 + t ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun R => Real.log (wσ.eigs j + R * wρ.eigs i))
        (wρ.eigs i / (wσ.eigs j + t * wρ.eigs i)) t := by
      have hin : HasDerivAt (fun R => wσ.eigs j + R * wρ.eigs i) (0 + 1 * wρ.eigs i) t :=
        (hasDerivAt_const t _).add ((hasDerivAt_id t).mul_const _)
      simpa using (hin.log ha_ne)
    have hd2 : HasDerivAt (fun R => Real.log (1 + R)) ((1 + t)⁻¹) t := by
      have hin : HasDerivAt (fun R => 1 + R) (0 + 1) t :=
        (hasDerivAt_const t _).add (hasDerivAt_id t)
      simpa [one_div] using (hin.log h1t_ne)
    have hdiff_d := (hd1.sub (hasDerivAt_const t (Real.log (wσ.eigs j)))).sub hd2
    simpa [sub_zero] using (hdiff_d.const_mul (wρ.eigs i)).const_mul (‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2)
  · simp only [if_neg hcond]
    exact hasDerivAt_const t 0

theorem tendstoAntiderivGAtTop {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : SupportLe ρ σ) (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) :
    Tendsto (fun R => antiderivG wρ wσ R) atTop (nhds (umegakiRelEntMat hρ.1 hσ.1)) := by
  rw [umegakiRelEntMatSpectral hρ.1 hσ.1 wρ wσ]
  unfold antiderivG
  refine tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => ?_
  by_cases hcond : 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0
  · have hi := hcond.1
    have hW := hcond.2
    simp only [if_pos hcond]
    have hμ : 0 < wσ.eigs j := eigPosOfOverlap hσ hsupp wρ wσ hi hW
    exact tendstoLogRatioLimit (‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2) (wρ.eigs i) (wσ.eigs j) hi hμ
  · simp only [if_neg hcond]
    rcases not_and_or.mp hcond with hni | hW0
    · have hi0 : wρ.eigs i = 0 := le_antisymm (not_lt.mp hni) (wρ.eigsNonneg hρ i)
      simp [hi0]
    · have hW : (wρ.Uᴴ * wσ.U) i j = 0 := not_ne_iff.mp hW0
      simp [hW]

/-- **General matrix Umegaki relative entropy DPI** for positive semidefinite matrices
under support domination `SupportLe ρ σ`. -/
theorem umegakiRelEntMatDpiKraus {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : SupportLe ρ σ) :
    umegakiRelEntMat (Φ.applyPsd hρ).1 (Φ.applyPsd hσ).1 ≤ umegakiRelEntMat hρ.1 hσ.1 := by
  let wρ := spectralWitnessOfHermitian hρ.1
  let wσ := spectralWitnessOfHermitian hσ.1
  let hρ' := Φ.applyPsd hρ
  let hσ' := Φ.applyPsd hσ
  let wρ' := spectralWitnessOfHermitian hρ'.1
  let wσ' := spectralWitnessOfHermitian hσ'.1
  have hsupp' : SupportLe (Φ.apply ρ) (Φ.apply σ) := supportLeKrausApply Φ hσ hsupp
  let D : ℝ → ℝ := fun R => antiderivG wρ wσ R - antiderivG wρ' wσ' R
  have hD_cont : ContinuousOn D (Set.Ici 0) :=
    (continuousOnAntiderivG hσ hsupp wρ wσ).sub
      (continuousOnAntiderivG hσ' hsupp' wρ' wσ')
  have hD_mono : MonotoneOn D (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hD_cont ?_ ?_
    · intro R hR
      rw [interior_Ici] at hR
      exact ((hasDerivAtAntiderivG hρ hσ hsupp wρ wσ hR).sub
        (hasDerivAtAntiderivG hρ' hσ' hsupp' wρ' wσ' hR)).differentiableAt.differentiableWithinAt
    · intro R hR
      rw [interior_Ici] at hR
      have hderiv := (hasDerivAtAntiderivG hρ hσ hsupp wρ wσ hR).fun_sub
        (hasDerivAtAntiderivG hρ' hσ' hsupp' wρ' wσ' hR)
      rw [hderiv.deriv]
      have htr : (Φ.apply ρ).trace.re = ρ.trace.re := congrArg Complex.re (Φ.applyTrace ρ)
      have hres := resolventFormDpiKraus Φ hρ hσ wρ wσ wρ' wσ' hR
      rw [htr]
      linarith
  have hD_nonneg : ∀ R : ℝ, 0 ≤ R → 0 ≤ D R := by
    intro R hR
    have h0 := hD_mono Set.self_mem_Ici hR hR
    have hD0 : D 0 = 0 := by simp [D, antiderivGZero]
    linarith
  have hD_tend : Tendsto (fun R => antiderivG wρ wσ R - antiderivG wρ' wσ' R) atTop
      (nhds (umegakiRelEntMat hρ.1 hσ.1 - umegakiRelEntMat (Φ.applyPsd hρ).1 (Φ.applyPsd hσ).1)) :=
    (tendstoAntiderivGAtTop hρ hσ hsupp wρ wσ).sub
      (tendstoAntiderivGAtTop hρ' hσ' hsupp' wρ' wσ')
  have hlim_nonneg :
      0 ≤ umegakiRelEntMat hρ.1 hσ.1 - umegakiRelEntMat (Φ.applyPsd hρ).1 (Φ.applyPsd hσ).1 := by
    refine ge_of_tendsto hD_tend ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact hD_nonneg R hR
  linarith

/-- **Finite-Dimensional Umegaki Relative Entropy Data-Processing Inequality (`umegakiRelEntDpiKraus`):**
For every `DensityState m` pair `(ρ, σ)` with `SupportLe ρ.mat σ.mat` and every CPTP
`KrausChannel ι m n`, `D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)`. -/
theorem umegakiRelEntDpiKraus {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m) (hsupp : SupportLe ρ.mat σ.mat) :
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ umegakiRelEnt ρ σ :=
  umegakiRelEntMatDpiKraus Φ ρ.psd σ.psd hsupp

/-- Full-rank specialization: unconditional Umegaki DPI whenever `σ.mat.PosDef`. -/
theorem umegakiRelEntDpiKrausOfPosDef {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m) (hσ : σ.mat.PosDef) :
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ umegakiRelEnt ρ σ :=
  umegakiRelEntDpiKraus Φ ρ σ (supportLeOfPosDef ρ.mat hσ)

end IntegralLimit

/-! ## Common recovery and the classical channel case -/

/-- A common channel reversing both states suffices for equality. No converse or
construction of a recovery channel is assumed. -/
theorem umegakiRelEntEqOfRecovery {ι κ m n : Type*} [Fintype ι] [Fintype κ]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (Ψ : KrausChannel κ n m) (ρ σ : DensityState m)
    (hsupp : SupportLe ρ.mat σ.mat)
    (hρ : Ψ.applyDensity (Φ.applyDensity ρ) = ρ)
    (hσ : Ψ.applyDensity (Φ.applyDensity σ) = σ) :
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) = umegakiRelEnt ρ σ := by
  apply le_antisymm (umegakiRelEntDpiKraus Φ ρ σ hsupp)
  have h := umegakiRelEntDpiKraus Ψ (Φ.applyDensity ρ) (Φ.applyDensity σ)
    (supportLeKrausApply Φ σ.psd hsupp)
  rwa [hρ, hσ] at h

section ClassicalChannel

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [Fintype m] in
private theorem sumSingle {α : Type*} [Fintype α] (i : m) (f : α → ℂ) :
    (∑ a, Matrix.single i i (f a)) = Matrix.single i i (∑ a, f a) :=
  (map_sum (Matrix.singleAddMonoidHom i i) f Finset.univ).symm

/-- Measure in the input basis and draw an output basis state from the kernel row. -/
noncomputable def KrausChannel.ofKernel (K : FinKernel m n) : KrausChannel (m × n) m n where
  kraus ab := Matrix.single ab.2 ab.1 (Real.sqrt ((K ab.1).w ab.2) : ℂ)
  tp := by
    rw [Fintype.sum_prod_type, ← Matrix.sum_single_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.conjTranspose_single, Complex.star_def, Complex.conj_ofReal,
      Matrix.single_mul_single_same, ← Complex.ofReal_mul, Real.mul_self_sqrt ((K i).nonneg _)]
    rw [sumSingle, ← Complex.ofReal_sum, (K i).sumEqOne, Complex.ofReal_one]

theorem applyDiagonalOfKernel (K : FinKernel m n) (p : FinDist m) :
    (KrausChannel.ofKernel K).applyDensity (diagonalState p) =
      diagonalState (pushKernel K p) := by
  apply DensityState.ext
  simp only [KrausChannel.applyDensity, KrausChannel.apply, KrausChannel.ofKernel,
    diagonalState, Fintype.sum_prod_type, Matrix.conjTranspose_single, Complex.star_def,
    Complex.conj_ofReal, Matrix.single_mul_mul_single, Matrix.diagonal_apply_eq]
  rw [Finset.sum_comm, ← Matrix.sum_single_eq_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sumSingle]
  congr 1
  simp only [pushKernel, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm _ (p.w i : ℂ), mul_assoc, ← Complex.ofReal_mul (Real.sqrt _),
    Real.mul_self_sqrt ((K i).nonneg j)]

/-- The real-log formula can increase without support. The channel sends true
to true and false to a fair draw. The input laws have disjoint support, so the
standard extended-real input divergence would be infinite. -/
theorem unsupportedDpiCounterexample :
    let ρ := diagonalState (diracDist true)
    let σ := diagonalState (diracDist false)
    let Φ := KrausChannel.ofKernel (fun b : Bool => if b then diracDist true else fairBool)
    ¬ SupportLe ρ.mat σ.mat ∧ umegakiRelEnt ρ σ = 0 ∧
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) = Real.log 2 ∧
    umegakiRelEnt ρ σ < umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) := by
  dsimp only
  rw [supportLeDiagonalIff, applyDiagonalOfKernel, applyDiagonalOfKernel,
    umegakiRelEntDiagonal, umegakiRelEntDiagonal]
  refine ⟨fun h => ?_, ?_⟩
  · have hz := h true (by simp [diracDist])
    simp [diracDist] at hz
  · have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    norm_num [klDiv, klDivFinset, pushKernel, diracDist, fairBool, hlog, hpos]

end ClassicalChannel

end Dao.Analysis.Quantum.QuantumRelativeEntropy
