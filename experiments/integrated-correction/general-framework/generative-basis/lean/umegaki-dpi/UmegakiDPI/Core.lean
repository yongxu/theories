import QuantumOperatorLayer.QuantumOperatorBase
import OperationalSpace.Models.QuantumL3
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite-Dimensional Matrix Umegaki Relative Entropy Data-Processing Inequality (`UmegakiDPI.Core`)

Self-contained, matrix-inverse-free, measure-theory-free proof of the finite-dimensional Umegaki
quantum relative entropy data-processing inequality (`D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)`) for arbitrary
`DensityState n` and CPTP `KrausChannel ι m n` under support domination `SupportLe ρ σ` (and
therefore unconditionally whenever `σ` is positive definite).

## Mathematical Proof Architecture (Variational Resolvent Integral)
1. **Basis-independent spectral functional calculus:** Canonical `SpectralWitness` via Mathlib's
   `Matrix.IsHermitian.spectral_theorem`, uniqueness across arbitrary `SpectralWitness`es
   (`funcApply_eq_of_eq`), and `matLog`.
2. **Umegaki relative entropy (`umegakiRelEntMat`, `umegakiRelEnt`):** Defined as
   `Re Tr(ρ log ρ - ρ log σ)` and proved equal to `∑ i j, ‖W i j‖^2 * (λ_i log λ_i - λ_i log μ_j)`
   in arbitrary spectral witnesses `(wρ, wσ)` with overlap unitary `W = wρ.Uᴴ * wσ.U`.
3. **Support domination (`SupportLe`):** Preserved under every `KrausChannel` (`supportLe_apply`),
   forcing `0 < μ_j` whenever `0 < λ_i` and `W i j ≠ 0` (`eig_pos_of_overlap`).
4. **Kadison–Schwarz inequality:** Elementary square-expansion proof on `ι × n` showing
   `IsPosSemidef (Φ.adjoint (Yᴴ * Y) - (Φ.adjoint Y)ᴴ * (Φ.adjoint Y))` for unital `Φ.adjoint`.
5. **Variational resolvent form `F_t(ρ, σ)` (`t > 0`):**
   `F_t(ρ, σ) = max_X (2 Re Tr(Xᴴ ρ) - Re Tr(Xᴴ X σ) - t Re Tr(X Xᴴ ρ))`
   evaluated in closed form without matrix inverses, yielding `F_t(Φ(ρ), Φ(σ)) ≤ F_t(ρ, σ)` for all
   `t > 0` by evaluating at `X = Φ.adjoint Y_*` via Kadison–Schwarz.
6. **Smooth integral limit (`R → +∞`):** An elementary antiderivative `antiderivG` has `G(0) = 0`,
   derivative `F_t(ρ, σ) - Re Tr(ρ) / (1 + t)` for `t > 0`, and limit `umegakiRelEntMat ρ σ` as
   `R → +∞`. Monotonicity via `monotoneOn_of_deriv_nonneg` finishes the DPI in both the general
   `IsPosSemidef`/`SupportLe` and `DensityState`/`IsPosDef` forms.

AI-written (track UQ1, 3 December 2026). No edits to `Becoming/Kernel/*`, `OperationalSpace/*`,
or `QuantumOperatorLayer/*`.
-/

open scoped Matrix BigOperators
open Filter Topology

namespace QuantumOperatorLayer

theorem complex_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  have hre : ‖z‖ ^ 2 = (z * star z).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have him : (z * star z).im = 0 := by
    rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  exact Complex.ext (by simp [hre]) him.symm

theorem star_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (v : n → ℂ) (w : m → ℂ) :
    star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Aᴴ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change (starRingEnd ℂ) (v j) * (starRingEnd ℂ) (A i j) * w i =
    (starRingEnd ℂ) (v j) * ((starRingEnd ℂ) (A i j) * w i)
  ring

theorem star_dotProduct_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (v : m → ℂ) (w : n → ℂ) :
    star v ⬝ᵥ (A *ᵥ w) = star (Aᴴ *ᵥ v) ⬝ᵥ w := by
  simpa [Matrix.conjTranspose_conjTranspose] using (star_mulVec_dotProduct Aᴴ v w).symm

theorem quadForm_conj_right {n : Type*} [Fintype n] [DecidableEq n]
    (U D : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((U * D * Uᴴ) *ᵥ v) = star (Uᴴ *ᵥ v) ⬝ᵥ (D *ᵥ (Uᴴ *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, star_dotProduct_mulVec, ← Matrix.mulVec_mulVec]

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

namespace SpectralWitness

theorem funcApply_eq_of_eq {n : Type*} [Fintype n] [DecidableEq n]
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

theorem eigs_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : IsPosSemidef A) (i : n) :
    0 ≤ w.eigs i := by
  let v : n → ℂ := fun r => w.U r i
  have hU : w.Uᴴ *ᵥ v = Pi.single i 1 := by
    ext j
    have hji := congrArg (fun M : Matrix n n ℂ => M j i) w.unitary.1
    simpa [v, Matrix.mulVec, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, dotProduct,
      eq_comm] using hji
  have hAv : star v ⬝ᵥ (A *ᵥ v) = (w.eigs i : ℂ) := by
    calc
      star v ⬝ᵥ (A *ᵥ v)
          = star v ⬝ᵥ ((w.U * Matrix.diagonal (fun k => (w.eigs k : ℂ)) * w.Uᴴ) *ᵥ v) := by
        congr 1; congr 1; exact w.decomp
      _ = star (w.Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun k => (w.eigs k : ℂ)) *ᵥ (w.Uᴴ *ᵥ v)) :=
        quadForm_conj_right w.U (Matrix.diagonal (fun k => (w.eigs k : ℂ))) v
      _ = star (Pi.single i (1 : ℂ)) ⬝ᵥ
            (Matrix.diagonal (fun k => (w.eigs k : ℂ)) *ᵥ Pi.single i (1 : ℂ)) := by rw [hU]
      _ = (w.eigs i : ℂ) := by simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]
  have hq := hA.2 v
  rw [hAv] at hq
  simpa using hq

theorem eigs_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : IsPosDef A) (i : n) :
    0 < w.eigs i := by
  let v : n → ℂ := fun r => w.U r i
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 := congrArg (fun M : Matrix n n ℂ => M i i) w.unitary.1
    dsimp only at h1
    have h0 : (∑ r, (w.Uᴴ) i r * w.U r i) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hvr : v r = 0 := congrFun hv0 r
      simp [v] at hvr
      simp [hvr]
    rw [Matrix.mul_apply, h0] at h1
    simp at h1
  have hU : w.Uᴴ *ᵥ v = Pi.single i 1 := by
    ext j
    have hji := congrArg (fun M : Matrix n n ℂ => M j i) w.unitary.1
    simpa [v, Matrix.mulVec, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, dotProduct,
      eq_comm] using hji
  have hAv : star v ⬝ᵥ (A *ᵥ v) = (w.eigs i : ℂ) := by
    calc
      star v ⬝ᵥ (A *ᵥ v)
          = star v ⬝ᵥ ((w.U * Matrix.diagonal (fun k => (w.eigs k : ℂ)) * w.Uᴴ) *ᵥ v) := by
        congr 1; congr 1; exact w.decomp
      _ = star (w.Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun k => (w.eigs k : ℂ)) *ᵥ (w.Uᴴ *ᵥ v)) :=
        quadForm_conj_right w.U (Matrix.diagonal (fun k => (w.eigs k : ℂ))) v
      _ = (w.eigs i : ℂ) := by
        rw [hU]; simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]
  have hq := hA.2 v hv_ne
  rw [hAv] at hq
  simpa using hq

theorem unitary_overlap_row_sum {n : Type*} [Fintype n] [DecidableEq n]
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
  have hre := congrArg Complex.re (complex_norm_sq_eq_mul_star (W i j)).symm
  rw [Complex.ofReal_re] at hre
  simpa [Matrix.conjTranspose_apply] using hre.symm

theorem unitary_overlap_col_sum {n : Type*} [Fintype n] [DecidableEq n]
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
  have hre := congrArg Complex.re (complex_norm_sq_eq_mul_star (W i j)).symm
  rw [Complex.ofReal_re] at hre
  simpa [Matrix.conjTranspose_apply, mul_comm] using hre.symm

end SpectralWitness

namespace KrausChannel

theorem adjoint_conjTranspose {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (Y : Matrix n n ℂ) :
    (Φ.adjoint Y)ᴴ = Φ.adjoint Yᴴ := by
  simp [KrausChannel.adjoint, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Elementary square-expansion proof of the Kadison–Schwarz operator inequality
`Φ*(Yᴴ Y) ≥ Φ*(Y)ᴴ Φ*(Y)` for any unital adjoint of a `KrausChannel`. -/
theorem kadison_schwarz {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (Y : Matrix n n ℂ) :
    IsPosSemidef (Φ.adjoint (Yᴴ * Y) - (Φ.adjoint Y)ᴴ * Φ.adjoint Y) := by
  refine ⟨?_, fun v => ?_⟩
  · have h1 : IsHermitian (Φ.adjoint (Yᴴ * Y)) :=
      Φ.adjoint_isHermitian (by simp [IsHermitian, Matrix.conjTranspose_mul])
    have h2 : IsHermitian ((Φ.adjoint Y)ᴴ * Φ.adjoint Y) := by
      simp [IsHermitian, Matrix.conjTranspose_mul]
    exact h1.sub h2
  · let u : m → ℂ := Φ.adjoint Y *ᵥ v
    let w : ι → n → ℂ := fun k => Y *ᵥ (Φ.kraus k *ᵥ v) - Φ.kraus k *ᵥ u
    have hquad_nonneg : ∀ (z : n → ℂ), 0 ≤ (star z ⬝ᵥ z).re := by
      intro z
      simp only [dotProduct, Complex.re_sum]
      refine Finset.sum_nonneg fun r _ => ?_
      change 0 ≤ (star (z r) * z r).re
      rw [mul_comm]
      have hre := congrArg Complex.re (complex_norm_sq_eq_mul_star (z r)).symm
      rw [Complex.ofReal_re] at hre
      rw [hre]
      exact sq_nonneg _
    have hs1 : ∑ k : ι, star (Y *ᵥ (Φ.kraus k *ᵥ v)) ⬝ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v)) =
        star v ⬝ᵥ (Φ.adjoint (Yᴴ * Y) *ᵥ v) := by
      rw [KrausChannel.adjoint, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc
        star (Y *ᵥ (Φ.kraus k *ᵥ v)) ⬝ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v))
            = star (Φ.kraus k *ᵥ v) ⬝ᵥ (Yᴴ *ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v))) :=
          star_mulVec_dotProduct Y (Φ.kraus k *ᵥ v) _
        _ = star v ⬝ᵥ ((Φ.kraus k)ᴴ *ᵥ (Yᴴ *ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v)))) :=
          star_mulVec_dotProduct (Φ.kraus k) v _
        _ = star v ⬝ᵥ (((Φ.kraus k)ᴴ * (Yᴴ * Y) * Φ.kraus k) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hs2 : ∑ k : ι, star (Y *ᵥ (Φ.kraus k *ᵥ v)) ⬝ᵥ (Φ.kraus k *ᵥ u) = star u ⬝ᵥ u := by
      calc
        ∑ k : ι, star (Y *ᵥ (Φ.kraus k *ᵥ v)) ⬝ᵥ (Φ.kraus k *ᵥ u)
            = ∑ k : ι, star ((Φ.kraus k)ᴴ *ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v))) ⬝ᵥ u := by
          refine Finset.sum_congr rfl fun k _ => star_dotProduct_mulVec (Φ.kraus k) _ u
        _ = ∑ k : ι, star (((Φ.kraus k)ᴴ * Y * Φ.kraus k) *ᵥ v) ⬝ᵥ u := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = star (∑ k : ι, ((Φ.kraus k)ᴴ * Y * Φ.kraus k) *ᵥ v) ⬝ᵥ u := by
          rw [← sum_dotProduct, star_sum]
        _ = star u ⬝ᵥ u := by simp only [u, KrausChannel.adjoint, Matrix.sum_mulVec]
    have hs3 : ∑ k : ι, star (Φ.kraus k *ᵥ u) ⬝ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v)) = star u ⬝ᵥ u := by
      calc
        ∑ k : ι, star (Φ.kraus k *ᵥ u) ⬝ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v))
            = ∑ k : ι, star u ⬝ᵥ ((Φ.kraus k)ᴴ *ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v))) := by
          refine Finset.sum_congr rfl fun k _ => star_mulVec_dotProduct (Φ.kraus k) u _
        _ = ∑ k : ι, star u ⬝ᵥ (((Φ.kraus k)ᴴ * Y * Φ.kraus k) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = star u ⬝ᵥ (Φ.adjoint Y *ᵥ v) := by
          rw [← dotProduct_sum]; simp [KrausChannel.adjoint, Matrix.sum_mulVec]
        _ = star u ⬝ᵥ u := rfl
    have hs4 : ∑ k : ι, star (Φ.kraus k *ᵥ u) ⬝ᵥ (Φ.kraus k *ᵥ u) = star u ⬝ᵥ u := by
      calc
        ∑ k : ι, star (Φ.kraus k *ᵥ u) ⬝ᵥ (Φ.kraus k *ᵥ u)
            = ∑ k : ι, star u ⬝ᵥ ((Φ.kraus k)ᴴ *ᵥ (Φ.kraus k *ᵥ u)) := by
          refine Finset.sum_congr rfl fun k _ => star_mulVec_dotProduct (Φ.kraus k) u _
        _ = ∑ k : ι, star u ⬝ᵥ (((Φ.kraus k)ᴴ * Φ.kraus k) *ᵥ u) := by
          simp only [Matrix.mulVec_mulVec]
        _ = star u ⬝ᵥ ((∑ k : ι, (Φ.kraus k)ᴴ * Φ.kraus k) *ᵥ u) := by
          rw [← dotProduct_sum, Matrix.sum_mulVec]
        _ = star u ⬝ᵥ u := by rw [Φ.tp, Matrix.one_mulVec]
    have huu : star v ⬝ᵥ (((Φ.adjoint Y)ᴴ * Φ.adjoint Y) *ᵥ v) = star u ⬝ᵥ u := by
      rw [← Matrix.mulVec_mulVec]
      exact (star_mulVec_dotProduct (Φ.adjoint Y) v (Φ.adjoint Y *ᵥ v)).symm
    have hdot_sub : ∀ (a b : n → ℂ),
        star (a - b) ⬝ᵥ (a - b) = star a ⬝ᵥ a - star a ⬝ᵥ b - star b ⬝ᵥ a + star b ⬝ᵥ b := by
      intro a b
      simp only [star_sub, dotProduct_sub, sub_dotProduct]
      ring
    have hid : ∑ k : ι, star (w k) ⬝ᵥ w k =
        star v ⬝ᵥ ((Φ.adjoint (Yᴴ * Y) - (Φ.adjoint Y)ᴴ * Φ.adjoint Y) *ᵥ v) := by
      calc
        ∑ k : ι, star (w k) ⬝ᵥ w k
            = ∑ k : ι, (star (Y *ᵥ (Φ.kraus k *ᵥ v)) ⬝ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v)) -
                star (Y *ᵥ (Φ.kraus k *ᵥ v)) ⬝ᵥ (Φ.kraus k *ᵥ u) -
                star (Φ.kraus k *ᵥ u) ⬝ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v)) +
                star (Φ.kraus k *ᵥ u) ⬝ᵥ (Φ.kraus k *ᵥ u)) := by
          refine Finset.sum_congr rfl fun k _ => hdot_sub _ _
        _ = (∑ k : ι, star (Y *ᵥ (Φ.kraus k *ᵥ v)) ⬝ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v))) -
              (∑ k : ι, star (Y *ᵥ (Φ.kraus k *ᵥ v)) ⬝ᵥ (Φ.kraus k *ᵥ u)) -
              (∑ k : ι, star (Φ.kraus k *ᵥ u) ⬝ᵥ (Y *ᵥ (Φ.kraus k *ᵥ v))) +
              (∑ k : ι, star (Φ.kraus k *ᵥ u) ⬝ᵥ (Φ.kraus k *ᵥ u)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = star v ⬝ᵥ (Φ.adjoint (Yᴴ * Y) *ᵥ v) -
              star v ⬝ᵥ (((Φ.adjoint Y)ᴴ * Φ.adjoint Y) *ᵥ v) := by
          rw [hs1, hs2, hs3, hs4, huu]; ring
        _ = star v ⬝ᵥ ((Φ.adjoint (Yᴴ * Y) - (Φ.adjoint Y)ᴴ * Φ.adjoint Y) *ᵥ v) := by
          rw [Matrix.sub_mulVec, dotProduct_sub]
    have hre : (star v ⬝ᵥ ((Φ.adjoint (Yᴴ * Y) - (Φ.adjoint Y)ᴴ * Φ.adjoint Y) *ᵥ v)).re =
        ∑ k : ι, (star (w k) ⬝ᵥ w k).re := by
      rw [← hid, Complex.re_sum]
    rw [hre]
    exact Finset.sum_nonneg fun k _ => hquad_nonneg (w k)

theorem trace_kadison_schwarz_left {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {σ : Matrix m m ℂ} (hσ : IsPosSemidef σ) (Y : Matrix n n ℂ) :
    (((Φ.adjoint Y)ᴴ * Φ.adjoint Y * σ).trace).re ≤ ((Yᴴ * Y * Φ.apply σ).trace).re := by
  have hks := Φ.kadison_schwarz Y
  have hnonneg : 0 ≤ ((Φ.adjoint (Yᴴ * Y) - (Φ.adjoint Y)ᴴ * Φ.adjoint Y) * σ).trace.re :=
    hks.trace_mul_nonneg hσ
  have hsplit : ((Φ.adjoint (Yᴴ * Y) - (Φ.adjoint Y)ᴴ * Φ.adjoint Y) * σ).trace.re =
      (Φ.adjoint (Yᴴ * Y) * σ).trace.re - ((Φ.adjoint Y)ᴴ * Φ.adjoint Y * σ).trace.re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have hadj : (Φ.adjoint (Yᴴ * Y) * σ).trace = (Yᴴ * Y * Φ.apply σ).trace :=
    Φ.trace_adjoint_eq (Yᴴ * Y) σ
  have hadj_re : (Φ.adjoint (Yᴴ * Y) * σ).trace.re = (Yᴴ * Y * Φ.apply σ).trace.re :=
    congrArg Complex.re hadj
  linarith

theorem trace_kadison_schwarz_right {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {ρ : Matrix m m ℂ} (hρ : IsPosSemidef ρ) (Y : Matrix n n ℂ) :
    ((Φ.adjoint Y * (Φ.adjoint Y)ᴴ * ρ).trace).re ≤ ((Y * Yᴴ * Φ.apply ρ).trace).re := by
  have h := trace_kadison_schwarz_left Φ hρ Yᴴ
  have hL : (Φ.adjoint Yᴴ)ᴴ * Φ.adjoint Yᴴ = Φ.adjoint Y * (Φ.adjoint Y)ᴴ := by
    rw [Φ.adjoint_conjTranspose, Matrix.conjTranspose_conjTranspose, Φ.adjoint_conjTranspose]
  have hR : (Yᴴ)ᴴ * Yᴴ = Y * Yᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  rw [hL, hR] at h
  exact h

end KrausChannel

end QuantumOperatorLayer

namespace UmegakiDPI

open QuantumOperatorLayer

/-! ## Section 1: Canonical Basis-Independent Spectral Functional Calculus -/

section SpectralCalculus

/-- Canonical spectral functional calculus `matFunc hA f` for any Hermitian matrix. -/
noncomputable def matFunc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) (f : ℝ → ℝ) : Matrix n n ℂ :=
  (spectralWitnessOfHermitian hA).funcApply f

theorem matFunc_eq_spectralWitness {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) (w : SpectralWitness A) (f : ℝ → ℝ) :
    matFunc hA f = w.funcApply f :=
  SpectralWitness.funcApply_eq_of_eq (spectralWitnessOfHermitian hA) w f

theorem matFunc_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) (f : ℝ → ℝ) :
    IsHermitian (matFunc hA f) :=
  (spectralWitnessOfHermitian hA).funcApply_isHermitian f

/-- Matrix logarithm on Hermitian matrices via Mathlib's totalized `Real.log` applied on the
spectrum (`Real.log 0 = 0`, `Real.log (-x) = Real.log x`). Agrees with the standard Hermitian
logarithm on `IsPosDef` operators and on the support of any PSD pair satisfying `SupportLe`. -/
noncomputable def matLog {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) : Matrix n n ℂ :=
  matFunc hA Real.log

end SpectralCalculus

/-! ## Section 2: Umegaki Quantum Relative Entropy & Spectral Formula -/

section RelEntDef

/-- Finite-valued Umegaki quantum relative entropy functional on Hermitian matrices:
`Re Tr(ρ log ρ - ρ log σ)` using `matLog` (`Real.log 0 = 0`). Matches standard Umegaki relative
entropy identically on supported PSD pairs (`SupportLe ρ σ`, see `umegakiRelEntMat_spectral` and
`eig_pos_of_overlap`); outside support, `SupportLe` necessity is exhibited by
`supportLe_necessary_countermodel`. -/
noncomputable def umegakiRelEntMat {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsHermitian ρ) (hσ : IsHermitian σ) : ℝ :=
  ((ρ * matLog hρ).trace - (ρ * matLog hσ).trace).re

/-- Umegaki quantum relative entropy `D(ρ ‖ σ)` between density states (matching standard Umegaki
entropy on `SupportLe ρ.mat σ.mat`). -/
noncomputable def umegakiRelEnt {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) : ℝ :=
  umegakiRelEntMat ρ.isHermitian σ.isHermitian

theorem trace_spectral_funcApply_re {n : Type*} [Fintype n] [DecidableEq n]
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
    rw [hterm, ← complex_norm_sq_eq_mul_star, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  exact hmul

theorem umegakiRelEntMat_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsHermitian ρ) (hσ : IsHermitian σ)
    (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) :
    umegakiRelEntMat hρ hσ =
      ∑ i, ∑ j, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 *
        (wρ.eigs i * Real.log (wρ.eigs i) - wρ.eigs i * Real.log (wσ.eigs j)) := by
  have h1 : (ρ * matLog hρ).trace.re =
      ∑ i, ∑ j, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * (wρ.eigs i * Real.log (wρ.eigs i)) := by
    have hlog := matFunc_eq_spectralWitness hρ wρ Real.log
    change (ρ * matFunc hρ Real.log).trace.re = _
    rw [hlog]
    have hdiag : (ρ * wρ.funcApply Real.log).trace.re = ∑ i, wρ.eigs i * Real.log (wρ.eigs i) := by
      have hm : ρ * wρ.funcApply Real.log = wρ.funcApply (fun x => x * Real.log x) := by
        calc
          ρ * wρ.funcApply Real.log = wρ.funcApply id * wρ.funcApply Real.log := by
            congr 1; exact wρ.funcApply_id.symm
          _ = wρ.funcApply (fun x => id x * Real.log x) := wρ.funcApply_mul id Real.log
          _ = wρ.funcApply (fun x => x * Real.log x) := rfl
      rw [hm, wρ.trace_funcApply, Complex.re_sum]
      simp
    rw [hdiag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, wρ.unitary_overlap_row_sum wσ i, one_mul]
  have h2 : (ρ * matLog hσ).trace.re =
      ∑ i, ∑ j, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * (wρ.eigs i * Real.log (wσ.eigs j)) := by
    have hlog := matFunc_eq_spectralWitness hσ wσ Real.log
    change (ρ * matFunc hσ Real.log).trace.re = _
    rw [hlog]
    exact trace_spectral_funcApply_re wρ wσ Real.log
  rw [umegakiRelEntMat, Complex.sub_re, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem umegakiRelEnt_self {n : Type*} [Fintype n] [DecidableEq n] (ρ : DensityState n) :
    umegakiRelEnt ρ ρ = 0 := by
  simp [umegakiRelEnt, umegakiRelEntMat]

end RelEntDef

/-! ## Section 3: Support Domination & CPTP Preservation -/

section Support

/-- Support domination `supp(ρ) ⊆ supp(σ)` via vanishing quadratic forms. -/
def SupportLe {n : Type*} [Fintype n] (ρ σ : Matrix n n ℂ) : Prop :=
  ∀ v : n → ℂ, (star v ⬝ᵥ (σ *ᵥ v)).re = 0 → (star v ⬝ᵥ (ρ *ᵥ v)).re = 0

theorem supportLe_self {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : SupportLe ρ ρ :=
  fun _ h => h

theorem supportLe_of_posDef {n : Type*} [Fintype n] (ρ : Matrix n n ℂ)
    {σ : Matrix n n ℂ} (hσ : IsPosDef σ) : SupportLe ρ σ := by
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0; simp
  · exact absurd hv (ne_of_gt (hσ.2 v hv0))

theorem supportLe_of_le_smul {n : Type*} [Fintype n] {ρ σ : Matrix n n ℂ} {c : ℝ}
    (_hc : 0 ≤ c) (hρ : IsPosSemidef ρ) (hle : ∀ v : n → ℂ,
      (star v ⬝ᵥ (ρ *ᵥ v)).re ≤ c * (star v ⬝ᵥ (σ *ᵥ v)).re) :
    SupportLe ρ σ := by
  intro v hv
  have h1 := hle v
  rw [hv, mul_zero] at h1
  exact le_antisymm h1 (hρ.2 v)

/-- Any `KrausChannel` preserves `SupportLe` on positive semidefinite operators. -/
theorem supportLe_kraus_apply {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {ρ σ : Matrix m m ℂ}
    (_hρ : IsPosSemidef ρ) (hσ : IsPosSemidef σ) (hsupp : SupportLe ρ σ) :
    SupportLe (Φ.apply ρ) (Φ.apply σ) := by
  intro v hv
  have hquad_eq : ∀ (X : Matrix m m ℂ),
      (star v ⬝ᵥ (Φ.apply X *ᵥ v)).re =
        ∑ k : ι, (star ((Φ.kraus k)ᴴ *ᵥ v) ⬝ᵥ (X *ᵥ ((Φ.kraus k)ᴴ *ᵥ v))).re := by
    intro X
    simp only [KrausChannel.apply, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, star_dotProduct_mulVec, ← Matrix.mulVec_mulVec]
  rw [hquad_eq σ] at hv
  have hzero : ∀ k ∈ Finset.univ,
      (star ((Φ.kraus k)ᴴ *ᵥ v) ⬝ᵥ (σ *ᵥ ((Φ.kraus k)ᴴ *ᵥ v))).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hσ.2 ((Φ.kraus k)ᴴ *ᵥ v)).mp hv
  rw [hquad_eq ρ]
  exact Finset.sum_eq_zero fun k hk => hsupp ((Φ.kraus k)ᴴ *ᵥ v) (hzero k hk)

/-- Under `SupportLe ρ σ`, any positive eigenvalue `0 < wρ.eigs i` with nonzero overlap
`(wρ.Uᴴ * wσ.U) i j ≠ 0` forces `0 < wσ.eigs j`. -/
theorem eig_pos_of_overlap {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsPosSemidef ρ) (hσ : IsPosSemidef σ)
    (hsupp : SupportLe ρ σ) (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ)
    {i j : n} (hi : 0 < wρ.eigs i) (hW : (wρ.Uᴴ * wσ.U) i j ≠ 0) :
    0 < wσ.eigs j := by
  by_contra hle
  have hμ0 : wσ.eigs j = 0 := le_antisymm (not_lt.mp hle) (wσ.eigs_nonneg hσ j)
  let v : n → ℂ := fun r => wσ.U r j
  have hv_σ : (star v ⬝ᵥ (σ *ᵥ v)).re = 0 := by
    have hU : wσ.Uᴴ *ᵥ v = Pi.single j 1 := by
      ext k
      have hkj := congrArg (fun M : Matrix n n ℂ => M k j) wσ.unitary.1
      simpa [v, Matrix.mulVec, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, dotProduct,
        eq_comm] using hkj
    have hq : star v ⬝ᵥ (σ *ᵥ v) = (wσ.eigs j : ℂ) := by
      calc
        star v ⬝ᵥ (σ *ᵥ v)
            = star v ⬝ᵥ ((wσ.U * Matrix.diagonal (fun k => (wσ.eigs k : ℂ)) * wσ.Uᴴ) *ᵥ v) := by
          congr 1; congr 1; exact wσ.decomp
        _ = star (wσ.Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun k => (wσ.eigs k : ℂ)) *ᵥ (wσ.Uᴴ *ᵥ v)) :=
          quadForm_conj_right wσ.U (Matrix.diagonal (fun k => (wσ.eigs k : ℂ))) v
        _ = (wσ.eigs j : ℂ) := by
          rw [hU]; simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]
    rw [hq, hμ0]; simp
  have hv_ρ := hsupp v hv_σ
  have hρ_expand : (star v ⬝ᵥ (ρ *ᵥ v)).re =
      ∑ k : n, wρ.eigs k * ‖(wρ.Uᴴ * wσ.U) k j‖ ^ 2 := by
    have hu : (wρ.Uᴴ *ᵥ v) = fun k => (wρ.Uᴴ * wσ.U) k j := by
      ext k
      simp [v, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    have hq : star v ⬝ᵥ (ρ *ᵥ v) =
        ∑ k : n, (wρ.eigs k : ℂ) * ((wρ.Uᴴ * wσ.U) k j * star ((wρ.Uᴴ * wσ.U) k j)) := by
      calc
        star v ⬝ᵥ (ρ *ᵥ v)
            = star v ⬝ᵥ ((wρ.U * Matrix.diagonal (fun k => (wρ.eigs k : ℂ)) * wρ.Uᴴ) *ᵥ v) := by
          congr 1; congr 1; exact wρ.decomp
        _ = star (wρ.Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun k => (wρ.eigs k : ℂ)) *ᵥ (wρ.Uᴴ *ᵥ v)) :=
          quadForm_conj_right wρ.U (Matrix.diagonal (fun k => (wρ.eigs k : ℂ))) v
        _ = ∑ k : n, star ((wρ.Uᴴ * wσ.U) k j) * ((wρ.eigs k : ℂ) * (wρ.Uᴴ * wσ.U) k j) := by
          rw [hu]; simp [dotProduct, Matrix.mulVec_diagonal]
        _ = ∑ k : n, (wρ.eigs k : ℂ) * ((wρ.Uᴴ * wσ.U) k j * star ((wρ.Uᴴ * wσ.U) k j)) := by
          refine Finset.sum_congr rfl fun k _ => by ring
    rw [hq, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← complex_norm_sq_eq_mul_star, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hρ_expand] at hv_ρ
  have hterm_zero : wρ.eigs i * ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (wρ.eigs_nonneg hρ k) (sq_nonneg _)).mp hv_ρ i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hterm_zero with hlam | hnorm
  · exact (ne_of_gt hi) hlam
  · exact hW (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

end Support

/-! ## Section 4: Variational Resolvent Form & Pointwise CPTP Contraction -/

section VariationalResolvent

/-- Spectral resolvent form `F_t(ρ, σ) = ∑ i j, ‖W i j‖^2 * λ_i^2 / (μ_j + t * λ_i)`. -/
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

theorem variationalObj_spectral {n : Type*} [Fintype n] [DecidableEq n]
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
    rw [hZ, ← complex_norm_sq_eq_mul_star, ← Complex.ofReal_mul, Complex.ofReal_re]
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
    rw [hZ, ← complex_norm_sq_eq_mul_star, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [variationalObj, h1, h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem variationalObj_le_resolventForm {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsPosSemidef ρ) (hσ : IsPosSemidef σ)
    (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) (X : Matrix n n ℂ) {t : ℝ} (ht : 0 < t) :
    variationalObj ρ σ X t ≤ resolventForm wρ wσ t := by
  rw [variationalObj_spectral wρ wσ X t]
  unfold resolventForm
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  set lam := wρ.eigs i
  set mu := wσ.eigs j
  set a := mu + t * lam
  set w := (wρ.Uᴴ * wσ.U) i j
  set z := (wρ.Uᴴ * X * wσ.U) i j
  have hlam : 0 ≤ lam := wρ.eigs_nonneg hρ i
  have hmu : 0 ≤ mu := wσ.eigs_nonneg hσ j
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
        have hre := congrArg Complex.re (complex_norm_sq_eq_mul_star (u - v))
        have hre1 := congrArg Complex.re (complex_norm_sq_eq_mul_star u)
        have hre2 := congrArg Complex.re (complex_norm_sq_eq_mul_star v)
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

theorem exists_variationalObj_eq_resolventForm {n : Type*} [Fintype n] [DecidableEq n]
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
  rw [variationalObj_spectral wρ wσ X t, hZ]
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
      rw [hs, ← complex_norm_sq_eq_mul_star, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hnorm : ‖((lam / a : ℝ) : ℂ) * w‖ ^ 2 = (lam / a) ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hdot, hnorm]
    field_simp [ha_ne]
    ring
  · rw [if_neg ha]
    simp [Z, if_neg ha]

/-- **Pointwise resolvent DPI:** `F_t(Φ(ρ), Φ(σ)) ≤ F_t(ρ, σ)` for all `t > 0`. -/
theorem resolventForm_dpi_kraus {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {ρ σ : Matrix m m ℂ} (hρ : IsPosSemidef ρ) (hσ : IsPosSemidef σ)
    (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ)
    (wρ' : SpectralWitness (Φ.apply ρ)) (wσ' : SpectralWitness (Φ.apply σ))
    {t : ℝ} (ht : 0 < t) :
    resolventForm wρ' wσ' t ≤ resolventForm wρ wσ t := by
  obtain ⟨Y, hY⟩ := exists_variationalObj_eq_resolventForm wρ' wσ' t
  let X : Matrix m m ℂ := Φ.adjoint Y
  have h1 : (Xᴴ * ρ).trace.re = (Yᴴ * Φ.apply ρ).trace.re := by
    rw [show Xᴴ = Φ.adjoint Yᴴ from Φ.adjoint_conjTranspose Y, Φ.trace_adjoint_eq]
  have h2 : (Xᴴ * X * σ).trace.re ≤ (Yᴴ * Y * Φ.apply σ).trace.re :=
    Φ.trace_kadison_schwarz_left hσ Y
  have h3 : (X * Xᴴ * ρ).trace.re ≤ (Y * Yᴴ * Φ.apply ρ).trace.re :=
    Φ.trace_kadison_schwarz_right hρ Y
  have hobj_le : variationalObj (Φ.apply ρ) (Φ.apply σ) Y t ≤ variationalObj ρ σ X t := by
    unfold variationalObj
    have ht3 : t * (X * Xᴴ * ρ).trace.re ≤ t * (Y * Yᴴ * Φ.apply ρ).trace.re :=
      mul_le_mul_of_nonneg_left h3 (le_of_lt ht)
    linarith
  calc
    resolventForm wρ' wσ' t = variationalObj (Φ.apply ρ) (Φ.apply σ) Y t := hY.symm
    _ ≤ variationalObj ρ σ X t := hobj_le
    _ ≤ resolventForm wρ wσ t := variationalObj_le_resolventForm hρ hσ wρ wσ X ht

end VariationalResolvent

/-! ## Section 5: Integral Limit & Main Finite-Dimensional Umegaki DPI -/

section IntegralLimit

theorem tendsto_log_ratio_limit (c lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) :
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

/-- Smooth antiderivative `G(R)` on `[0, ∞)` satisfying `G(0) = 0`, `G'(t) = F_t(ρ, σ) - Tr(ρ)/(1+t)`,
and `G(R) → D(ρ ‖ σ)` as `R → +∞`. -/
noncomputable def antiderivG {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) (R : ℝ) : ℝ :=
  ∑ i : n, ∑ j : n,
    if 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0 then
      ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 *
        (wρ.eigs i * (Real.log (wσ.eigs j + R * wρ.eigs i) - Real.log (wσ.eigs j) - Real.log (1 + R)))
    else 0

theorem antiderivG_zero {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) :
    antiderivG wρ wσ 0 = 0 := by
  unfold antiderivG
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs <;> simp

theorem trace_re_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsPosSemidef ρ) (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) :
    ρ.trace.re = ∑ i : n, ∑ j : n,
      if 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0 then
        ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * wρ.eigs i
      else 0 := by
  have htr : ρ.trace.re = ∑ i : n, wρ.eigs i := by
    calc
      ρ.trace.re = (wρ.funcApply id).trace.re := by conv_lhs => rw [← wρ.funcApply_id]
      _ = ∑ i : n, wρ.eigs i := by rw [wρ.trace_funcApply, Complex.re_sum]; simp
  rw [htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 0 < wρ.eigs i
  · calc
      wρ.eigs i = (∑ j : n, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2) * wρ.eigs i := by
        rw [wρ.unitary_overlap_row_sum wσ i, one_mul]
      _ = ∑ j : n, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * wρ.eigs i := Finset.sum_mul _ _ _
      _ = ∑ j : n, if 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0 then
            ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * wρ.eigs i else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hW : (wρ.Uᴴ * wσ.U) i j = 0
        · simp [hi, hW]
        · simp [hi, hW]
  · have hi0 : wρ.eigs i = 0 := le_antisymm (not_lt.mp hi) (wρ.eigs_nonneg hρ i)
    simp [hi0]

theorem continuousOn_antiderivG {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsPosSemidef ρ) (hσ : IsPosSemidef σ)
    (hsupp : SupportLe ρ σ) (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) :
    ContinuousOn (fun R => antiderivG wρ wσ R) (Set.Ici 0) := by
  unfold antiderivG
  refine continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ => ?_
  by_cases hcond : 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0
  · have hi := hcond.1
    have hW := hcond.2
    simp only [if_pos hcond]
    have hμ : 0 < wσ.eigs j := eig_pos_of_overlap hρ hσ hsupp wρ wσ hi hW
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

theorem hasDerivAt_antiderivG {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsPosSemidef ρ) (hσ : IsPosSemidef σ)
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
        have hμ : 0 < wσ.eigs j := eig_pos_of_overlap hρ hσ hsupp wρ wσ hi hW
        have hpos : 0 < wσ.eigs j + t * wρ.eigs i := by positivity
        rw [if_pos hpos, if_pos hcond]; ring
      · rw [if_neg hcond]
        rcases not_and_or.mp hcond with hni | hW0
        · have hi0 : wρ.eigs i = 0 := le_antisymm (not_lt.mp hni) (wρ.eigs_nonneg hρ i)
          split_ifs <;> simp [hi0]
        · have hW : (wρ.Uᴴ * wσ.U) i j = 0 := not_ne_iff.mp hW0
          split_ifs <;> simp [hW]
    rw [hres, trace_re_spectral hρ wρ wσ, Finset.sum_div, ← Finset.sum_sub_distrib]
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
    have hμ : 0 < wσ.eigs j := eig_pos_of_overlap hρ hσ hsupp wρ wσ hi hW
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

theorem tendsto_antiderivG_atTop {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsPosSemidef ρ) (hσ : IsPosSemidef σ)
    (hsupp : SupportLe ρ σ) (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) :
    Tendsto (fun R => antiderivG wρ wσ R) atTop (nhds (umegakiRelEntMat hρ.1 hσ.1)) := by
  rw [umegakiRelEntMat_spectral hρ.1 hσ.1 wρ wσ]
  unfold antiderivG
  refine tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => ?_
  by_cases hcond : 0 < wρ.eigs i ∧ (wρ.Uᴴ * wσ.U) i j ≠ 0
  · have hi := hcond.1
    have hW := hcond.2
    simp only [if_pos hcond]
    have hμ : 0 < wσ.eigs j := eig_pos_of_overlap hρ hσ hsupp wρ wσ hi hW
    exact tendsto_log_ratio_limit (‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2) (wρ.eigs i) (wσ.eigs j) hi hμ
  · simp only [if_neg hcond]
    rcases not_and_or.mp hcond with hni | hW0
    · have hi0 : wρ.eigs i = 0 := le_antisymm (not_lt.mp hni) (wρ.eigs_nonneg hρ i)
      simp [hi0]
    · have hW : (wρ.Uᴴ * wσ.U) i j = 0 := not_ne_iff.mp hW0
      simp [hW]

/-- **General matrix Umegaki relative entropy DPI** for positive semidefinite matrices
under support domination `SupportLe ρ σ`. -/
theorem umegakiRelEntMat_dpi_kraus {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {ρ σ : Matrix m m ℂ} (hρ : IsPosSemidef ρ) (hσ : IsPosSemidef σ)
    (hsupp : SupportLe ρ σ) :
    umegakiRelEntMat (Φ.apply_psd hρ).1 (Φ.apply_psd hσ).1 ≤ umegakiRelEntMat hρ.1 hσ.1 := by
  let wρ := spectralWitnessOfHermitian hρ.1
  let wσ := spectralWitnessOfHermitian hσ.1
  let hρ' := Φ.apply_psd hρ
  let hσ' := Φ.apply_psd hσ
  let wρ' := spectralWitnessOfHermitian hρ'.1
  let wσ' := spectralWitnessOfHermitian hσ'.1
  have hsupp' : SupportLe (Φ.apply ρ) (Φ.apply σ) := supportLe_kraus_apply Φ hρ hσ hsupp
  let D : ℝ → ℝ := fun R => antiderivG wρ wσ R - antiderivG wρ' wσ' R
  have hD_cont : ContinuousOn D (Set.Ici 0) :=
    (continuousOn_antiderivG hρ hσ hsupp wρ wσ).sub
      (continuousOn_antiderivG hρ' hσ' hsupp' wρ' wσ')
  have hD_mono : MonotoneOn D (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hD_cont ?_ ?_
    · intro R hR
      rw [interior_Ici] at hR
      exact ((hasDerivAt_antiderivG hρ hσ hsupp wρ wσ hR).sub
        (hasDerivAt_antiderivG hρ' hσ' hsupp' wρ' wσ' hR)).differentiableAt.differentiableWithinAt
    · intro R hR
      rw [interior_Ici] at hR
      have hderiv := (hasDerivAt_antiderivG hρ hσ hsupp wρ wσ hR).fun_sub
        (hasDerivAt_antiderivG hρ' hσ' hsupp' wρ' wσ' hR)
      rw [hderiv.deriv]
      have htr : (Φ.apply ρ).trace.re = ρ.trace.re := congrArg Complex.re (Φ.apply_trace ρ)
      have hres := resolventForm_dpi_kraus Φ hρ hσ wρ wσ wρ' wσ' hR
      rw [htr]
      linarith
  have hD_nonneg : ∀ R : ℝ, 0 ≤ R → 0 ≤ D R := by
    intro R hR
    have h0 := hD_mono Set.self_mem_Ici hR hR
    have hD0 : D 0 = 0 := by simp [D, antiderivG_zero]
    linarith
  have hD_tend : Tendsto (fun R => antiderivG wρ wσ R - antiderivG wρ' wσ' R) atTop
      (nhds (umegakiRelEntMat hρ.1 hσ.1 - umegakiRelEntMat (Φ.apply_psd hρ).1 (Φ.apply_psd hσ).1)) :=
    (tendsto_antiderivG_atTop hρ hσ hsupp wρ wσ).sub
      (tendsto_antiderivG_atTop hρ' hσ' hsupp' wρ' wσ')
  have hlim_nonneg :
      0 ≤ umegakiRelEntMat hρ.1 hσ.1 - umegakiRelEntMat (Φ.apply_psd hρ).1 (Φ.apply_psd hσ).1 := by
    refine ge_of_tendsto hD_tend ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact hD_nonneg R hR
  linarith

/-- **Finite-Dimensional Umegaki Relative Entropy Data-Processing Inequality (`umegakiRelEnt_dpi_kraus`):**
For every `DensityState m` pair `(ρ, σ)` with `SupportLe ρ.mat σ.mat` and every CPTP
`KrausChannel ι m n`, `D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)`. -/
theorem umegakiRelEnt_dpi_kraus {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m) (hsupp : SupportLe ρ.mat σ.mat) :
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ umegakiRelEnt ρ σ :=
  umegakiRelEntMat_dpi_kraus Φ ρ.psd σ.psd hsupp

/-- Full-rank specialization: unconditional Umegaki DPI whenever `IsPosDef σ.mat`. -/
theorem umegakiRelEnt_dpi_kraus_of_posDef {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m) (hσ : IsPosDef σ.mat) :
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ umegakiRelEnt ρ σ :=
  umegakiRelEnt_dpi_kraus Φ ρ σ (supportLe_of_posDef ρ.mat hσ)

end IntegralLimit

end UmegakiDPI
