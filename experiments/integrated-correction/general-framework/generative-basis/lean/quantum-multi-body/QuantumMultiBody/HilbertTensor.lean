import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import QuantumMultiBody.MultiQubitPauli
import QuantumMultiBody.OperationalBridge
import OperationalSpace.Models.QuantumL3

/-!
# Hilbert Tensor Coherence, Kronecker Naturality & Multi-Body Channels (`QuantumMultiBody.HilbertTensor`)

3 December 2026 (Row `SB1`, harvested from May 2026 `HilbertEnriched.lean` and joined directly
into `OperationalSpace.Models.QuantumL3` and `QuantumMultiBody.MultiQubitPauli`):

1. **Concrete Coordinate Hilbert Space & Symmetric Monoidal Coherence Isometries:**
   - `coordHilb ι := EuclideanSpace ℂ ι` with orthonormal basis `coordHilbONB` and isometric
     reindexing `coordHilbReindex` (`LinearIsometryEquiv.piLpCongrLeft`).
   - Unitary/isometric structural equivalences (`coordHilbLeftUnitor`, `coordHilbRightUnitor`,
     `coordHilbAssociator`, `coordHilbBraiding`, `coordHilbTensorMap`) satisfying all five
     Mac Lane symmetric monoidal coherence laws (`coordHilb_triangle`, `coordHilb_pentagon`,
     `coordHilb_braiding_involutive`, `coordHilb_braiding_hexagon`,
     `coordHilb_braiding_inv_hexagon`), with Hilbert adjoint equal to inverse
     (`coordHilbReindex_adjoint`).
2. **Matrix-to-Hilbert Action & Kronecker Functoriality:**
   - `coordMatrixMap`, `coordMatrixMap_one`, `coordMatrixMap_mul`, `coordMatrixMap_adjoint`
     (`LinearMap.adjoint (coordMatrixMap A) = coordMatrixMap Aᴴ`).
   - `coordKroneckerMap`, `coordKroneckerMap_one`, `coordKroneckerMap_comp`, and
     `coordKroneckerMap_adjoint` (`(A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ`).
3. **Isometric Tensor-Product Comparison & Kronecker Naturality:**
   - `coordHilbTensorIso : (coordHilb ι ⊗[ℂ] coordHilb τ) ≃ₗᵢ[ℂ] coordHilb (ι × τ)` via
     `OrthonormalBasis.tensorProduct`, preserving norms and adjoint-inversion, and satisfying
     exact naturality with Mathlib's `TensorProduct.map` (`coordHilbTensorIso_kronecker_naturality`).
4. **Operational Multi-Body Tensor Bridge:**
   - `kronecker_unitary`, `kronecker_unitary_preserves_baseDist`, and
     `kronecker_unitary_on_prodState` on `OperationalSpace.Models.QuantumL3.quantumBipartiteComposite`.
   - `pauliWordAppend` and `pauliNMat_append`: `(n + m)`-qubit Pauli words factor via explicit
     coordinate reindexing as the Kronecker product `pauliNMat w₁ ⊗ₖ pauliNMat w₂`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, contain zero disallowed words,
and depend only on Lean's three standard axioms via Mathlib.
-/

namespace QuantumMultiBody

open Module
open scoped Matrix Kronecker TensorProduct BigOperators
open OperationalSpace
open OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer

/-! ## Section 1: Concrete Coordinate Hilbert Spaces & Monoidal Coherence Isometries -/

/-- Concrete finite-coordinate complex Hilbert space `EuclideanSpace ℂ ι`. -/
noncomputable abbrev coordHilb (ι : Type) [Fintype ι] : Type :=
  EuclideanSpace ℂ ι

/-- Standard orthonormal basis of `coordHilb ι`. -/
noncomputable def coordHilbONB (ι : Type) [Fintype ι] :
    OrthonormalBasis ι ℂ (coordHilb ι) :=
  EuclideanSpace.basisFun ι ℂ

/-- Standard linear basis of `coordHilb ι`, agreeing with `(coordHilbONB ι).toBasis`. -/
noncomputable def coordHilbBasis (ι : Type) [Fintype ι] :
    Basis ι ℂ (coordHilb ι) :=
  (Pi.basisFun ℂ ι).map ((EuclideanSpace.equiv ι ℂ).symm.toLinearEquiv)

theorem coordHilbBasis_eq_onb_toBasis (ι : Type) [Fintype ι] :
    coordHilbBasis ι = (coordHilbONB ι).toBasis := by
  unfold coordHilbONB coordHilbBasis
  change (Pi.basisFun ℂ ι).map (EuclideanSpace.equiv ι ℂ).symm.toLinearEquiv =
    PiLp.basisFun 2 ℂ ι
  rfl

/-- Isometric reindexing of finite-coordinate Hilbert spaces via a coordinate equivalence. -/
noncomputable def coordHilbReindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    coordHilb ι ≃ₗᵢ[ℂ] coordHilb κ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

/-- Composition of coordinate reindexing isometries equals reindexing by the composite equiv. -/
theorem coordHilbReindex_trans {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (e : ι ≃ κ) (f : κ ≃ τ) :
    (coordHilbReindex e).trans (coordHilbReindex f) =
      coordHilbReindex (e.trans f) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply PiLp.ext
  intro t
  rfl

/-- Hilbert adjoint of any coordinate reindexing isometry is its inverse. -/
theorem coordHilbReindex_adjoint {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    LinearMap.adjoint (coordHilbReindex e).toLinearMap =
      (coordHilbReindex e).symm.toLinearMap := by
  simpa using LinearIsometryEquiv.adjoint_toLinearMap_eq_symm (coordHilbReindex e)

/-- Isometric tensor action of coordinate equivalences on product-indexed spaces. -/
noncomputable def coordHilbTensorMap {ι κ τ υ : Type}
    [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]
    (e : ι ≃ κ) (f : τ ≃ υ) :
    coordHilb (ι × τ) ≃ₗᵢ[ℂ] coordHilb (κ × υ) :=
  coordHilbReindex (Equiv.prodCongr e f)

/-- Isometric left unitor on coordinate Hilbert spaces. -/
noncomputable def coordHilbLeftUnitor (ι : Type) [Fintype ι] :
    coordHilb (PUnit × ι) ≃ₗᵢ[ℂ] coordHilb ι :=
  coordHilbReindex (Equiv.punitProd ι)

/-- Isometric right unitor on coordinate Hilbert spaces. -/
noncomputable def coordHilbRightUnitor (ι : Type) [Fintype ι] :
    coordHilb (ι × PUnit) ≃ₗᵢ[ℂ] coordHilb ι :=
  coordHilbReindex (Equiv.prodPUnit ι)

/-- Isometric associator on coordinate Hilbert spaces. -/
noncomputable def coordHilbAssociator (ι κ τ : Type)
    [Fintype ι] [Fintype κ] [Fintype τ] :
    coordHilb ((ι × κ) × τ) ≃ₗᵢ[ℂ] coordHilb (ι × (κ × τ)) :=
  coordHilbReindex (Equiv.prodAssoc ι κ τ)

/-- Isometric symmetric braiding on coordinate Hilbert spaces. -/
noncomputable def coordHilbBraiding (ι κ : Type) [Fintype ι] [Fintype κ] :
    coordHilb (ι × κ) ≃ₗᵢ[ℂ] coordHilb (κ × ι) :=
  coordHilbReindex (Equiv.prodComm ι κ)

/-- **Mac Lane Triangle Coherence (`coordHilb_triangle`):**
Isometric triangle law for finite-coordinate Hilbert spaces. -/
theorem coordHilb_triangle (ι κ : Type) [Fintype ι] [Fintype κ] :
    (coordHilbAssociator ι PUnit κ).trans
        (coordHilbTensorMap (Equiv.refl ι) (Equiv.punitProd κ)) =
      coordHilbTensorMap (Equiv.prodPUnit ι) (Equiv.refl κ) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply PiLp.ext
  intro q
  rcases q with ⟨i, k⟩
  rfl

/-- **Mac Lane Pentagon Coherence (`coordHilb_pentagon`):**
Isometric pentagon law for finite-coordinate Hilbert spaces. -/
theorem coordHilb_pentagon (ι κ τ υ : Type)
    [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ] :
    (coordHilbAssociator (ι × κ) τ υ).trans (coordHilbAssociator ι κ (τ × υ)) =
      ((coordHilbTensorMap (Equiv.prodAssoc ι κ τ) (Equiv.refl υ)).trans
        (coordHilbAssociator ι (κ × τ) υ)).trans
        (coordHilbTensorMap (Equiv.refl ι) (Equiv.prodAssoc κ τ υ)) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply PiLp.ext
  intro q
  rcases q with ⟨i, k, t, u⟩
  rfl

/-- **Braiding Involution (`coordHilb_braiding_involutive`):**
Swapping tensor coordinates twice recovers the identity isometry. -/
theorem coordHilb_braiding_involutive (ι κ : Type) [Fintype ι] [Fintype κ] :
    (coordHilbBraiding ι κ).trans (coordHilbBraiding κ ι) =
      LinearIsometryEquiv.refl ℂ (coordHilb (ι × κ)) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply PiLp.ext
  intro q
  rcases q with ⟨i, k⟩
  rfl

/-- **First Braided Hexagon Coherence (`coordHilb_braiding_hexagon`):**
Symmetric monoidal hexagon law for coordinate Hilbert isometries. -/
theorem coordHilb_braiding_hexagon (ι κ τ : Type)
    [Fintype ι] [Fintype κ] [Fintype τ] :
    ((coordHilbAssociator ι κ τ).trans (coordHilbBraiding ι (κ × τ))).trans
        (coordHilbAssociator κ τ ι) =
      ((coordHilbTensorMap (Equiv.prodComm ι κ) (Equiv.refl τ)).trans
        (coordHilbAssociator κ ι τ)).trans
        (coordHilbTensorMap (Equiv.refl κ) (Equiv.prodComm ι τ)) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply PiLp.ext
  intro q
  rcases q with ⟨k, t, i⟩
  rfl

/-- **Second Braided Hexagon Coherence (`coordHilb_braiding_inv_hexagon`):**
Inverse-associator hexagon law for coordinate Hilbert isometries. -/
theorem coordHilb_braiding_inv_hexagon (ι κ τ : Type)
    [Fintype ι] [Fintype κ] [Fintype τ] :
    ((coordHilbAssociator ι κ τ).symm.trans (coordHilbBraiding (ι × κ) τ)).trans
        (coordHilbAssociator τ ι κ).symm =
      ((coordHilbTensorMap (Equiv.refl ι) (Equiv.prodComm κ τ)).trans
        (coordHilbAssociator ι τ κ).symm).trans
        (coordHilbTensorMap (Equiv.prodComm ι τ) (Equiv.refl κ)) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply PiLp.ext
  intro q
  rcases q with ⟨⟨t, i⟩, k⟩
  rfl

/-! ## Section 2: Matrix-to-Hilbert Action & Kronecker Functoriality -/

/-- Matrix action as a complex linear map `coordHilb ι →ₗ[ℂ] coordHilb κ`. -/
noncomputable def coordMatrixMap {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℂ) :
    coordHilb ι →ₗ[ℂ] coordHilb κ :=
  Matrix.toEuclideanLin A

theorem coordMatrixMap_one (ι : Type) [Fintype ι] [DecidableEq ι] :
    coordMatrixMap (1 : Matrix ι ι ℂ) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  change (EuclideanSpace.equiv ι ℂ).symm
      (Matrix.toLin' (1 : Matrix ι ι ℂ) (EuclideanSpace.equiv ι ℂ v)) = v
  rw [Matrix.toLin'_one]
  exact (EuclideanSpace.equiv ι ℂ).symm_apply_apply v

theorem coordMatrixMap_mul {ι κ τ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (A : Matrix τ κ ℂ) (B : Matrix κ ι ℂ) :
    coordMatrixMap (A * B) = (coordMatrixMap A).comp (coordMatrixMap B) := by
  apply LinearMap.ext
  intro v
  change (EuclideanSpace.equiv τ ℂ).symm
      (Matrix.toLin' (A * B) (EuclideanSpace.equiv ι ℂ v)) =
    (EuclideanSpace.equiv τ ℂ).symm
      (Matrix.toLin' A
        (EuclideanSpace.equiv κ ℂ
          ((EuclideanSpace.equiv κ ℂ).symm
            (Matrix.toLin' B (EuclideanSpace.equiv ι ℂ v)))))
  rw [Matrix.toLin'_mul_apply, (EuclideanSpace.equiv κ ℂ).apply_symm_apply]

/-- Hilbert adjoint of a coordinate matrix map is its conjugate transpose. -/
theorem coordMatrixMap_adjoint {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℂ) :
    LinearMap.adjoint (coordMatrixMap A) = coordMatrixMap Aᴴ :=
  (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm

/-- Kronecker product matrix action `coordHilb (ι × τ) →ₗ[ℂ] coordHilb (κ × υ)`. -/
noncomputable def coordKroneckerMap {ι κ τ υ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
    (A : Matrix κ ι ℂ) (B : Matrix υ τ ℂ) :
    coordHilb (ι × τ) →ₗ[ℂ] coordHilb (κ × υ) :=
  coordMatrixMap (A ⊗ₖ B)

theorem coordKroneckerMap_one (ι τ : Type)
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] :
    coordKroneckerMap (1 : Matrix ι ι ℂ) (1 : Matrix τ τ ℂ) = LinearMap.id := by
  unfold coordKroneckerMap
  rw [Matrix.one_kronecker_one, coordMatrixMap_one]

theorem coordKroneckerMap_comp {src mid dst src₂ mid₂ dst₂ : Type}
    [Fintype src] [DecidableEq src] [Fintype mid] [DecidableEq mid] [Fintype dst] [DecidableEq dst]
    [Fintype src₂] [DecidableEq src₂] [Fintype mid₂] [DecidableEq mid₂]
    [Fintype dst₂] [DecidableEq dst₂]
    (A₁ : Matrix mid src ℂ) (A₂ : Matrix dst mid ℂ)
    (B₁ : Matrix mid₂ src₂ ℂ) (B₂ : Matrix dst₂ mid₂ ℂ) :
    coordKroneckerMap (A₂ * A₁) (B₂ * B₁) =
      (coordKroneckerMap A₂ B₂).comp (coordKroneckerMap A₁ B₁) := by
  unfold coordKroneckerMap
  rw [Matrix.mul_kronecker_mul, coordMatrixMap_mul]

/-- Hilbert adjoint of a Kronecker coordinate map equals the Kronecker conjugate transpose. -/
theorem coordKroneckerMap_adjoint {ι κ τ υ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
    (A : Matrix κ ι ℂ) (B : Matrix υ τ ℂ) :
    LinearMap.adjoint (coordKroneckerMap A B) = coordKroneckerMap Aᴴ Bᴴ := by
  unfold coordKroneckerMap
  rw [coordMatrixMap_adjoint, Matrix.conjTranspose_kronecker]

/-! ## Section 3: Isometric Tensor-Product Comparison & Kronecker Naturality -/

/-- Canonical isometric comparison `(coordHilb ι ⊗[ℂ] coordHilb τ) ≃ₗᵢ[ℂ] coordHilb (ι × τ)`
built from `OrthonormalBasis.tensorProduct`. -/
noncomputable def coordHilbTensorIso (ι τ : Type) [Fintype ι] [Fintype τ] :
    (coordHilb ι ⊗[ℂ] coordHilb τ) ≃ₗᵢ[ℂ] coordHilb (ι × τ) :=
  ((coordHilbONB ι).tensorProduct (coordHilbONB τ)).equiv
    (coordHilbONB (ι × τ)) (Equiv.refl (ι × τ))

theorem coordHilbTensorIso_norm (ι τ : Type) [Fintype ι] [Fintype τ]
    (x : coordHilb ι ⊗[ℂ] coordHilb τ) :
    ‖coordHilbTensorIso ι τ x‖ = ‖x‖ :=
  (coordHilbTensorIso ι τ).norm_map x

theorem coordHilbTensorIso_adjoint (ι τ : Type) [Fintype ι] [Fintype τ] :
    LinearMap.adjoint (coordHilbTensorIso ι τ).toLinearMap =
      (coordHilbTensorIso ι τ).symm.toLinearMap := by
  simpa using LinearIsometryEquiv.adjoint_toLinearMap_eq_symm (coordHilbTensorIso ι τ)

theorem coordHilbTensorIso_toMatrix (ι τ : Type)
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] :
    LinearMap.toMatrix
        ((coordHilbBasis ι).tensorProduct (coordHilbBasis τ))
        (coordHilbBasis (ι × τ))
        ((coordHilbTensorIso ι τ).toLinearMap) = 1 := by
  have hBase :
      ((coordHilbTensorIso ι τ).toLinearEquiv) =
        ((coordHilbBasis ι).tensorProduct (coordHilbBasis τ)).equivFun.trans
          (coordHilbBasis (ι × τ)).equivFun.symm := by
    unfold coordHilbTensorIso
    rw [coordHilbBasis_eq_onb_toBasis ι, coordHilbBasis_eq_onb_toBasis τ,
      coordHilbBasis_eq_onb_toBasis (ι × τ)]
    rfl
  ext x y
  rw [LinearMap.toMatrix_apply, Matrix.one_apply]
  change (coordHilbBasis (ι × τ)).repr
      ((coordHilbTensorIso ι τ).toLinearEquiv
        (((coordHilbBasis ι).tensorProduct (coordHilbBasis τ)) y)) x =
    if x = y then 1 else 0
  rw [hBase]
  have h :
      ((coordHilbBasis ι).tensorProduct (coordHilbBasis τ)).equivFun
          (((coordHilbBasis ι).tensorProduct (coordHilbBasis τ)) y) =
        Pi.single y (1 : ℂ) := by
    ext z
    simp [Basis.equivFun_self, Pi.single_apply, eq_comm]
  change (coordHilbBasis (ι × τ)).repr
      ((coordHilbBasis (ι × τ)).equivFun.symm
        (((coordHilbBasis ι).tensorProduct (coordHilbBasis τ)).equivFun
          (((coordHilbBasis ι).tensorProduct (coordHilbBasis τ)) y))) x =
    if x = y then 1 else 0
  rw [h]
  change (coordHilbBasis (ι × τ)).equivFun
      ((coordHilbBasis (ι × τ)).equivFun.symm (Pi.single y (1 : ℂ))) x =
    if x = y then 1 else 0
  rw [LinearEquiv.apply_symm_apply]
  simp [Pi.single_apply]

/-- **Kronecker Naturality (`coordHilbTensorIso_kronecker_naturality`):**
Under the isometric comparison `coordHilbTensorIso`, Mathlib's `TensorProduct.map` of two
matrix actions commutes identically with `coordKroneckerMap A B`. -/
theorem coordHilbTensorIso_kronecker_naturality {ι κ τ υ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
    (A : Matrix κ ι ℂ) (B : Matrix υ τ ℂ) :
    (coordKroneckerMap A B).comp (coordHilbTensorIso ι τ).toLinearMap =
      (coordHilbTensorIso κ υ).toLinearMap.comp
        (TensorProduct.map (coordMatrixMap A) (coordMatrixMap B)) := by
  change
    (Matrix.toLin (coordHilbBasis (ι × τ)) (coordHilbBasis (κ × υ)) (A ⊗ₖ B)).comp
        (coordHilbTensorIso ι τ).toLinearMap =
      (coordHilbTensorIso κ υ).toLinearMap.comp
        (TensorProduct.map
          (Matrix.toLin (coordHilbBasis ι) (coordHilbBasis κ) A)
          (Matrix.toLin (coordHilbBasis τ) (coordHilbBasis υ) B))
  apply (LinearMap.toMatrix
    ((coordHilbBasis ι).tensorProduct (coordHilbBasis τ))
    (coordHilbBasis (κ × υ))).injective
  have hL := LinearMap.toMatrix_comp
    ((coordHilbBasis ι).tensorProduct (coordHilbBasis τ))
    (coordHilbBasis (ι × τ))
    (coordHilbBasis (κ × υ))
    (Matrix.toLin (coordHilbBasis (ι × τ)) (coordHilbBasis (κ × υ)) (A ⊗ₖ B))
    (coordHilbTensorIso ι τ).toLinearMap
  have hR := LinearMap.toMatrix_comp
    ((coordHilbBasis ι).tensorProduct (coordHilbBasis τ))
    ((coordHilbBasis κ).tensorProduct (coordHilbBasis υ))
    (coordHilbBasis (κ × υ))
    (coordHilbTensorIso κ υ).toLinearMap
    (TensorProduct.map
      (Matrix.toLin (coordHilbBasis ι) (coordHilbBasis κ) A)
      (Matrix.toLin (coordHilbBasis τ) (coordHilbBasis υ) B))
  rw [hL]
  erw [hR]
  rw [← Matrix.toLin_kronecker
    (coordHilbBasis ι) (coordHilbBasis τ)
    (coordHilbBasis κ) (coordHilbBasis υ) A B]
  simp [coordHilbTensorIso_toMatrix]

/-! ## Section 4: Direct `OperationalSpace.Models.QuantumL3` & Multi-Qubit Tensor Bridge -/

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_unitary {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (U : Matrix ι ι ℂ) (V : Matrix τ τ ℂ)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 ∧ (U ⊗ₖ V) * (U ⊗ₖ V)ᴴ = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU.1, hV.1,
      Matrix.one_kronecker_one]
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU.2, hV.2,
      Matrix.one_kronecker_one]

/-- **Composite Unitary Base-Distance Isometry (`kronecker_unitary_preserves_baseDist`):**
Any product unitary channel `U ⊗ₖ V` preserves `quantumBaseNormSpace (ι × τ).baseDist` and
`traceDist` identically via `unitary_preserves_baseDist`. -/
theorem kronecker_unitary_preserves_baseDist {ι τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (U : Matrix ι ι ℂ) (V : Matrix τ τ ℂ)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (ρ σ : DensityState (ι × τ)) :
    (quantumBaseNormSpace (ι × τ)).baseDist
        ((unitaryOperationalChannel (U ⊗ₖ V) (kronecker_unitary U V hU hV).1).applyState
          (densityToState ρ)).val
        ((unitaryOperationalChannel (U ⊗ₖ V) (kronecker_unitary U V hU hV).1).applyState
          (densityToState σ)).val =
      (quantumBaseNormSpace (ι × τ)).baseDist (densityToState ρ).val (densityToState σ).val ∧
    traceDist
        ((unitaryKrausChannel (U ⊗ₖ V) (kronecker_unitary U V hU hV).1).applyDensity ρ)
        ((unitaryKrausChannel (U ⊗ₖ V) (kronecker_unitary U V hU hV).1).applyDensity σ) =
      traceDist ρ σ :=
  unitary_preserves_baseDist (U ⊗ₖ V) (kronecker_unitary U V hU hV) ρ σ

/-- **Product-State Kronecker Channel Factorization (`kronecker_unitary_on_prodState`):**
Applying `unitaryOperationalChannel (U ⊗ₖ V)` to `quantumBipartiteComposite ι τ`'s product state
`prodState ρ σ` equals the product state of the individually evolved states. -/
theorem kronecker_unitary_on_prodState {ι τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (U : Matrix ι ι ℂ) (V : Matrix τ τ ℂ)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (ρ : DensityState ι) (σ : DensityState τ) :
    (unitaryOperationalChannel (U ⊗ₖ V) (kronecker_unitary U V hU hV).1).applyState
        ((quantumBipartiteComposite ι τ).prodState (densityToState ρ) (densityToState σ)) =
      (quantumBipartiteComposite ι τ).prodState
        ((unitaryOperationalChannel U hU.1).applyState (densityToState ρ))
        ((unitaryOperationalChannel V hV.1).applyState (densityToState σ)) := by
  apply State.ext
  apply Subtype.ext
  change (unitaryKrausChannel (U ⊗ₖ V) (kronecker_unitary U V hU hV).1).apply
      (ρ.mat ⊗ₖ σ.mat) =
    (unitaryKrausChannel U hU.1).apply ρ.mat ⊗ₖ (unitaryKrausChannel V hV.1).apply σ.mat
  simp only [KrausChannel.apply, unitaryKrausChannel, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- Append two multi-qubit Pauli words (`Fin n → PauliBase` and `Fin m → PauliBase`) into a word
on `Fin (n + m)`. -/
def pauliWordAppend {n m : ℕ}
    (w₁ : Fin n → PauliBase) (w₂ : Fin m → PauliBase) : Fin (n + m) → PauliBase :=
  fun i => if h : (i : ℕ) < n then w₁ ⟨i, h⟩ else w₂ ⟨i - n, by omega⟩

theorem pauliWordAppend_zero {m : ℕ}
    (w₁ : Fin 0 → PauliBase) (w₂ : Fin m → PauliBase) :
    pauliWordAppend w₁ w₂ =
      fun i : Fin (0 + m) => w₂ (Fin.cast (Nat.zero_add m) i) := by
  funext i
  dsimp only [pauliWordAppend]
  split_ifs with h
  · exact absurd h (Nat.not_lt_zero _)
  · exact congrArg w₂ (Fin.ext (by simp))

/-- Transport a `pauliNMat` evaluation along a width equality `k₁ = k₂`. -/
theorem pauliNMat_cast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (w : Fin k₁ → PauliBase),
    pauliNMat (fun i : Fin k₂ => w (Fin.cast hk.symm i)) =
      Matrix.reindex (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hk))
        (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hk)) (pauliNMat w)
  | k₁, _, rfl, w => by
      have hw : (fun i : Fin k₁ => w (Fin.cast rfl i)) = w := by
        funext i; rfl
      rw [hw]
      ext i j
      simp [Matrix.reindex_apply]

/-- Canonical identification `Fin (2 ^ 0) ≃ PUnit`. -/
def finPowZeroEquiv : Fin (2 ^ 0) ≃ Unit where
  toFun _ := ()
  invFun _ := 0
  left_inv i := Fin.ext (by have h := i.isLt; simp at h; omega)
  right_inv u := by cases u; rfl

/-- Recursive basis equivalence `Fin (2 ^ n) × Fin (2 ^ m) ≃ Fin (2 ^ (n + m))` aligned with
the recursion order of `pauliNMat`. -/
def qubitTensorEquiv : ∀ (n m : ℕ), Fin (2 ^ n) × Fin (2 ^ m) ≃ Fin (2 ^ (n + m))
  | 0, m =>
      ((Equiv.prodCongr finPowZeroEquiv (Equiv.refl (Fin (2 ^ m)))).trans
        (Equiv.punitProd (Fin (2 ^ m)))).trans
        (Equiv.cast (by simp))
  | n + 1, m =>
      let hCast : Fin (2 ^ (n + m + 1)) ≃ Fin (2 ^ ((n + 1) + m)) :=
        Equiv.cast (by rw [Nat.add_right_comm n 1 m])
      ((((Equiv.prodCongr (qubitProdEquiv n).symm (Equiv.refl _)).trans
        (Equiv.prodAssoc (Fin 2) (Fin (2 ^ n)) (Fin (2 ^ m)))).trans
        (Equiv.prodCongr (Equiv.refl _) (qubitTensorEquiv n m))).trans
        (qubitProdEquiv (n + m))).trans hCast

/-- **Multi-Qubit Word Tensor Factorization (`pauliNMat_append`):**
Concatenating an `n`-qubit word `w₁` and an `m`-qubit word `w₂` yields the reindexed Kronecker
product `pauliNMat w₁ ⊗ₖ pauliNMat w₂` under `qubitTensorEquiv n m`. -/
theorem pauliNMat_append : ∀ {n m : ℕ} (w₁ : Fin n → PauliBase) (w₂ : Fin m → PauliBase),
    pauliNMat (pauliWordAppend w₁ w₂) =
      Matrix.reindex (qubitTensorEquiv n m) (qubitTensorEquiv n m)
        (pauliNMat w₁ ⊗ₖ pauliNMat w₂)
  | 0, m, w₁, w₂ => by
      rw [pauliWordAppend_zero w₁ w₂]
      have hCast :
          pauliNMat (fun i : Fin (0 + m) => w₂ (Fin.cast (Nat.zero_add m) i)) =
            Matrix.reindex (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) (Nat.zero_add m).symm))
              (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) (Nat.zero_add m).symm))
              (pauliNMat w₂) := by
        simpa using pauliNMat_cast (Nat.zero_add m).symm w₂
      rw [hCast, pauliNMat_zero]
      ext i j
      dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      have hIdx : ∀ x : Fin (2 ^ (0 + m)),
          ((qubitTensorEquiv 0 m).symm x).1 = (0 : Fin (2 ^ 0)) ∧
          ((qubitTensorEquiv 0 m).symm x).2 =
            (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) (Nat.zero_add m).symm)).symm x := by
        intro x
        constructor
        · exact Fin.ext (by
            have hlt := ((qubitTensorEquiv 0 m).symm x).1.isLt
            simp at hlt
            omega)
        · exact Fin.ext rfl
      have hi1 := (hIdx i).1
      have hj1 := (hIdx j).1
      have hi2 := (hIdx i).2
      have hj2 := (hIdx j).2
      rw [hi1, hj1, hi2, hj2, Matrix.one_apply_eq, one_mul]
  | n + 1, m, w₁, w₂ => by
      have hcomm : (n + m) + 1 = n + 1 + m := (Nat.add_right_comm n 1 m).symm
      let w' : Fin ((n + m) + 1) → PauliBase :=
        fun i => pauliWordAppend w₁ w₂ (Fin.cast hcomm i)
      have hCastBack :
          pauliNMat (pauliWordAppend w₁ w₂) =
            Matrix.reindex (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hcomm))
              (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hcomm)) (pauliNMat w') := by
        have hEq :
            (fun i : Fin (n + 1 + m) => w' (Fin.cast hcomm.symm i)) = pauliWordAppend w₁ w₂ := by
          funext i
          dsimp only [w']
          simp
        simpa [hEq] using pauliNMat_cast hcomm w'
      have hHead : w' 0 = w₁ 0 := by
        dsimp only [w', pauliWordAppend]
        have h0 : (Fin.cast hcomm (0 : Fin (n + m + 1)) : ℕ) < n + 1 := by
          simp
        rw [dif_pos h0]
        exact congrArg w₁ (Fin.ext rfl)
      have hTail : (fun i : Fin (n + m) => w' i.succ) =
          pauliWordAppend (fun i : Fin n => w₁ i.succ) w₂ := by
        funext i
        dsimp only [w', pauliWordAppend]
        by_cases hi : (i : ℕ) < n
        · have h1 : (Fin.cast hcomm i.succ : ℕ) < n + 1 := by simp; omega
          rw [dif_pos h1, dif_pos hi]
          exact congrArg w₁ (Fin.ext (by simp))
        · have h1 : ¬ ((Fin.cast hcomm i.succ : ℕ) < n + 1) := by simp; omega
          rw [dif_neg h1, dif_neg hi]
          exact congrArg w₂ (Fin.ext (by simp))
      rw [hCastBack, pauliNMat_succ w', hHead, hTail,
        pauliNMat_append (fun i : Fin n => w₁ i.succ) w₂]
      rw [pauliNMat_succ w₁]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        qubitTensorEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.symm_symm,
        Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply, Equiv.refl_symm,
        Prod.map_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
        Equiv.symm_apply_apply, mul_assoc]

end QuantumMultiBody
