import OperationalSpace.PureMarginalFactorization
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Broadcasting commuting density matrices

AI-written, 29 November 2026. Measuring a joint eigenbasis and preparing two copies of
the observed basis vector preserves both marginals of each input. The converse for an
arbitrary pair of mixed states (Barnum et al.) remains open in this development.
-/

namespace OperationalSpace.Quantum

open QuantumOperatorLayer
open scoped Matrix Kronecker BigOperators

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- The joint eigenbasis includes an orthonormal basis of each degenerate joint eigenspace. -/
theorem commuting_density_joint_basis (ρ σ : DensityState n) (h : Commute ρ.mat σ.mat) :
    ∃ b : OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n),
      ∃ r s : Fin (Fintype.card n) → ℂ, ∀ k,
        ρ.mat *ᵥ WithLp.ofLp (b k) = r k • WithLp.ofLp (b k) ∧
        σ.mat *ᵥ WithLp.ofLp (b k) = s k • WithLp.ofLp (b k) := by
  classical
  have hr := Matrix.isSymmetric_toEuclideanLin_iff.mpr (show ρ.mat.IsHermitian from ρ.psd.1)
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr (show σ.mat.IsHermitian from σ.psd.1)
  have hc : Commute ρ.mat.toEuclideanLin σ.mat.toEuclideanLin :=
    h.map (Matrix.toLpLinAlgEquiv 2)
  let V := fun i : ℂ × ℂ => Module.End.eigenspace ρ.mat.toEuclideanLin i.2 ⊓
    Module.End.eigenspace σ.mat.toEuclideanLin i.1
  have hall : DirectSum.IsInternal V := hr.directSum_isInternal_of_commute hs hc
  letI : Fintype {i // V i ≠ ⊥} :=
    (WellFoundedGT.finite_ne_bot_of_iSupIndep hall.submodule_iSupIndep).fintype
  have hd := DirectSum.isInternal_ne_bot_iff.mpr hall
  have ho := (hr.orthogonalFamily_eigenspace_inf_eigenspace hs).comp
    (Subtype.val_injective (p := fun i => V i ≠ ⊥))
  have hn : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := by simp
  let label := fun k => hd.subordinateOrthonormalBasisIndex hn k ho
  refine ⟨hd.subordinateOrthonormalBasis hn ho, fun k => (label k).val.2, fun k => (label k).val.1, ?_⟩
  intro k
  have hk := hd.subordinateOrthonormalBasis_subordinate hn k ho
  exact ⟨congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp hk.1),
    congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp hk.2)⟩

/-- Resolution of the identity by the projectors of an orthonormal basis. -/
theorem basis_projectors_sum (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) :
    ∑ k, Matrix.vecMulVec (WithLp.ofLp (b k)) (star (WithLp.ofLp (b k))) = 1 := by
  have hu := (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_self_mul_conjTranspose b
  ext i j
  simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Pi.star_apply] using congrFun (congrFun hu i) j

/-- Product amplitude for two copies of a basis vector. -/
def doubleAmplitude (v : n → ℂ) (ab : n × n) : ℂ := v ab.1 * v ab.2

omit [DecidableEq n] in
theorem doubleAmplitude_normalized (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    star (doubleAmplitude v) ⬝ᵥ doubleAmplitude v = 1 := by
  change ∑ p : n × n, star (v p.1 * v p.2) * (v p.1 * v p.2) = 1
  rw [Fintype.sum_prod_type]
  calc
    _ = (star v ⬝ᵥ v) * (star v ⬝ᵥ v) := by
      simp only [dotProduct, Finset.sum_mul, Finset.mul_sum, Pi.star_apply, star_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = 1 := by rw [hv, mul_one]

omit [DecidableEq n] in
theorem basis_vector_normalized (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) (k : ι) :
    star (WithLp.ofLp (b k)) ⬝ᵥ WithLp.ofLp (b k) = 1 := by
  classical
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- The outcome k has Kraus operator |bₖ bₖ⟩⟨bₖ|. -/
noncomputable def basisBroadcastChannel (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) :
    KrausChannel ι n (n × n) where
  kraus k := Matrix.vecMulVec (doubleAmplitude (WithLp.ofLp (b k))) (star (WithLp.ofLp (b k)))
  tp := by
    simpa only [Matrix.conjTranspose_vecMulVec, star_star, Matrix.vecMulVec_mul_vecMulVec,
      doubleAmplitude_normalized _ (basis_vector_normalized b _), one_smul] using
      basis_projectors_sum b

/-- On a density matrix diagonal in b, both marginals recover its spectral expansion. -/
theorem basisBroadcast_marginals (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n))
    (ρ : DensityState n) (d : ι → ℂ)
    (he : ∀ k, ρ.mat *ᵥ WithLp.ofLp (b k) = d k • WithLp.ofLp (b k)) :
    partialTraceRightDensity ((basisBroadcastChannel b).applyDensity ρ) = ρ ∧
    partialTraceLeftDensity ((basisBroadcastChannel b).applyDensity ρ) = ρ := by
  let v := fun k => WithLp.ofLp (b k)
  let P := fun k => Matrix.vecMulVec (v k) (star (v k))
  have split : ∑ k, d k • P k = ρ.mat := by
    calc
      _ = ρ.mat * ∑ k, P k := by
        simp only [Matrix.mul_sum, P, Matrix.mul_vecMulVec, v, he, Matrix.smul_vecMulVec]
      _ = ρ.mat := by rw [show ∑ k, P k = 1 from basis_projectors_sum b, Matrix.mul_one]
  have tr : ∀ k, (P k).trace = 1 := fun k => by
    change (Matrix.vecMulVec (v k) (star (v k))).trace = 1
    rw [Matrix.trace_vecMulVec, dotProduct_comm]
    exact basis_vector_normalized b k
  have out : (basisBroadcastChannel b).apply ρ.mat = ∑ k, d k • (P k ⊗ₖ P k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    let w := doubleAmplitude (v k)
    change Matrix.vecMulVec w (star (v k)) * ρ.mat * (Matrix.vecMulVec w (star (v k)))ᴴ = _
    rw [Matrix.conjTranspose_vecMulVec, star_star, Matrix.mul_assoc, Matrix.mul_vecMulVec,
      show ρ.mat *ᵥ v k = d k • v k from he k, Matrix.smul_vecMulVec,
      Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
      show star (v k) ⬝ᵥ v k = 1 from basis_vector_normalized b k, one_smul]
    congr 1
    ext ⟨i,j⟩ ⟨i',j'⟩
    simp only [w, doubleAmplitude, P, Matrix.vecMulVec_apply, Matrix.kronecker_apply,
      Pi.star_apply, star_mul]
    ring
  constructor <;> apply DensityState.ext
  · change partialTraceRight ((basisBroadcastChannel b).apply ρ.mat) = ρ.mat
    rw [out, ← split]
    ext i j
    change ∑ l, (∑ k, d k • (P k ⊗ₖ P k)) (i,l) (j,l) = _
    simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrFun (congrFun (by rw [partialTraceRight_smul, partialTraceRight_kronecker,
      tr, one_smul] : partialTraceRight (d k • (P k ⊗ₖ P k)) = d k • P k) i) j
  · change partialTraceLeft ((basisBroadcastChannel b).apply ρ.mat) = ρ.mat
    rw [out, ← split]
    ext i j
    change ∑ l, (∑ k, d k • (P k ⊗ₖ P k)) (l,i) (l,j) = _
    simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrFun (congrFun (by rw [partialTraceLeft_smul, partialTraceLeft_kronecker,
      tr, one_smul] : partialTraceLeft (d k • (P k ⊗ₖ P k)) = d k • P k) i) j

/-- Every pair of commuting finite density matrices admits one channel broadcasting both.
Necessity for arbitrary mixed pairs remains a separate frontier. -/
theorem commuting_density_broadcastable (ρ σ : DensityState n) (h : Commute ρ.mat σ.mat) :
    ∃ Φ : KrausChannel (Fin (Fintype.card n)) n (n × n),
      (partialTraceRightDensity (Φ.applyDensity ρ) = ρ ∧
        partialTraceLeftDensity (Φ.applyDensity ρ) = ρ) ∧
      (partialTraceRightDensity (Φ.applyDensity σ) = σ ∧
        partialTraceLeftDensity (Φ.applyDensity σ) = σ) := by
  obtain ⟨b, r, s, he⟩ := commuting_density_joint_basis ρ σ h
  exact ⟨basisBroadcastChannel b, basisBroadcast_marginals b ρ r (fun k => (he k).1),
    basisBroadcast_marginals b σ s (fun k => (he k).2)⟩

end OperationalSpace.Quantum
