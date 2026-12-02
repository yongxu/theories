import OperationalSpace.PureMarginalFactorization
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Quantum Broadcasting iff Commutation (`OperationalSpace.CommutingBroadcast`)

29 November 2026 (sufficiency); 2 December 2026 (Barnum et al. 1996 mixed-state necessity).
Proves the full finite-dimensional mixed-state characterization of quantum broadcasting:
two arbitrary density matrices `ρ, σ : DensityState n` are jointly broadcastable by a CPTP
`KrausChannel` if and only if they commute (`quantum_broadcastable_iff_commute`).
- **Sufficiency (`commuting_density_broadcastable`):** Measuring a joint eigenbasis and preparing
  two copies of the observed basis vector preserves both marginals of each input.
- **Necessity (`commute_of_broadcastable`):** Restricting to the support projection `Q` of
  `ω = (1/2) ρ + (1/2) σ`, multiplicative-domain commutation gives `Commute A B` for supported
  Hermitian observables `A` and `B` fixed by the compressed duals `Q T₁(·) Q` and `Q T₂(·) Q`
  (`heisenbergLeft` / `heisenbergRight`), forcing the positive spectral projections `P_s⁺` of
  `H_s = ρ - s • ω` to commute, nest, remain constant between eigenvalues of `ω⁻¹/² ρ ω⁻¹/²`,
  and decompose `ρ` and `ω` into jointly commuting blocks.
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

/-- Every pair of commuting finite density matrices admits one channel broadcasting both. -/
theorem commuting_density_broadcastable (ρ σ : DensityState n) (h : Commute ρ.mat σ.mat) :
    ∃ Φ : KrausChannel (Fin (Fintype.card n)) n (n × n),
      (partialTraceRightDensity (Φ.applyDensity ρ) = ρ ∧
        partialTraceLeftDensity (Φ.applyDensity ρ) = ρ) ∧
      (partialTraceRightDensity (Φ.applyDensity σ) = σ ∧
        partialTraceLeftDensity (Φ.applyDensity σ) = σ) := by
  obtain ⟨b, r, s, he⟩ := commuting_density_joint_basis ρ σ h
  exact ⟨basisBroadcastChannel b, basisBroadcast_marginals b ρ r (fun k => (he k).1),
    basisBroadcast_marginals b σ s (fun k => (he k).2)⟩

/-! ## Section 2: Joint Hermitian Diagonalization & Unitary-Diagonal Algebra -/

/-- Any two commuting Hermitian `n × n` complex matrices share an `n`-indexed orthonormal
eigenbasis with real eigenvalues. -/
theorem commuting_hermitian_joint_basis {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) (h : Commute A B) :
    ∃ (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (r s : n → ℝ), ∀ k,
      A *ᵥ WithLp.ofLp (b k) = (r k : ℂ) • WithLp.ofLp (b k) ∧
      B *ᵥ WithLp.ofLp (b k) = (s k : ℂ) • WithLp.ofLp (b k) := by
  classical
  have hr := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hc : Commute A.toEuclideanLin B.toEuclideanLin :=
    h.map (Matrix.toLpLinAlgEquiv 2)
  let V := fun i : ℂ × ℂ => Module.End.eigenspace A.toEuclideanLin i.2 ⊓
    Module.End.eigenspace B.toEuclideanLin i.1
  have hall : DirectSum.IsInternal V := hr.directSum_isInternal_of_commute hs hc
  letI : Fintype {i // V i ≠ ⊥} :=
    (WellFoundedGT.finite_ne_bot_of_iSupIndep hall.submodule_iSupIndep).fintype
  have hd := DirectSum.isInternal_ne_bot_iff.mpr hall
  have ho := (hr.orthogonalFamily_eigenspace_inf_eigenspace hs).comp
    (Subtype.val_injective (p := fun i => V i ≠ ⊥))
  have hn : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := by simp
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n) :=
    (hd.subordinateOrthonormalBasis hn ho).reindex e
  let label := fun k => hd.subordinateOrthonormalBasisIndex hn (e.symm k) ho
  have eig_real : ∀ (M : Matrix n n ℂ) (hM : IsHermitian M) (c : ℂ) (k : n),
      M *ᵥ WithLp.ofLp (b k) = c • WithLp.ofLp (b k) → (c.re : ℂ) = c := by
    intro M hM c k hk
    let v := WithLp.ofLp (b k)
    have hv : star v ⬝ᵥ v = 1 := basis_vector_normalized b k
    have hc_eq : c = star v ⬝ᵥ (M *ᵥ v) := by
      calc
        c = c * (star v ⬝ᵥ v) := by rw [hv, mul_one]
        _ = star v ⬝ᵥ (c • v) := by rw [dotProduct_smul, smul_eq_mul]
        _ = star v ⬝ᵥ (M *ᵥ v) := by rw [hk]
    have him : c.im = 0 := by
      rw [hc_eq]
      exact hM.quadForm_im_zero v
    exact Complex.ext rfl him.symm
  have hk_raw : ∀ k,
      A *ᵥ WithLp.ofLp (b k) = (label k).val.2 • WithLp.ofLp (b k) ∧
      B *ᵥ WithLp.ofLp (b k) = (label k).val.1 • WithLp.ofLp (b k) := by
    intro k
    have hk := hd.subordinateOrthonormalBasis_subordinate hn (e.symm k) ho
    have hb_eq : b k = (hd.subordinateOrthonormalBasis hn ho) (e.symm k) := by
      simp [b]
    rw [hb_eq]
    exact ⟨congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp hk.1),
      congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp hk.2)⟩
  refine ⟨b, fun k => (label k).val.2.re, fun k => (label k).val.1.re, fun k => ?_⟩
  obtain ⟨hAk, hBk⟩ := hk_raw k
  exact ⟨by rw [eig_real A hA _ k hAk, hAk], by rw [eig_real B hB _ k hBk, hBk]⟩

/-- Real diagonal conjugation `U * diagonal(d) * Uᴴ`. -/
noncomputable def diagConjugate (U : Matrix n n ℂ) (d : n → ℝ) : Matrix n n ℂ :=
  U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ

theorem diagConjugate_isHermitian (U : Matrix n n ℂ) (d : n → ℝ) :
    IsHermitian (diagConjugate U d) :=
  (isHermitian_diagonal_real d).conj_right U

theorem diagConjugate_psd (U : Matrix n n ℂ) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsPosSemidef (diagConjugate U d) :=
  (IsPosSemidef.diagonal hd).conj_right U

theorem diagConjugate_add (U : Matrix n n ℂ) (d₁ d₂ : n → ℝ) :
    diagConjugate U d₁ + diagConjugate U d₂ = diagConjugate U (fun i => d₁ i + d₂ i) := by
  simp only [diagConjugate, ← Matrix.mul_add, ← Matrix.add_mul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.ofReal_add]
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem diagConjugate_sub (U : Matrix n n ℂ) (d₁ d₂ : n → ℝ) :
    diagConjugate U d₁ - diagConjugate U d₂ = diagConjugate U (fun i => d₁ i - d₂ i) := by
  simp only [diagConjugate, ← Matrix.mul_sub, ← Matrix.sub_mul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.ofReal_sub]
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem diagConjugate_smul (U : Matrix n n ℂ) (c : ℝ) (d : n → ℝ) :
    (c : ℂ) • diagConjugate U d = diagConjugate U (fun i => c * d i) := by
  rw [diagConjugate, diagConjugate, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.ofReal_mul]
  · simp [hij]

theorem diagConjugate_mul {U : Matrix n n ℂ} (hU : IsUnitary U) (d₁ d₂ : n → ℝ) :
    diagConjugate U d₁ * diagConjugate U d₂ = diagConjugate U (fun i => d₁ i * d₂ i) := by
  simp only [diagConjugate]
  calc
    U * Matrix.diagonal (fun i => (d₁ i : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (d₂ i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (d₁ i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (d₂ i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (d₁ i : ℂ)) *
          Matrix.diagonal (fun i => (d₂ i : ℂ))) * Uᴴ := by
          rw [hU.1, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => ((d₁ i * d₂ i : ℝ) : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp [Complex.ofReal_mul]

theorem diagConjugate_one {U : Matrix n n ℂ} (hU : IsUnitary U) :
    diagConjugate U (fun _ => 1) = 1 := by
  simp [diagConjugate, hU.2]

theorem diagConjugate_trace {U : Matrix n n ℂ} (hU : IsUnitary U) (d : n → ℝ) :
    (diagConjugate U d).trace = ∑ i, (d i : ℂ) := by
  rw [diagConjugate, Matrix.mul_assoc, Matrix.trace_mul_comm U _, Matrix.mul_assoc, hU.1,
    Matrix.mul_one, Matrix.trace_diagonal]

/-- Change-of-basis unitary matrix from an orthonormal basis `b`. -/
noncomputable def basisUnitary (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) : Matrix n n ℂ :=
  (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis

theorem basisUnitary_isUnitary (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    IsUnitary (basisUnitary b) :=
  ⟨(EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_conjTranspose_mul_self b,
   (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_self_mul_conjTranspose b⟩

omit [DecidableEq n] in
theorem basisUnitary_apply (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (i j : n) :
    basisUnitary b i j = WithLp.ofLp (b j) i := by
  rw [basisUnitary, Module.Basis.toMatrix_apply]
  rfl

theorem basisUnitary_conjTranspose_mulVec
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (k : n) :
    (basisUnitary b)ᴴ *ᵥ WithLp.ofLp (b k) = Pi.single k 1 := by
  ext i
  simp only [Matrix.mulVec, Matrix.conjTranspose_apply, basisUnitary_apply, dotProduct]
  have horth := orthonormal_iff_ite.mp b.orthonormal i k
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
  simpa [dotProduct, Pi.star_apply, Pi.single_apply] using horth

theorem diagConjugate_basis_mulVec
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (d : n → ℝ) (k : n) :
    diagConjugate (basisUnitary b) d *ᵥ WithLp.ofLp (b k) = (d k : ℂ) • WithLp.ofLp (b k) := by
  calc
    diagConjugate (basisUnitary b) d *ᵥ WithLp.ofLp (b k)
        = basisUnitary b *ᵥ (Matrix.diagonal (fun j => (d j : ℂ)) *ᵥ
            ((basisUnitary b)ᴴ *ᵥ WithLp.ofLp (b k))) := by
          simp only [diagConjugate, ← Matrix.mulVec_mulVec]
    _ = basisUnitary b *ᵥ ((d k : ℂ) • ((basisUnitary b)ᴴ *ᵥ WithLp.ofLp (b k))) := by
          rw [basisUnitary_conjTranspose_mulVec]
          congr 1
          ext i
          simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hik : i = k
          · subst hik; simp
          · simp [hik]
    _ = (d k : ℂ) • ((basisUnitary b * (basisUnitary b)ᴴ) *ᵥ WithLp.ofLp (b k)) := by
          rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
    _ = (d k : ℂ) • WithLp.ofLp (b k) := by
          rw [(basisUnitary_isUnitary b).2, Matrix.one_mulVec]

theorem diagConjugate_eq_of_eigenvectors {A : Matrix n n ℂ}
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (r : n → ℝ)
    (he : ∀ k, A *ᵥ WithLp.ofLp (b k) = (r k : ℂ) • WithLp.ofLp (b k)) :
    A = diagConjugate (basisUnitary b) r := by
  let v := fun k => WithLp.ofLp (b k)
  let P := fun k => Matrix.vecMulVec (v k) (star (v k))
  have hsplit : ∑ k, (r k : ℂ) • P k = A := by
    calc
      ∑ k, (r k : ℂ) • P k = A * ∑ k, P k := by
        simp only [Matrix.mul_sum, P, Matrix.mul_vecMulVec, v, he, Matrix.smul_vecMulVec]
      _ = A := by rw [show ∑ k, P k = 1 from basis_projectors_sum b, Matrix.mul_one]
  rw [← hsplit]
  ext a c
  simp only [diagConjugate, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, basisUnitary_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    (r k : ℂ) * (Matrix.vecMulVec (v k) (star (v k)) a c)
        = (r k : ℂ) * (v k a * star (v k c)) := rfl
    _ = (∑ x, v x a * if k = x then (r x : ℂ) else 0) * star (v k c) := by
          rw [Finset.sum_eq_single k]
          · simp [v]; ring
          · intro x _ hx; simp [Ne.symm hx]
          · intro hmem; exact absurd (Finset.mem_univ k) hmem
    _ = (∑ x, WithLp.ofLp (b x) a * if x = k then (r x : ℂ) else 0) * star (WithLp.ofLp (b k) c) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hkx : x = k
          · subst hkx; simp [v]
          · simp [hkx, Ne.symm hkx]

theorem diagConjugate_conj_unitary {U : Matrix n n ℂ} (hU : IsUnitary U) (d : n → ℝ) :
    Uᴴ * diagConjugate U d * U = Matrix.diagonal (fun i => (d i : ℂ)) := by
  simp only [diagConjugate, Matrix.mul_assoc]
  calc
    Uᴴ * (U * (Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * U)))
        = (Uᴴ * U) * Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (d i : ℂ)) := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]

/-- If `Z ≥ 0` lives inside the support projection `P` of `H = diagConjugate U d` (with `d ≥ 0`)
and `Re Tr(H * Z) = 0`, then `Z = 0`. -/
theorem diagConjugate_eq_zero_of_psd_trace_zero {U : Matrix n n ℂ} (hU : IsUnitary U)
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) {p : n → Prop} [DecidablePred p]
    (hp : ∀ i, p i → 0 < d i) {Z : Matrix n n ℂ} (hZ : IsPosSemidef Z)
    (hPZ : diagConjugate U (fun i => if p i then 1 else 0) * Z *
      diagConjugate U (fun i => if p i then 1 else 0) = Z)
    (htr : (diagConjugate U d * Z).trace.re = 0) :
    Z = 0 := by
  let Z' : Matrix n n ℂ := Uᴴ * Z * U
  have hZ' : IsPosSemidef Z' := hZ.conj U
  have htr' : ∑ i : n, d i * (Z' i i).re = 0 := by
    have htrC : (diagConjugate U d * Z).trace = ∑ i : n, (d i : ℂ) * Z' i i := by
      calc
        (diagConjugate U d * Z).trace
            = (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ * Z).trace := rfl
        _ = (Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * Z * U)).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U _]
          simp only [Matrix.mul_assoc]
        _ = ∑ i : n, (d i : ℂ) * Z' i i := by
          simp [Z', Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
    have hre := congrArg Complex.re htrC
    rw [htr, Complex.re_sum] at hre
    calc
      ∑ i : n, d i * (Z' i i).re = ∑ i : n, ((d i : ℂ) * Z' i i).re := by
        refine Finset.sum_congr rfl fun i _ => by simp
      _ = 0 := hre.symm
  have hdiag_zero : ∀ i : n, p i → (Z' i i).re = 0 := by
    intro i hi
    have hterm : d i * (Z' i i).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hd j) (hZ'.diag_nonneg j)).mp
        htr' i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hp i hi))
  have hZ'_proj : Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) * Z' *
      Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) = Z' := by
    let P := diagConjugate U (fun i => if p i then 1 else 0)
    have hPconj : Uᴴ * P * U = Matrix.diagonal (fun i => ((if p i then (1 : ℝ) else 0 : ℝ) : ℂ)) :=
      diagConjugate_conj_unitary hU _
    have hD_eq : (Matrix.diagonal fun i => if p i then (1 : ℂ) else 0) =
        Matrix.diagonal (fun i => ((if p i then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases hpj : p i <;> simp [hpj]
      · simp [hij]
    rw [hD_eq, ← hPconj]
    calc
      (Uᴴ * P * U) * Z' * (Uᴴ * P * U)
          = Uᴴ * (P * (U * Uᴴ) * Z * (U * Uᴴ) * P) * U := by
            simp only [Z', Matrix.mul_assoc]
      _ = Uᴴ * (P * Z * P) * U := by rw [hU.2, Matrix.mul_one, Matrix.mul_one]
      _ = Z' := by rw [hPZ]
  have hZ'_zero : Z' = 0 := by
    ext i j
    by_cases hi : p i
    · exact (hZ'.apply_eq_zero_of_diag_zero (hdiag_zero i hi) j).1
    · have hij := congrFun (congrFun hZ'_proj i) j
      simp [Matrix.mul_apply, Matrix.diagonal_apply, hi] at hij
      exact hij.symm
  calc
    Z = 1 * Z * 1 := by simp
    _ = (U * Uᴴ) * Z * (U * Uᴴ) := by rw [hU.2]
    _ = U * Z' * Uᴴ := by simp only [Z', Matrix.mul_assoc]
    _ = U * 0 * Uᴴ := by rw [hZ'_zero]
    _ = 0 := by simp

theorem diagConjugate_proj_range_eq_span (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (p : n → Prop) [DecidablePred p] :
    LinearMap.range (diagConjugate (basisUnitary b) (fun i => if p i then 1 else 0)).toEuclideanLin =
      Submodule.span ℂ (Set.range fun i : {i // p i} => b i.1) := by
  let P := diagConjugate (basisUnitary b) (fun i => if p i then 1 else 0)
  have hP_apply : ∀ i : n, P.toEuclideanLin (b i) = if p i then b i else 0 := by
    intro i
    apply PiLp.ext
    intro j
    have hmul : P *ᵥ WithLp.ofLp (b i) =
        (if p i then (1 : ℂ) else 0) • WithLp.ofLp (b i) := by
      have h := diagConjugate_basis_mulVec b (fun i => if p i then 1 else 0) i
      by_cases hpi : p i
      · simpa [P, hpi] using h
      · simpa [P, hpi] using h
    have hval := congrFun hmul j
    change (P *ᵥ WithLp.ofLp (b i)) j = WithLp.ofLp (if p i then b i else 0) j
    rw [hval]
    split_ifs <;> simp
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    rw [← b.sum_repr' x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    have hPi : P.toEuclideanLin (b i) ∈ Submodule.span ℂ (Set.range fun i : {i // p i} => b i.1) := by
      rw [hP_apply i]
      split_ifs with hi
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ hPi
  · rw [Submodule.span_le]
    rintro y ⟨⟨i, hi⟩, rfl⟩
    refine ⟨b i, ?_⟩
    change P.toEuclideanLin (b i) = b i
    rw [hP_apply i, if_pos hi]

theorem diagConjugate_proj_finrank (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (p : n → Prop) [DecidablePred p] :
    Module.finrank ℂ
      (LinearMap.range (diagConjugate (basisUnitary b) (fun i => if p i then 1 else 0)).toEuclideanLin) =
      (Finset.univ.filter p).card := by
  rw [diagConjugate_proj_range_eq_span b p]
  have hli : LinearIndependent ℂ (fun i : {i // p i} => b i.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_subtype]

theorem diagConjugate_proj_trace_re (U : Matrix n n ℂ) (hU : IsUnitary U)
    (p : n → Prop) [DecidablePred p] :
    (diagConjugate U (fun i => if p i then 1 else 0)).trace.re = ((Finset.univ.filter p).card : ℝ) := by
  rw [diagConjugate_trace hU, Complex.re_sum]
  simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero, Complex.one_re, Complex.zero_re]
  simp [Finset.sum_boole]

/-! ## Section 3: Midpoint Support, Heisenberg Duals, & Multiplicative Domain -/

/-- Equal-weight midpoint mixture `(1/2) ρ + (1/2) σ`. -/
noncomputable def midpointDensity (ρ σ : DensityState n) : DensityState n :=
  DensityState.mix (κ := Bool) (fun _ => 1 / 2) (fun _ => by norm_num)
    (by norm_num [Fintype.sum_bool]) (fun b => if b then σ else ρ)

theorem midpointDensity_mat (ρ σ : DensityState n) :
    (midpointDensity ρ σ).mat = (1 / 2 : ℂ) • ρ.mat + (1 / 2 : ℂ) • σ.mat := by
  dsimp only [midpointDensity, DensityState.mix]
  rw [Fintype.sum_bool, add_comm]
  norm_num only [if_true, if_false, Bool.false_eq_true, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

theorem midpointDensity_sub_left_psd (ρ σ : DensityState n) :
    IsPosSemidef ((2 : ℂ) • (midpointDensity ρ σ).mat - ρ.mat) := by
  have hEq : (2 : ℂ) • (midpointDensity ρ σ).mat - ρ.mat = σ.mat := by
    rw [midpointDensity_mat]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [hEq]
  exact σ.psd

theorem midpointDensity_sub_right_psd (ρ σ : DensityState n) :
    IsPosSemidef ((2 : ℂ) • (midpointDensity ρ σ).mat - σ.mat) := by
  have hEq : (2 : ℂ) • (midpointDensity ρ σ).mat - σ.mat = ρ.mat := by
    rw [midpointDensity_mat]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [hEq]
  exact ρ.psd

theorem midpointDensity_broadcast_marginals (Φ : KrausChannel ι n (n × n)) (ρ σ : DensityState n)
    (hρR : partialTraceRightDensity (Φ.applyDensity ρ) = ρ)
    (hρL : partialTraceLeftDensity (Φ.applyDensity ρ) = ρ)
    (hσR : partialTraceRightDensity (Φ.applyDensity σ) = σ)
    (hσL : partialTraceLeftDensity (Φ.applyDensity σ) = σ) :
    partialTraceRight (Φ.apply (midpointDensity ρ σ).mat) = (midpointDensity ρ σ).mat ∧
    partialTraceLeft (Φ.apply (midpointDensity ρ σ).mat) = (midpointDensity ρ σ).mat := by
  have hρR' : partialTraceRight (Φ.apply ρ.mat) = ρ.mat := congrArg DensityState.mat hρR
  have hρL' : partialTraceLeft (Φ.apply ρ.mat) = ρ.mat := congrArg DensityState.mat hρL
  have hσR' : partialTraceRight (Φ.apply σ.mat) = σ.mat := congrArg DensityState.mat hσR
  have hσL' : partialTraceLeft (Φ.apply σ.mat) = σ.mat := congrArg DensityState.mat hσL
  rw [midpointDensity_mat, Φ.apply_add, Φ.apply_smul, Φ.apply_smul]
  constructor
  · rw [partialTraceRight_add, partialTraceRight_smul, partialTraceRight_smul, hρR', hσR']
  · rw [partialTraceLeft_add, partialTraceLeft_smul, partialTraceLeft_smul, hρL', hσL']

/-- Left-marginal Heisenberg dual `T₁ A := Φᴴ(A ⊗ₖ 1)`. -/
noncomputable def heisenbergLeft (Φ : KrausChannel ι n (n × n)) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  Φ.adjoint (A ⊗ₖ (1 : Matrix n n ℂ))

/-- Right-marginal Heisenberg dual `T₂ B := Φᴴ(1 ⊗ₖ B)`. -/
noncomputable def heisenbergRight (Φ : KrausChannel ι n (n × n)) (B : Matrix n n ℂ) : Matrix n n ℂ :=
  Φ.adjoint ((1 : Matrix n n ℂ) ⊗ₖ B)

theorem heisenbergLeft_one (Φ : KrausChannel ι n (n × n)) :
    heisenbergLeft Φ 1 = 1 := by
  rw [heisenbergLeft, Matrix.one_kronecker_one, Φ.adjoint_one]

theorem heisenbergRight_one (Φ : KrausChannel ι n (n × n)) :
    heisenbergRight Φ 1 = 1 := by
  rw [heisenbergRight, Matrix.one_kronecker_one, Φ.adjoint_one]

theorem heisenbergLeft_sub (Φ : KrausChannel ι n (n × n)) (A B : Matrix n n ℂ) :
    heisenbergLeft Φ (A - B) = heisenbergLeft Φ A - heisenbergLeft Φ B := by
  simp only [heisenbergLeft, KrausChannel.adjoint]
  have hsub : (A - B) ⊗ₖ (1 : Matrix n n ℂ) = A ⊗ₖ 1 - B ⊗ₖ 1 := by
    ext ⟨i, j⟩ ⟨i', j'⟩; simp; ring
  rw [hsub]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem heisenbergRight_sub (Φ : KrausChannel ι n (n × n)) (A B : Matrix n n ℂ) :
    heisenbergRight Φ (A - B) = heisenbergRight Φ A - heisenbergRight Φ B := by
  simp only [heisenbergRight, KrausChannel.adjoint]
  have hsub : (1 : Matrix n n ℂ) ⊗ₖ (A - B) = 1 ⊗ₖ A - 1 ⊗ₖ B := by
    ext ⟨i, j⟩ ⟨i', j'⟩; simp; ring
  rw [hsub]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem heisenbergLeft_psd (Φ : KrausChannel ι n (n × n)) {A : Matrix n n ℂ}
    (hA : IsPosSemidef A) : IsPosSemidef (heisenbergLeft Φ A) :=
  Φ.adjoint_psd (hA.kronecker isPosSemidef_one)

theorem heisenbergRight_psd (Φ : KrausChannel ι n (n × n)) {B : Matrix n n ℂ}
    (hB : IsPosSemidef B) : IsPosSemidef (heisenbergRight Φ B) :=
  Φ.adjoint_psd (isPosSemidef_one.kronecker hB)

theorem trace_mul_kronecker_one (M : Matrix (n × n) (n × n) ℂ) (A : Matrix n n ℂ) :
    (M * (A ⊗ₖ (1 : Matrix n n ℂ))).trace = (partialTraceRight M * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, partialTraceRight, Matrix.of_apply]
  calc
    ∑ i : n, ∑ j : n, ∑ i' : n, ∑ j' : n, M (i, j) (i', j') * (A i' i * (if j' = j then (1 : ℂ) else 0))
        = ∑ i : n, ∑ j : n, ∑ i' : n, M (i, j) (i', j) * A i' i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
    _ = ∑ i : n, ∑ i' : n, (∑ j : n, M (i, j) (i', j)) * A i' i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_mul]

theorem trace_mul_one_kronecker (M : Matrix (n × n) (n × n) ℂ) (B : Matrix n n ℂ) :
    (M * ((1 : Matrix n n ℂ) ⊗ₖ B)).trace = (partialTraceLeft M * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, partialTraceLeft, Matrix.of_apply]
  calc
    ∑ i : n, ∑ j : n, ∑ i' : n, ∑ j' : n, M (i, j) (i', j') * ((if i' = i then (1 : ℂ) else 0) * B j' j)
        = ∑ i : n, ∑ j : n, ∑ j' : n, M (i, j) (i, j') * B j' j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro i' _ hi'; simp [hi']
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
    _ = ∑ j : n, ∑ j' : n, (∑ i : n, M (i, j) (i, j')) * B j' j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ => by rw [Finset.sum_mul]

theorem trace_mul_heisenbergLeft (Φ : KrausChannel ι n (n × n)) {X : Matrix n n ℂ}
    (hMarg : partialTraceRight (Φ.apply X) = X) (A : Matrix n n ℂ) :
    (X * heisenbergLeft Φ A).trace = (X * A).trace := by
  rw [heisenbergLeft, Φ.trace_mul_adjoint_eq, trace_mul_kronecker_one, hMarg]

theorem trace_mul_heisenbergRight (Φ : KrausChannel ι n (n × n)) {X : Matrix n n ℂ}
    (hMarg : partialTraceLeft (Φ.apply X) = X) (B : Matrix n n ℂ) :
    (X * heisenbergRight Φ B).trace = (X * B).trace := by
  rw [heisenbergRight, Φ.trace_mul_adjoint_eq, trace_mul_one_kronecker, hMarg]

omit [DecidableEq n] in
theorem trace_mul_conj_idem {A Q X : Matrix n n ℂ} :
    (A * (Q * X * Q)).trace = ((Q * A * Q) * X).trace := by
  calc
    (A * (Q * X * Q)).trace = ((A * Q) * (X * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = ((X * Q) * (A * Q)).trace := Matrix.trace_mul_comm _ _
    _ = (X * (Q * A * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Q * A * Q) * X).trace := Matrix.trace_mul_comm _ _

theorem support_mul_of_dominated {U : Matrix n n ℂ} (hU : IsUnitary U)
    {μ : n → ℝ} (hμ : ∀ i, 0 ≤ μ i) {X : Matrix n n ℂ}
    (hX : IsPosSemidef X)
    (hDom : IsPosSemidef ((2 : ℂ) • diagConjugate U μ - X)) :
    let Q := diagConjugate U (fun i => if 0 < μ i then 1 else 0)
    Q * X = X ∧ X * Q = X ∧ Q * X * Q = X := by
  intro Q
  let Qperp := diagConjugate U (fun i => if 0 < μ i then 0 else 1)
  have hQperp_eq : 1 - Q = Qperp := by
    rw [← diagConjugate_one hU, diagConjugate_sub]
    congr 1; ext i; split_ifs <;> ring
  have hQperp_herm : IsHermitian Qperp := diagConjugate_isHermitian U _
  have hQ_herm : IsHermitian Q := diagConjugate_isHermitian U _
  have hQperp_ω : Qperp * diagConjugate U μ = 0 := by
    rw [diagConjugate_mul hU]
    have h0 : (fun i => (if 0 < μ i then (0 : ℝ) else 1) * μ i) = fun _ => 0 := by
      ext i
      by_cases hi : 0 < μ i
      · simp [hi]
      · have hle : μ i ≤ 0 := not_lt.mp hi
        have heq : μ i = 0 := le_antisymm hle (hμ i)
        simp [heq]
    rw [h0]
    simp [diagConjugate]
  have hsum_zero : Qperp * X * Qperp + Qperp * ((2 : ℂ) • diagConjugate U μ - X) * Qperp = 0 := by
    calc
      Qperp * X * Qperp + Qperp * ((2 : ℂ) • diagConjugate U μ - X) * Qperp
          = Qperp * (X + ((2 : ℂ) • diagConjugate U μ - X)) * Qperp := by
            simp only [Matrix.mul_add, Matrix.add_mul]
      _ = Qperp * ((2 : ℂ) • diagConjugate U μ) * Qperp := by
            congr 2; ext i j; simp
      _ = (2 : ℂ) • (Qperp * diagConjugate U μ) * Qperp := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by rw [hQperp_ω]; simp
  have hP1 : IsPosSemidef (Qperp * X * Qperp) := by
    simpa only [hQperp_herm.eq] using hX.conj_right Qperp
  have hP2 : IsPosSemidef (Qperp * ((2 : ℂ) • diagConjugate U μ - X) * Qperp) := by
    simpa only [hQperp_herm.eq] using hDom.conj_right Qperp
  have htr_zero : (Qperp * X * Qperp).trace.re +
      (Qperp * ((2 : ℂ) • diagConjugate U μ - X) * Qperp).trace.re = 0 := by
    rw [← Complex.add_re, ← Matrix.trace_add, hsum_zero]
    simp
  have hP1_tr : (Qperp * X * Qperp).trace.re = 0 := by
    linarith [hP1.trace_nonneg, hP2.trace_nonneg]
  have hP1_zero : Qperp * X * Qperp = 0 := hP1.trace_eq_zero_iff.mp hP1_tr
  have hXQperp : X * Qperp = 0 := by
    ext i j
    have hmul : X *ᵥ (Qperp *ᵥ Pi.single j (1 : ℂ)) = 0 := by
      apply IsPosSemidef.mulVec_eq_zero_of_quadForm_eq_zero hX
      have hq : star (Qperp *ᵥ Pi.single j (1 : ℂ)) ⬝ᵥ (X *ᵥ (Qperp *ᵥ Pi.single j (1 : ℂ))) =
          star (Pi.single j (1 : ℂ)) ⬝ᵥ ((Qperp * X * Qperp) *ᵥ Pi.single j (1 : ℂ)) := by
        have h := quadForm_conj Qperp X (Pi.single j (1 : ℂ))
        simpa only [hQperp_herm.eq] using h.symm
      rw [hq, hP1_zero]
      simp
    have hj := congrFun hmul i
    simpa [Matrix.mulVec_mulVec, Matrix.mulVec_single] using hj
  have hXQ : X * Q = X := by
    have hsub : X - X * Q = 0 := by
      calc
        X - X * Q = X * (1 - Q) := by rw [Matrix.mul_sub, Matrix.mul_one]
        _ = X * Qperp := by rw [hQperp_eq]
        _ = 0 := hXQperp
    exact (sub_eq_zero.mp hsub).symm
  have hQX : Q * X = X := by
    calc
      Q * X = Qᴴ * Xᴴ := by rw [hQ_herm.eq, hX.1.eq]
      _ = (X * Q)ᴴ := (Matrix.conjTranspose_mul X Q).symm
      _ = Xᴴ := by rw [hXQ]
      _ = X := hX.1.eq
  exact ⟨hQX, hXQ, by rw [hQX, hXQ]⟩

theorem heisenberg_support_fixed (Φ : KrausChannel ι n (n × n)) {ω : Matrix n n ℂ}
    {U : Matrix n n ℂ} (hU : IsUnitary U) {μ : n → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hω : ω = diagConjugate U μ)
    (hMargR : partialTraceRight (Φ.apply ω) = ω)
    (hMargL : partialTraceLeft (Φ.apply ω) = ω) :
    let Q := diagConjugate U (fun i => if 0 < μ i then 1 else 0)
    Q * heisenbergLeft Φ Q * Q = Q ∧ Q * heisenbergRight Φ Q * Q = Q := by
  intro Q
  have hQ_herm : IsHermitian Q := diagConjugate_isHermitian U _
  have hQ_idem : Q * Q = Q := by
    rw [diagConjugate_mul hU]
    congr 1; ext i; split_ifs <;> ring
  have hQ_ω : ω * Q = ω := by
    rw [hω, diagConjugate_mul hU]
    congr 1; ext i
    by_cases hi : 0 < μ i
    · simp [hi]
    · have h0 : μ i = 0 := le_antisymm (not_lt.mp hi) (hμ i)
      simp [h0]
  have hQω : Q * ω = ω := by
    rw [hω, diagConjugate_mul hU]
    congr 1; ext i
    by_cases hi : 0 < μ i
    · simp [hi]
    · have h0 : μ i = 0 := le_antisymm (not_lt.mp hi) (hμ i)
      simp [h0]
  have h1Q_psd : IsPosSemidef (1 - Q) := by
    rw [← diagConjugate_one hU, diagConjugate_sub]
    exact diagConjugate_psd U fun i => by split_ifs <;> norm_num
  have hL_zero : Q - Q * heisenbergLeft Φ Q * Q = 0 := by
    let Z := Q - Q * heisenbergLeft Φ Q * Q
    have hZ_eq : Z = Q * heisenbergLeft Φ (1 - Q) * Q := by
      dsimp only [Z]
      rw [heisenbergLeft_sub, heisenbergLeft_one, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hQ_idem]
    have hZ_psd : IsPosSemidef Z := by
      rw [hZ_eq]
      simpa only [hQ_herm.eq] using (heisenbergLeft_psd Φ h1Q_psd).conj_right Q
    have hQZ : Q * Z * Q = Z := by
      dsimp only [Z]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hQ_idem]
      rw [← Matrix.mul_assoc Q Q, hQ_idem]
    have htr : (diagConjugate U μ * Z).trace.re = 0 := by
      rw [← hω]
      have htrC : (ω * Z).trace = 0 := by
        calc
          (ω * Z).trace = (ω * (Q * heisenbergLeft Φ (1 - Q) * Q)).trace := by rw [hZ_eq]
          _ = ((Q * ω * Q) * heisenbergLeft Φ (1 - Q)).trace := trace_mul_conj_idem
          _ = (ω * heisenbergLeft Φ (1 - Q)).trace := by rw [hQω, hQ_ω]
          _ = (ω * (1 - Q)).trace := trace_mul_heisenbergLeft Φ hMargR (1 - Q)
          _ = (ω - ω * Q).trace := by rw [Matrix.mul_sub, Matrix.mul_one]
          _ = 0 := by rw [hQ_ω, sub_self, Matrix.trace_zero]
      rw [htrC]; simp
    exact diagConjugate_eq_zero_of_psd_trace_zero hU hμ (fun _ hi => hi) hZ_psd hQZ htr
  have hR_zero : Q - Q * heisenbergRight Φ Q * Q = 0 := by
    let Z := Q - Q * heisenbergRight Φ Q * Q
    have hZ_eq : Z = Q * heisenbergRight Φ (1 - Q) * Q := by
      dsimp only [Z]
      rw [heisenbergRight_sub, heisenbergRight_one, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hQ_idem]
    have hZ_psd : IsPosSemidef Z := by
      rw [hZ_eq]
      simpa only [hQ_herm.eq] using (heisenbergRight_psd Φ h1Q_psd).conj_right Q
    have hQZ : Q * Z * Q = Z := by
      dsimp only [Z]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hQ_idem]
      rw [← Matrix.mul_assoc Q Q, hQ_idem]
    have htr : (diagConjugate U μ * Z).trace.re = 0 := by
      rw [← hω]
      have htrC : (ω * Z).trace = 0 := by
        calc
          (ω * Z).trace = (ω * (Q * heisenbergRight Φ (1 - Q) * Q)).trace := by rw [hZ_eq]
          _ = ((Q * ω * Q) * heisenbergRight Φ (1 - Q)).trace := trace_mul_conj_idem
          _ = (ω * heisenbergRight Φ (1 - Q)).trace := by rw [hQω, hQ_ω]
          _ = (ω * (1 - Q)).trace := trace_mul_heisenbergRight Φ hMargL (1 - Q)
          _ = (ω - ω * Q).trace := by rw [Matrix.mul_sub, Matrix.mul_one]
          _ = 0 := by rw [hQ_ω, sub_self, Matrix.trace_zero]
      rw [htrC]; simp
    exact diagConjugate_eq_zero_of_psd_trace_zero hU hμ (fun _ hi => hi) hZ_psd hQZ htr
  exact ⟨(sub_eq_zero.mp hL_zero).symm, (sub_eq_zero.mp hR_zero).symm⟩

theorem eq_zero_of_conjTranspose_mul_self_eq_zero {m k : Type*} [Fintype m] [Fintype k]
    {M : Matrix m k ℂ} (hM : Mᴴ * M = 0) : M = 0 := by
  have htr : (Mᴴ * M).trace.re = 0 := by rw [hM]; simp
  rw [Matrix.trace, Complex.re_sum] at htr
  have hdiag : ∀ j : k, (∑ i : m, ((M i j).re ^ 2 + (M i j).im ^ 2)) = 0 := by
    intro j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => by
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      change 0 ≤ ((starRingEnd ℂ) (M i c) * M i c).re
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [mul_self_nonneg (M i c).re, mul_self_nonneg (M i c).im]).mp htr j (Finset.mem_univ j)
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at hj
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (M i j).re ^ 2 + (M i j).im ^ 2 = ((starRingEnd ℂ) (M i j) * M i j).re
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  ext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)).mp (hdiag j) i (Finset.mem_univ i)
  have hre : (M i j).re = 0 := by nlinarith [sq_nonneg (M i j).re, sq_nonneg (M i j).im]
  have him : (M i j).im = 0 := by nlinarith [sq_nonneg (M i j).re, sq_nonneg (M i j).im]
  exact Complex.ext hre him

theorem kraus_intertwine_of_fixed_heisenbergLeft (Φ : KrausChannel ι n (n × n))
    {ω : Matrix n n ℂ} {U : Matrix n n ℂ} (hU : IsUnitary U) {μ : n → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hω : ω = diagConjugate U μ) (hMargR : partialTraceRight (Φ.apply ω) = ω)
    {A : Matrix n n ℂ} (hA : IsHermitian A)
    (hQA : diagConjugate U (fun i => if 0 < μ i then 1 else 0) * A *
      diagConjugate U (fun i => if 0 < μ i then 1 else 0) = A)
    (hTA : diagConjugate U (fun i => if 0 < μ i then 1 else 0) * heisenbergLeft Φ A *
      diagConjugate U (fun i => if 0 < μ i then 1 else 0) = A) :
    ∀ k : ι,
      (A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k *
        diagConjugate U (fun i => if 0 < μ i then 1 else 0) = Φ.kraus k * A := by
  let Q := diagConjugate U (fun i => if 0 < μ i then 1 else 0)
  have hQ_herm : IsHermitian Q := diagConjugate_isHermitian U _
  have hQ_idem : Q * Q = Q := by
    rw [diagConjugate_mul hU]; congr 1; ext i; split_ifs <;> ring
  have hQA_left : Q * A = A := by
    calc Q * A = Q * (Q * A * Q) := by rw [hQA]
      _ = (Q * Q) * A * Q := by simp only [Matrix.mul_assoc]
      _ = Q * A * Q := by rw [hQ_idem]
      _ = A := hQA
  have hAQ_right : A * Q = A := by
    calc A * Q = (Q * A * Q) * Q := by rw [hQA]
      _ = Q * A * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * A * Q := by rw [hQ_idem]
      _ = A := hQA
  have hQ_ω : ω * Q = ω := by
    rw [hω, diagConjugate_mul hU]; congr 1; ext i
    by_cases hi : 0 < μ i
    · simp [hi]
    · have h0 : μ i = 0 := le_antisymm (not_lt.mp hi) (hμ i); simp [h0]
  have hQω : Q * ω = ω := by
    rw [hω, diagConjugate_mul hU]; congr 1; ext i
    by_cases hi : 0 < μ i
    · simp [hi]
    · have h0 : μ i = 0 := le_antisymm (not_lt.mp hi) (hμ i); simp [h0]
  let D : ι → Matrix (n × n) n ℂ := fun k => (A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * Q - Φ.kraus k * A
  have hA1_herm : IsHermitian (A ⊗ₖ (1 : Matrix n n ℂ)) := isHermitian_kronecker hA isHermitian_one
  have hsum_D : ∑ k : ι, (D k)ᴴ * D k = Q * heisenbergLeft Φ (A * A) * Q - A * A := by
    have hterm : ∀ k : ι, (D k)ᴴ * D k =
        Q * (Φ.kraus k)ᴴ * ((A * A) ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * Q -
        Q * (Φ.kraus k)ᴴ * (A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * A -
        A * (Φ.kraus k)ᴴ * (A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * Q +
        A * (Φ.kraus k)ᴴ * Φ.kraus k * A := by
      intro k
      dsimp only [D]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hQ_herm.eq, hA1_herm.eq, hA.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub]
      have hsq : (A ⊗ₖ (1 : Matrix n n ℂ)) * (A ⊗ₖ (1 : Matrix n n ℂ)) = (A * A) ⊗ₖ 1 := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      have hsq' : (A ⊗ₖ (1 : Matrix n n ℂ)) * ((A ⊗ₖ (1 : Matrix n n ℂ)) * (Φ.kraus k * Q)) =
          ((A * A) ⊗ₖ (1 : Matrix n n ℂ)) * (Φ.kraus k * Q) := by
        rw [← Matrix.mul_assoc, hsq]
      rw [hsq']
      rw [← sub_add]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : ∑ k : ι, Q * (Φ.kraus k)ᴴ * ((A * A) ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * Q =
        Q * heisenbergLeft Φ (A * A) * Q := by
      simp only [heisenbergLeft, KrausChannel.adjoint, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    have s2 : ∑ k : ι, Q * (Φ.kraus k)ᴴ * (A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * A = A * A := by
      have h : ∑ k : ι, Q * (Φ.kraus k)ᴴ * (A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * A =
          (Q * heisenbergLeft Φ A * Q) * A := by
        simp only [heisenbergLeft, KrausChannel.adjoint, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 3
        calc Φ.kraus k * A = Φ.kraus k * (Q * A) := by rw [hQA_left]
          _ = Φ.kraus k * (Q * A) := rfl
      rw [h, hTA]
    have s3 : ∑ k : ι, A * (Φ.kraus k)ᴴ * (A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * Q = A * A := by
      have h : ∑ k : ι, A * (Φ.kraus k)ᴴ * (A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * Q =
          A * (Q * heisenbergLeft Φ A * Q) := by
        simp only [heisenbergLeft, KrausChannel.adjoint, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc A * ((Φ.kraus k)ᴴ * ((A ⊗ₖ 1) * (Φ.kraus k * Q)))
            = (A * Q) * ((Φ.kraus k)ᴴ * ((A ⊗ₖ 1) * (Φ.kraus k * Q))) := by rw [hAQ_right]
          _ = A * (Q * ((Φ.kraus k)ᴴ * ((A ⊗ₖ 1) * (Φ.kraus k * Q)))) := by simp only [Matrix.mul_assoc]
      rw [h, hTA]
    have s4 : ∑ k : ι, A * (Φ.kraus k)ᴴ * Φ.kraus k * A = A * A := by
      calc
        ∑ k : ι, A * (Φ.kraus k)ᴴ * Φ.kraus k * A
            = A * (∑ k : ι, (Φ.kraus k)ᴴ * Φ.kraus k) * A := by
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        _ = A * A := by rw [Φ.tp, Matrix.mul_one]
    rw [s1, s2, s3, s4]
    rw [sub_add_cancel]
  have htr_sum : (∑ k : ι, (ω * (Q * ((D k)ᴴ * D k) * Q)).trace.re) = 0 := by
    have htrC : (∑ k : ι, (ω * (Q * ((D k)ᴴ * D k) * Q)).trace) = 0 := by
      have hcomm : ∀ k : ι, (ω * (Q * ((D k)ᴴ * D k) * Q)).trace = (ω * ((D k)ᴴ * D k)).trace := by
        intro k
        calc
          (ω * (Q * ((D k)ᴴ * D k) * Q)).trace
              = ((Q * ω * Q) * ((D k)ᴴ * D k)).trace := trace_mul_conj_idem
          _ = (ω * ((D k)ᴴ * D k)).trace := by rw [hQω, hQ_ω]
      simp_rw [hcomm, ← Matrix.trace_sum, ← Matrix.mul_sum, hsum_D, Matrix.mul_sub, Matrix.trace_sub]
      have h1 : (ω * (Q * heisenbergLeft Φ (A * A) * Q)).trace = (ω * (A * A)).trace := by
        calc
          (ω * (Q * heisenbergLeft Φ (A * A) * Q)).trace
              = ((Q * ω * Q) * heisenbergLeft Φ (A * A)).trace := trace_mul_conj_idem
          _ = (ω * heisenbergLeft Φ (A * A)).trace := by rw [hQω, hQ_ω]
          _ = (ω * (A * A)).trace := trace_mul_heisenbergLeft Φ hMargR (A * A)
      rw [h1, sub_self]
    rw [← Complex.re_sum, htrC, Complex.zero_re]
  intro k
  have hZk_psd : IsPosSemidef (Q * ((D k)ᴴ * D k) * Q) := by
    simpa only [hQ_herm.eq] using (IsPosSemidef.gram (D k)).conj_right Q
  have htr_k : (diagConjugate U μ * (Q * ((D k)ᴴ * D k) * Q)).trace.re = 0 := by
    rw [← hω]
    refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ?_).mp htr_sum k (Finset.mem_univ k)
    have hω_psd : IsPosSemidef ω := by
      rw [hω]; exact diagConjugate_psd U hμ
    have hZj_psd : IsPosSemidef (Q * ((D j)ᴴ * D j) * Q) := by
      simpa only [hQ_herm.eq] using (IsPosSemidef.gram (D j)).conj_right Q
    exact hω_psd.trace_mul_nonneg hZj_psd
  have hQZk : Q * (Q * ((D k)ᴴ * D k) * Q) * Q = Q * ((D k)ᴴ * D k) * Q := by
    simp only [Matrix.mul_assoc, hQ_idem]
    rw [← Matrix.mul_assoc Q Q, hQ_idem]
  have hZk_zero := diagConjugate_eq_zero_of_psd_trace_zero hU hμ (fun _ hi => hi) hZk_psd hQZk htr_k
  have hMk_zero : (D k * Q)ᴴ * (D k * Q) = 0 := by
    calc
      (D k * Q)ᴴ * (D k * Q) = Q * ((D k)ᴴ * D k) * Q := by
        rw [Matrix.conjTranspose_mul, hQ_herm.eq]; simp only [Matrix.mul_assoc]
      _ = 0 := hZk_zero
  have hDkQ : D k * Q = 0 := eq_zero_of_conjTranspose_mul_self_eq_zero hMk_zero
  have hDkQ_exp : (A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * Q - Φ.kraus k * A = 0 := by
    calc
      (A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * Q - Φ.kraus k * A
          = ((A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * (Q * Q)) - Φ.kraus k * (A * Q) := by
            rw [hQ_idem, hAQ_right]
      _ = D k * Q := by simp only [D, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := hDkQ
  exact sub_eq_zero.mp hDkQ_exp

theorem kraus_intertwine_of_fixed_heisenbergRight (Φ : KrausChannel ι n (n × n))
    {ω : Matrix n n ℂ} {U : Matrix n n ℂ} (hU : IsUnitary U) {μ : n → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hω : ω = diagConjugate U μ) (hMargL : partialTraceLeft (Φ.apply ω) = ω)
    {B : Matrix n n ℂ} (hB : IsHermitian B)
    (hQB : diagConjugate U (fun i => if 0 < μ i then 1 else 0) * B *
      diagConjugate U (fun i => if 0 < μ i then 1 else 0) = B)
    (hTB : diagConjugate U (fun i => if 0 < μ i then 1 else 0) * heisenbergRight Φ B *
      diagConjugate U (fun i => if 0 < μ i then 1 else 0) = B) :
    ∀ k : ι,
      ((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k *
        diagConjugate U (fun i => if 0 < μ i then 1 else 0) = Φ.kraus k * B := by
  let Q := diagConjugate U (fun i => if 0 < μ i then 1 else 0)
  have hQ_herm : IsHermitian Q := diagConjugate_isHermitian U _
  have hQ_idem : Q * Q = Q := by
    rw [diagConjugate_mul hU]; congr 1; ext i; split_ifs <;> ring
  have hQB_left : Q * B = B := by
    calc Q * B = Q * (Q * B * Q) := by rw [hQB]
      _ = (Q * Q) * B * Q := by simp only [Matrix.mul_assoc]
      _ = Q * B * Q := by rw [hQ_idem]
      _ = B := hQB
  have hBQ_right : B * Q = B := by
    calc B * Q = (Q * B * Q) * Q := by rw [hQB]
      _ = Q * B * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * B * Q := by rw [hQ_idem]
      _ = B := hQB
  have hQ_ω : ω * Q = ω := by
    rw [hω, diagConjugate_mul hU]; congr 1; ext i
    by_cases hi : 0 < μ i
    · simp [hi]
    · have h0 : μ i = 0 := le_antisymm (not_lt.mp hi) (hμ i); simp [h0]
  have hQω : Q * ω = ω := by
    rw [hω, diagConjugate_mul hU]; congr 1; ext i
    by_cases hi : 0 < μ i
    · simp [hi]
    · have h0 : μ i = 0 := le_antisymm (not_lt.mp hi) (hμ i); simp [h0]
  let D : ι → Matrix (n × n) n ℂ := fun k => ((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k * Q - Φ.kraus k * B
  have h1B_herm : IsHermitian ((1 : Matrix n n ℂ) ⊗ₖ B) := isHermitian_kronecker isHermitian_one hB
  have hsum_D : ∑ k : ι, (D k)ᴴ * D k = Q * heisenbergRight Φ (B * B) * Q - B * B := by
    have hterm : ∀ k : ι, (D k)ᴴ * D k =
        Q * (Φ.kraus k)ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ (B * B)) * Φ.kraus k * Q -
        Q * (Φ.kraus k)ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k * B -
        B * (Φ.kraus k)ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k * Q +
        B * (Φ.kraus k)ᴴ * Φ.kraus k * B := by
      intro k
      dsimp only [D]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hQ_herm.eq, h1B_herm.eq, hB.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub]
      have hsq : ((1 : Matrix n n ℂ) ⊗ₖ B) * ((1 : Matrix n n ℂ) ⊗ₖ B) = 1 ⊗ₖ (B * B) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      have hsq' : ((1 : Matrix n n ℂ) ⊗ₖ B) * (((1 : Matrix n n ℂ) ⊗ₖ B) * (Φ.kraus k * Q)) =
          ((1 : Matrix n n ℂ) ⊗ₖ (B * B)) * (Φ.kraus k * Q) := by
        rw [← Matrix.mul_assoc, hsq]
      rw [hsq']
      rw [← sub_add]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : ∑ k : ι, Q * (Φ.kraus k)ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ (B * B)) * Φ.kraus k * Q =
        Q * heisenbergRight Φ (B * B) * Q := by
      simp only [heisenbergRight, KrausChannel.adjoint, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    have s2 : ∑ k : ι, Q * (Φ.kraus k)ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k * B = B * B := by
      have h : ∑ k : ι, Q * (Φ.kraus k)ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k * B =
          (Q * heisenbergRight Φ B * Q) * B := by
        simp only [heisenbergRight, KrausChannel.adjoint, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 3
        calc Φ.kraus k * B = Φ.kraus k * (Q * B) := by rw [hQB_left]
          _ = Φ.kraus k * (Q * B) := rfl
      rw [h, hTB]
    have s3 : ∑ k : ι, B * (Φ.kraus k)ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k * Q = B * B := by
      have h : ∑ k : ι, B * (Φ.kraus k)ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k * Q =
          B * (Q * heisenbergRight Φ B * Q) := by
        simp only [heisenbergRight, KrausChannel.adjoint, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc B * ((Φ.kraus k)ᴴ * (((1 : Matrix n n ℂ) ⊗ₖ B) * (Φ.kraus k * Q)))
            = (B * Q) * ((Φ.kraus k)ᴴ * (((1 : Matrix n n ℂ) ⊗ₖ B) * (Φ.kraus k * Q))) := by rw [hBQ_right]
          _ = B * (Q * ((Φ.kraus k)ᴴ * (((1 : Matrix n n ℂ) ⊗ₖ B) * (Φ.kraus k * Q)))) := by simp only [Matrix.mul_assoc]
      rw [h, hTB]
    have s4 : ∑ k : ι, B * (Φ.kraus k)ᴴ * Φ.kraus k * B = B * B := by
      calc
        ∑ k : ι, B * (Φ.kraus k)ᴴ * Φ.kraus k * B
            = B * (∑ k : ι, (Φ.kraus k)ᴴ * Φ.kraus k) * B := by
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        _ = B * B := by rw [Φ.tp, Matrix.mul_one]
    rw [s1, s2, s3, s4]
    rw [sub_add_cancel]
  have htr_sum : (∑ k : ι, (ω * (Q * ((D k)ᴴ * D k) * Q)).trace.re) = 0 := by
    have htrC : (∑ k : ι, (ω * (Q * ((D k)ᴴ * D k) * Q)).trace) = 0 := by
      have hcomm : ∀ k : ι, (ω * (Q * ((D k)ᴴ * D k) * Q)).trace = (ω * ((D k)ᴴ * D k)).trace := by
        intro k
        calc
          (ω * (Q * ((D k)ᴴ * D k) * Q)).trace
              = ((Q * ω * Q) * ((D k)ᴴ * D k)).trace := trace_mul_conj_idem
          _ = (ω * ((D k)ᴴ * D k)).trace := by rw [hQω, hQ_ω]
      simp_rw [hcomm, ← Matrix.trace_sum, ← Matrix.mul_sum, hsum_D, Matrix.mul_sub, Matrix.trace_sub]
      have h1 : (ω * (Q * heisenbergRight Φ (B * B) * Q)).trace = (ω * (B * B)).trace := by
        calc
          (ω * (Q * heisenbergRight Φ (B * B) * Q)).trace
              = ((Q * ω * Q) * heisenbergRight Φ (B * B)).trace := trace_mul_conj_idem
          _ = (ω * heisenbergRight Φ (B * B)).trace := by rw [hQω, hQ_ω]
          _ = (ω * (B * B)).trace := trace_mul_heisenbergRight Φ hMargL (B * B)
      rw [h1, sub_self]
    rw [← Complex.re_sum, htrC, Complex.zero_re]
  intro k
  have hZk_psd : IsPosSemidef (Q * ((D k)ᴴ * D k) * Q) := by
    simpa only [hQ_herm.eq] using (IsPosSemidef.gram (D k)).conj_right Q
  have htr_k : (diagConjugate U μ * (Q * ((D k)ᴴ * D k) * Q)).trace.re = 0 := by
    rw [← hω]
    refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ?_).mp htr_sum k (Finset.mem_univ k)
    have hω_psd : IsPosSemidef ω := by
      rw [hω]; exact diagConjugate_psd U hμ
    have hZj_psd : IsPosSemidef (Q * ((D j)ᴴ * D j) * Q) := by
      simpa only [hQ_herm.eq] using (IsPosSemidef.gram (D j)).conj_right Q
    exact hω_psd.trace_mul_nonneg hZj_psd
  have hQZk : Q * (Q * ((D k)ᴴ * D k) * Q) * Q = Q * ((D k)ᴴ * D k) * Q := by
    simp only [Matrix.mul_assoc, hQ_idem]
    rw [← Matrix.mul_assoc Q Q, hQ_idem]
  have hZk_zero := diagConjugate_eq_zero_of_psd_trace_zero hU hμ (fun _ hi => hi) hZk_psd hQZk htr_k
  have hMk_zero : (D k * Q)ᴴ * (D k * Q) = 0 := by
    calc
      (D k * Q)ᴴ * (D k * Q) = Q * ((D k)ᴴ * D k) * Q := by
        rw [Matrix.conjTranspose_mul, hQ_herm.eq]; simp only [Matrix.mul_assoc]
      _ = 0 := hZk_zero
  have hDkQ : D k * Q = 0 := eq_zero_of_conjTranspose_mul_self_eq_zero hMk_zero
  have hDkQ_exp : ((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k * Q - Φ.kraus k * B = 0 := by
    calc
      ((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k * Q - Φ.kraus k * B
          = (((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k * (Q * Q)) - Φ.kraus k * (B * Q) := by
            rw [hQ_idem, hBQ_right]
      _ = D k * Q := by simp only [D, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := hDkQ
  exact sub_eq_zero.mp hDkQ_exp

theorem commute_of_fixed_heisenberg (Φ : KrausChannel ι n (n × n))
    {ω : Matrix n n ℂ} {U : Matrix n n ℂ} (hU : IsUnitary U) {μ : n → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hω : ω = diagConjugate U μ)
    (hMargR : partialTraceRight (Φ.apply ω) = ω)
    (hMargL : partialTraceLeft (Φ.apply ω) = ω)
    {A B : Matrix n n ℂ} (hA : IsHermitian A) (hB : IsHermitian B)
    (hQA : diagConjugate U (fun i => if 0 < μ i then 1 else 0) * A *
      diagConjugate U (fun i => if 0 < μ i then 1 else 0) = A)
    (hQB : diagConjugate U (fun i => if 0 < μ i then 1 else 0) * B *
      diagConjugate U (fun i => if 0 < μ i then 1 else 0) = B)
    (hTA : diagConjugate U (fun i => if 0 < μ i then 1 else 0) * heisenbergLeft Φ A *
      diagConjugate U (fun i => if 0 < μ i then 1 else 0) = A)
    (hTB : diagConjugate U (fun i => if 0 < μ i then 1 else 0) * heisenbergRight Φ B *
      diagConjugate U (fun i => if 0 < μ i then 1 else 0) = B) :
    Commute A B := by
  let Q := diagConjugate U (fun i => if 0 < μ i then 1 else 0)
  have hQ_herm : IsHermitian Q := diagConjugate_isHermitian U _
  have hA1_herm : IsHermitian (A ⊗ₖ (1 : Matrix n n ℂ)) := isHermitian_kronecker hA isHermitian_one
  have h1B_herm : IsHermitian ((1 : Matrix n n ℂ) ⊗ₖ B) := isHermitian_kronecker isHermitian_one hB
  have hL := kraus_intertwine_of_fixed_heisenbergLeft Φ hU hμ hω hMargR hA hQA hTA
  have hR := kraus_intertwine_of_fixed_heisenbergRight Φ hU hμ hω hMargL hB hQB hTB
  have hL' : ∀ k : ι, Q * (Φ.kraus k)ᴴ * (A ⊗ₖ (1 : Matrix n n ℂ)) = A * (Φ.kraus k)ᴴ := by
    intro k
    have h := congrArg Matrix.conjTranspose (hL k)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ_herm.eq, hA1_herm.eq,
      Matrix.conjTranspose_mul, hA.eq, ← Matrix.mul_assoc] at h
    exact h
  have hR' : ∀ k : ι, Q * (Φ.kraus k)ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ B) = B * (Φ.kraus k)ᴴ := by
    intro k
    have h := congrArg Matrix.conjTranspose (hR k)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ_herm.eq, h1B_herm.eq,
      Matrix.conjTranspose_mul, hB.eq, ← Matrix.mul_assoc] at h
    exact h
  have hAB_comm : (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B) =
      ((1 : Matrix n n ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  change A * B = B * A
  calc
    A * B = A * (∑ k : ι, (Φ.kraus k)ᴴ * Φ.kraus k) * B := by rw [Φ.tp, Matrix.mul_one]
    _ = ∑ k : ι, (A * (Φ.kraus k)ᴴ) * (Φ.kraus k * B) := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = ∑ k : ι, (Q * (Φ.kraus k)ᴴ * (A ⊗ₖ (1 : Matrix n n ℂ))) *
          (((1 : Matrix n n ℂ) ⊗ₖ B) * Φ.kraus k * Q) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hL' k, hR k]
    _ = ∑ k : ι, (Q * (Φ.kraus k)ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ B)) *
          ((A ⊗ₖ (1 : Matrix n n ℂ)) * Φ.kraus k * Q) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (A ⊗ₖ 1), hAB_comm, Matrix.mul_assoc]
    _ = ∑ k : ι, (B * (Φ.kraus k)ᴴ) * (Φ.kraus k * A) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hR' k, hL k]
    _ = B * (∑ k : ι, (Φ.kraus k)ᴴ * Φ.kraus k) * A := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = B * A := by rw [Φ.tp, Matrix.mul_one]

/-! ## Section 4: Spectral Splits of `ρ - s • ω` & Barnum et al. (1996) Necessity -/

/-- Positive/negative spectral splitting of a Hermitian operator `H` inside a projection `Q`
when `H` has trivial kernel on `range Q`. -/
structure SpectralSplit {n : Type*} [Fintype n] [DecidableEq n]
    (Q H : Matrix n n ℂ) where
  Ppos : Matrix n n ℂ
  Pneg : Matrix n n ℂ
  Hpos : Matrix n n ℂ
  Hneg : Matrix n n ℂ
  Ppos_herm : IsHermitian Ppos
  Pneg_herm : IsHermitian Pneg
  Ppos_psd : IsPosSemidef Ppos
  Pneg_psd : IsPosSemidef Pneg
  Hpos_psd : IsPosSemidef Hpos
  Hneg_psd : IsPosSemidef Hneg
  Ppos_idem : Ppos * Ppos = Ppos
  Pneg_idem : Pneg * Pneg = Pneg
  Ppos_mul_Pneg : Ppos * Pneg = 0
  Pneg_mul_Ppos : Pneg * Ppos = 0
  sum_P : Ppos + Pneg = Q
  Q_mul_Ppos : Q * Ppos = Ppos
  Ppos_mul_Q : Ppos * Q = Ppos
  Q_mul_Pneg : Q * Pneg = Pneg
  Pneg_mul_Q : Pneg * Q = Pneg
  sub_H : Hpos - Hneg = H
  H_mul_Ppos : H * Ppos = Hpos
  Ppos_mul_H_Pneg : Ppos * H * Pneg = 0
  Ppos_H_Ppos : Ppos * H * Ppos = Hpos
  Pneg_H_Pneg : Pneg * H * Pneg = -Hneg
  Hpos_kill : ∀ Z, IsPosSemidef Z → Ppos * Z * Ppos = Z → (Hpos * Z).trace.re = 0 → Z = 0
  Hneg_kill : ∀ Z, IsPosSemidef Z → Pneg * Z * Pneg = Z → (Hneg * Z).trace.re = 0 → Z = 0

theorem diagConjugate_quadForm_re {U : Matrix n n ℂ} (f : n → ℝ)
    (v : n → ℂ) :
    let z := Uᴴ *ᵥ v
    (star v ⬝ᵥ (diagConjugate U f *ᵥ v)).re =
      ∑ i : n, f i * ((z i).re ^ 2 + (z i).im ^ 2) := by
  intro z
  have hq : star v ⬝ᵥ (diagConjugate U f *ᵥ v) =
      star z ⬝ᵥ (Matrix.diagonal (fun i => (f i : ℂ)) *ᵥ z) := by
    have h := quadForm_conj Uᴴ (Matrix.diagonal (fun i => (f i : ℂ))) v
    simpa only [diagConjugate, Matrix.conjTranspose_conjTranspose] using h
  rw [hq]
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hzz : (star (z i) * ((f i : ℂ) * z i)).re = f i * ((z i).re ^ 2 + (z i).im ^ 2) := by
    change ((starRingEnd ℂ) (z i) * ((f i : ℂ) * z i)).re = _
    simp [Complex.mul_re]
    ring
  exact hzz

theorem diagConjugate_quadForm_pos_of_proj {U : Matrix n n ℂ} (hU : IsUnitary U)
    (f : n → ℝ) (p : n → Prop) [DecidablePred p] (hf : ∀ i, p i → 0 < f i)
    {v : n → ℂ} (hv : v ≠ 0)
    (hPv : diagConjugate U (fun i => if p i then 1 else 0) *ᵥ v = v) :
    0 < (star v ⬝ᵥ (diagConjugate U f *ᵥ v)).re := by
  rw [diagConjugate_quadForm_re f v]
  let z := Uᴴ *ᵥ v
  have hz_ne : z ≠ 0 := hU.conjTranspose.mulVec_ne_zero hv
  have hz_proj : ∀ i, ¬ p i → z i = 0 := by
    intro i hpi
    have hdiag : Matrix.diagonal (fun j => ((if p j then (1 : ℝ) else 0 : ℝ) : ℂ)) *ᵥ z = z := by
      calc
        Matrix.diagonal (fun j => ((if p j then (1 : ℝ) else 0 : ℝ) : ℂ)) *ᵥ z
            = (Uᴴ * diagConjugate U (fun j => if p j then 1 else 0) * U) *ᵥ (Uᴴ *ᵥ v) := by
              rw [diagConjugate_conj_unitary hU]
        _ = Uᴴ *ᵥ (diagConjugate U (fun j => if p j then 1 else 0) *ᵥ ((U * Uᴴ) *ᵥ v)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᴴ *ᵥ v := by rw [hU.2, Matrix.one_mulVec, hPv]
    have hi := congrFun hdiag i
    rw [Matrix.mulVec_diagonal] at hi
    simpa [hpi] using hi.symm
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz_ne
  have hp₀ : p i₀ := by
    by_contra hnot
    exact hi₀ (hz_proj i₀ hnot)
  have hsq_pos : 0 < (z i₀).re ^ 2 + (z i₀).im ^ 2 := by
    have hri : (z i₀).re ≠ 0 ∨ (z i₀).im ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hi₀ (Complex.ext hboth.1 hboth.2)
    rcases hri with hr | hi
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, mul_pos (hf i₀ hp₀) hsq_pos⟩
  by_cases hpi : p i
  · exact mul_nonneg (le_of_lt (hf i hpi)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · have hz0 : (Uᴴ *ᵥ v) i = 0 := hz_proj i hpi
    rw [hz0]
    norm_num

theorem diagConjugate_quadForm_neg_of_proj {U : Matrix n n ℂ} (hU : IsUnitary U)
    (f : n → ℝ) (p : n → Prop) [DecidablePred p] (hf : ∀ i, p i → f i < 0)
    {v : n → ℂ} (hv : v ≠ 0)
    (hPv : diagConjugate U (fun i => if p i then 1 else 0) *ᵥ v = v) :
    (star v ⬝ᵥ (diagConjugate U f *ᵥ v)).re < 0 := by
  have hpos := diagConjugate_quadForm_pos_of_proj hU (fun i => -f i) p
    (fun i hi => neg_pos.mpr (hf i hi)) hv hPv
  have hneg : diagConjugate U (fun i => -f i) = -diagConjugate U f := by
    rw [← neg_one_smul ℂ (diagConjugate U f), ← Complex.ofReal_one, ← Complex.ofReal_neg,
      diagConjugate_smul]
    congr 1; ext i; ring
  rw [hneg, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re] at hpos
  linarith

theorem exists_spectralSplit {Q M ωSqrt ωInvSqrt ρMat ωMat : Matrix n n ℂ}
    (bM : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (qM mM : n → ℝ)
    (hqM : ∀ i, qM i = 0 ∨ qM i = 1)
    (hQ_eq : Q = diagConjugate (basisUnitary bM) qM)
    (hM_eq : M = diagConjugate (basisUnitary bM) mM)
    (hQ_herm : IsHermitian Q) (hQ_idem : Q * Q = Q)
    (hωInv_herm : IsHermitian ωInvSqrt)
    (hωSqrt_sq : ωSqrt * ωSqrt = ωMat)
    (hωInv_sqrt : ωInvSqrt * ωSqrt = Q) (hωSqrt_inv : ωSqrt * ωInvSqrt = Q)
    (hQ_ωSqrt : Q * ωSqrt = ωSqrt)
    (hQ_ωInv : Q * ωInvSqrt = ωInvSqrt)
    (hQ_ρ : Q * ρMat = ρMat) (hρ_Q : ρMat * Q = ρMat)
    (hQ_ω : Q * ωMat = ωMat) (hω_Q : ωMat * Q = ωMat)
    (hQM : Q * M = M)
    (hρ_eq : ωSqrt * M * ωSqrt = ρMat)
    (hρ_herm : IsHermitian ρMat) (hω_herm : IsHermitian ωMat)
    (s : ℝ) (hs : ∀ i, qM i = 1 → mM i ≠ s) :
    ∃ sp : SpectralSplit Q (ρMat - (s : ℂ) • ωMat),
      sp.Ppos.trace.re = ((Finset.univ.filter fun i => qM i = 1 ∧ s < mM i).card : ℝ) := by
  classical
  let H : Matrix n n ℂ := ρMat - (s : ℂ) • ωMat
  have hH_herm : IsHermitian H := hρ_herm.sub (hω_herm.smul_real s)
  have hQH : Q * H = H := by
    simp only [H, Matrix.mul_sub, Matrix.mul_smul, hQ_ρ, hQ_ω]
  have hHQ : H * Q = H := by
    simp only [H, Matrix.sub_mul, Matrix.smul_mul, hρ_Q, hω_Q]
  have hQH_comm : Commute Q H := hQH.trans hHQ.symm
  obtain ⟨bH, qH, hH, hbH⟩ := commuting_hermitian_joint_basis hQ_herm hH_herm hQH_comm
  let UH := basisUnitary bH
  have hUH : IsUnitary UH := basisUnitary_isUnitary bH
  let UM := basisUnitary bM
  have hUM : IsUnitary UM := basisUnitary_isUnitary bM
  have hQ_UH : Q = diagConjugate UH qH :=
    diagConjugate_eq_of_eigenvectors bH qH (fun k => (hbH k).1)
  have hH_UH : H = diagConjugate UH hH :=
    diagConjugate_eq_of_eigenvectors bH hH (fun k => (hbH k).2)
  have hqH01 : ∀ i, qH i = 0 ∨ qH i = 1 := by
    intro i
    let v := WithLp.ofLp (bH i)
    have hv : star v ⬝ᵥ v = 1 := basis_vector_normalized bH i
    have h1 : Q *ᵥ (Q *ᵥ v) = (qH i * qH i : ℂ) • v := by
      rw [(hbH i).1, Matrix.mulVec_smul, (hbH i).1, smul_smul, ← Complex.ofReal_mul]
    have h2 : Q *ᵥ (Q *ᵥ v) = (qH i : ℂ) • v := by
      rw [Matrix.mulVec_mulVec, hQ_idem, (hbH i).1]
    have heq : (qH i * qH i : ℂ) = (qH i : ℂ) := by
      calc
        (qH i * qH i : ℂ) = (qH i * qH i : ℂ) * (star v ⬝ᵥ v) := by rw [hv, mul_one]
        _ = star v ⬝ᵥ ((qH i * qH i : ℂ) • v) := by rw [dotProduct_smul, smul_eq_mul]
        _ = star v ⬝ᵥ ((qH i : ℂ) • v) := by rw [← h1, h2]
        _ = (qH i : ℂ) := by rw [dotProduct_smul, smul_eq_mul, hv, mul_one]
    have hre := congrArg Complex.re heq
    simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have hfac : qH i * (qH i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hH_eq_M : H = ωSqrt * (M - (s : ℂ) • Q) * ωSqrt := by
    simp only [H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hρ_eq]
    rw [Matrix.mul_assoc ωSqrt Q ωSqrt, hQ_ωSqrt, hωSqrt_sq]
  have hhH_ne_zero : ∀ i, qH i = 1 → hH i ≠ 0 := by
    intro i hqi hhi
    let v := WithLp.ofLp (bH i)
    have hv_norm : star v ⬝ᵥ v = 1 := basis_vector_normalized bH i
    have hv_ne : v ≠ 0 := by
      intro hv0; rw [hv0, dotProduct_zero] at hv_norm; norm_num at hv_norm
    have hQv : Q *ᵥ v = v := by
      simpa [v, hqi] using (hbH i).1
    have hHv : H *ᵥ v = 0 := by
      simpa [v, hhi] using (hbH i).2
    let u := ωSqrt *ᵥ v
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hv_ne
      calc
        v = Q *ᵥ v := hQv.symm
        _ = (ωInvSqrt * ωSqrt) *ᵥ v := by rw [hωInv_sqrt]
        _ = ωInvSqrt *ᵥ u := (Matrix.mulVec_mulVec v ωInvSqrt ωSqrt).symm
        _ = ωInvSqrt *ᵥ 0 := by rw [hu0]
        _ = 0 := Matrix.mulVec_zero _
    have hQu : Q *ᵥ u = u := by
      calc
        Q *ᵥ u = (Q * ωSqrt) *ᵥ v := Matrix.mulVec_mulVec v Q ωSqrt
        _ = u := by rw [hQ_ωSqrt]
    have hMu : (M - (s : ℂ) • Q) *ᵥ u = 0 := by
      have hQ_sub : Q * (M - (s : ℂ) • Q) = M - (s : ℂ) • Q := by
        rw [Matrix.mul_sub, Matrix.mul_smul, hQM, hQ_idem]
      calc
        (M - (s : ℂ) • Q) *ᵥ u
            = (Q * (M - (s : ℂ) • Q)) *ᵥ u := by rw [hQ_sub]
        _ = Q *ᵥ ((M - (s : ℂ) • Q) *ᵥ u) := (Matrix.mulVec_mulVec u Q (M - (s : ℂ) • Q)).symm
        _ = (ωInvSqrt * ωSqrt) *ᵥ ((M - (s : ℂ) • Q) *ᵥ (ωSqrt *ᵥ v)) := by rw [hωInv_sqrt]
        _ = ωInvSqrt *ᵥ (H *ᵥ v) := by
              simp only [Matrix.mulVec_mulVec, hH_eq_M, Matrix.mul_assoc]
        _ = 0 := by rw [hHv, Matrix.mulVec_zero]
    let z := UMᴴ *ᵥ u
    have hz_ne : z ≠ 0 := hUM.conjTranspose.mulVec_ne_zero hu_ne
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hz_ne
    have hz_k : z k = star (WithLp.ofLp (bM k)) ⬝ᵥ u := by
      simp only [z, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]
      rfl
    have hM_diag : M = diagConjugate UM mM := hM_eq
    have hQ_diag : Q = diagConjugate UM qM := hQ_eq
    have hdotQ : star (WithLp.ofLp (bM k)) ⬝ᵥ (Q *ᵥ u) = (qM k : ℂ) * z k := by
      have hq' : star (WithLp.ofLp (bM k)) ⬝ᵥ (Q *ᵥ u) = star (Q *ᵥ WithLp.ofLp (bM k)) ⬝ᵥ u := by
        rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hQ_herm.eq]
      rw [hq']
      have hQk : Q *ᵥ WithLp.ofLp (bM k) = (qM k : ℂ) • WithLp.ofLp (bM k) := by
        rw [hQ_diag]; exact diagConjugate_basis_mulVec bM qM k
      rw [hQk]
      have hstar_smul : star ((qM k : ℂ) • WithLp.ofLp (bM k)) = (qM k : ℂ) • star (WithLp.ofLp (bM k)) := by
        ext j; simp
      rw [hstar_smul, smul_dotProduct, smul_eq_mul, hz_k]
    have hqk1 : qM k = 1 := by
      have hzk_eq : z k = (qM k : ℂ) * z k := by
        calc z k = star (WithLp.ofLp (bM k)) ⬝ᵥ u := hz_k
          _ = star (WithLp.ofLp (bM k)) ⬝ᵥ (Q *ᵥ u) := by rw [hQu]
          _ = (qM k : ℂ) * z k := hdotQ
      rcases hqM k with h0 | h1
      · rw [h0, Complex.ofReal_zero, zero_mul] at hzk_eq
        exact absurd hzk_eq hk
      · exact h1
    have hdotM : star (WithLp.ofLp (bM k)) ⬝ᵥ (M *ᵥ u) = (mM k : ℂ) * z k := by
      have hM_herm : IsHermitian M := by rw [hM_diag]; exact diagConjugate_isHermitian UM mM
      have hm' : star (WithLp.ofLp (bM k)) ⬝ᵥ (M *ᵥ u) = star (M *ᵥ WithLp.ofLp (bM k)) ⬝ᵥ u := by
        rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hM_herm.eq]
      rw [hm']
      have hMk : M *ᵥ WithLp.ofLp (bM k) = (mM k : ℂ) • WithLp.ofLp (bM k) := by
        rw [hM_diag]; exact diagConjugate_basis_mulVec bM mM k
      rw [hMk]
      have hstar_smul : star ((mM k : ℂ) • WithLp.ofLp (bM k)) = (mM k : ℂ) • star (WithLp.ofLp (bM k)) := by
        ext j; simp
      rw [hstar_smul, smul_dotProduct, smul_eq_mul, hz_k]
    have hzero : ((mM k : ℂ) - (s : ℂ)) * z k = 0 := by
      have h0 := congrArg (fun w => star (WithLp.ofLp (bM k)) ⬝ᵥ w) hMu
      dsimp only at h0
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hdotM, hdotQ, hqk1, Complex.ofReal_one, one_mul, dotProduct_zero] at h0
      linear_combination h0
    have hms : (mM k : ℂ) = (s : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hk)
    exact hs k hqk1 (Complex.ofReal_injective hms)
  have hhH_zero_of_q0 : ∀ i, qH i = 0 → hH i = 0 := by
    intro i hqi
    let v := WithLp.ofLp (bH i)
    have hv : star v ⬝ᵥ v = 1 := basis_vector_normalized bH i
    have h0 : H *ᵥ v = 0 := by
      calc H *ᵥ v = (H * Q) *ᵥ v := by rw [hHQ]
        _ = H *ᵥ (Q *ᵥ v) := (Matrix.mulVec_mulVec v H Q).symm
        _ = H *ᵥ ((0 : ℂ) • v) := by rw [(hbH i).1, hqi, Complex.ofReal_zero]
        _ = 0 := by simp
    have heq : (hH i : ℂ) = 0 := by
      calc (hH i : ℂ) = (hH i : ℂ) * (star v ⬝ᵥ v) := by rw [hv, mul_one]
        _ = star v ⬝ᵥ ((hH i : ℂ) • v) := by rw [dotProduct_smul, smul_eq_mul]
        _ = star v ⬝ᵥ (H *ᵥ v) := by rw [(hbH i).2]
        _ = 0 := by rw [h0, dotProduct_zero]
    exact Complex.ofReal_injective heq
  let Ppos := diagConjugate UH (fun i => if qH i = 1 ∧ 0 < hH i then 1 else 0)
  let Pneg := diagConjugate UH (fun i => if qH i = 1 ∧ hH i < 0 then 1 else 0)
  let Hpos := diagConjugate UH (fun i => if qH i = 1 ∧ 0 < hH i then hH i else 0)
  let Hneg := diagConjugate UH (fun i => if qH i = 1 ∧ hH i < 0 then -hH i else 0)
  have hsumP : Ppos + Pneg = Q := by
    rw [diagConjugate_add, hQ_UH]
    congr 1; ext i
    rcases hqH01 i with h0 | h1
    · simp [h0]
    · have hne := hhH_ne_zero i h1
      rcases lt_trichotomy (hH i) 0 with hlt | heq | hgt
      · simp [h1, hlt, not_lt.mpr (le_of_lt hlt)]
      · exact absurd heq hne
      · simp [h1, hgt, not_lt.mpr (le_of_lt hgt)]
  have hsubH : Hpos - Hneg = H := by
    rw [diagConjugate_sub, hH_UH]
    congr 1; ext i
    rcases hqH01 i with h0 | h1
    · simp [h0, hhH_zero_of_q0 i h0]
    · have hne := hhH_ne_zero i h1
      rcases lt_trichotomy (hH i) 0 with hlt | heq | hgt
      · simp [h1, hlt, not_lt.mpr (le_of_lt hlt)]
      · exact absurd heq hne
      · simp [h1, hgt, not_lt.mpr (le_of_lt hgt)]
  let sp : SpectralSplit Q H :=
    { Ppos := Ppos
      Pneg := Pneg
      Hpos := Hpos
      Hneg := Hneg
      Ppos_herm := diagConjugate_isHermitian UH _
      Pneg_herm := diagConjugate_isHermitian UH _
      Ppos_psd := diagConjugate_psd UH fun _ => by split_ifs <;> norm_num
      Pneg_psd := diagConjugate_psd UH fun _ => by split_ifs <;> norm_num
      Hpos_psd := diagConjugate_psd UH fun i => by
        split_ifs with h
        · exact le_of_lt h.2
        · norm_num
      Hneg_psd := diagConjugate_psd UH fun i => by
        split_ifs with h
        · linarith [h.2]
        · norm_num
      Ppos_idem := by
        rw [diagConjugate_mul hUH]; congr 1; ext i; split_ifs <;> ring
      Pneg_idem := by
        rw [diagConjugate_mul hUH]; congr 1; ext i; split_ifs <;> ring
      Ppos_mul_Pneg := by
        rw [diagConjugate_mul hUH]
        have h0 : (fun i => (if qH i = 1 ∧ 0 < hH i then (1 : ℝ) else 0) *
            (if qH i = 1 ∧ hH i < 0 then 1 else 0)) = fun _ => 0 := by
          ext i; split_ifs with h1 h2
          · linarith [h1.2, h2.2]
          · ring
          · ring
          · ring
        rw [h0]; simp [diagConjugate]
      Pneg_mul_Ppos := by
        rw [diagConjugate_mul hUH]
        have h0 : (fun i => (if qH i = 1 ∧ hH i < 0 then (1 : ℝ) else 0) *
            (if qH i = 1 ∧ 0 < hH i then 1 else 0)) = fun _ => 0 := by
          ext i; split_ifs with h1 h2
          · linarith [h1.2, h2.2]
          · ring
          · ring
          · ring
        rw [h0]; simp [diagConjugate]
      sum_P := hsumP
      Q_mul_Ppos := by
        rw [hQ_UH, diagConjugate_mul hUH]; congr 1; ext i
        split_ifs with h
        · simp [h.1]
        · ring
      Ppos_mul_Q := by
        rw [hQ_UH, diagConjugate_mul hUH]; congr 1; ext i
        split_ifs with h
        · simp [h.1]
        · ring
      Q_mul_Pneg := by
        rw [hQ_UH, diagConjugate_mul hUH]; congr 1; ext i
        split_ifs with h
        · simp [h.1]
        · ring
      Pneg_mul_Q := by
        rw [hQ_UH, diagConjugate_mul hUH]; congr 1; ext i
        split_ifs with h
        · simp [h.1]
        · ring
      sub_H := hsubH
      H_mul_Ppos := by
        rw [hH_UH, diagConjugate_mul hUH]; congr 1; ext i
        split_ifs <;> ring
      Ppos_mul_H_Pneg := by
        rw [hH_UH, diagConjugate_mul hUH, diagConjugate_mul hUH]
        have h0 : (fun i => (if qH i = 1 ∧ 0 < hH i then (1 : ℝ) else 0) * hH i *
            (if qH i = 1 ∧ hH i < 0 then 1 else 0)) = fun _ => 0 := by
          ext i; split_ifs with h1 h2
          · linarith [h1.2, h2.2]
          · ring
          · ring
          · ring
        rw [h0]; simp [diagConjugate]
      Ppos_H_Ppos := by
        rw [hH_UH, diagConjugate_mul hUH, diagConjugate_mul hUH]; congr 1; ext i
        split_ifs <;> ring
      Pneg_H_Pneg := by
        rw [hH_UH, diagConjugate_mul hUH, diagConjugate_mul hUH]
        have h0 : (fun i => (if qH i = 1 ∧ hH i < 0 then (1 : ℝ) else 0) * hH i *
            (if qH i = 1 ∧ hH i < 0 then 1 else 0)) =
            fun i => -(if qH i = 1 ∧ hH i < 0 then -hH i else 0) := by
          ext i; split_ifs <;> ring
        have hneg_diag : diagConjugate UH (fun i => -(if qH i = 1 ∧ hH i < 0 then -hH i else 0)) = -Hneg := by
          rw [← neg_one_smul ℂ Hneg]
          have hs := diagConjugate_smul UH (-1) (fun i => if qH i = 1 ∧ hH i < 0 then -hH i else 0)
          simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using hs.symm
        rw [h0, hneg_diag]
      Hpos_kill := fun Z hZ hPZ htr =>
        diagConjugate_eq_zero_of_psd_trace_zero hUH
          (fun i => by split_ifs with h; exact le_of_lt h.2; norm_num)
          (fun i hi => by simp [hi]) hZ hPZ htr
      Hneg_kill := fun Z hZ hPZ htr =>
        diagConjugate_eq_zero_of_psd_trace_zero hUH
          (fun i => by split_ifs with h; linarith [h.2]; norm_num)
          (fun i hi => by simp [hi]) hZ hPZ htr }
  -- Sylvester inertia via finrank on range Q
  let S_QH := Finset.univ.filter fun i => qH i = 1
  let S_posH := Finset.univ.filter fun i => qH i = 1 ∧ 0 < hH i
  let S_negH := Finset.univ.filter fun i => qH i = 1 ∧ hH i < 0
  let S_QM := Finset.univ.filter fun i => qM i = 1
  let S_posM := Finset.univ.filter fun i => qM i = 1 ∧ s < mM i
  let S_negM := Finset.univ.filter fun i => qM i = 1 ∧ mM i < s
  have hQ_eq_filter_H : Q = diagConjugate UH (fun i => if qH i = 1 then 1 else 0) := by
    rw [hQ_UH]; congr 1; ext i
    rcases hqH01 i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hQ_eq_filter_M : Q = diagConjugate UM (fun i => if qM i = 1 then 1 else 0) := by
    rw [hQ_eq]; congr 1; ext i
    rcases hqM i with h0 | h1
    · simp [h0]
    · simp [h1]
  let UQ := LinearMap.range Q.toEuclideanLin
  have hfin_UQ_M : Module.finrank ℂ UQ = S_QM.card := by
    change Module.finrank ℂ (LinearMap.range Q.toEuclideanLin) = S_QM.card
    conv_lhs => rw [hQ_eq_filter_M]
    exact diagConjugate_proj_finrank bM (fun i => qM i = 1)
  have hfin_UQ_H : Module.finrank ℂ UQ = S_QH.card := by
    change Module.finrank ℂ (LinearMap.range Q.toEuclideanLin) = S_QH.card
    conv_lhs => rw [hQ_eq_filter_H]
    exact diagConjugate_proj_finrank bH (fun i => qH i = 1)
  let Vpos := LinearMap.range Ppos.toEuclideanLin
  let Vneg := LinearMap.range Pneg.toEuclideanLin
  have hfin_Vpos : Module.finrank ℂ Vpos = S_posH.card :=
    diagConjugate_proj_finrank bH (fun i => qH i = 1 ∧ 0 < hH i)
  have hfin_Vneg : Module.finrank ℂ Vneg = S_negH.card :=
    diagConjugate_proj_finrank bH (fun i => qH i = 1 ∧ hH i < 0)
  let fPos : {i // qM i = 1 ∧ s < mM i} → EuclideanSpace ℂ n :=
    fun i => WithLp.toLp 2 (ωInvSqrt *ᵥ WithLp.ofLp (bM i.1))
  let fNeg : {i // qM i = 1 ∧ mM i < s} → EuclideanSpace ℂ n :=
    fun i => WithLp.toLp 2 (ωInvSqrt *ᵥ WithLp.ofLp (bM i.1))
  let Wpos := Submodule.span ℂ (Set.range fPos)
  let Wneg := Submodule.span ℂ (Set.range fNeg)
  have hf_li : ∀ (r : n → Prop) [DecidablePred r], (∀ i, r i → qM i = 1) →
      LinearIndependent ℂ (fun i : {i // r i} => WithLp.toLp 2 (ωInvSqrt *ᵥ WithLp.ofLp (bM i.1))) := by
    intro r _ hr
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hQbi : ∀ j : {i // r i}, Q *ᵥ WithLp.ofLp (bM j.1) = WithLp.ofLp (bM j.1) := by
      intro j
      rw [hQ_eq, diagConjugate_basis_mulVec, hr j.1 j.2, Complex.ofReal_one, one_smul]
    have happ := congrArg (ωSqrt.toEuclideanLin) hc
    rw [map_zero, map_sum] at happ
    have hterm : ∀ j : {i // r i},
        ωSqrt.toEuclideanLin (c j • WithLp.toLp 2 (ωInvSqrt *ᵥ WithLp.ofLp (bM j.1))) =
        c j • bM j.1 := by
      intro j
      rw [map_smul]
      congr 1
      apply PiLp.ext
      intro a
      change (ωSqrt *ᵥ (ωInvSqrt *ᵥ WithLp.ofLp (bM j.1))) a = WithLp.ofLp (bM j.1) a
      rw [Matrix.mulVec_mulVec, hωSqrt_inv, hQbi j]
    simp_rw [hterm] at happ
    have hliM := bM.toBasis.linearIndependent.comp (fun j : {i // r i} => j.1) Subtype.val_injective
    exact (Fintype.linearIndependent_iff.mp hliM) c happ i
  have hfin_Wpos : Module.finrank ℂ Wpos = S_posM.card := by
    rw [finrank_span_eq_card (hf_li _ (fun _ h => h.1)), Fintype.card_subtype]
  have hfin_Wneg : Module.finrank ℂ Wneg = S_negM.card := by
    rw [finrank_span_eq_card (hf_li _ (fun _ h => h.1)), Fintype.card_subtype]
  have hVpos_le : Vpos ≤ UQ := by
    rintro y ⟨x, rfl⟩
    refine ⟨Ppos.toEuclideanLin x, ?_⟩
    apply PiLp.ext; intro a
    change (Q *ᵥ (Ppos *ᵥ WithLp.ofLp x)) a = (Ppos *ᵥ WithLp.ofLp x) a
    rw [Matrix.mulVec_mulVec, sp.Q_mul_Ppos]
  have hVneg_le : Vneg ≤ UQ := by
    rintro y ⟨x, rfl⟩
    refine ⟨Pneg.toEuclideanLin x, ?_⟩
    apply PiLp.ext; intro a
    change (Q *ᵥ (Pneg *ᵥ WithLp.ofLp x)) a = (Pneg *ᵥ WithLp.ofLp x) a
    rw [Matrix.mulVec_mulVec, sp.Q_mul_Pneg]
  have hWpos_le : Wpos ≤ UQ := by
    rw [Submodule.span_le]
    rintro y ⟨i, rfl⟩
    refine ⟨WithLp.toLp 2 (ωInvSqrt *ᵥ WithLp.ofLp (bM i.1)), ?_⟩
    apply PiLp.ext; intro a
    change (Q *ᵥ (ωInvSqrt *ᵥ WithLp.ofLp (bM i.1))) a = (ωInvSqrt *ᵥ WithLp.ofLp (bM i.1)) a
    rw [Matrix.mulVec_mulVec, hQ_ωInv]
  have hWneg_le : Wneg ≤ UQ := by
    rw [Submodule.span_le]
    rintro y ⟨i, rfl⟩
    refine ⟨WithLp.toLp 2 (ωInvSqrt *ᵥ WithLp.ofLp (bM i.1)), ?_⟩
    apply PiLp.ext; intro a
    change (Q *ᵥ (ωInvSqrt *ᵥ WithLp.ofLp (bM i.1))) a = (ωInvSqrt *ᵥ WithLp.ofLp (bM i.1)) a
    rw [Matrix.mulVec_mulVec, hQ_ωInv]
  have hVpos_quad : ∀ v ∈ Vpos, v ≠ 0 → 0 < (star (WithLp.ofLp v) ⬝ᵥ (H *ᵥ WithLp.ofLp v)).re := by
    rintro v ⟨x, rfl⟩ hv
    have hPv : Ppos *ᵥ WithLp.ofLp (Ppos.toEuclideanLin x) = WithLp.ofLp (Ppos.toEuclideanLin x) := by
      change Ppos *ᵥ (Ppos *ᵥ WithLp.ofLp x) = Ppos *ᵥ WithLp.ofLp x
      rw [Matrix.mulVec_mulVec, sp.Ppos_idem]
    have hv' : WithLp.ofLp (Ppos.toEuclideanLin x) ≠ 0 := by
      intro h0; apply hv; apply PiLp.ext; intro a; exact congrFun h0 a
    rw [hH_UH]
    exact diagConjugate_quadForm_pos_of_proj hUH hH (fun i => qH i = 1 ∧ 0 < hH i) (fun _ h => h.2) hv' hPv
  have hVneg_quad : ∀ v ∈ Vneg, v ≠ 0 → (star (WithLp.ofLp v) ⬝ᵥ (H *ᵥ WithLp.ofLp v)).re < 0 := by
    rintro v ⟨x, rfl⟩ hv
    have hPv : Pneg *ᵥ WithLp.ofLp (Pneg.toEuclideanLin x) = WithLp.ofLp (Pneg.toEuclideanLin x) := by
      change Pneg *ᵥ (Pneg *ᵥ WithLp.ofLp x) = Pneg *ᵥ WithLp.ofLp x
      rw [Matrix.mulVec_mulVec, sp.Pneg_idem]
    have hv' : WithLp.ofLp (Pneg.toEuclideanLin x) ≠ 0 := by
      intro h0; apply hv; apply PiLp.ext; intro a; exact congrFun h0 a
    rw [hH_UH]
    exact diagConjugate_quadForm_neg_of_proj hUH hH (fun i => qH i = 1 ∧ hH i < 0) (fun _ h => h.2) hv' hPv
  have hW_quad_pullback : ∀ (r : n → Prop) [DecidablePred r], (∀ i, r i → qM i = 1) →
      ∀ v ∈ Submodule.span ℂ (Set.range fun i : {i // r i} => WithLp.toLp 2 (ωInvSqrt *ᵥ WithLp.ofLp (bM i.1))),
      v ≠ 0 → ∃ y : n → ℂ, y ≠ 0 ∧
        diagConjugate UM (fun i => if r i then 1 else 0) *ᵥ y = y ∧
        star (WithLp.ofLp v) ⬝ᵥ (H *ᵥ WithLp.ofLp v) =
          star y ⬝ᵥ (diagConjugate UM (fun i => mM i - s * qM i) *ᵥ y) := by
    intro r _ hr v hv hne
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hv
    let y : n → ℂ := ∑ i : {i // r i}, c i • WithLp.ofLp (bM i.1)
    have hv_eq : WithLp.ofLp v = ωInvSqrt *ᵥ y := by
      rw [← hc]
      simp only [y, WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hne
      apply PiLp.ext; intro a
      change (WithLp.ofLp v) a = 0
      rw [hv_eq, hy0, Matrix.mulVec_zero]; rfl
    have hPy : diagConjugate UM (fun i => if r i then 1 else 0) *ᵥ y = y := by
      let Pr := diagConjugate UM (fun i => if r i then 1 else 0)
      have hPr_b : ∀ j : {i // r i}, Pr *ᵥ WithLp.ofLp (bM j.1) = WithLp.ofLp (bM j.1) := by
        intro j
        have h := diagConjugate_basis_mulVec bM (fun i => if r i then 1 else 0) j.1
        simpa only [Pr, if_pos j.2, Complex.ofReal_one, one_smul] using h
      simp only [y, Matrix.mulVec_sum, Matrix.mulVec_smul]
      refine Finset.sum_congr rfl fun j _ => by rw [hPr_b j]
    have hQ_y : Q *ᵥ y = y := by
      have hQr : Q * diagConjugate UM (fun i => if r i then 1 else 0) =
          diagConjugate UM (fun i => if r i then 1 else 0) := by
        rw [hQ_eq, diagConjugate_mul hUM]; congr 1; ext i
        split_ifs with hri
        · rw [hr i hri, one_mul]
        · ring
      calc Q *ᵥ y = (Q * diagConjugate UM (fun i => if r i then 1 else 0)) *ᵥ y := by
              rw [← Matrix.mulVec_mulVec, hPy]
        _ = diagConjugate UM (fun i => if r i then 1 else 0) *ᵥ y := by rw [hQr]
        _ = y := hPy
    have hquad : star (WithLp.ofLp v) ⬝ᵥ (H *ᵥ WithLp.ofLp v) =
        star y ⬝ᵥ (diagConjugate UM (fun i => mM i - s * qM i) *ᵥ y) := by
      have hωHω : ωInvSqrt * H * ωInvSqrt = M - (s : ℂ) • Q := by
        calc
          ωInvSqrt * H * ωInvSqrt
              = ωInvSqrt * (ωSqrt * (M - (s : ℂ) • Q) * ωSqrt) * ωInvSqrt := by rw [hH_eq_M]
          _ = (ωInvSqrt * ωSqrt) * (M - (s : ℂ) • Q) * (ωSqrt * ωInvSqrt) := by
                simp only [Matrix.mul_assoc]
          _ = Q * (M - (s : ℂ) • Q) * Q := by rw [hωInv_sqrt, hωSqrt_inv]
          _ = M - (s : ℂ) • Q := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
                  Matrix.smul_mul, hQM, hQ_idem]
                have hMQ : M * Q = M := by
                  rw [hM_eq, hQ_eq, diagConjugate_mul hUM]
                  congr 1; ext i
                  rcases hqM i with h0 | h1
                  · have hMi : mM i = 0 := by
                      have h := diagConjugate_mul hUM qM mM
                      rw [← hQ_eq, ← hM_eq, hQM, hM_eq] at h
                      have hd := congrArg (fun X => (UMᴴ * X * UM) i i) h
                      dsimp only at hd
                      rw [diagConjugate_conj_unitary hUM, diagConjugate_conj_unitary hUM] at hd
                      simp only [Matrix.diagonal_apply_eq, h0, Complex.ofReal_zero, zero_mul] at hd
                      exact Complex.ofReal_injective (hd.trans Complex.ofReal_zero.symm)
                    simp [h0, hMi]
                  · simp [h1]
                rw [hMQ]
      have hM_sub : M - (s : ℂ) • Q = diagConjugate UM (fun i => mM i - s * qM i) := by
        rw [hM_eq, hQ_eq, diagConjugate_smul, diagConjugate_sub]
      rw [hv_eq, ← hM_sub, ← hωHω]
      have hq := quadForm_conj ωInvSqrt H y
      simpa only [hωInv_herm.eq] using hq.symm
    exact ⟨y, hy_ne, hPy, hquad⟩
  have hWpos_quad : ∀ v ∈ Wpos, v ≠ 0 → 0 < (star (WithLp.ofLp v) ⬝ᵥ (H *ᵥ WithLp.ofLp v)).re := by
    intro v hv hne
    obtain ⟨y, hy_ne, hPy, hquad⟩ := hW_quad_pullback _ (fun _ h => h.1) v hv hne
    rw [hquad]
    refine diagConjugate_quadForm_pos_of_proj hUM (fun i => mM i - s * qM i)
      (fun i => qM i = 1 ∧ s < mM i) (fun i hi => by dsimp only; rw [hi.1]; linarith [hi.2]) hy_ne hPy
  have hWneg_quad : ∀ v ∈ Wneg, v ≠ 0 → (star (WithLp.ofLp v) ⬝ᵥ (H *ᵥ WithLp.ofLp v)).re < 0 := by
    intro v hv hne
    obtain ⟨y, hy_ne, hPy, hquad⟩ := hW_quad_pullback _ (fun _ h => h.1) v hv hne
    rw [hquad]
    refine diagConjugate_quadForm_neg_of_proj hUM (fun i => mM i - s * qM i)
      (fun i => qM i = 1 ∧ mM i < s) (fun i hi => by dsimp only; rw [hi.1]; linarith [hi.2]) hy_ne hPy
  have hdisj1 : Vpos ⊓ Wneg = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    by_contra hne
    have h1 := hVpos_quad v hv1 hne
    have h2 := hWneg_quad v hv2 hne
    linarith
  have hdisj2 : Vneg ⊓ Wpos = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    by_contra hne
    have h1 := hVneg_quad v hv1 hne
    have h2 := hWpos_quad v hv2 hne
    linarith
  have hle1 : S_posH.card + S_negM.card ≤ S_QM.card := by
    rw [← hfin_Vpos, ← hfin_Wneg, ← hfin_UQ_M]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Vpos Wneg
    rw [hdisj1, finrank_bot, add_zero] at hsum
    rw [← hsum]
    exact Submodule.finrank_mono (sup_le hVpos_le hWneg_le)
  have hle2 : S_negH.card + S_posM.card ≤ S_QM.card := by
    rw [← hfin_Vneg, ← hfin_Wpos, ← hfin_UQ_M]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Vneg Wpos
    rw [hdisj2, finrank_bot, add_zero] at hsum
    rw [← hsum]
    exact Submodule.finrank_mono (sup_le hVneg_le hWpos_le)
  have hsumH : S_posH.card + S_negH.card = S_QH.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [S_posH, S_negH, S_QH, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h1
        rcases lt_or_gt_of_ne (hhH_ne_zero i h1) with hlt | hgt
        · exact Or.inr ⟨h1, hlt⟩
        · exact Or.inl ⟨h1, hgt⟩
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S_posH, S_negH, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      linarith [h1.2, h2.2]
  have hsumM : S_posM.card + S_negM.card = S_QM.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [S_posM, S_negM, S_QM, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h1
        rcases lt_or_gt_of_ne (hs i h1).symm with hlt | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨h1, hgt⟩
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S_posM, S_negM, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      linarith [h1.2, h2.2]
  have hcard_eq : S_posH.card = S_posM.card := by
    have hQH_QM : S_QH.card = S_QM.card := by rw [← hfin_UQ_H, hfin_UQ_M]
    omega
  refine ⟨sp, ?_⟩
  change Ppos.trace.re = (S_posM.card : ℝ)
  rw [diagConjugate_proj_trace_re UH hUH, hcard_eq]

theorem spectralSplit_fixed_dual {Q H : Matrix n n ℂ} (sp : SpectralSplit Q H)
    (T : Matrix n n ℂ → Matrix n n ℂ)
    (hT_psd : ∀ {X}, IsPosSemidef X → IsPosSemidef (T X))
    (hT_sub : ∀ X Y, T (X - Y) = T X - T Y)
    (hTQ : Q * T Q * Q = Q)
    (hT_tr : ∀ X, (H * T X).trace = (H * X).trace) :
    Q * T sp.Ppos * Q = sp.Ppos := by
  let Y := Q * T sp.Ppos * Q
  have hQ_herm : IsHermitian Q := by rw [← sp.sum_P]; exact sp.Ppos_herm.add sp.Pneg_herm
  have hY_psd : IsPosSemidef Y := by
    simpa only [hQ_herm.eq] using ((hT_psd sp.Ppos_psd).conj_right Q)
  have hQY_eq : Q - Y = Q * T sp.Pneg * Q := by
    have hPneg : sp.Pneg = Q - sp.Ppos := eq_sub_of_add_eq' sp.sum_P
    rw [hPneg, hT_sub, Matrix.mul_sub, Matrix.sub_mul, hTQ]
  have hQY_psd : IsPosSemidef (Q - Y) := by
    rw [hQY_eq]
    simpa only [hQ_herm.eq] using ((hT_psd sp.Pneg_psd).conj_right Q)
  have hsum_zero : (sp.Hpos * (Q - Y)).trace.re + (sp.Hneg * Y).trace.re = 0 := by
    have hQ_Hpos : sp.Hpos * Q = sp.Hpos := by
      calc
        sp.Hpos * Q = (H * sp.Ppos) * Q := by rw [sp.H_mul_Ppos]
        _ = H * (sp.Ppos * Q) := by rw [Matrix.mul_assoc]
        _ = sp.Hpos := by rw [sp.Ppos_mul_Q, sp.H_mul_Ppos]
    have hH_Q : Q * H * Q = H := by
      have hH_decomp : sp.Ppos * H * sp.Ppos + sp.Pneg * H * sp.Pneg = H := by
        rw [sp.Ppos_H_Ppos, sp.Pneg_H_Pneg, ← sub_eq_add_neg, sp.sub_H]
      calc
        Q * H * Q = Q * (sp.Ppos * H * sp.Ppos + sp.Pneg * H * sp.Pneg) * Q := by rw [hH_decomp]
        _ = (Q * sp.Ppos) * H * (sp.Ppos * Q) + (Q * sp.Pneg) * H * (sp.Pneg * Q) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = sp.Ppos * H * sp.Ppos + sp.Pneg * H * sp.Pneg := by
              rw [sp.Q_mul_Ppos, sp.Ppos_mul_Q, sp.Q_mul_Pneg, sp.Pneg_mul_Q]
        _ = H := hH_decomp
    have htrC : (sp.Hpos * (Q - Y)).trace + (sp.Hneg * Y).trace = 0 := by
      calc
        (sp.Hpos * (Q - Y)).trace + (sp.Hneg * Y).trace
            = (sp.Hpos * Q).trace - (sp.Hpos * Y).trace + (sp.Hneg * Y).trace := by
              rw [Matrix.mul_sub, Matrix.trace_sub]
        _ = sp.Hpos.trace - ((sp.Hpos - sp.Hneg) * Y).trace := by
              rw [hQ_Hpos, Matrix.sub_mul, Matrix.trace_sub]; ring
        _ = sp.Hpos.trace - (H * (Q * T sp.Ppos * Q)).trace := by rw [sp.sub_H]
        _ = sp.Hpos.trace - ((Q * H * Q) * T sp.Ppos).trace := by rw [trace_mul_conj_idem]
        _ = sp.Hpos.trace - (H * T sp.Ppos).trace := by rw [hH_Q]
        _ = sp.Hpos.trace - (H * sp.Ppos).trace := by rw [hT_tr]
        _ = 0 := by rw [sp.H_mul_Ppos, sub_self]
    rw [← Complex.add_re, htrC, Complex.zero_re]
  have h1 : (sp.Hpos * (Q - Y)).trace.re = 0 := by
    linarith [sp.Hpos_psd.trace_mul_nonneg hQY_psd, sp.Hneg_psd.trace_mul_nonneg hY_psd]
  have h2 : (sp.Hneg * Y).trace.re = 0 := by
    linarith [sp.Hpos_psd.trace_mul_nonneg hQY_psd, sp.Hneg_psd.trace_mul_nonneg hY_psd]
  have hPpos_kill : sp.Ppos * (Q - Y) * sp.Ppos = 0 := by
    refine sp.Hpos_kill (sp.Ppos * (Q - Y) * sp.Ppos) ?_ ?_ ?_
    · simpa only [sp.Ppos_herm.eq] using hQY_psd.conj_right sp.Ppos
    · simp only [Matrix.mul_assoc, sp.Ppos_idem]
      rw [← Matrix.mul_assoc sp.Ppos sp.Ppos, sp.Ppos_idem]
    · have hHpos_P : sp.Ppos * sp.Hpos * sp.Ppos = sp.Hpos := by
        calc
          sp.Ppos * sp.Hpos * sp.Ppos = sp.Ppos * (sp.Ppos * H * sp.Ppos) * sp.Ppos := by
            rw [sp.Ppos_H_Ppos]
          _ = (sp.Ppos * sp.Ppos) * H * (sp.Ppos * sp.Ppos) := by simp only [Matrix.mul_assoc]
          _ = sp.Hpos := by rw [sp.Ppos_idem, sp.Ppos_H_Ppos]
      rw [trace_mul_conj_idem, hHpos_P, h1]
  have hPneg_kill : sp.Pneg * Y * sp.Pneg = 0 := by
    refine sp.Hneg_kill (sp.Pneg * Y * sp.Pneg) ?_ ?_ ?_
    · simpa only [sp.Pneg_herm.eq] using hY_psd.conj_right sp.Pneg
    · simp only [Matrix.mul_assoc, sp.Pneg_idem]
      rw [← Matrix.mul_assoc sp.Pneg sp.Pneg, sp.Pneg_idem]
    · have hHneg_P : sp.Pneg * sp.Hneg * sp.Pneg = sp.Hneg := by
        calc
          sp.Pneg * sp.Hneg * sp.Pneg = -(sp.Pneg * (sp.Pneg * H * sp.Pneg) * sp.Pneg) := by
            rw [sp.Pneg_H_Pneg]; simp
          _ = -((sp.Pneg * sp.Pneg) * H * (sp.Pneg * sp.Pneg)) := by simp only [Matrix.mul_assoc]
          _ = -(sp.Pneg * H * sp.Pneg) := by rw [sp.Pneg_idem]
          _ = sp.Hneg := by rw [sp.Pneg_H_Pneg, neg_neg]
      rw [trace_mul_conj_idem, hHneg_P, h2]
  have hYPneg : Y * sp.Pneg = 0 := by
    ext i j
    have hmul : Y *ᵥ (sp.Pneg *ᵥ Pi.single j (1 : ℂ)) = 0 := by
      apply IsPosSemidef.mulVec_eq_zero_of_quadForm_eq_zero hY_psd
      have hq : star (sp.Pneg *ᵥ Pi.single j (1 : ℂ)) ⬝ᵥ (Y *ᵥ (sp.Pneg *ᵥ Pi.single j (1 : ℂ))) =
          star (Pi.single j (1 : ℂ)) ⬝ᵥ ((sp.Pneg * Y * sp.Pneg) *ᵥ Pi.single j (1 : ℂ)) := by
        have h := quadForm_conj sp.Pneg Y (Pi.single j (1 : ℂ))
        simpa only [sp.Pneg_herm.eq] using h.symm
      rw [hq, hPneg_kill]
      simp
    have hj := congrFun hmul i
    simpa [Matrix.mulVec_mulVec, Matrix.mulVec_single] using hj
  have hPnegY : sp.Pneg * Y = 0 := by
    calc
      sp.Pneg * Y = sp.Pnegᴴ * Yᴴ := by rw [sp.Pneg_herm.eq, hY_psd.1.eq]
      _ = (Y * sp.Pneg)ᴴ := (Matrix.conjTranspose_mul Y sp.Pneg).symm
      _ = 0 := by rw [hYPneg, Matrix.conjTranspose_zero]
  have hPposYPpos : sp.Ppos * Y * sp.Ppos = sp.Ppos := by
    have hsub : sp.Ppos * Q * sp.Ppos - sp.Ppos * Y * sp.Ppos = 0 := by
      calc
        sp.Ppos * Q * sp.Ppos - sp.Ppos * Y * sp.Ppos
            = sp.Ppos * (Q - Y) * sp.Ppos := by simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = 0 := hPpos_kill
    rw [sp.Ppos_mul_Q, sp.Ppos_idem] at hsub
    exact (sub_eq_zero.mp hsub).symm
  have hQY : Q * Y * Q = Y := by
    have hQ_idem : Q * Q = Q := by
      calc
        Q * Q = (sp.Ppos + sp.Pneg) * (sp.Ppos + sp.Pneg) := by rw [sp.sum_P]
        _ = (sp.Ppos * sp.Ppos + sp.Ppos * sp.Pneg) + (sp.Pneg * sp.Ppos + sp.Pneg * sp.Pneg) := by
              rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        _ = sp.Ppos + sp.Pneg := by
              rw [sp.Ppos_idem, sp.Ppos_mul_Pneg, sp.Pneg_mul_Ppos, sp.Pneg_idem, add_zero, zero_add]
        _ = Q := sp.sum_P
    dsimp only [Y]
    simp only [Matrix.mul_assoc, hQ_idem]
    rw [← Matrix.mul_assoc Q Q, hQ_idem]
  calc
    Y = Q * Y * Q := hQY.symm
    _ = (sp.Ppos + sp.Pneg) * Y * (sp.Ppos + sp.Pneg) := by rw [sp.sum_P]
    _ = (sp.Ppos * Y * sp.Ppos + sp.Pneg * Y * sp.Ppos) + (sp.Ppos * Y * sp.Pneg + sp.Pneg * Y * sp.Pneg) := by
          simp only [Matrix.mul_add, Matrix.add_mul]
    _ = sp.Ppos := by
          rw [hPposYPpos, hPneg_kill, hPnegY, Matrix.zero_mul, add_zero,
            Matrix.mul_assoc sp.Ppos Y sp.Pneg, hYPneg, Matrix.mul_zero, add_zero, add_zero]

/-- From a commuting nested family of spectral splits of `ρMat - s • ωMat` on `range Q`,
`ρMat` and `ωMat` commute by block-diagonalizing along the eigenvalue jumps `lam`. -/
theorem commute_of_spectralSplit_family
    {Q ρMat ωMat : Matrix n n ℂ}
    (hQ_ρ_Q : Q * ρMat * Q = ρMat)
    (hQ_ω : Q * ωMat = ωMat) (hω_Q : ωMat * Q = ωMat)
    (hρ_herm : IsHermitian ρMat) (hω_herm : IsHermitian ωMat)
    {k : ℕ} (hk : 0 < k) (lam : Fin k → ℝ) (hlam_mono : StrictMono lam)
    (qM mM : n → ℝ)
    (hmem_lam : ∀ i, qM i = 1 → ∃ j : Fin k, lam j = mM i)
    (hQ_tr_card : Q.trace.re = ((Finset.univ.filter fun i => qM i = 1).card : ℝ))
    (hex_split : ∀ s : ℝ, (∀ j : Fin k, s ≠ lam j) →
      ∃ sp : SpectralSplit Q (ρMat - (s : ℂ) • ωMat),
        sp.Ppos.trace.re = ((Finset.univ.filter fun i => qM i = 1 ∧ s < mM i).card : ℝ))
    (hP_nested : ∀ {s₁ s₂ : ℝ}, s₁ < s₂ →
      ∀ (sp₁ : SpectralSplit Q (ρMat - (s₁ : ℂ) • ωMat))
        (sp₂ : SpectralSplit Q (ρMat - (s₂ : ℂ) • ωMat)),
      sp₁.Pneg * sp₂.Ppos = 0 ∧ sp₁.Ppos * sp₂.Ppos = sp₂.Ppos ∧ sp₂.Ppos * sp₁.Ppos = sp₂.Ppos) :
    ρMat * ωMat = ωMat * ρMat := by
  classical
  let H : ℝ → Matrix n n ℂ := fun s => ρMat - (s : ℂ) • ωMat
  let mid : Fin (k + 1) → ℝ := fun j =>
    if h0 : j.1 = 0 then lam ⟨0, hk⟩ - 1
    else if hk1 : j.1 = k then lam ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1
    else (lam ⟨j.1 - 1, by omega⟩ + lam ⟨j.1, by omega⟩) / 2
  have hP_const : ∀ {s₁ s₂ : ℝ}, s₁ < s₂ →
      ∀ (sp₁ : SpectralSplit Q (H s₁)) (sp₂ : SpectralSplit Q (H s₂)),
      sp₁.Ppos.trace.re = sp₂.Ppos.trace.re → sp₁.Ppos = sp₂.Ppos := by
    intro s₁ s₂ hlt sp₁ sp₂ htr
    obtain ⟨_, h12, h21⟩ := hP_nested hlt sp₁ sp₂
    have hD_herm : IsHermitian (sp₁.Ppos - sp₂.Ppos) := sp₁.Ppos_herm.sub sp₂.Ppos_herm
    have hD_idem : (sp₁.Ppos - sp₂.Ppos) * (sp₁.Ppos - sp₂.Ppos) = sp₁.Ppos - sp₂.Ppos := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, sp₁.Ppos_idem, sp₂.Ppos_idem, h12, h21]
      rw [sub_self, sub_zero]
    have hD_psd : IsPosSemidef (sp₁.Ppos - sp₂.Ppos) := by
      have hG : (sp₁.Ppos - sp₂.Ppos)ᴴ * (sp₁.Ppos - sp₂.Ppos) = sp₁.Ppos - sp₂.Ppos := by
        rw [hD_herm.eq, hD_idem]
      rw [← hG]; exact IsPosSemidef.gram _
    have hD_tr : (sp₁.Ppos - sp₂.Ppos).trace.re = 0 := by
      rw [Matrix.trace_sub, Complex.sub_re, htr, sub_self]
    exact sub_eq_zero.mp (hD_psd.trace_eq_zero_iff.mp hD_tr)
  have hfin_lt : ∀ {a b : ℕ} (ha : a < k) (hb : b < k), a < b → lam ⟨a, ha⟩ < lam ⟨b, hb⟩ :=
    fun ha hb hab => hlam_mono (Fin.lt_def.mpr hab)
  have hfin_le : ∀ {a b : ℕ} (ha : a < k) (hb : b < k), a ≤ b → lam ⟨a, ha⟩ ≤ lam ⟨b, hb⟩ :=
    fun ha hb hab => hlam_mono.monotone (Fin.le_def.mpr hab)
  have hmid_apply : ∀ a : ℕ, (ha : a < k + 1) →
      mid ⟨a, ha⟩ =
        if h0 : a = 0 then lam ⟨0, hk⟩ - 1
        else if hk1 : a = k then lam ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1
        else (lam ⟨a - 1, by omega⟩ + lam ⟨a, by omega⟩) / 2 := fun _ _ => rfl
  have hmid_ne : ∀ j : Fin (k + 1), ∀ j' : Fin k, mid j ≠ lam j' := by
    intro j j'
    have hj_lt : j.1 < k + 1 := j.isLt
    have hj'_lt : j'.1 < k := j'.isLt
    have hjeq : j = ⟨j.1, hj_lt⟩ := Fin.ext rfl
    rw [hjeq, hmid_apply j.1 hj_lt]
    split_ifs with h0 hk1
    · have hle : lam ⟨0, hk⟩ ≤ lam j' := hfin_le hk hj'_lt (Nat.zero_le _)
      linarith
    · have hle : lam j' ≤ lam ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := hfin_le hj'_lt _ (by omega)
      linarith
    · have hj1 : j.1 - 1 < k := by omega
      have hj2 : j.1 < k := by omega
      by_cases hle : j'.1 ≤ j.1 - 1
      · have h1 : lam j' ≤ lam ⟨j.1 - 1, hj1⟩ := hfin_le hj'_lt hj1 hle
        have h2 : lam ⟨j.1 - 1, hj1⟩ < lam ⟨j.1, hj2⟩ := hfin_lt hj1 hj2 (by omega)
        linarith
      · have h1 : lam ⟨j.1, hj2⟩ ≤ lam j' := hfin_le hj2 hj'_lt (by omega)
        have h2 : lam ⟨j.1 - 1, hj1⟩ < lam ⟨j.1, hj2⟩ := hfin_lt hj1 hj2 (by omega)
        linarith
  have hmid_mono : StrictMono mid := by
    intro a b hab
    have hmono_succ : ∀ j : ℕ, (hj : j + 1 < k + 1) → mid ⟨j, by omega⟩ < mid ⟨j + 1, hj⟩ := by
      intro j hj
      rw [hmid_apply j (by omega), hmid_apply (j + 1) hj]
      by_cases h0 : j = 0 <;> by_cases h1k : j + 1 = k
      · have hk1 : k = 1 := by omega
        have hj0 : (⟨0, hk⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
          Fin.ext (by dsimp; omega)
        rw [dif_pos h0, dif_neg (by omega : j + 1 ≠ 0), dif_pos h1k, hj0]
        linarith
      · have hj1 : 1 < k := by omega
        have hlt : lam ⟨0, hk⟩ < lam ⟨1, hj1⟩ := hfin_lt hk hj1 (by omega)
        rw [dif_pos h0, dif_neg (by omega : j + 1 ≠ 0), dif_neg h1k]
        have heq0 : (⟨j + 1 - 1, by omega⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
        have heq1 : (⟨j + 1, by omega⟩ : Fin k) = ⟨1, hj1⟩ := Fin.ext (by dsimp; omega)
        rw [heq0, heq1]
        linarith
      · have hjk : j ≠ k := by omega
        have hj1 : j - 1 < k := by omega
        have hjt : j < k := by omega
        have hlt : lam ⟨j - 1, hj1⟩ < lam ⟨j, hjt⟩ := hfin_lt hj1 hjt (by omega)
        have heq : (⟨j, hjt⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
          Fin.ext (by dsimp; omega)
        rw [dif_neg h0, dif_neg hjk, dif_neg (by omega : j + 1 ≠ 0), dif_pos h1k, ← heq]
        linarith
      · have hjk : j ≠ k := by omega
        have hj1 : j - 1 < k := by omega
        have hjt : j < k := by omega
        have hjt1 : j + 1 < k := by omega
        have hlt1 : lam ⟨j - 1, hj1⟩ < lam ⟨j, hjt⟩ := hfin_lt hj1 hjt (by omega)
        have hlt2 : lam ⟨j, hjt⟩ < lam ⟨j + 1, hjt1⟩ := hfin_lt hjt hjt1 (by omega)
        rw [dif_neg h0, dif_neg hjk, dif_neg (by omega : j + 1 ≠ 0), dif_neg h1k]
        have heq0 : (⟨j + 1 - 1, by omega⟩ : Fin k) = ⟨j, hjt⟩ := Fin.ext (by dsimp)
        have heq1 : (⟨j + 1, by omega⟩ : Fin k) = ⟨j + 1, hjt1⟩ := Fin.ext rfl
        rw [heq0, heq1]
        linarith
    have hstep : ∀ d : ℕ, ∀ j : ℕ, (hj : j + d + 1 < k + 1) →
        mid ⟨j, by omega⟩ < mid ⟨j + d + 1, hj⟩ := by
      intro d
      induction d with
      | zero => intro j hj; exact hmono_succ j hj
      | succ d ih =>
        intro j hj
        exact lt_trans (ih j (by omega)) (hmono_succ (j + d + 1) hj)
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have hab' : a.1 < b.1 := hab
    have hdiff : b.1 = a.1 + (b.1 - a.1 - 1) + 1 := by omega
    have hfin := hstep (b.1 - a.1 - 1) a.1 (by omega)
    have ha_eq : (⟨a.1, ha_lt⟩ : Fin (k + 1)) = a := Fin.ext rfl
    have hb_eq : (⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ : Fin (k + 1)) = b := Fin.ext hdiff.symm
    rw [← ha_eq, ← hb_eq]
    exact hfin
  let spMid : ∀ j : Fin (k + 1), SpectralSplit Q (H (mid j)) :=
    fun j => Classical.choose (hex_split (mid j) (hmid_ne j))
  have hspMid_tr : ∀ j : Fin (k + 1),
      (spMid j).Ppos.trace.re =
        ((Finset.univ.filter fun i => qM i = 1 ∧ mid j < mM i).card : ℝ) :=
    fun j => Classical.choose_spec (hex_split (mid j) (hmid_ne j))
  let Pmid : Fin (k + 1) → Matrix n n ℂ := fun j => (spMid j).Ppos
  have hPmid_zero : Pmid 0 = Q := by
    have hm0 : mid 0 = lam ⟨0, hk⟩ - 1 := by simp [mid]
    have hfilt : (Finset.univ.filter fun i => qM i = 1 ∧ mid 0 < mM i) =
        (Finset.univ.filter fun i => qM i = 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hqi
      obtain ⟨j, hj⟩ := hmem_lam i hqi
      have hge : lam ⟨0, hk⟩ ≤ mM i := by rw [← hj]; exact hfin_le hk j.isLt (Nat.zero_le _)
      linarith
    have htr0 : (spMid 0).Ppos.trace.re = Q.trace.re := by
      rw [hspMid_tr 0, hfilt, hQ_tr_card]
    have hneg_eq : (spMid 0).Pneg = Q - Pmid 0 := eq_sub_of_add_eq' (spMid 0).sum_P
    have hneg_tr : (spMid 0).Pneg.trace.re = 0 := by
      rw [hneg_eq, Matrix.trace_sub, Complex.sub_re, htr0, sub_self]
    have hneg0 : (spMid 0).Pneg = 0 := (spMid 0).Pneg_psd.trace_eq_zero_iff.mp hneg_tr
    rw [hneg0] at hneg_eq
    exact (sub_eq_zero.mp hneg_eq.symm).symm
  have hPmid_last : Pmid (Fin.last k) = 0 := by
    have hmk : mid (Fin.last k) = lam ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1 := by
      have hlast : (Fin.last k : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := rfl
      rw [hlast, hmid_apply k (Nat.lt_succ_self k)]
      have hkne : k ≠ 0 := Nat.ne_of_gt hk
      simp only [hkne, ↓reduceDIte]
    have hfilt : (Finset.univ.filter fun i => qM i = 1 ∧ mid (Fin.last k) < mM i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ ⟨hqi, hlt⟩
      obtain ⟨j, hj⟩ := hmem_lam i hqi
      have hj_lt := j.isLt
      have hle : mM i ≤ lam ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
        rw [← hj]; exact hfin_le hj_lt _ (by omega)
      linarith
    have htrk : (Pmid (Fin.last k)).trace.re = 0 := by
      change (spMid (Fin.last k)).Ppos.trace.re = 0
      rw [hspMid_tr (Fin.last k), hfilt, Finset.card_empty, Nat.cast_zero]
    exact (spMid (Fin.last k)).Ppos_psd.trace_eq_zero_iff.mp htrk
  let E : Fin k → Matrix n n ℂ := fun j => Pmid j.castSucc - Pmid j.succ
  have hE_sum : ∑ j : Fin k, E j = Q := by
    have htele : ∀ t : ℕ, (ht : t ≤ k) →
        ∑ j ∈ Finset.range t, (if h : j < k then E ⟨j, h⟩ else 0) =
          Pmid 0 - Pmid ⟨t, Nat.lt_succ_of_le ht⟩ := by
      intro t
      induction t with
      | zero => intro _; simp [Fin.zero_eta]
      | succ t ih =>
        intro ht
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le ht), dif_pos (Nat.lt_of_succ_le ht)]
        dsimp only [E]
        have h1 : (⟨t, ht⟩ : Fin k).castSucc = ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩ := rfl
        have h2 : (⟨t, ht⟩ : Fin k).succ = ⟨t + 1, Nat.lt_succ_of_le ht⟩ := rfl
        rw [h1, h2]
        exact sub_add_sub_cancel _ _ _
    have hsum_range : ∑ j : Fin k, E j =
        ∑ j ∈ Finset.range k, (if h : j < k then E ⟨j, h⟩ else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < k then E ⟨j, h⟩ else 0)]
      refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    rw [hsum_range, htele k (le_refl k)]
    have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [hlast, hPmid_zero, hPmid_last, sub_zero]
  have hE_herm : ∀ j, IsHermitian (E j) := fun j =>
    (spMid j.castSucc).Ppos_herm.sub (spMid j.succ).Ppos_herm
  have hPmid_nested : ∀ {a b : Fin (k + 1)}, a ≤ b →
      Pmid a * Pmid b = Pmid b ∧ Pmid b * Pmid a = Pmid b := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨(spMid a).Ppos_idem, (spMid a).Ppos_idem⟩
    · exact ⟨(hP_nested (hmid_mono hlt) (spMid a) (spMid b)).2.1,
        (hP_nested (hmid_mono hlt) (spMid a) (spMid b)).2.2⟩
  have hmid_lo_lam : ∀ j : Fin k, mid j.castSucc < lam j := by
    intro j
    have hj_lt := j.isLt
    have hj_cs : j.castSucc = ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩ := rfl
    rw [hj_cs, hmid_apply j.1 (Nat.lt_succ_of_lt hj_lt)]
    split_ifs with h0 hk1
    · have hj0 : j = ⟨0, hk⟩ := Fin.ext h0
      rw [hj0]; linarith
    · omega
    · have hj1 : j.1 - 1 < k := by omega
      have hlt : lam ⟨j.1 - 1, hj1⟩ < lam j := hfin_lt hj1 hj_lt (by omega)
      linarith
  have hlam_hi_mid : ∀ j : Fin k, lam j < mid j.succ := by
    intro j
    have hj_lt := j.isLt
    have hj_s : j.succ = ⟨j.1 + 1, Nat.add_lt_add_right hj_lt 1⟩ := rfl
    rw [hj_s, hmid_apply (j.1 + 1) (Nat.add_lt_add_right hj_lt 1)]
    have h0s : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
    by_cases hk1 : j.1 + 1 = k
    · have hjk : j = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      rw [dif_neg h0s, dif_pos hk1, ← hjk]
      linarith
    · have hj1 : j.1 + 1 < k := by omega
      have hlt : lam j < lam ⟨j.1 + 1, hj1⟩ := hfin_lt hj_lt hj1 (by omega)
      have heq0 : (⟨j.1 + 1 - 1, by rw [Nat.add_sub_cancel]; exact hj_lt⟩ : Fin k) = j :=
        Fin.ext (Nat.add_sub_cancel _ 1)
      have heq1 : (⟨j.1 + 1, hj1⟩ : Fin k) = ⟨j.1 + 1, hj1⟩ := rfl
      rw [dif_neg h0s, dif_neg hk1, heq0]
      linarith
  have hmid_lo_above : ∀ j : Fin k, (j.1 = 0 ∨ ∃ hj : 0 < j.1, lam ⟨j.1 - 1, by omega⟩ < mid j.castSucc) := by
    intro j
    have hj_lt := j.isLt
    by_cases h0 : j.1 = 0
    · exact Or.inl h0
    · refine Or.inr ⟨Nat.pos_of_ne_zero h0, ?_⟩
      have hj_cs : j.castSucc = ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩ := rfl
      rw [hj_cs, hmid_apply j.1 (Nat.lt_succ_of_lt hj_lt)]
      have hjk : j.1 ≠ k := by omega
      rw [dif_neg h0, dif_neg hjk]
      have hj1 : j.1 - 1 < k := by omega
      have hlt : lam ⟨j.1 - 1, hj1⟩ < lam ⟨j.1, hj_lt⟩ := hfin_lt hj1 hj_lt (by omega)
      linarith
  have hmid_hi_below : ∀ j : Fin k, (j.1 + 1 = k ∨ ∃ hj : j.1 + 1 < k, mid j.succ < lam ⟨j.1 + 1, hj⟩) := by
    intro j
    have hj_lt := j.isLt
    by_cases hk1 : j.1 + 1 = k
    · exact Or.inl hk1
    · refine Or.inr ⟨by omega, ?_⟩
      have hj_s : j.succ = ⟨j.1 + 1, Nat.add_lt_add_right hj_lt 1⟩ := rfl
      rw [hj_s, hmid_apply (j.1 + 1) (Nat.add_lt_add_right hj_lt 1)]
      have h0s : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
      rw [dif_neg h0s, dif_neg hk1]
      have hj1 : j.1 + 1 < k := by omega
      have hlt : lam ⟨j.1, hj_lt⟩ < lam ⟨j.1 + 1, hj1⟩ := hfin_lt hj_lt hj1 (by omega)
      have heq : (⟨j.1 + 1 - 1, by rw [Nat.add_sub_cancel]; exact hj_lt⟩ : Fin k) = ⟨j.1, hj_lt⟩ :=
        Fin.ext (Nat.add_sub_cancel _ 1)
      rw [heq]
      linarith
  have hinterval_eq_lo : ∀ j : Fin k, ∀ s : ℝ, mid j.castSucc < s → s < lam j →
      ∃ sp : SpectralSplit Q (H s), sp.Ppos = Pmid j.castSucc := by
    intro j s hs1 hs2
    have hj_lt := j.isLt
    have hs_ne : ∀ j' : Fin k, s ≠ lam j' := by
      intro j' heq
      have hj'_lt := j'.isLt
      rcases le_or_gt j j' with hle | hlt
      · linarith [hlam_mono.monotone hle]
      · rcases hmid_lo_above j with h0 | ⟨hjpos, hgt⟩
        · have : j'.1 < j.1 := hlt; omega
        · have hle : lam j' ≤ lam ⟨j.1 - 1, by omega⟩ := hfin_le hj'_lt _ (Nat.le_sub_one_of_lt hlt)
          linarith
    obtain ⟨sp, hsp_tr⟩ := hex_split s hs_ne
    have hfilt : (Finset.univ.filter fun i => qM i = 1 ∧ mid j.castSucc < mM i) =
        (Finset.univ.filter fun i => qM i = 1 ∧ s < mM i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hqi, hlt⟩
        refine ⟨hqi, ?_⟩
        obtain ⟨j', hj'⟩ := hmem_lam i hqi
        have hj'_lt := j'.isLt
        rw [← hj'] at hlt ⊢
        rcases lt_or_ge j' j with hjj | hjj
        · rcases hmid_lo_above j with h0 | ⟨_, hgt⟩
          · have : j'.1 < j.1 := hjj; omega
          · have : lam j' ≤ lam ⟨j.1 - 1, by omega⟩ := hfin_le hj'_lt _ (Nat.le_sub_one_of_lt hjj)
            linarith
        · exact lt_of_lt_of_le hs2 (hlam_mono.monotone hjj)
      · rintro ⟨hqi, hlt⟩; exact ⟨hqi, lt_trans hs1 hlt⟩
    have htr_eq : (spMid j.castSucc).Ppos.trace.re = sp.Ppos.trace.re := by
      rw [hspMid_tr, hsp_tr, hfilt]
    exact ⟨sp, (hP_const hs1 (spMid j.castSucc) sp htr_eq).symm⟩
  have hinterval_eq_hi : ∀ j : Fin k, ∀ s : ℝ, lam j < s → s < mid j.succ →
      ∃ sp : SpectralSplit Q (H s), sp.Ppos = Pmid j.succ := by
    intro j s hs1 hs2
    have hj_lt := j.isLt
    have hs_ne : ∀ j' : Fin k, s ≠ lam j' := by
      intro j' heq
      have hj'_lt := j'.isLt
      rcases le_or_gt j' j with hle | hlt
      · linarith [hlam_mono.monotone hle]
      · rcases hmid_hi_below j with hk1 | ⟨hjlt, hlt_m⟩
        · have : j.1 < j'.1 := hlt; omega
        · have hjge : lam ⟨j.1 + 1, hjlt⟩ ≤ lam j' := hfin_le hjlt hj'_lt hlt
          linarith
    obtain ⟨sp, hsp_tr⟩ := hex_split s hs_ne
    have hfilt : (Finset.univ.filter fun i => qM i = 1 ∧ s < mM i) =
        (Finset.univ.filter fun i => qM i = 1 ∧ mid j.succ < mM i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hqi, hlt⟩
        refine ⟨hqi, ?_⟩
        obtain ⟨j', hj'⟩ := hmem_lam i hqi
        have hj'_lt := j'.isLt
        rw [← hj'] at hlt ⊢
        rcases le_or_gt j' j with hle | hgt
        · linarith [hlam_mono.monotone hle]
        · rcases hmid_hi_below j with hk1 | ⟨hjlt, hlt_m⟩
          · have : j.1 < j'.1 := hgt; omega
          · exact lt_of_lt_of_le hlt_m (hfin_le hjlt hj'_lt hgt)
      · rintro ⟨hqi, hlt⟩; exact ⟨hqi, lt_trans hs2 hlt⟩
    have htr_eq : sp.Ppos.trace.re = (spMid j.succ).Ppos.trace.re := by
      rw [hsp_tr, hspMid_tr, hfilt]
    exact ⟨sp, hP_const hs2 sp (spMid j.succ) htr_eq⟩
  have hoff_diag : ∀ i j : Fin k, i ≠ j → E j * ωMat * E i = 0 ∧ E j * ρMat * E i = 0 := by
    have hlt_case : ∀ i j : Fin k, i < j → E j * ωMat * E i = 0 ∧ E j * ρMat * E i = 0 := by
      intro i j hij
      let s₁ : ℝ := (2 * lam i + mid i.succ) / 3
      let s₂ : ℝ := (lam i + 2 * mid i.succ) / 3
      have hm_gt := hlam_hi_mid i
      have hs1_lo : lam i < s₁ := by dsimp [s₁]; linarith
      have hs1_hi : s₁ < mid i.succ := by dsimp [s₁]; linarith
      have hs2_lo : lam i < s₂ := by dsimp [s₂]; linarith
      have hs2_hi : s₂ < mid i.succ := by dsimp [s₂]; linarith
      have hs12 : s₁ ≠ s₂ := by dsimp [s₁, s₂]; linarith
      have hzero_s : ∀ s : ℝ, lam i < s → s < mid i.succ → E j * H s * E i = 0 := by
        intro s hsl hsh
        obtain ⟨sp, hsp⟩ := hinterval_eq_hi i s hsl hsh
        have hEj : E j * sp.Ppos = E j := by
          have hle1 : i.succ ≤ j.castSucc := Fin.le_def.mpr hij
          have hle2 : i.succ ≤ j.succ := le_trans hle1 (le_of_lt Fin.castSucc_lt_succ)
          dsimp only [E]
          rw [hsp, Matrix.sub_mul, (hPmid_nested hle1).2, (hPmid_nested hle2).2]
        have hEi : sp.Pneg * E i = E i := by
          have hPneg : sp.Pneg = Q - sp.Ppos := eq_sub_of_add_eq' sp.sum_P
          have hQ_Ei : Q * E i = E i := by
            dsimp only [E]
            rw [Matrix.mul_sub, (spMid i.castSucc).Q_mul_Ppos, (spMid i.succ).Q_mul_Ppos]
          have hP_Ei : sp.Ppos * E i = 0 := by
            have hle : i.castSucc ≤ i.succ := le_of_lt Fin.castSucc_lt_succ
            dsimp only [E]
            rw [hsp, Matrix.mul_sub, (hPmid_nested hle).2, (spMid i.succ).Ppos_idem, sub_self]
          rw [hPneg, Matrix.sub_mul, hQ_Ei, hP_Ei, sub_zero]
        calc
          E j * H s * E i = (E j * sp.Ppos) * H s * (sp.Pneg * E i) := by rw [hEj, hEi]
          _ = E j * (sp.Ppos * H s * sp.Pneg) * E i := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [sp.Ppos_mul_H_Pneg, Matrix.mul_zero, Matrix.zero_mul]
      have hz1 := hzero_s s₁ hs1_lo hs1_hi
      have hz2 := hzero_s s₂ hs2_lo hs2_hi
      have hHdiff : H s₁ - H s₂ = ((s₂ - s₁ : ℝ) : ℂ) • ωMat := by
        simp only [H, Complex.ofReal_sub]
        ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hdiff : ((s₂ - s₁ : ℝ) : ℂ) • (E j * ωMat * E i) = 0 := by
        calc
          ((s₂ - s₁ : ℝ) : ℂ) • (E j * ωMat * E i)
              = E j * (H s₁ - H s₂) * E i := by
                rw [hHdiff, Matrix.mul_smul, Matrix.smul_mul]
          _ = E j * H s₁ * E i - E j * H s₂ * E i := by simp only [Matrix.mul_sub, Matrix.sub_mul]
          _ = 0 := by rw [hz1, hz2, sub_zero]
      have hω0 : E j * ωMat * E i = 0 := by
        have hneC : ((s₂ - s₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hs12.symm)
        exact (smul_eq_zero.mp hdiff).resolve_left hneC
      have hρ0 : E j * ρMat * E i = 0 := by
        have h1 : E j * ρMat * E i - (s₁ : ℂ) • (E j * ωMat * E i) = 0 := by
          simpa only [H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using hz1
        rw [hω0, smul_zero, sub_zero] at h1
        exact h1
      exact ⟨hω0, hρ0⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_case i j hlt
    · obtain ⟨hω0, hρ0⟩ := hlt_case j i hgt
      have h1 : E j * ωMat * E i = (E i * ωMat * E j)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hE_herm i).eq, (hE_herm j).eq,
          hω_herm.eq, Matrix.mul_assoc]
      have h2 : E j * ρMat * E i = (E i * ρMat * E j)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hE_herm i).eq, (hE_herm j).eq,
          hρ_herm.eq, Matrix.mul_assoc]
      exact ⟨by rw [h1, hω0, Matrix.conjTranspose_zero], by rw [h2, hρ0, Matrix.conjTranspose_zero]⟩
  have hdiag_block : ∀ j : Fin k, E j * ρMat * E j = (lam j : ℂ) • (E j * ωMat * E j) := by
    intro j
    let A := E j * ρMat * E j
    let B := E j * ωMat * E j
    have hA_herm : IsHermitian A := by
      simpa only [(hE_herm j).eq] using hρ_herm.conj_right (E j)
    have hB_herm : IsHermitian B := by
      simpa only [(hE_herm j).eq] using hω_herm.conj_right (E j)
    have hlo_psd : ∀ s : ℝ, mid j.castSucc < s → s < lam j →
        IsPosSemidef (E j * H s * E j) := by
      intro s hs1 hs2
      obtain ⟨sp, hsp⟩ := hinterval_eq_lo j s hs1 hs2
      have hEj : E j * sp.Ppos = E j := by
        have hle : j.castSucc ≤ j.succ := le_of_lt Fin.castSucc_lt_succ
        dsimp only [E]
        rw [hsp, Matrix.sub_mul, (spMid j.castSucc).Ppos_idem, (hPmid_nested hle).2]
      have hEj' : sp.Ppos * E j = E j := by
        have hle : j.castSucc ≤ j.succ := le_of_lt Fin.castSucc_lt_succ
        dsimp only [E]
        rw [hsp, Matrix.mul_sub, (spMid j.castSucc).Ppos_idem, (hPmid_nested hle).1]
      have heq : E j * H s * E j = E j * sp.Hpos * E j := by
        calc
          E j * H s * E j = (E j * sp.Ppos) * H s * (sp.Ppos * E j) := by rw [hEj, hEj']
          _ = E j * (sp.Ppos * H s * sp.Ppos) * E j := by simp only [Matrix.mul_assoc]
          _ = E j * sp.Hpos * E j := by rw [sp.Ppos_H_Ppos]
      rw [heq]
      simpa only [(hE_herm j).eq] using sp.Hpos_psd.conj_right (E j)
    have hhi_psd : ∀ s : ℝ, lam j < s → s < mid j.succ →
        IsPosSemidef (-(E j * H s * E j)) := by
      intro s hs1 hs2
      obtain ⟨sp, hsp⟩ := hinterval_eq_hi j s hs1 hs2
      have hEj : E j * sp.Pneg = E j := by
        have hPneg : sp.Pneg = Q - sp.Ppos := eq_sub_of_add_eq' sp.sum_P
        have hle : j.castSucc ≤ j.succ := le_of_lt Fin.castSucc_lt_succ
        have hE_Q : E j * Q = E j := by
          dsimp only [E]
          rw [Matrix.sub_mul, (spMid j.castSucc).Ppos_mul_Q, (spMid j.succ).Ppos_mul_Q]
        have hE_P : E j * sp.Ppos = 0 := by
          dsimp only [E]
          rw [hsp, Matrix.sub_mul, (hPmid_nested hle).1, (spMid j.succ).Ppos_idem, sub_self]
        rw [hPneg, Matrix.mul_sub, hE_Q, hE_P, sub_zero]
      have hEj' : sp.Pneg * E j = E j := by
        have hPneg : sp.Pneg = Q - sp.Ppos := eq_sub_of_add_eq' sp.sum_P
        have hle : j.castSucc ≤ j.succ := le_of_lt Fin.castSucc_lt_succ
        have hQ_E : Q * E j = E j := by
          dsimp only [E]
          rw [Matrix.mul_sub, (spMid j.castSucc).Q_mul_Ppos, (spMid j.succ).Q_mul_Ppos]
        have hP_E : sp.Ppos * E j = 0 := by
          dsimp only [E]
          rw [hsp, Matrix.mul_sub, (hPmid_nested hle).2, (spMid j.succ).Ppos_idem, sub_self]
        rw [hPneg, Matrix.sub_mul, hQ_E, hP_E, sub_zero]
      have heq : -(E j * H s * E j) = E j * sp.Hneg * E j := by
        calc
          -(E j * H s * E j) = -(E j * sp.Pneg * H s * (sp.Pneg * E j)) := by
            rw [hEj, hEj']
          _ = E j * (-(sp.Pneg * H s * sp.Pneg)) * E j := by
            simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
          _ = E j * sp.Hneg * E j := by rw [sp.Pneg_H_Pneg, neg_neg]
      rw [heq]
      simpa only [(hE_herm j).eq] using sp.Hneg_psd.conj_right (E j)
    refine IsHermitian.ext_quadForm hA_herm (hB_herm.smul_real (lam j)) fun v => ?_
    let α : ℝ := (star v ⬝ᵥ (A *ᵥ v)).re
    let β : ℝ := (star v ⬝ᵥ (B *ᵥ v)).re
    have hRHS : (star v ⬝ᵥ (((lam j : ℂ) • B) *ᵥ v)).re = lam j * β := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hRHS]
    have hquad_H : ∀ s : ℝ, (star v ⬝ᵥ ((E j * H s * E j) *ᵥ v)).re = α - s * β := by
      intro s
      have hsplit : E j * H s * E j = A - (s : ℂ) • B := by
        simp only [A, B, H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hsplit, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
    have hle_lo : lam j * β ≤ α := by
      by_contra hlt
      push Not at hlt
      let δ := lam j - mid j.castSucc
      have hδ : 0 < δ := sub_pos.mpr (hmid_lo_lam j)
      let ε := min (δ / 2) ((lam j * β - α) / (|β| + 1))
      have hε_pos : 0 < ε := lt_min (half_pos hδ) (div_pos (sub_pos.mpr hlt) (by positivity))
      have hs1 : mid j.castSucc < lam j - ε := by
        have h1 : ε ≤ δ / 2 := min_le_left _ _
        linarith
      have hs2 : lam j - ε < lam j := sub_lt_self _ hε_pos
      have hpsd := (hlo_psd (lam j - ε) hs1 hs2).2 v
      rw [hquad_H (lam j - ε)] at hpsd
      have hε_bound : ε * (|β| + 1) ≤ lam j * β - α := by
        have h1 : ε ≤ (lam j * β - α) / (|β| + 1) := min_le_right _ _
        exact (le_div_iff₀ (by positivity)).mp h1
      have hεβ : ε * β ≤ ε * |β| := mul_le_mul_of_nonneg_left (le_abs_self β) (le_of_lt hε_pos)
      nlinarith
    have hle_hi : α ≤ lam j * β := by
      by_contra hlt
      push Not at hlt
      let δ := mid j.succ - lam j
      have hδ : 0 < δ := sub_pos.mpr (hlam_hi_mid j)
      let ε := min (δ / 2) ((α - lam j * β) / (|β| + 1))
      have hε_pos : 0 < ε := lt_min (half_pos hδ) (div_pos (sub_pos.mpr hlt) (by positivity))
      have hs1 : lam j < lam j + ε := lt_add_of_pos_right _ hε_pos
      have hs2 : lam j + ε < mid j.succ := by
        have h1 : ε ≤ δ / 2 := min_le_left _ _
        linarith
      have hpsd := (hhi_psd (lam j + ε) hs1 hs2).2 v
      rw [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re, hquad_H (lam j + ε)] at hpsd
      have hε_bound : ε * (|β| + 1) ≤ α - lam j * β := by
        have h1 : ε ≤ (α - lam j * β) / (|β| + 1) := min_le_right _ _
        exact (le_div_iff₀ (by positivity)).mp h1
      have hεβ : ε * β ≤ ε * |β| := mul_le_mul_of_nonneg_left (le_abs_self β) (le_of_lt hε_pos)
      nlinarith
    exact le_antisymm hle_hi hle_lo
  have hω_sandwich : ∀ j : Fin k, ωMat * E j = E j * ωMat * E j ∧ E j * ωMat = E j * ωMat * E j := by
    intro j
    have hL : ωMat * E j = E j * ωMat * E j := by
      calc
        ωMat * E j = (Q * ωMat) * E j := by rw [hQ_ω]
        _ = (∑ i : Fin k, E i) * ωMat * E j := by rw [hE_sum]
        _ = ∑ i : Fin k, E i * ωMat * E j := by simp only [Matrix.sum_mul]
        _ = E j * ωMat * E j := by
              rw [Finset.sum_eq_single j]
              · intro i _ hij; exact (hoff_diag j i hij.symm).1
              · intro hmem; exact absurd (Finset.mem_univ j) hmem
    have hR : E j * ωMat = E j * ωMat * E j := by
      calc
        E j * ωMat = E j * (ωMat * Q) := by rw [hω_Q]
        _ = E j * (ωMat * ∑ i : Fin k, E i) := by rw [hE_sum]
        _ = ∑ i : Fin k, E j * ωMat * E i := by simp only [Matrix.mul_sum, Matrix.mul_assoc]
        _ = E j * ωMat * E j := by
              rw [Finset.sum_eq_single j]
              · intro i _ hij; exact (hoff_diag i j hij).1
              · intro hmem; exact absurd (Finset.mem_univ j) hmem
    exact ⟨hL, hR⟩
  have hρ_decomp : ρMat = ∑ j : Fin k, (lam j : ℂ) • (E j * ωMat * E j) := by
    calc
      ρMat = Q * ρMat * Q := hQ_ρ_Q.symm
      _ = (∑ i : Fin k, E i) * ρMat * (∑ j : Fin k, E j) := by rw [hE_sum]
      _ = (∑ i : Fin k, E i * ρMat) * (∑ j : Fin k, E j) := by rw [Matrix.sum_mul]
      _ = ∑ i : Fin k, (E i * ρMat) * (∑ j : Fin k, E j) := by rw [Matrix.sum_mul]
      _ = ∑ i : Fin k, ∑ j : Fin k, E i * ρMat * E j := by
            refine Finset.sum_congr rfl fun i _ => Matrix.mul_sum _ _ _
      _ = ∑ j : Fin k, E j * ρMat * E j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · intro i _ hij; exact (hoff_diag j i hij.symm).2
            · intro hmem; exact absurd (Finset.mem_univ j) hmem
      _ = ∑ j : Fin k, (lam j : ℂ) • (E j * ωMat * E j) := by
            refine Finset.sum_congr rfl fun j _ => hdiag_block j
  rw [hρ_decomp, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  calc
    E j * ωMat * E j * ωMat = (ωMat * E j) * ωMat := by rw [← (hω_sandwich j).1]
    _ = ωMat * (E j * ωMat) := Matrix.mul_assoc _ _ _
    _ = ωMat * (E j * ωMat * E j) := by congr 1; exact (hω_sandwich j).2

/-- Helper: two commuting spectral splits of `ρMat - s • ωMat` on the positive support `Q` of `ω`
with `s₁ < s₂` satisfy nestedness (`Ppos(s₂) ≤ Ppos(s₁)`). -/
theorem spectralSplit_nested
    {Uω : Matrix n n ℂ} (hUω : IsUnitary Uω) {μ : n → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {ρMat : Matrix n n ℂ} (ω : DensityState n)
    (hω_diag : ω.mat = diagConjugate Uω μ)
    {s₁ s₂ : ℝ} (hlt : s₁ < s₂)
    (sp₁ : SpectralSplit (diagConjugate Uω (fun i => if 0 < μ i then 1 else 0)) (ρMat - (s₁ : ℂ) • ω.mat))
    (sp₂ : SpectralSplit (diagConjugate Uω (fun i => if 0 < μ i then 1 else 0)) (ρMat - (s₂ : ℂ) • ω.mat))
    (hcomm : Commute sp₁.Ppos sp₂.Ppos) :
    sp₁.Pneg * sp₂.Ppos = 0 ∧ sp₁.Ppos * sp₂.Ppos = sp₂.Ppos ∧ sp₂.Ppos * sp₁.Ppos = sp₂.Ppos := by
  let Q := diagConjugate Uω (fun i => if 0 < μ i then 1 else 0)
  let H : ℝ → Matrix n n ℂ := fun s => ρMat - (s : ℂ) • ω.mat
  have hcomm_neg : Commute sp₁.Pneg sp₂.Ppos := by
    have hPneg : sp₁.Pneg = Q - sp₁.Ppos := eq_sub_of_add_eq' sp₁.sum_P
    rw [Commute, SemiconjBy, hPneg, Matrix.sub_mul, Matrix.mul_sub, sp₂.Q_mul_Ppos,
      sp₂.Ppos_mul_Q, hcomm.eq]
  let R := sp₁.Pneg * sp₂.Ppos
  have hR_herm : IsHermitian R := by
    dsimp only [R]
    rw [IsHermitian, Matrix.conjTranspose_mul, sp₂.Ppos_herm.eq, sp₁.Pneg_herm.eq]
    exact hcomm_neg.eq.symm
  have hR_idem : R * R = R := by
    calc
      R * R = (sp₁.Pneg * sp₂.Ppos) * (sp₁.Pneg * sp₂.Ppos) := rfl
      _ = (sp₁.Pneg * sp₁.Pneg) * (sp₂.Ppos * sp₂.Ppos) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc sp₂.Ppos sp₁.Pneg, ← hcomm_neg.eq, Matrix.mul_assoc]
      _ = R := by rw [sp₁.Pneg_idem, sp₂.Ppos_idem]
  have hR_psd : IsPosSemidef R := by
    have hG : Rᴴ * R = R := by rw [hR_herm.eq, hR_idem]
    rw [← hG]; exact IsPosSemidef.gram R
  have hQR : Q * R * Q = R := by
    calc Q * R * Q = (Q * sp₁.Pneg) * (sp₂.Ppos * Q) := by simp only [R, Matrix.mul_assoc]
      _ = R := by rw [sp₁.Q_mul_Pneg, sp₂.Ppos_mul_Q]
  have hR_Pneg : R * sp₁.Pneg = R := by
    calc R * sp₁.Pneg = sp₂.Ppos * (sp₁.Pneg * sp₁.Pneg) := by
            simp only [R, hcomm_neg.eq, Matrix.mul_assoc]
      _ = R := by rw [sp₁.Pneg_idem, ← hcomm_neg.eq]
  have hPneg_R : sp₁.Pneg * R = R := by
    calc sp₁.Pneg * R = (sp₁.Pneg * sp₁.Pneg) * sp₂.Ppos := by simp only [R, Matrix.mul_assoc]
      _ = R := by rw [sp₁.Pneg_idem]
  have hR_Ppos : R * sp₂.Ppos = R := by
    calc R * sp₂.Ppos = sp₁.Pneg * (sp₂.Ppos * sp₂.Ppos) := by simp only [R, Matrix.mul_assoc]
      _ = R := by rw [sp₂.Ppos_idem]
  have hPpos_R : sp₂.Ppos * R = R := by
    calc sp₂.Ppos * R = (sp₂.Ppos * sp₂.Ppos) * sp₁.Pneg := by
            simp only [R, hcomm_neg.eq, Matrix.mul_assoc]
      _ = R := by rw [sp₂.Ppos_idem, ← hcomm_neg.eq]
  have h1_neg : IsPosSemidef (-(R * H s₁ * R)) := by
    have heq : -(R * H s₁ * R) = R * sp₁.Hneg * R := by
      calc
        -(R * H s₁ * R) = -((R * sp₁.Pneg) * H s₁ * (sp₁.Pneg * R)) := by rw [hR_Pneg, hPneg_R]
        _ = R * (-(sp₁.Pneg * H s₁ * sp₁.Pneg)) * R := by
          simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
        _ = R * sp₁.Hneg * R := by rw [sp₁.Pneg_H_Pneg, neg_neg]
    rw [heq]
    simpa only [hR_herm.eq] using sp₁.Hneg_psd.conj_right R
  have h2_pos : IsPosSemidef (R * H s₂ * R) := by
    have heq : R * H s₂ * R = R * sp₂.Hpos * R := by
      calc
        R * H s₂ * R = (R * sp₂.Ppos) * H s₂ * (sp₂.Ppos * R) := by rw [hR_Ppos, hPpos_R]
        _ = R * (sp₂.Ppos * H s₂ * sp₂.Ppos) * R := by simp only [Matrix.mul_assoc]
        _ = R * sp₂.Hpos * R := by rw [sp₂.Ppos_H_Ppos]
    rw [heq]
    simpa only [hR_herm.eq] using sp₂.Hpos_psd.conj_right R
  have hdiff_eq : (s₂ - s₁ : ℂ) • (R * ω.mat * R) = R * H s₁ * R - R * H s₂ * R := by
    have hHdiff : H s₁ - H s₂ = (s₂ - s₁ : ℂ) • ω.mat := by
      simp only [H]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hHdiff, Matrix.mul_smul, Matrix.smul_mul]
  have hneg_diff : IsPosSemidef (-((s₂ - s₁ : ℂ) • (R * ω.mat * R))) := by
    have heq : -((s₂ - s₁ : ℂ) • (R * ω.mat * R)) = -(R * H s₁ * R) + R * H s₂ * R := by
      rw [hdiff_eq, neg_sub, sub_eq_add_neg, add_comm]
    rw [heq]
    exact h1_neg.add h2_pos
  have hpos_diff : IsPosSemidef ((s₂ - s₁ : ℂ) • (R * ω.mat * R)) := by
    have hRωR : IsPosSemidef (R * ω.mat * R) := by
      simpa only [hR_herm.eq] using ω.psd.conj_right R
    have hsc : (s₂ - s₁ : ℂ) = ((s₂ - s₁ : ℝ) : ℂ) := by simp
    rw [hsc]
    exact hRωR.smul_nonneg (sub_nonneg.mpr (le_of_lt hlt))
  have htr_diff : ((s₂ - s₁ : ℂ) • (R * ω.mat * R)).trace.re = 0 := by
    have htr_neg : (-((s₂ - s₁ : ℂ) • (R * ω.mat * R))).trace.re ≥ 0 := hneg_diff.trace_nonneg
    have htr_pos : ((s₂ - s₁ : ℂ) • (R * ω.mat * R)).trace.re ≥ 0 := hpos_diff.trace_nonneg
    rw [Matrix.trace_neg, Complex.neg_re] at htr_neg
    linarith
  have htr_Rω : (diagConjugate Uω μ * R).trace.re = 0 := by
    rw [← hω_diag]
    rw [← Complex.ofReal_sub] at htr_diff
    have h1 : ((s₂ - s₁ : ℝ) * (R * ω.mat * R).trace.re) = 0 := by
      simpa only [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] using htr_diff
    have h2 : (R * ω.mat * R).trace.re = 0 :=
      (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (ne_of_gt hlt))
    have htr_eq : (ω.mat * R).trace = (R * ω.mat * R).trace := by
      calc
        (ω.mat * R).trace = (ω.mat * (R * R)).trace := by rw [hR_idem]
        _ = ((ω.mat * R) * R).trace := by rw [← Matrix.mul_assoc]
        _ = (R * (ω.mat * R)).trace := Matrix.trace_mul_comm _ _
        _ = (R * ω.mat * R).trace := by rw [← Matrix.mul_assoc]
    rw [htr_eq, h2]
  have hR0 : R = 0 := diagConjugate_eq_zero_of_psd_trace_zero hUω hμ (fun _ hi => hi) hR_psd hQR htr_Rω
  have h12 : sp₁.Ppos * sp₂.Ppos = sp₂.Ppos := by
    have hPpos1 : sp₁.Ppos = Q - sp₁.Pneg := eq_sub_of_add_eq sp₁.sum_P
    rw [hPpos1, Matrix.sub_mul, sp₂.Q_mul_Ppos]
    change sp₂.Ppos - R = sp₂.Ppos
    rw [hR0, sub_zero]
  exact ⟨hR0, h12, by rw [← hcomm.eq, h12]⟩

/-- Helper: given the midpoint support triple `(Q, ωSqrt, ωInvSqrt)` and rescaled operator `M`,
marginal invariance of `ρ` and `ω` under `Φ` forces `ρ.mat * ω.mat = ω.mat * ρ.mat`. -/
theorem commute_of_support_triple (Φ : KrausChannel ι n (n × n))
    (ρ : DensityState n) (ω : DensityState n)
    (hρR' : partialTraceRight (Φ.apply ρ.mat) = ρ.mat)
    (hρL' : partialTraceLeft (Φ.apply ρ.mat) = ρ.mat)
    (hωMargR : partialTraceRight (Φ.apply ω.mat) = ω.mat)
    (hωMargL : partialTraceLeft (Φ.apply ω.mat) = ω.mat)
    {Uω : Matrix n n ℂ} (hUω : IsUnitary Uω) {μ : n → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hω_diag : ω.mat = diagConjugate Uω μ)
    {ωSqrt ωInvSqrt M : Matrix n n ℂ}
    (hQ_herm : IsHermitian (diagConjugate Uω (fun i => if 0 < μ i then 1 else 0)))
    (hQ_idem : diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) *
      diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) =
      diagConjugate Uω (fun i => if 0 < μ i then 1 else 0))
    (hωInv_herm : IsHermitian ωInvSqrt)
    (hωSqrt_sq : ωSqrt * ωSqrt = ω.mat)
    (hωInv_sqrt : ωInvSqrt * ωSqrt = diagConjugate Uω (fun i => if 0 < μ i then 1 else 0))
    (hωSqrt_inv : ωSqrt * ωInvSqrt = diagConjugate Uω (fun i => if 0 < μ i then 1 else 0))
    (hQ_ωSqrt : diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) * ωSqrt = ωSqrt)
    (hQ_ωInv : diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) * ωInvSqrt = ωInvSqrt)
    (hQ_ρ : diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) * ρ.mat = ρ.mat)
    (hρ_Q : ρ.mat * diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) = ρ.mat)
    (hQ_ρ_Q : diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) * ρ.mat *
      diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) = ρ.mat)
    (hQ_ω : diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) * ω.mat = ω.mat)
    (hω_Q : ω.mat * diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) = ω.mat)
    (hHeisQ : diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) *
        heisenbergLeft Φ (diagConjugate Uω (fun i => if 0 < μ i then 1 else 0)) *
        diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) =
        diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) ∧
      diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) *
        heisenbergRight Φ (diagConjugate Uω (fun i => if 0 < μ i then 1 else 0)) *
        diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) =
        diagConjugate Uω (fun i => if 0 < μ i then 1 else 0))
    (hM_herm : IsHermitian M)
    (hQM : diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) * M = M)
    (hMQ : M * diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) = M)
    (hρ_eq_M : ωSqrt * M * ωSqrt = ρ.mat) :
    ρ.mat * ω.mat = ω.mat * ρ.mat := by
  classical
  let Q := diagConjugate Uω (fun i => if 0 < μ i then 1 else 0)
  obtain ⟨bM, qM, mM, hbM⟩ := commuting_hermitian_joint_basis hQ_herm hM_herm (hQM.trans hMQ.symm)
  let UM := basisUnitary bM
  have hQ_diag_M : Q = diagConjugate UM qM :=
    diagConjugate_eq_of_eigenvectors bM qM (fun k => (hbM k).1)
  have hM_diag_M : M = diagConjugate UM mM :=
    diagConjugate_eq_of_eigenvectors bM mM (fun k => (hbM k).2)
  have hqM01 : ∀ i, qM i = 0 ∨ qM i = 1 := by
    intro i
    let v := WithLp.ofLp (bM i)
    have hv : star v ⬝ᵥ v = 1 := basis_vector_normalized bM i
    have h1 : Q *ᵥ (Q *ᵥ v) = (qM i * qM i : ℂ) • v := by
      rw [(hbM i).1, Matrix.mulVec_smul, (hbM i).1, smul_smul, ← Complex.ofReal_mul]
    have h2 : Q *ᵥ (Q *ᵥ v) = (qM i : ℂ) • v := by
      rw [Matrix.mulVec_mulVec, hQ_idem, (hbM i).1]
    have heq : (qM i * qM i : ℂ) = (qM i : ℂ) := by
      calc
        (qM i * qM i : ℂ) = (qM i * qM i : ℂ) * (star v ⬝ᵥ v) := by rw [hv, mul_one]
        _ = star v ⬝ᵥ ((qM i * qM i : ℂ) • v) := by rw [dotProduct_smul, smul_eq_mul]
        _ = star v ⬝ᵥ ((qM i : ℂ) • v) := by rw [← h1, h2]
        _ = (qM i : ℂ) := by rw [dotProduct_smul, smul_eq_mul, hv, mul_one]
    have hre := congrArg Complex.re heq
    simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have hfac : qM i * (qM i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let S_M : Finset ℝ := Finset.image mM (Finset.univ.filter fun i => qM i = 1)
  have hQ_tr_card : Q.trace.re = ((Finset.univ.filter fun i => qM i = 1).card : ℝ) := by
    have hQ_eq_f : Q = diagConjugate UM (fun i => if qM i = 1 then 1 else 0) := by
      rw [hQ_diag_M]; congr 1; ext i
      rcases hqM01 i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hQ_eq_f, diagConjugate_proj_trace_re UM (basisUnitary_isUnitary bM)]
  have hS_M_ne : S_M.Nonempty := by
    rw [Finset.image_nonempty]
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hQ0 : Q = 0 := by
      have hQ_tr : Q.trace.re = 0 := by
        rw [hQ_tr_card, h_empty, Finset.card_empty, Nat.cast_zero]
      exact (diagConjugate_psd Uω fun _ => by split_ifs <;> norm_num).trace_eq_zero_iff.mp hQ_tr
    have hω0 : ω.mat = 0 := by
      have hQ0' : diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) = 0 := hQ0
      rw [← hQ_ω, hQ0', Matrix.zero_mul]
    have h1 : (1 : ℂ) = 0 := by rw [← ω.trace_one, hω0, Matrix.trace_zero]
    norm_num at h1
  obtain ⟨k, hk, lam, hlam_mono, hmem_lam_q⟩ :
      ∃ (k : ℕ) (_ : 0 < k) (lam : Fin k → ℝ),
        StrictMono lam ∧ ∀ i, qM i = 1 → ∃ j : Fin k, lam j = mM i := by
    refine ⟨S_M.card, Finset.card_pos.mpr hS_M_ne, fun j => (S_M.orderIsoOfFin rfl j).1,
      fun i j hij => (S_M.orderIsoOfFin rfl).strictMono hij, fun i hqi => ?_⟩
    obtain ⟨j, hj⟩ := (S_M.orderIsoOfFin rfl).surjective
      ⟨mM i, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi⟩, rfl⟩⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  have hnot_SM : ∀ s : ℝ, (∀ j : Fin k, s ≠ lam j) → ∀ i, qM i = 1 → mM i ≠ s := by
    intro s hs i hqi hmi
    obtain ⟨j, hj⟩ := hmem_lam_q i hqi
    exact hs j (hj.trans hmi).symm
  have hex_split : ∀ s : ℝ, (∀ j : Fin k, s ≠ lam j) →
      ∃ sp : SpectralSplit Q (ρ.mat - (s : ℂ) • ω.mat),
        sp.Ppos.trace.re = ((Finset.univ.filter fun i => qM i = 1 ∧ s < mM i).card : ℝ) := by
    intro s hs
    exact exists_spectralSplit bM qM mM hqM01 hQ_diag_M hM_diag_M hQ_herm hQ_idem
      hωInv_herm hωSqrt_sq hωInv_sqrt hωSqrt_inv hQ_ωSqrt hQ_ωInv
      hQ_ρ hρ_Q hQ_ω hω_Q hQM hρ_eq_M ρ.isHermitian ω.isHermitian s (hnot_SM s hs)
  have hsplit_fixed : ∀ s : ℝ, (sp : SpectralSplit Q (ρ.mat - (s : ℂ) • ω.mat)) →
      Q * heisenbergLeft Φ sp.Ppos * Q = sp.Ppos ∧
      Q * heisenbergRight Φ sp.Ppos * Q = sp.Ppos := by
    intro s sp
    have hL_tr : ∀ X, ((ρ.mat - (s : ℂ) • ω.mat) * heisenbergLeft Φ X).trace =
        ((ρ.mat - (s : ℂ) • ω.mat) * X).trace := by
      intro X
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
        trace_mul_heisenbergLeft Φ hρR' X, trace_mul_heisenbergLeft Φ hωMargR X]
    have hR_tr : ∀ X, ((ρ.mat - (s : ℂ) • ω.mat) * heisenbergRight Φ X).trace =
        ((ρ.mat - (s : ℂ) • ω.mat) * X).trace := by
      intro X
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
        trace_mul_heisenbergRight Φ hρL' X, trace_mul_heisenbergRight Φ hωMargL X]
    exact ⟨spectralSplit_fixed_dual sp (heisenbergLeft Φ) (fun hX => heisenbergLeft_psd Φ hX)
        (heisenbergLeft_sub Φ) hHeisQ.1 hL_tr,
      spectralSplit_fixed_dual sp (heisenbergRight Φ) (fun hX => heisenbergRight_psd Φ hX)
        (heisenbergRight_sub Φ) hHeisQ.2 hR_tr⟩
  have hP_comm : ∀ {s₁ s₂ : ℝ} (sp₁ : SpectralSplit Q (ρ.mat - (s₁ : ℂ) • ω.mat))
      (sp₂ : SpectralSplit Q (ρ.mat - (s₂ : ℂ) • ω.mat)),
      Commute sp₁.Ppos sp₂.Ppos := by
    intro s₁ s₂ sp₁ sp₂
    have hf₁ := hsplit_fixed s₁ sp₁
    have hf₂ := hsplit_fixed s₂ sp₂
    have hQ₁ : Q * sp₁.Ppos * Q = sp₁.Ppos := by rw [sp₁.Q_mul_Ppos, sp₁.Ppos_mul_Q]
    have hQ₂ : Q * sp₂.Ppos * Q = sp₂.Ppos := by rw [sp₂.Q_mul_Ppos, sp₂.Ppos_mul_Q]
    exact commute_of_fixed_heisenberg Φ hUω hμ hω_diag hωMargR hωMargL
      sp₁.Ppos_herm sp₂.Ppos_herm hQ₁ hQ₂ hf₁.1 hf₂.2
  have hP_nested : ∀ {s₁ s₂ : ℝ}, s₁ < s₂ →
      ∀ (sp₁ : SpectralSplit Q (ρ.mat - (s₁ : ℂ) • ω.mat))
        (sp₂ : SpectralSplit Q (ρ.mat - (s₂ : ℂ) • ω.mat)),
      sp₁.Pneg * sp₂.Ppos = 0 ∧ sp₁.Ppos * sp₂.Ppos = sp₂.Ppos ∧ sp₂.Ppos * sp₁.Ppos = sp₂.Ppos :=
    fun hlt sp₁ sp₂ => spectralSplit_nested hUω hμ ω hω_diag hlt sp₁ sp₂ (hP_comm sp₁ sp₂)
  exact commute_of_spectralSplit_family hQ_ρ_Q hQ_ω hω_Q ρ.isHermitian ω.isHermitian
    hk lam hlam_mono qM mM hmem_lam_q hQ_tr_card hex_split hP_nested

/-- Helper: constructs the support square root `ωSqrt`, pseudoinverse `ωInvSqrt`, and rescaled
operator `M` from a diagonalization of `ωMat` and a dominated Hermitian `ρMat`. -/
theorem exists_support_triple {Uω : Matrix n n ℂ} (hUω : IsUnitary Uω)
    {μ : n → ℝ} (hμ : ∀ i, 0 ≤ μ i) {ωMat ρMat : Matrix n n ℂ}
    (hω_diag : ωMat = diagConjugate Uω μ) (hρ_herm : IsHermitian ρMat)
    (hQ_ρ_Q : diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) * ρMat *
      diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) = ρMat) :
    ∃ (ωSqrt ωInvSqrt M : Matrix n n ℂ),
      IsHermitian (diagConjugate Uω (fun i => if 0 < μ i then 1 else 0)) ∧
      diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) *
        diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) =
        diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) ∧
      IsHermitian ωInvSqrt ∧
      ωSqrt * ωSqrt = ωMat ∧
      ωInvSqrt * ωSqrt = diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) ∧
      ωSqrt * ωInvSqrt = diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) ∧
      diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) * ωSqrt = ωSqrt ∧
      diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) * ωInvSqrt = ωInvSqrt ∧
      diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) * ωMat = ωMat ∧
      ωMat * diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) = ωMat ∧
      IsHermitian M ∧
      diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) * M = M ∧
      M * diagConjugate Uω (fun i => if 0 < μ i then 1 else 0) = M ∧
      ωSqrt * M * ωSqrt = ρMat := by
  let Q := diagConjugate Uω (fun i => if 0 < μ i then 1 else 0)
  let ωSqrt := diagConjugate Uω (fun i => if 0 < μ i then Real.sqrt (μ i) else 0)
  let ωInvSqrt := diagConjugate Uω (fun i => if 0 < μ i then (Real.sqrt (μ i))⁻¹ else 0)
  let M := ωInvSqrt * ρMat * ωInvSqrt
  have hQ_herm : IsHermitian Q := diagConjugate_isHermitian Uω _
  have hωInv_herm : IsHermitian ωInvSqrt := diagConjugate_isHermitian Uω _
  have hQ_idem : Q * Q = Q := by
    rw [diagConjugate_mul hUω]; congr 1; ext i; split_ifs <;> ring
  have hωSqrt_sq : ωSqrt * ωSqrt = ωMat := by
    rw [diagConjugate_mul hUω, hω_diag]; congr 1; ext i
    by_cases hi : 0 < μ i
    · simp [hi, Real.mul_self_sqrt (le_of_lt hi)]
    · have h0 : μ i = 0 := le_antisymm (not_lt.mp hi) (hμ i); simp [h0]
  have hωInv_sqrt : ωInvSqrt * ωSqrt = Q := by
    rw [diagConjugate_mul hUω]; congr 1; ext i
    by_cases hi : 0 < μ i
    · have hsq : Real.sqrt (μ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hi)
      simp [hi, inv_mul_cancel₀ hsq]
    · simp [hi]
  have hωSqrt_inv : ωSqrt * ωInvSqrt = Q := by
    rw [diagConjugate_mul hUω]; congr 1; ext i
    by_cases hi : 0 < μ i
    · have hsq : Real.sqrt (μ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hi)
      simp [hi, mul_inv_cancel₀ hsq]
    · simp [hi]
  have hQ_ωSqrt : Q * ωSqrt = ωSqrt := by
    rw [diagConjugate_mul hUω]; congr 1; ext i; split_ifs <;> ring
  have hQ_ωInv : Q * ωInvSqrt = ωInvSqrt := by
    rw [diagConjugate_mul hUω]; congr 1; ext i; split_ifs <;> ring
  have hωInv_Q : ωInvSqrt * Q = ωInvSqrt := by
    rw [diagConjugate_mul hUω]; congr 1; ext i; split_ifs <;> ring
  have hQ_ω : Q * ωMat = ωMat := by
    rw [hω_diag, diagConjugate_mul hUω]; congr 1; ext i
    by_cases hi : 0 < μ i
    · simp [hi]
    · have h0 : μ i = 0 := le_antisymm (not_lt.mp hi) (hμ i); simp [h0]
  have hω_Q : ωMat * Q = ωMat := by
    rw [hω_diag, diagConjugate_mul hUω]; congr 1; ext i
    by_cases hi : 0 < μ i
    · simp [hi]
    · have h0 : μ i = 0 := le_antisymm (not_lt.mp hi) (hμ i); simp [h0]
  have hM_herm : IsHermitian M := by
    simpa only [hωInv_herm.eq] using hρ_herm.conj_right ωInvSqrt
  have hQM : Q * M = M := by
    dsimp only [M]; simp only [← Matrix.mul_assoc, hQ_ωInv]
  have hMQ : M * Q = M := by
    dsimp only [M]; simp only [Matrix.mul_assoc, hωInv_Q]
  have hρ_eq_M : ωSqrt * M * ωSqrt = ρMat := by
    calc
      ωSqrt * M * ωSqrt = (ωSqrt * ωInvSqrt) * ρMat * (ωInvSqrt * ωSqrt) := by
        simp only [M, Matrix.mul_assoc]
      _ = Q * ρMat * Q := by rw [hωSqrt_inv, hωInv_sqrt]
      _ = ρMat := hQ_ρ_Q
  exact ⟨ωSqrt, ωInvSqrt, M, hQ_herm, hQ_idem, hωInv_herm, hωSqrt_sq, hωInv_sqrt,
    hωSqrt_inv, hQ_ωSqrt, hQ_ωInv, hQ_ω, hω_Q, hM_herm, hQM, hMQ, hρ_eq_M⟩

/-- **Barnum et al. (1996) Mixed-State Quantum No-Broadcasting Necessity:**
Any CPTP `KrausChannel` that jointly reproduces both marginals of two arbitrary finite-dimensional
mixed states `ρ` and `σ` forces `ρ` and `σ` to commute. -/
theorem commute_of_broadcastable (ρ σ : DensityState n) (Φ : KrausChannel ι n (n × n))
    (hρR : partialTraceRightDensity (Φ.applyDensity ρ) = ρ)
    (hρL : partialTraceLeftDensity (Φ.applyDensity ρ) = ρ)
    (hσR : partialTraceRightDensity (Φ.applyDensity σ) = σ)
    (hσL : partialTraceLeftDensity (Φ.applyDensity σ) = σ) :
    Commute ρ.mat σ.mat := by
  classical
  let ω := midpointDensity ρ σ
  have hωMarg := midpointDensity_broadcast_marginals Φ ρ σ hρR hρL hσR hσL
  have hρR' : partialTraceRight (Φ.apply ρ.mat) = ρ.mat := congrArg DensityState.mat hρR
  have hρL' : partialTraceLeft (Φ.apply ρ.mat) = ρ.mat := congrArg DensityState.mat hρL
  obtain ⟨bω, μ, _, hbω⟩ :=
    commuting_hermitian_joint_basis ω.isHermitian isHermitian_one (Commute.one_right _)
  obtain ⟨Uω, hUω, hω_diag⟩ :
      ∃ Uω : Matrix n n ℂ, IsUnitary Uω ∧ ω.mat = diagConjugate Uω μ :=
    ⟨basisUnitary bω, basisUnitary_isUnitary bω,
      diagConjugate_eq_of_eigenvectors bω μ (fun k => (hbω k).1)⟩
  have hμ : ∀ i, 0 ≤ μ i := by
    intro i
    let v := WithLp.ofLp (bω i)
    have hv : star v ⬝ᵥ v = 1 := basis_vector_normalized bω i
    have hq := ω.psd.2 v
    have heq : star v ⬝ᵥ (ω.mat *ᵥ v) = (μ i : ℂ) := by
      rw [(hbω i).1, dotProduct_smul, smul_eq_mul, hv, mul_one]
    rw [heq, Complex.ofReal_re] at hq
    exact hq
  have hρ_dom : IsPosSemidef ((2 : ℂ) • diagConjugate Uω μ - ρ.mat) := by
    rw [← hω_diag]; exact midpointDensity_sub_left_psd ρ σ
  obtain ⟨hQ_ρ, hρ_Q, hQ_ρ_Q⟩ := support_mul_of_dominated hUω hμ ρ.psd hρ_dom
  have hHeisQ := heisenberg_support_fixed Φ hUω hμ hω_diag hωMarg.1 hωMarg.2
  obtain ⟨ωSqrt, ωInvSqrt, M, hQ_herm, hQ_idem, hωInv_herm, hωSqrt_sq, hωInv_sqrt,
      hωSqrt_inv, hQ_ωSqrt, hQ_ωInv, hQ_ω, hω_Q, hM_herm, hQM, hMQ, hρ_eq_M⟩ :=
    exists_support_triple hUω hμ hω_diag ρ.isHermitian hQ_ρ_Q
  have hρω : ρ.mat * ω.mat = ω.mat * ρ.mat :=
    commute_of_support_triple Φ ρ ω hρR' hρL' hωMarg.1 hωMarg.2 hUω hμ hω_diag
      hQ_herm hQ_idem hωInv_herm hωSqrt_sq hωInv_sqrt hωSqrt_inv hQ_ωSqrt hQ_ωInv
      hQ_ρ hρ_Q hQ_ρ_Q hQ_ω hω_Q hHeisQ hM_herm hQM hMQ hρ_eq_M
  have h12_comm : (1 / 2 : ℂ) • (ρ.mat * σ.mat) = (1 / 2 : ℂ) • (σ.mat * ρ.mat) := by
    have hL : ρ.mat * ω.mat = (1 / 2 : ℂ) • (ρ.mat * ρ.mat) + (1 / 2 : ℂ) • (ρ.mat * σ.mat) := by
      dsimp only [ω]
      rw [midpointDensity_mat, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    have hR : ω.mat * ρ.mat = (1 / 2 : ℂ) • (ρ.mat * ρ.mat) + (1 / 2 : ℂ) • (σ.mat * ρ.mat) := by
      dsimp only [ω]
      rw [midpointDensity_mat, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    rw [hL, hR] at hρω
    exact add_left_cancel hρω
  change ρ.mat * σ.mat = σ.mat * ρ.mat
  calc
    ρ.mat * σ.mat = (2 : ℂ) • ((1 / 2 : ℂ) • (ρ.mat * σ.mat)) := by
      rw [smul_smul]; norm_num
    _ = (2 : ℂ) • ((1 / 2 : ℂ) • (σ.mat * ρ.mat)) := by rw [h12_comm]
    _ = σ.mat * ρ.mat := by rw [smul_smul]; norm_num

/-- Contrapositive form: non-commuting density states cannot be jointly broadcast by any CPTP
`KrausChannel`. -/
theorem no_broadcasting_noncommuting (ρ σ : DensityState n) (Φ : KrausChannel ι n (n × n))
    (hnc : ¬ Commute ρ.mat σ.mat) :
    ¬ (partialTraceRightDensity (Φ.applyDensity ρ) = ρ ∧
       partialTraceLeftDensity (Φ.applyDensity ρ) = ρ ∧
       partialTraceRightDensity (Φ.applyDensity σ) = σ ∧
       partialTraceLeftDensity (Φ.applyDensity σ) = σ) :=
  fun h => hnc (commute_of_broadcastable ρ σ Φ h.1 h.2.1 h.2.2.1 h.2.2.2)

/-- **Full Finite-Dimensional Mixed-State Quantum No-Broadcasting Theorem (Barnum et al. 1996):**
Two arbitrary density states `ρ, σ : DensityState n` are jointly broadcastable by a finite-Kraus
CPTP channel if and only if they commute (`Commute ρ.mat σ.mat`). -/
theorem quantum_broadcastable_iff_commute (ρ σ : DensityState n) :
    (∃ (ι : Type) (_ : Fintype ι) (Φ : KrausChannel ι n (n × n)),
      (partialTraceRightDensity (Φ.applyDensity ρ) = ρ ∧
        partialTraceLeftDensity (Φ.applyDensity ρ) = ρ) ∧
      (partialTraceRightDensity (Φ.applyDensity σ) = σ ∧
        partialTraceLeftDensity (Φ.applyDensity σ) = σ)) ↔
      Commute ρ.mat σ.mat := by
  constructor
  · rintro ⟨ι, _, Φ, ⟨hρR, hρL⟩, ⟨hσR, hσL⟩⟩
    exact commute_of_broadcastable ρ σ Φ hρR hρL hσR hσL
  · intro h
    obtain ⟨Φ, hρ, hσ⟩ := commuting_density_broadcastable ρ σ h
    exact ⟨Fin (Fintype.card n), inferInstance, Φ, hρ, hσ⟩

end OperationalSpace.Quantum
