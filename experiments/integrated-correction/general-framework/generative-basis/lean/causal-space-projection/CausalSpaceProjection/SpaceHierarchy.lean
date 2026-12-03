import OperationalSpace.Base
import OperationalSpace.Classicality
import OperationalSpace.Models.ClassicalL2
import OperationalSpace.Models.QuantumL3
import QuantumOperatorLayer
import CausalFlowPhysics.DecoherenceAndClassicality
import CausalFlowPhysics.InternalEntropyProduction
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Marginals, purification, and basis representations

Discarding the right system commutes with a deterministic transformation on that
system. Which states can arise by discarding part of a pure state depends on the
composite. Changing an orthonormal basis, in contrast, is reversible on the entire
state space. A controlled interaction with an unobserved bath selects a basis in
which populations survive and coherences can disappear.
-/

namespace CausalSpaceProjection

section OperationalCausality

open OperationalSpace

variable {V₁ V₂ V₁₂ : Type*}
  [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
  [AddCommGroup V₁₂] [Module ℝ V₁₂]
  {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}

/-- On product tests, the joint transformation pulls back only the right test. -/
def ActsLocallyOnRight (C : BipartiteComposite B₁ B₂ B₁₂)
    (ΦB : OperationalChannel B₂ B₂) (F : OperationalChannel B₁₂ B₁₂) : Prop :=
  ∀ (φ : V₁ →ₗ[ℝ] ℝ) (ψ : V₂ →ₗ[ℝ] ℝ) (x : V₁₂),
    C.prodForm φ ψ (F.map x) = C.prodForm φ (ψ.comp ΦB.map) x

/-- Pairing with the right discard evaluates the left marginal. -/
def MarginalCompatibleLeft (C : BipartiteComposite B₁ B₂ B₁₂) : Prop :=
  ∀ (φ : V₁ →ₗ[ℝ] ℝ) (x : V₁₂), C.prodForm φ B₂.unit x = φ (C.margLeft.map x)

/-- Pulling back the discard along a deterministic channel fixes it. Thus all left
effect probabilities survive a right-local channel, for arbitrary joint input states. -/
theorem causality_implies_no_signaling_effects (C : BipartiteComposite B₁ B₂ B₁₂)
    (ΦB : OperationalChannel B₂ B₂) (F : OperationalChannel B₁₂ B₁₂)
    (hlocal : ActsLocallyOnRight C ΦB F) (e₁ : Effect B₁) (s : State B₁₂) :
    C.prodForm e₁.form B₂.unit (F.applyState s).val = C.prodForm e₁.form B₂.unit s.val ∧
    (MarginalCompatibleLeft C →
      e₁.eval (C.margLeft.applyState (F.applyState s)) = e₁.eval (C.margLeft.applyState s)) := by
  have discard : B₂.unit.comp ΦB.map = B₂.unit := LinearMap.ext ΦB.preserves_unit
  have prob := hlocal e₁.form B₂.unit s.val
  rw [discard] at prob
  refine ⟨prob, fun hm => ?_⟩
  exact (hm e₁.form (F.map s.val)).symm.trans (prob.trans (hm e₁.form s.val))

end OperationalCausality

section ConcreteMarginals

open OperationalSpace OperationalSpace.Models.ClassicalL2 OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer
open scoped BigOperators Kronecker

/-- Apply a classical channel to each right-hand slice, including for correlated inputs. -/
def classicalRightChannel (U : Type*) {V : Type*} [Fintype U] [Fintype V]
    (Φ : OperationalChannel (classicalBaseNormSpace V) (classicalBaseNormSpace V)) :
    OperationalChannel (classicalBaseNormSpace (U × V)) (classicalBaseNormSpace (U × V)) where
  map := {
    toFun := fun x p => Φ.map (fun v => x (p.1, v)) p.2
    map_add' := fun x y => funext fun p =>
      congrFun (Φ.map.map_add (fun v => x (p.1, v)) (fun v => y (p.1, v))) p.2
    map_smul' := fun c x => funext fun p =>
      congrFun (Φ.map.map_smul c (fun v => x (p.1, v))) p.2 }
  maps_pos := fun {x} hx p => Φ.maps_pos (x := fun v => x (p.1, v)) (fun v => hx (p.1, v)) p.2
  preserves_unit := by
    intro x
    change ∑ p : U × V, Φ.map (fun v => x (p.1, v)) p.2 = ∑ p : U × V, x p
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ => Φ.preserves_unit (fun v => x (u, v))

theorem classical_local_channel_no_signaling {U V : Type*} [Fintype U] [Fintype V]
    (Φ : OperationalChannel (classicalBaseNormSpace V) (classicalBaseNormSpace V))
    (e : Effect (classicalBaseNormSpace U)) (s : State (classicalBaseNormSpace (U × V))) :
    let C := classicalBipartiteComposite U V
    e.eval (C.margLeft.applyState ((classicalRightChannel U Φ).applyState s)) =
      e.eval (C.margLeft.applyState s) :=
  (causality_implies_no_signaling_effects (classicalBipartiteComposite U V) Φ
    (classicalRightChannel U Φ) (fun _ _ _ => rfl) e s).2 (fun _ _ => rfl)

theorem quantum_marginal_compatible_left (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] : MarginalCompatibleLeft (quantumBipartiteComposite m n) := by
  intro φ x
  rw [rieszHerm_eval φ]
  change ((rieszHerm φ ⊗ₖ rieszHerm (quantumBaseNormSpace n).unit) * x.val).trace.re =
    (rieszHerm φ * (OperationalSpace.Quantum.partialTraceRightChannel m n).apply x.val).trace.re
  rw [rieszHerm_quantumUnit, trace_kronecker_left, OperationalSpace.Quantum.partialTraceRightChannel_apply]
  rfl

end ConcreteMarginals

section LocalKraus

open QuantumOperatorLayer
open scoped Matrix Kronecker BigOperators

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- Extend a local channel to the joint system by acting identically on the first factor. -/
noncomputable def idTensorKraus (m : Type*) [Fintype m] [DecidableEq m]
    (Φ : KrausChannel ι n n) : KrausChannel ι (m × n) (m × n) where
  kraus k := (1 : Matrix m m ℂ) ⊗ₖ Φ.kraus k
  tp := by
    simp_rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    rw [← Matrix.one_kronecker_one]
    ext ⟨i, b⟩ ⟨j, c⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, ← Finset.mul_sum]
    rw [← Matrix.sum_apply, Φ.tp]

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The environment channel acts separately on each matrix block indexed by the system. -/
theorem idTensorKraus_apply_block (Φ : KrausChannel ι n n) (X : Matrix (m × n) (m × n) ℂ)
    (i j : m) (b c : n) :
    (idTensorKraus m Φ).apply X (i,b) (j,c) =
      Φ.apply (X.submatrix (Prod.mk i) (Prod.mk j)) b c := by
  simp only [KrausChannel.apply, Matrix.sum_apply, idTensorKraus]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, Matrix.submatrix_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- Tracing each block commutes with the joint action because the environment channel preserves trace. -/
theorem quantum_local_channel_no_signaling (Φ : KrausChannel ι n n) (ρ : DensityState (m × n)) :
    partialTraceB_density ((idTensorKraus m Φ).applyDensity ρ) = partialTraceB_density ρ := by
  apply DensityState.ext
  ext i j
  change (∑ b, (idTensorKraus m Φ).apply ρ.mat (i,b) (j,b)) = _
  simp only [idTensorKraus_apply_block]
  exact Φ.apply_trace (ρ.mat.submatrix (Prod.mk i) (Prod.mk j))

open OperationalSpace OperationalSpace.Models.QuantumL3

/-- Pulling a product observable back through the joint channel acts on its right factor alone. -/
theorem idTensorKraus_acts_locally (Φ : KrausChannel ι n n) :
    ActsLocallyOnRight (quantumBipartiteComposite m n) (krausOperationalChannel Φ)
      (krausOperationalChannel (idTensorKraus m Φ)) := by
  intro φ ψ X
  have hR : rieszHerm (ψ.comp (krausOperationalChannel Φ).map) = Φ.adjoint (rieszHerm ψ) := by
    refine rieszHerm_eq_of_trace_re _ (Φ.adjoint_isHermitian (rieszHerm_isHermitian ψ)) ?_
    intro Y
    rw [LinearMap.comp_apply, rieszHerm_eval ψ, Φ.trace_adjoint_eq]
    rfl
  have hprod : (idTensorKraus m Φ).adjoint (rieszHerm φ ⊗ₖ rieszHerm ψ) =
      rieszHerm φ ⊗ₖ Φ.adjoint (rieszHerm ψ) := by
    simp only [KrausChannel.adjoint, idTensorKraus, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    ext ⟨i, b⟩ ⟨j, c⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]
  change ((rieszHerm φ ⊗ₖ rieszHerm ψ) * (idTensorKraus m Φ).apply X.1).trace.re =
    ((rieszHerm φ ⊗ₖ rieszHerm (ψ.comp (krausOperationalChannel Φ).map)) * X.1).trace.re
  rw [← KrausChannel.trace_adjoint_eq, hprod, hR]

theorem quantum_composite_marginal_no_signaling (Φ : KrausChannel ι n n)
    (s : State (quantumBaseNormSpace (m × n))) :
    (quantumBipartiteComposite m n).margLeft.applyState
      ((krausOperationalChannel (idTensorKraus m Φ)).applyState s) =
      (quantumBipartiteComposite m n).margLeft.applyState s := by
  rw [← densityToState_stateToDensity s]
  change (krausOperationalChannel (Quantum.partialTraceRightChannel m n)).applyState _ =
    (krausOperationalChannel (Quantum.partialTraceRightChannel m n)).applyState _
  simp only [krausOperationalChannel_applyState, Quantum.partialTraceRightChannel_applyDensity,
    Quantum.partialTraceRightDensity_eq_partialTraceB_density, quantum_local_channel_no_signaling]

end LocalKraus

section QuantumPurification

open QuantumOperatorLayer
open scoped Matrix BigOperators

/-- The density operator of a normalized wavefunction. -/
noncomputable abbrev pureKetDensity {n : Type*} [Fintype n] [DecidableEq n]
    (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) : DensityState n :=
  DensityState.pure ψ hψ

/-- Grouping the amplitudes by system and environment makes the reduced state a Gram matrix. -/
theorem pureKetDensity_marginal_gram {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (ψ : n × m → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (partialTraceB_density (pureKetDensity ψ hψ)).mat =
      (Matrix.of fun i j => ψ (i, j)) * (Matrix.of fun i j => ψ (i, j))ᴴ := rfl

/-- Reading the entries of a Gram factor as joint amplitudes purifies any density operator. -/
theorem quantum_purification_exists {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) :
    ∃ (ψ : n × n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
      partialTraceB_density (pureKetDensity ψ hψ) = ρ := by
  obtain ⟨A, hA⟩ := ρ.psd.exists_gram
  let ψ : n × n → ℂ := fun p => A p.1 p.2
  have hψ : star ψ ⬝ᵥ ψ = 1 := by
    calc
      star ψ ⬝ᵥ ψ = (A * Aᴴ).trace := by
        simp [dotProduct, ψ, Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply, mul_comm]
      _ = 1 := hA ▸ ρ.trace_one
  exact ⟨ψ, hψ, DensityState.ext ((pureKetDensity_marginal_gram ψ hψ).trans hA.symm)⟩

/-- The Bell state realizing the quantum fair coin has a normalized joint ket. -/
theorem bellPhiPlus_has_pure_ket :
    ∃ (ψ : Fin 2 × Fin 2 → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
      pureKetDensity ψ hψ = bellPhiPlus := by
  let c : ℂ := (Real.sqrt (1 / 2) : ℝ)
  let ψ : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then c else 0
  have hcc : c * star c = (1 / 2 : ℂ) := by
    simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hmat : Matrix.vecMulVec ψ (star ψ) = bellPhiPlus.mat := by
    ext ⟨i, j⟩ ⟨k, l⟩
    by_cases hij : i = j <;> by_cases hkl : k = l
    · simp only [Matrix.vecMulVec_apply, Pi.star_apply, ψ, bellPhiPlus, bellPhiPlusMat,
        Matrix.of_apply, hij, hkl, ↓reduceIte, and_self]
      exact hcc
    · simp [Matrix.vecMulVec_apply, ψ, bellPhiPlus, bellPhiPlusMat, hij, hkl]
    · simp [Matrix.vecMulVec_apply, ψ, bellPhiPlus, bellPhiPlusMat, hij, hkl]
    · simp [Matrix.vecMulVec_apply, ψ, bellPhiPlus, bellPhiPlusMat, hij, hkl]
  have hψ : star ψ ⬝ᵥ ψ = 1 := by
    rw [dotProduct_comm, ← Matrix.trace_vecMulVec, hmat, bellPhiPlus.trace_one]
  exact ⟨ψ, hψ, DensityState.ext hmat⟩

open Matrix QuantumOperatorLayer
open scoped Matrix ComplexConjugate InnerProductSpace

/-- Equal reduced Gram matrices determine a right unitary, including for rectangular
matrices of deficient rank. Extend the isometry of the two column ranges. -/
theorem exists_unitary_of_mul_conjTranspose_eq {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A B : Matrix n m ℂ) (h : A * Aᴴ = B * Bᴴ) :
    ∃ U : Matrix m m ℂ, IsUnitary U ∧ B = A * U := by
  classical
  let bn := (EuclideanSpace.basisFun n ℂ).toBasis
  let bm := (EuclideanSpace.basisFun m ℂ).toBasis
  let f := Matrix.toLin bn bm Aᴴ
  let g := Matrix.toLin bn bm Bᴴ
  have gram : f.adjoint.comp f = g.adjoint.comp g := by
    have adj (X : Matrix n m ℂ) :
        (Matrix.toLin bn bm Xᴴ).adjoint = Matrix.toLin bm bn X := by
      simpa [bm, bn] using (Matrix.toLin_conjTranspose (EuclideanSpace.basisFun n ℂ)
        (EuclideanSpace.basisFun m ℂ) Xᴴ).symm
    simpa only [f, g, adj, ← Matrix.toLin_mul bn bm bn] using
      congrArg (Matrix.toLin bn bn) h
  have norms (x : EuclideanSpace ℂ n) : ‖f x‖ = ‖g x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right]
    exact congrArg (fun z => Real.sqrt (inner ℂ x z).re) (LinearMap.congr_fun gram x)
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have back (y : LinearMap.range f) : f (r y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hr y)
  let T : LinearMap.range f →ₗᵢ[ℂ] EuclideanSpace ℂ m :=
    { toLinearMap := g.comp r
      norm_map' y := by change ‖g (r y)‖ = ‖y.val‖; rw [← norms, back] }
  have factors : T.extend.toLinearMap.comp f = g := by
    ext1 x
    change T.extend (f.rangeRestrict x : LinearMap.range f).val = g x
    rw [T.extend_apply]
    change g (r (f.rangeRestrict x)) = g x
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, ← norms, map_sub, back]
    simp
  let V := LinearMap.toMatrix bm bm T.extend.toLinearMap
  have leftInv : Vᴴ * V = 1 := by
    change (LinearMap.toMatrix bm bm T.extend.toLinearMap)ᴴ * _ = _
    rw [← LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun m ℂ)
      (EuclideanSpace.basisFun m ℂ), ← LinearMap.toMatrix_comp]
    rw [T.extend.adjoint_comp_self', LinearMap.toMatrix_id]
  have eqB : V * Aᴴ = Bᴴ := by
    simpa only [LinearMap.toMatrix_comp bn bm bm, f, g, LinearMap.toMatrix_toLin, V] using
      congrArg (LinearMap.toMatrix bn bm) factors
  exact ⟨Vᴴ, (show IsUnitary V from ⟨leftInv, mul_eq_one_comm.mp leftInv⟩).conjTranspose,
    by simpa using (congrArg Matrix.conjTranspose eqB).symm⟩

open QuantumMultiBody CausalFlowPhysics
open scoped Kronecker

/-- Two purifying kets with the same marginal differ by a unitary on their common environment. -/
theorem quantum_purification_unique_unitary {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (ψ₁ ψ₂ : n × m → ℂ) (h₁ : star ψ₁ ⬝ᵥ ψ₁ = 1) (h₂ : star ψ₂ ⬝ᵥ ψ₂ = 1)
    (same : partialTraceB_density (pureKetDensity ψ₁ h₁) =
      partialTraceB_density (pureKetDensity ψ₂ h₂)) :
    ∃ U : Matrix m m ℂ, IsUnitary U ∧ ∃ hlocal : IsUnitary ((1 : Matrix n n ℂ) ⊗ₖ U),
      pureKetDensity ψ₂ h₂ =
        (unitaryKrausChannel (1 ⊗ₖ U) hlocal.1).applyDensity (pureKetDensity ψ₁ h₁) := by
  let A : Matrix n m ℂ := Matrix.of fun i j => ψ₁ (i, j)
  let B : Matrix n m ℂ := Matrix.of fun i j => ψ₂ (i, j)
  have grams : A * Aᴴ = B * Bᴴ := by
    simpa only [pureKetDensity_marginal_gram, A, B] using congrArg DensityState.mat same
  obtain ⟨R, hR, factor⟩ := exists_unitary_of_mul_conjTranspose_eq A B grams
  have hu : IsUnitary Rᵀ := by
    constructor
    · simpa only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.transpose_conjTranspose,
        Matrix.conjTranspose_transpose] using congrArg Matrix.transpose hR.2
    · simpa only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.transpose_conjTranspose,
        Matrix.conjTranspose_transpose] using congrArg Matrix.transpose hR.1
  let M := (1 : Matrix n n ℂ) ⊗ₖ Rᵀ
  have hM : IsUnitary M :=
    Matrix.kronecker_mem_unitary (U₁ := (1 : Matrix n n ℂ)) (U₂ := Rᵀ) isUnitary_one hu
  have ket : M *ᵥ ψ₁ = ψ₂ := by
    change (1 ⊗ₖ Rᵀ) *ᵥ Matrix.vec Aᵀ = Matrix.vec Bᵀ
    rw [← Matrix.vec_mul_eq_mulVec, factor, Matrix.transpose_mul]
  refine ⟨Rᵀ, hu, hM, DensityState.ext ?_⟩
  change Matrix.vecMulVec ψ₂ (star ψ₂) =
    (unitaryKrausChannel M hM.1).apply (Matrix.vecMulVec ψ₁ (star ψ₁))
  rw [unitaryKrausChannel_apply_eq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec, ket]

end QuantumPurification

section ClassicalPurification

open OperationalSpace OperationalSpace.Models.ClassicalL2
open scoped BigOperators

/-- A normalized state for which every strict binary convex decomposition is trivial. -/
def IsExtremeOpState {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (s : State B) : Prop :=
  ∀ (s₁ s₂ : State B) (t : ℝ), 0 < t → t < 1 →
    s.val = (1 - t) • s₁.val + t • s₂.val → s₁ = s ∧ s₂ = s

/-- The extreme finite probability measures are exactly the point masses. -/
theorem classical_extreme_iff_dirac {U : Type*} [Fintype U]
    (s : State (classicalBaseNormSpace U)) :
    IsExtremeOpState _ s ↔ ∃ u₀ : U, s.val u₀ = 1 ∧ ∀ u, u ≠ u₀ → s.val u = 0 := by
  classical
  constructor
  · intro h
    have he : s.val ∈ (stdSimplex ℝ U).extremePoints ℝ := by
      refine ⟨⟨s.pos, s.unit_one⟩, ?_⟩
      intro x hx y hy hseg
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
      let p : State (classicalBaseNormSpace U) := ⟨x, hx.1, hx.2⟩
      let q : State (classicalBaseNormSpace U) := ⟨y, hy.1, hy.2⟩
      have hm : s.val = (1 - b) • p.val + b • q.val := by
        rw [show 1 - b = a by linarith]
        exact heq.symm
      exact congrArg State.val (h p q b hb (by linarith) hm).1
    rw [← convexHull_basis_eq_stdSimplex] at he
    obtain ⟨u₀, hu₀⟩ := extremePoints_convexHull_subset he
    exact ⟨u₀, by simp [← hu₀], fun u hu => by simp [← hu₀, Ne.symm hu]⟩
  · rintro ⟨u₀, hone, hzero⟩ p q t ht ht' hmix
    have hsupport (u : U) (hu : u ≠ u₀) : p.val u = 0 ∧ q.val u = 0 := by
      have h := congrFun hmix u
      change s.val u = (1 - t) * p.val u + t * q.val u at h
      rw [hzero u hu] at h
      have hp := mul_nonneg (sub_nonneg.mpr ht'.le) (p.pos u)
      have hq := mul_nonneg ht.le (q.pos u)
      exact ⟨(mul_eq_zero.mp (show (1 - t) * p.val u = 0 by linarith)).resolve_left
          (sub_ne_zero.mpr ht'.ne'), (mul_eq_zero.mp (show t * q.val u = 0 by linarith)).resolve_left ht.ne'⟩
    have hdirac (r : State (classicalBaseNormSpace U))
        (hr : ∀ u, u ≠ u₀ → r.val u = 0) : r = s := by
      apply State.ext
      funext u
      by_cases hu : u = u₀
      · subst u
        have hnorm : ∑ i, r.val i = 1 := r.unit_one
        rw [Finset.sum_eq_single u₀ (fun i _ hi => hr i hi) (by simp)] at hnorm
        exact hnorm.trans hone.symm
      · rw [hr u hu, hzero u hu]
    exact ⟨hdirac p (fun u hu => (hsupport u hu).1), hdirac q (fun u hu => (hsupport u hu).2)⟩

/-- Marginalizing a point mass on a product gives a point mass on the first factor. -/
theorem classical_bipartite_extreme_marginal_is_extreme {U V : Type*} [Fintype U] [Fintype V]
    (joint : State (classicalBaseNormSpace (U × V))) (h : IsExtremeOpState _ joint) :
    IsExtremeOpState _ ((classicalBipartiteComposite U V).margLeft.applyState joint) := by
  classical
  obtain ⟨⟨u₀, v₀⟩, hone, hzero⟩ := (classical_extreme_iff_dirac joint).mp h
  apply (classical_extreme_iff_dirac _).mpr
  refine ⟨u₀, ?_, ?_⟩
  · change ∑ v : V, joint.val (u₀, v) = 1
    rw [Finset.sum_eq_single v₀ _ (by simp), hone]
    exact fun v _ hv => hzero _ (fun heq => hv (congrArg Prod.snd heq))
  · intro u hu
    change ∑ v : V, joint.val (u, v) = 0
    exact Finset.sum_eq_zero fun v _ => hzero (u, v) (fun heq => hu (congrArg Prod.fst heq))

/-- A mixed classical state admits no pure extension for any finite environment. -/
theorem classical_mixed_no_purification {U : Type*} [Fintype U] (V : Type*) [Fintype V]
    (s : State (classicalBaseNormSpace U)) (hmixed : ¬ IsExtremeOpState _ s) :
    ¬ ∃ joint : State (classicalBaseNormSpace (U × V)), IsExtremeOpState _ joint ∧
        (classicalBipartiteComposite U V).margLeft.applyState joint = s := by
  rintro ⟨joint, h, rfl⟩
  exact hmixed (classical_bipartite_extreme_marginal_is_extreme joint h)

/-- Uniform probability measure on the two classical outcomes. -/
noncomputable def classicalFairCoin : State (classicalBaseNormSpace (Fin 2)) where
  val _ := 1 / 2
  pos _ := by norm_num
  unit_one := by
    change ∑ _ : Fin 2, (1 / 2 : ℝ) = 1
    norm_num [Fin.sum_univ_two]

theorem classical_fair_coin_no_purification (V : Type*) [Fintype V] :
    ¬ ∃ joint : State (classicalBaseNormSpace (Fin 2 × V)), IsExtremeOpState _ joint ∧
        (classicalBipartiteComposite (Fin 2) V).margLeft.applyState joint = classicalFairCoin := by
  apply classical_mixed_no_purification
  intro h
  obtain ⟨u, hu, _⟩ := (classical_extreme_iff_dirac classicalFairCoin).mp h
  norm_num [classicalFairCoin] at hu

end ClassicalPurification

section FairCoinDichotomy

open OperationalSpace OperationalSpace.Models.ClassicalL2 QuantumOperatorLayer
open scoped Matrix

/-- The Bell ket purifies the maximally mixed qubit. No finite classical environment
can purify the fair coin, even though its two outcome probabilities are the same. -/
theorem purification_dichotomy_fair_coin (V : Type*) [Fintype V] :
    (∃ (ψ : Fin 2 × Fin 2 → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1), pureKetDensity ψ hψ = bellPhiPlus) ∧
    partialTraceB_density bellPhiPlus = DensityState.maxMixed (Fin 2) ∧
    ¬ ∃ joint : State (classicalBaseNormSpace (Fin 2 × V)), IsExtremeOpState _ joint ∧
        (classicalBipartiteComposite (Fin 2) V).margLeft.applyState joint = classicalFairCoin :=
  ⟨bellPhiPlus_has_pure_ket, CausalFlowPhysics.bellPhiPlus_marginalS_eq_maxMixed,
    classical_fair_coin_no_purification V⟩

end FairCoinDichotomy

section WavefunctionRepresentations

open QuantumOperatorLayer QuantumMultiBody CausalFlowPhysics LayerJoins
open scoped Matrix BigOperators

/-- The columns of a unitary give an orthonormal basis of the finite Hilbert space. -/
structure BasisRepresentation (n : Type*) [Fintype n] [DecidableEq n] where
  U : Matrix n n ℂ
  hU : IsUnitary U

/-- Wavefunction coordinate vector in the orthonormal basis given by the columns of unitary `U`. -/
noncomputable def wavefunctionCoords {n : Type*} [Fintype n] (U : Matrix n n ℂ) (ψ : n → ℂ) : n → ℂ :=
  Uᴴ *ᵥ ψ

/-- Unitary basis-change channel `ρ ↦ Uᴴ ρ U` expressing a density operator in basis `U`. -/
noncomputable def basisReprChannel {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : IsUnitary U) : KrausChannel (Fin 1) n n :=
  unitaryKrausChannel Uᴴ hU.conjTranspose.1

/-- Changing orthonormal basis preserves inner products exactly. -/
theorem wavefunction_basis_preserves_inner {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : IsUnitary U) (ψ φ : n → ℂ) :
    star (wavefunctionCoords U ψ) ⬝ᵥ wavefunctionCoords U φ = star ψ ⬝ᵥ φ := by
  unfold wavefunctionCoords
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.conjTranspose_conjTranspose, hU.2, Matrix.vecMul_one]

/-- Changing orthonormal basis is invertible and preserves trace distance identically (zero loss). -/
theorem wavefunction_basis_lossless_traceDist {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : IsUnitary U) (ρ σ : DensityState n) :
    (basisReprChannel Uᴴ hU.conjTranspose).applyDensity ((basisReprChannel U hU).applyDensity ρ) = ρ ∧
    traceDist ((basisReprChannel U hU).applyDensity ρ) ((basisReprChannel U hU).applyDensity σ) =
      traceDist ρ σ := by
  constructor
  · apply DensityState.ext
    exact unitaryKrausChannel_inv_apply Uᴴ hU.conjTranspose.1 hU.conjTranspose.2 ρ.mat
  · exact (unitary_preserves_baseDist Uᴴ hU.conjTranspose ρ σ).2

/-- Two-point discrete Fourier / Hadamard unitary matrix switching position and momentum bases. -/
noncomputable def hadamardU : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, 1; 1, -1]

theorem hadamardU_isUnitary : IsUnitary hadamardU := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hH : hadamardUᴴ = hadamardU := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hadamardU, Matrix.conjTranspose_apply]
  have hsq : hadamardU * hadamardU = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hadamardU, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, one_div, Complex.ofReal_inv, mul_one, mul_neg, neg_mul, neg_neg,
        Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero] <;>
      (rw [hs]; norm_num)
  exact ⟨by rw [hH, hsq], by rw [hH, hsq]⟩

/-- The Hadamard/DFT basis transform maps position ket `|0⟩` to momentum ket `|+⟩` without loss. -/
theorem hadamard_position_momentum_equiv :
    IsUnitary hadamardU ∧
    wavefunctionCoords hadamardU QuantumOperatorLayer.ket0 = CausalFlowPhysics.ketPlus ∧
    wavefunctionCoords hadamardUᴴ CausalFlowPhysics.ketPlus = QuantumOperatorLayer.ket0 := by
  have hmap : wavefunctionCoords hadamardU QuantumOperatorLayer.ket0 = CausalFlowPhysics.ketPlus := by
    funext i
    fin_cases i <;>
      simp [wavefunctionCoords, hadamardU, QuantumOperatorLayer.ket0, CausalFlowPhysics.ketPlus,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hadamardU_isUnitary, hmap, ?_⟩
  rw [← hmap]
  unfold wavefunctionCoords
  rw [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, hadamardU_isUnitary.2, Matrix.one_mulVec]

/-- Transport the basis and vector together by the active rotation W. In the rotated basis,
the conjugated evolution then has exactly the original wavefunction coordinates. -/
theorem isolated_no_privileged_basis {n : Type*} [Fintype n] [DecidableEq n]
    (U₁ U₂ V : Matrix n n ℂ)
    (h₁ : IsUnitary U₁) (h₂ : IsUnitary U₂) (hV : IsUnitary V) :
    let W := U₂ * U₁ᴴ
    IsUnitary W ∧ IsUnitary (W * V * Wᴴ) ∧
      (W * V * Wᴴ) * W = W * V ∧
      ∀ ψ, wavefunctionCoords U₂ ((W * V * Wᴴ) *ᵥ (W *ᵥ ψ)) =
        wavefunctionCoords U₁ (V *ᵥ ψ) := by
  let W := U₂ * U₁ᴴ
  have hW : IsUnitary W := UmegakiDPI.isUnitary_mul_compat h₂ h₁.conjTranspose
  have hcomm : (W * V * Wᴴ) * W = W * V := by rw [Matrix.mul_assoc, hW.1, Matrix.mul_one]
  refine ⟨hW, UmegakiDPI.isUnitary_mul_compat (UmegakiDPI.isUnitary_mul_compat hW hV)
    hW.conjTranspose, hcomm, ?_⟩
  intro ψ
  change U₂ᴴ *ᵥ ((W * V * Wᴴ) *ᵥ (W *ᵥ ψ)) = U₁ᴴ *ᵥ (V *ᵥ ψ)
  rw [Matrix.mulVec_mulVec ψ (W * V * Wᴴ) W, hcomm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [W, ← Matrix.mul_assoc, h₂.1, Matrix.one_mul]

/-- A controlled-Z interaction with a maximally mixed bath fixes both pointer states.
The complementary-basis input loses its coherence at trace distance exactly one half. -/
theorem coupling_breaks_basis_symmetry :
    let ω := DensityState.maxMixed (Fin 2)
    let Φ := stinespringLocalChannel czUnitary czUnitary_isUnitary.1 ω
    Φ.applyDensity QuantumOperatorLayer.ket0State = QuantumOperatorLayer.ket0State ∧
    Φ.applyDensity ket1State = ket1State ∧
    Φ.applyDensity ketPlusState = ω ∧
    traceDist (Φ.applyDensity QuantumOperatorLayer.ket0State) QuantumOperatorLayer.ket0State = 0 ∧
    traceDist (Φ.applyDensity ket1State) ket1State = 0 ∧
    traceDist (Φ.applyDensity ketPlusState) ketPlusState = 1 / 2 ∧
    0 < traceDist (Φ.applyDensity ketPlusState) ketPlusState := by
  let ω := DensityState.maxMixed (Fin 2)
  let Φ := stinespringLocalChannel czUnitary czUnitary_isUnitary.1 ω
  have fixed (ρ : DensityState (Fin 2)) (hd : ∀ i j, i ≠ j → ρ.mat i j = 0) :
      Φ.applyDensity ρ = ρ := by
    apply DensityState.ext
    ext i j
    change Φ.apply ρ.mat i j = ρ.mat i j
    by_cases hij : i = j
    · subst j
      exact pointer_decoherence_diag_preserved czFamily czFamily_isUnitary ω ρ.mat i
    · rw [show Φ.apply ρ.mat i j = decoherenceFactor czFamily ω i j * ρ.mat i j from
          pointer_decoherence_entry_law czFamily czFamily_isUnitary ω ρ.mat i j, hd i j hij, mul_zero]
  have plus : Φ.applyDensity ketPlusState = ω :=
    (stinespringLocalChannel_applyDensity czUnitary czUnitary_isUnitary.1 ω ketPlusState).trans
      cz_einselection_entropy_and_classicality.2.1
  let spectrum : SpectralWitness (ω.mat - ketPlusState.mat) := {
    U := hadamardU
    unitary := hadamardU_isUnitary
    eigs := ![-1/2, 1/2]
    decomp := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [ω, DensityState.maxMixed, ketPlusState_mat_entry, hadamardU,
          Matrix.mul_apply, Matrix.vecMul_diagonal, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Complex.star_def] <;>
        ring_nf <;> norm_num <;>
        (rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num) }
  have distance : traceDist (Φ.applyDensity ketPlusState) ketPlusState = 1 / 2 := by
    rw [plus, traceDist, spectral_traceNormSplit spectrum]
    norm_num [spectrum, Fin.sum_univ_two]
  have h₀ : Φ.applyDensity QuantumOperatorLayer.ket0State = QuantumOperatorLayer.ket0State := by
    apply fixed
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ket0State_mat_eq, projZ0]
  have h₁ : Φ.applyDensity ket1State = ket1State := by
    apply fixed
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ket1State_mat_eq, projZ1]
  exact ⟨h₀, h₁, plus, (traceDist_eq_zero_iff ..).mpr h₀, (traceDist_eq_zero_iff ..).mpr h₁,
    distance, distance.symm ▸ (by norm_num : (0 : ℝ) < 1 / 2)⟩

end WavefunctionRepresentations

end CausalSpaceProjection
