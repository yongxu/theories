import Becoming.Dephasing
import LayerJoins.ClassicalFamilies

/-!
# Basis dephasing on finite complex matrices

The image of the basis Lüders channel on density states equals the image of `diagState`.
Every two effects pulled back through it admit a joint table. The output trace distance
equals the total variation distance of the input basis distributions. Mixing the identity
with basis dephasing at weight t ∈ [0,1] retains (1 − t) of the trace distance of two
states with equal diagonals. The sharp qubit Z and X pullbacks admit a joint table exactly
at t = 1. Casting the two-branch integer control matrix after recording and reduction
gives basis dephasing of the cast initial control matrix.
-/

namespace LayerJoins
open QuantumOperatorLayer OperationalSpace OperationalSpace.Models.QuantumL3
open scoped Matrix BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Lüders channel of the rank-one projectors in the index basis. -/
noncomputable def pinch : KrausChannel n n n :=
  ludersChannel basisProj (classicalProj_isOrthoProjFamily (id : n → n))

/-- Basis dephasing retains precisely the diagonal entries of any square complex matrix. -/
theorem pinch_apply (M : Matrix n n ℂ) :
    pinch.apply M = Matrix.diagonal M.diag := by
  ext i j
  simp only [pinch, ludersChannel_apply_eq, ludersApply, Matrix.sum_apply, basisProj]
  by_cases hij : i = j
  · subst j
    simp [mul_ite, ite_mul]
  · simp [mul_ite, ite_mul, hij]

/-- On density states the output is the embedded distribution of basis outcomes. -/
theorem pinch_state (ρ : DensityState n) :
    pinch.applyDensity ρ = diagState (diagDist ρ) := by
  apply DensityState.ext
  change pinch.apply ρ.mat = _
  rw [pinch_apply, diagState_mat]
  congr 1
  funext i
  apply Complex.ext <;> simp [Matrix.diag, diagDist, ρ.isHermitian.diag_im_zero i]

/-- The image of basis dephasing on density states is exactly the image of `diagState`. -/
theorem pinch_range :
    Set.range (pinch (n := n)).applyDensity = Set.range (diagState (U := n)) := by
  ext ρ
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨_, (pinch_state σ).symm⟩
  · rintro ⟨p, rfl⟩
    refine ⟨diagState p, DensityState.ext ?_⟩
    exact luders_classicalProj_diagDensity id p

/-- The trace distance after complete dephasing equals the total variation distance between
the two input basis distributions. -/
theorem pinch_traceDist (ρ σ : DensityState n) :
    traceDist (pinch.applyDensity ρ) (pinch.applyDensity σ) =
      ObservationalFidelity.tvDist (diagDist ρ) (diagDist σ) := by
  rw [pinch_state, pinch_state]
  exact l3_commutative_recovers_l2.2.2 _ _

/-- Pulling an effect back through a finite Kraus channel applies its adjoint to the Riesz matrix. -/
theorem riesz_pullback {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (Φ : KrausChannel ι n m) (e : Effect (quantumBaseNormSpace m)) :
    rieszHerm (e.pullback (krausOperationalChannel Φ)).form = Φ.adjoint (rieszHerm e.form) := by
  apply rieszHerm_eq_of_trace_re _ (Φ.adjoint_isHermitian (rieszHerm_isHermitian _))
  intro X
  change e.form ((krausOperationalChannel Φ).map X) = _
  rw [rieszHerm_eval, Φ.trace_adjoint_eq]
  rfl

/-- The Riesz matrix of a pulled-back effect is the diagonal of its original matrix. -/
theorem pinch_pullback_matrix (e : Effect (quantumBaseNormSpace n)) :
    rieszHerm (e.pullback (krausOperationalChannel pinch)).form =
      Matrix.diagonal (rieszHerm e.form).diag := by
  rw [riesz_pullback, ← pinch_apply]
  simp only [pinch, KrausChannel.adjoint, KrausChannel.apply, ludersChannel,
    (basisProj_isHermitian _).eq]

/-- Any two effects pulled back through complete basis dephasing admit a joint table. -/
theorem pinched_effects_joint (e f : Effect (quantumBaseNormSpace n)) :
    JointEffectCompatible _ (e.pullback (krausOperationalChannel pinch))
      (f.pullback (krausOperationalChannel pinch)) := by
  apply diagonal_effects_joint <;> intro i j hij <;>
    rw [pinch_pullback_matrix, Matrix.diagonal_apply_ne _ hij]

/-- Cast the four integer control-matrix numerators entrywise to a complex qubit matrix. -/
noncomputable def controlMatrix (M : Becoming.Dephasing.Matrix) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(M.zz : ℂ), (M.zo : ℂ); (M.oz : ℂ), (M.oo : ℂ)]

open Becoming.Dephasing in
/-- On a two-branch integer preparation with a blank register, the reduced numerator matrix
after recording equals basis dephasing of the initial reduced numerator matrix. -/
theorem recording_reduces_to_pinch (v : Vec) :
    controlMatrix (controlDensity (recordBranch (withBlank v))) =
      pinch.apply (controlMatrix (controlDensity (withBlank v))) := by
  rw [recording_reduces_to_dephase, pinch_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [controlMatrix, dephase, Matrix.diag]

/-- Apply the identity with weight 1 − t and complete basis dephasing with weight t. -/
noncomputable def partialPinch (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    OperationalChannel (quantumBaseNormSpace n) (quantumBaseNormSpace n) := by
  let B := quantumBaseNormSpace n
  let Δ : OperationalChannel B B := krausOperationalChannel pinch
  refine ⟨(1 - t) • (LinearMap.id : HermMat n →ₗ[ℝ] HermMat n) + t • Δ.map, ?_, ?_⟩
  · intro X hX
    change B.Pos ((1 - t) • X + t • Δ.map X)
    exact B.pos_add (B.pos_smul (sub_nonneg.mpr h1) hX) (B.pos_smul h0 (Δ.maps_pos hX))
  · intro X
    change B.unit ((1 - t) • X + t • Δ.map X) = B.unit X
    rw [map_add, map_smul, map_smul, Δ.preserves_unit, smul_eq_mul, smul_eq_mul]
    ring

/-- Under partial basis dephasing, states with the same diagonal retain the fraction 1 − t
of their original trace distance, for 0 ≤ t ≤ 1. -/
theorem partial_same_diag_distance (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (ρ σ : DensityState n) (h : diagDist ρ = diagDist σ) :
    (quantumBaseNormSpace n).baseDist ((partialPinch t h0 h1).applyState (densityToState ρ)).val
      ((partialPinch t h0 h1).applyState (densityToState σ)).val = (1 - t) * traceDist ρ σ := by
  change (quantumBaseNormSpace n).baseDist
    (mixState t h0 h1 (densityToState ρ) (densityToState (pinch.applyDensity ρ))).val
    (mixState t h0 h1 (densityToState σ) (densityToState (pinch.applyDensity σ))).val = _
  rw [pinch_state, pinch_state, h, baseDist_mixState_eq, quantum_baseDist_eq_traceDist]

/-- The matrix of an effect pulled back through partial basis dephasing is the convex
combination of its original matrix and its diagonal, with diagonal weight t. -/
theorem partialPinch_pullback_matrix (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (e : Effect (quantumBaseNormSpace n)) :
    rieszHerm (e.pullback (partialPinch t h0 h1)).form =
      ((1 - t : ℝ) : ℂ) • rieszHerm e.form + (t : ℂ) • Matrix.diagonal (rieszHerm e.form).diag := by
  have h : (e.pullback (partialPinch t h0 h1)).form =
      (1 - t) • e.form + t • (e.pullback (krausOperationalChannel pinch)).form := by
    ext X
    simp [Effect.pullback, partialPinch]
  rw [h, rieszHerm_add, rieszHerm_smul, rieszHerm_smul, pinch_pullback_matrix]

/-- Basis dephasing keeps the sharp Z effect fixed. For 0 ≤ t ≤ 1 the pullbacks of the
sharp Z and X effects through partial basis dephasing admit a joint table exactly at t = 1. -/
theorem partialPinch_zx_joint_iff (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    JointEffectCompatible _ (projZ0Effect.pullback (partialPinch t h0 h1))
      (projXPlusEffect.pullback (partialPinch t h0 h1)) ↔ t = 1 := by
  have hz : rieszHerm (projZ0Effect.pullback (partialPinch t h0 h1)).form = projZ0 := by
    rw [partialPinch_pullback_matrix, show rieszHerm projZ0Effect.form = projZ0 from
      rieszHerm_effectOfMatrix _ _ _]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projZ0, Matrix.diag]
  have fixed : projZ0Effect.pullback (partialPinch t h0 h1) = projZ0Effect := by
    apply Effect.ext
    ext X
    rw [rieszHerm_eval, hz]
    rfl
  rw [fixed]
  have sharp := pauliZProj_isOrthoProjFamily.1 true
  apply (sharp_effect_joint_iff_commute_all (P := projZ0) sharp.2 sharp.1 _).trans
  rw [partialPinch_pullback_matrix,
    show rieszHerm projXPlusEffect.form = projXPlus from rieszHerm_effectOfMatrix _ _ _]
  constructor
  · intro hc
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) hc
    norm_num [projZ0, projXPlus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diag,
      Complex.mul_re, Complex.sub_re] at h
    linarith
  · rintro rfl
    simp only [sub_self, Complex.ofReal_zero, zero_smul, Complex.ofReal_one, one_smul, zero_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projZ0, Matrix.mul_diagonal, Matrix.diagonal_mul]

end LayerJoins

#print axioms LayerJoins.pinch_apply
#print axioms LayerJoins.pinch_state
#print axioms LayerJoins.pinch_range
#print axioms LayerJoins.pinch_traceDist
#print axioms LayerJoins.riesz_pullback
#print axioms LayerJoins.pinch_pullback_matrix
#print axioms LayerJoins.pinched_effects_joint
#print axioms LayerJoins.recording_reduces_to_pinch
#print axioms LayerJoins.partial_same_diag_distance
#print axioms LayerJoins.partialPinch_pullback_matrix
#print axioms LayerJoins.partialPinch_zx_joint_iff
