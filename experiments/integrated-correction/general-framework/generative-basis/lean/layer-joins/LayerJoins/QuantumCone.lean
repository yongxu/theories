import LayerJoins.ClosedCones
import LayerJoins.ClassicalFamilies

namespace LayerJoins

open OperationalSpace OperationalSpace.Models.QuantumL3 OperationalSpace.Models.ClassicalL2
open QuantumOperatorLayer
open scoped Matrix

/-- The Hermitian matrices over a finite index type form a finite-dimensional real vector space. -/
theorem quantum_finiteDimensional (n : Type*) [Fintype n] : FiniteDimensional ℝ (HermMat n) :=
  inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ)))

/-- On the quantum base-norm space over a finite index type, a Hermitian matrix at which every
positive functional is nonnegative is positive semidefinite: the cone is dual-closed. The test
functionals are the traces against the rank-one matrices `v vᴴ`. -/
theorem quantum_dualClosed (n : Type*) [Fintype n] [DecidableEq n] :
    DualClosed (quantumBaseNormSpace n) := by
  intro w hw
  refine ⟨w.2, fun v => ?_⟩
  let P := Matrix.vecMulVec v (star v)
  have hP : IsPosSemidef P := vecMulVec_self_isPosSemidef v
  have h := hw (traceForm P) (fun X hX => hP.trace_mul_nonneg hX)
  change 0 ≤ (P * w.1).trace.re at h
  rwa [Matrix.trace_mul_comm, trace_mul_vecMulVec w.1 v] at h

open scoped MatrixOrder ComplexOrder in
/-- On the quantum base-norm space over a finite index type, every real-linear functional is
bounded above on the positive semidefinite matrices by a multiple of the real trace: the states
are bounded. The bound is any upper bound of the spectrum of the functional's Hermitian matrix. -/
theorem quantum_boundedStates (n : Type*) [Fintype n] [DecidableEq n] :
    BoundedStates (quantumBaseNormSpace n) := by
  intro φ
  let A := rieszHerm φ
  have hA : IsSelfAdjoint A := rieszHerm_isHermitian φ
  obtain ⟨t, ht⟩ := A.finite_real_spectrum.bddAbove
  have hle : A ≤ algebraMap ℝ (Matrix n n ℂ) t :=
    le_algebraMap_of_spectrum_le (fun _ hx => ht hx) hA
  have h := Matrix.le_iff.mp hle
  rw [Algebra.algebraMap_eq_smul_one] at h
  have hP : IsPosSemidef (t • (1 : Matrix n n ℂ) - A) :=
    ⟨h.isHermitian, fun v => (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1⟩
  refine ⟨t, fun X hX => ?_⟩
  have htr := hP.trace_mul_nonneg (show IsPosSemidef X.1 from hX)
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.smul_re] at htr
  rw [rieszHerm_eval]
  exact sub_nonneg.mp htr

/-- The quantum base-norm space over a finite index type is carried onto a finite classical
model by a real-linear equivalence that maps the positive semidefinite cone exactly onto the
classical cone and the real trace onto the classical unit, exactly where the index type has at
most one element. A call of `all_pairs_joint_iff_classical_of_dualClosed`, whose two premises are
`quantum_dualClosed` and `quantum_boundedStates`, and of row LJ's
`all_pairs_joint_iff_subsingleton`. -/
theorem quantum_classical_equiv_iff_subsingleton (n : Type*) [Fintype n] [DecidableEq n] :
    (∃ (m : ℕ) (φ : HermMat n ≃ₗ[ℝ] (Fin m → ℝ)),
      (∀ v, (quantumBaseNormSpace n).Pos v ↔ (classicalBaseNormSpace (Fin m)).Pos (φ v)) ∧
      (∀ v, (quantumBaseNormSpace n).unit v = (classicalBaseNormSpace (Fin m)).unit (φ v))) ↔
    Subsingleton n := by
  letI := quantum_finiteDimensional n
  exact (all_pairs_joint_iff_classical_of_dualClosed (quantum_dualClosed n)
    (quantum_boundedStates n)).symm.trans all_pairs_joint_iff_subsingleton

end LayerJoins

#print axioms LayerJoins.quantum_dualClosed
#print axioms LayerJoins.quantum_boundedStates
#print axioms LayerJoins.quantum_classical_equiv_iff_subsingleton
