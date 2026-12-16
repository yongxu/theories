import OperationalSpace.Cones.ClosedCones
import QuantumOperatorLayer.QuantumL3
import QuantumOperatorLayer.QuantumOperatorBase
import QuantumOperatorLayer.PureMarginalFactorization
import Mathlib.Analysis.Matrix.Order

/-!
# Quantum Cone Separation (`QuantumOperatorLayer.QuantumCone`)

Moved from `LayerJoins.QuantumCone` (`Layer 3`). Proves directly—with zero dependency on the
retired `LayerJoins.ClassicalFamilies` intermediate files—that every pair of quantum effects on
`quantumBaseNormSpace n` is jointly compatible (equivalently, `quantumBaseNormSpace n` maps onto a
classical simplex cone) iff `Subsingleton n` (`dim ≤ 1`).
-/

namespace QuantumOperatorLayer

open OperationalSpace OperationalSpace.Cones OperationalSpace.Models.QuantumL3
open OperationalSpace.SimplexBase OperationalSpace.Quantum
open scoped Matrix BigOperators

noncomputable def basisProj {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    Matrix n n ℂ :=
  Matrix.diagonal fun k => if k = i then (1 : ℂ) else 0

noncomputable def pairVec {n : Type*} [DecidableEq n] (i j : n) : n → ℂ :=
  fun k => if k = i ∨ k = j then 1 else 0

noncomputable def pairProj {n : Type*} [DecidableEq n] (i j : n) :
    Matrix n n ℂ :=
  ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec (pairVec i j) (star (pairVec i j))

theorem pairProj_apply {n : Type*} [DecidableEq n] (i j a b : n) :
    pairProj i j a b = if (a = i ∨ a = j) ∧ (b = i ∨ b = j) then (1 / 2 : ℂ) else 0 := by
  simp only [pairProj, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, pairVec,
    Pi.star_apply]
  split_ifs <;> simp_all

theorem basisProj_psd {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    IsPosSemidef (basisProj i) := by
  have hEq : basisProj i =
      Matrix.diagonal fun k => ((if k = i then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = i <;> simp [basisProj, ha]
    · simp [basisProj, Matrix.diagonal_apply_ne _ hab]
  rw [hEq]
  refine IsPosSemidef.diagonal (fun (k : n) => ?_)
  split_ifs <;> norm_num

theorem one_sub_basisProj_psd {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    IsPosSemidef (1 - basisProj i) := by
  have hEq : (1 : Matrix n n ℂ) - basisProj i =
      Matrix.diagonal fun k => ((if k = i then (0 : ℝ) else 1 : ℝ) : ℂ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = i <;> simp [basisProj, ha]
    · simp [basisProj, Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
  rw [hEq]
  refine IsPosSemidef.diagonal (fun (k : n) => ?_)
  split_ifs <;> norm_num

theorem pairProj_psd {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    IsPosSemidef (pairProj i j) :=
  (vecMulVec_self_isPosSemidef (pairVec i j)).smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem one_sub_pairProj_psd {n : Type*} [Fintype n] [DecidableEq n] {i j : n} (hij : i ≠ j) :
    IsPosSemidef (1 - pairProj i j) := by
  have hHerm : IsHermitian (1 - pairProj i j) := isHermitian_one.sub (pairProj_psd i j).1
  refine ⟨hHerm, fun v => ?_⟩
  have hQuadPair : star v ⬝ᵥ (pairProj i j *ᵥ v) =
      ((1 / 2 : ℝ) : ℂ) * (star (v i + v j) * (v i + v j)) := by
    have hdot : (star (pairVec i j) ⬝ᵥ v) = v i + v j := by
      simp only [dotProduct, Pi.star_apply, pairVec]
      have hsplit : (∑ k : n, (if k = i ∨ k = j then (1 : ℂ) else 0) * v k) =
          ∑ k : n, ((if k = i then v k else 0) + (if k = j then v k else 0)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exfalso; exact hij (hki.symm.trans hkj)
        · simp [hki, hij]
        · simp [hkj, hij.symm]
        · simp [hki, hkj]
      have h0 : ∀ k : n, star (if k = i ∨ k = j then (1 : ℂ) else 0) * v k =
          (if k = i ∨ k = j then (1 : ℂ) else 0) * v k := fun k => by
        split_ifs <;> simp
      simp_rw [h0]
      rw [hsplit, Finset.sum_add_distrib]
      simp
    calc
      star v ⬝ᵥ (pairProj i j *ᵥ v)
          = ((1 / 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Matrix.vecMulVec (pairVec i j) (star (pairVec i j)) *ᵥ v)) := by
            simp only [pairProj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = ((1 / 2 : ℝ) : ℂ) * ((star v ⬝ᵥ pairVec i j) * (star (pairVec i j) ⬝ᵥ v)) := by
            congr 1
            simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
              Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
      _ = ((1 / 2 : ℝ) : ℂ) * (star (v i + v j) * (v i + v j)) := by
            have hstar_dot : star v ⬝ᵥ pairVec i j = star (star (pairVec i j) ⬝ᵥ v) := by
              simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
              refine Finset.sum_congr rfl fun k _ => mul_comm _ _
            rw [hstar_dot, hdot]
  have hSub : (star v ⬝ᵥ ((1 - pairProj i j) *ᵥ v)).re =
      (1 / 2 : ℝ) * (star (v i - v j) * (v i - v j)).re +
        ∑ k ∈ (Finset.univ.erase i).erase j, (star (v k) * v k).re := by
    have hSplit1 : (star v ⬝ᵥ ((1 : Matrix n n ℂ) *ᵥ v)) =
        star (v i) * v i + star (v j) * v j +
          ∑ k ∈ (Finset.univ.erase i).erase j, star (v k) * v k := by
      rw [Matrix.one_mulVec]
      simp only [dotProduct, Pi.star_apply]
      have hi : i ∈ (Finset.univ : Finset n) := Finset.mem_univ i
      have hj : j ∈ (Finset.univ : Finset n).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
      ring
    rw [Matrix.sub_mulVec, dotProduct_sub, hSplit1, hQuadPair, Complex.sub_re,
      Complex.add_re, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]
    have hAlg : star (v i) * v i + star (v j) * v j -
        ((1 / 2 : ℝ) : ℂ) * (star (v i + v j) * (v i + v j)) =
        ((1 / 2 : ℝ) : ℂ) * (star (v i - v j) * (v i - v j)) := by
      simp only [star_add, star_sub]
      push_cast
      ring
    have hAlgRe : (star (v i) * v i).re + (star (v j) * v j).re -
        (1 / 2 : ℝ) * (star (v i + v j) * (v i + v j)).re =
        (1 / 2 : ℝ) * (star (v i - v j) * (v i - v j)).re := by
      have := congrArg Complex.re hAlg
      simpa [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] using this
    linarith
  rw [hSub]
  have hDiff_nn : 0 ≤ (1 / 2 : ℝ) * (star (v i - v j) * (v i - v j)).re := by
    refine mul_nonneg (by norm_num) ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, neg_mul, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hRest_nn : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, (star (v k) * v k).re := by
    refine Finset.sum_nonneg fun k _ => ?_
    simpa [Complex.star_def, Complex.mul_re] using add_nonneg (mul_self_nonneg (v k).re)
      (mul_self_nonneg (v k).im)
  exact add_nonneg hDiff_nn hRest_nn

theorem all_pairs_joint_iff_subsingleton (n : Type*) [Fintype n] [DecidableEq n] :
    AllPairs (quantumBaseNormSpace n) ↔ Subsingleton n := by
  constructor
  · intro hall
    rw [subsingleton_iff]
    intro i j
    by_contra hij
    let e := effectOfMatrix (basisProj i) (basisProj_psd i) (one_sub_basisProj_psd i)
    let f := effectOfMatrix (pairProj i j) (pairProj_psd i j) (one_sub_pairProj_psd hij)
    obtain ⟨G, hG, h11, h10, h01, _⟩ :=
      (jointEffectCompatible_iff_psd_table e f).1 (hall e f)
    rw [rieszHerm_effectOfMatrix] at h11 h10 h01
    let ej : n → ℂ := Pi.single j 1
    let ei : n → ℂ := Pi.single i 1
    have hq_tt : (star ej ⬝ᵥ (G (true, true) *ᵥ ej)).re = 0 := by
      have hsum : star ej ⬝ᵥ (G (true, true) *ᵥ ej) + star ej ⬝ᵥ (G (true, false) *ᵥ ej) =
          star ej ⬝ᵥ (basisProj i *ᵥ ej) := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, h11]
      have h0 : (star ej ⬝ᵥ (basisProj i *ᵥ ej)).re = 0 := by
        simp [ej, basisProj, dotProduct, Matrix.mulVec, Pi.single_apply, Ne.symm hij]
      have h1 := (hG (true, true)).2 ej
      have h2 := (hG (true, false)).2 ej
      have hre := congrArg Complex.re hsum
      rw [Complex.add_re, h0] at hre
      linarith
    have hmul_tt : G (true, true) *ᵥ ej = 0 :=
      IsPosSemidef.mulVec_eq_zero_of_quadForm_eq_zero (hG (true, true)) hq_tt
    have hij_tt : G (true, true) i j = 0 := by
      have := congrFun hmul_tt i
      simpa [Matrix.mulVec, dotProduct, ej, Pi.single_apply] using this
    have hq_ft : (star ei ⬝ᵥ (G (false, true) *ᵥ ei)).re = 0 := by
      have hsum : star ei ⬝ᵥ (G (false, true) *ᵥ ei) + star ei ⬝ᵥ (G (false, false) *ᵥ ei) =
          star ei ⬝ᵥ ((1 - basisProj i) *ᵥ ei) := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, h10]
      have h0 : (star ei ⬝ᵥ ((1 - basisProj i) *ᵥ ei)).re = 0 := by
        simp [ei, basisProj, dotProduct, Matrix.mulVec, Pi.single_apply]
      have h1 := (hG (false, true)).2 ei
      have h2 := (hG (false, false)).2 ei
      have hre := congrArg Complex.re hsum
      rw [Complex.add_re, h0] at hre
      linarith
    have hmul_ft : G (false, true) *ᵥ ei = 0 :=
      IsPosSemidef.mulVec_eq_zero_of_quadForm_eq_zero (hG (false, true)) hq_ft
    have hji_ft : G (false, true) j i = 0 := by
      have := congrFun hmul_ft j
      simpa [Matrix.mulVec, dotProduct, ei, Pi.single_apply] using this
    have hij_ft : G (false, true) i j = 0 := by
      have hh := (hG (false, true)).1.apply_conj i j
      rw [hji_ft] at hh
      simpa using congrArg star hh.symm
    have hsum_ij := congrFun (congrFun h01 i) j
    rw [Matrix.add_apply, hij_tt, hij_ft, zero_add, pairProj_apply] at hsum_ij
    simp at hsum_ij
  · intro hsub
    by_cases hne : Nonempty n
    · obtain ⟨i₀⟩ := hne
      let φ : HermMat n ≃ₗ[ℝ] (Fin 1 → ℝ) :=
        { toFun := fun X _ => (X.1 i₀ i₀).re
          invFun := fun f =>
            ⟨Matrix.of fun _ _ => (f 0 : ℂ), by
              ext a b
              simp⟩
          left_inv := fun X => by
            apply Subtype.ext
            ext a b
            have ha : a = i₀ := Subsingleton.elim a i₀
            have hb : b = i₀ := Subsingleton.elim b i₀
            rw [ha, hb]
            have him : (X.1 i₀ i₀).im = 0 := by
              have hc := (herm_isHermitian X).apply_conj i₀ i₀
              have himc := congrArg Complex.im hc
              simp only [Complex.star_def, Complex.conj_im] at himc
              linarith
            exact Complex.ext rfl him.symm
          right_inv := fun f => by
            ext k
            rw [Subsingleton.elim k 0]
            simp
          map_add' := fun X Y => by
            ext k
            simp
          map_smul' := fun r X => by
            ext k
            simp }
      refine all_pairs_joint_of_classical_equiv φ (fun X => ?_) (fun X => ?_)
      · constructor
        · intro hX _
          have hq := hX.2 (Pi.single i₀ 1)
          have hqeq : (star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (X.1 *ᵥ Pi.single i₀ (1 : ℂ))).re =
              (X.1 i₀ i₀).re := by
            have hv : ∀ a : n, a = i₀ := fun a => Subsingleton.elim a i₀
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply]
            rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
            · simp
            · intro b _ hb; exact absurd (hv b) hb
            · intro hi; exact absurd (Finset.mem_univ i₀) hi
            · intro a _ ha; exact absurd (hv a) ha
            · intro hi; exact absurd (Finset.mem_univ i₀) hi
          simpa [φ, hqeq] using hq
        · intro hf
          refine ⟨X.2, fun v => ?_⟩
          have h0 := hf 0
          have hsum : (star v ⬝ᵥ (X.1 *ᵥ v)).re =
              ((v i₀).re ^ 2 + (v i₀).im ^ 2) * (X.1 i₀ i₀).re := by
            have hv : ∀ a : n, a = i₀ := fun a => Subsingleton.elim a i₀
            simp only [dotProduct, Matrix.mulVec]
            rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
            · simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
                Complex.conj_re, Complex.conj_im]
              have him : (X.1 i₀ i₀).im = 0 := by
                have hc := (herm_isHermitian X).apply_conj i₀ i₀
                have himc := congrArg Complex.im hc
                simp only [Complex.star_def, Complex.conj_im] at himc
                linarith
              rw [him]
              ring
            · intro b _ hb; exact absurd (hv b) hb
            · intro hi; exact absurd (Finset.mem_univ i₀) hi
            · intro a _ ha; exact absurd (hv a) ha
            · intro hi; exact absurd (Finset.mem_univ i₀) hi
          rw [hsum]
          exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) h0
      · change X.1.trace.re = ∑ _ : Fin 1, (X.1 i₀ i₀).re
        simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]
        rw [Complex.re_sum, Finset.sum_eq_single i₀]
        · intro a _ ha; exact absurd (Subsingleton.elim a i₀) ha
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
    · intro e f
      have hIsEmpty : IsEmpty n := not_nonempty_iff.mp hne
      have hZero : ∀ X : HermMat n, X = 0 := fun X => by
        apply Subtype.ext
        ext a
        exact isEmptyElim a
      refine ⟨fun _ => 0, fun _ _ _ => le_rfl, ?_, ?_, ?_, ?_⟩
      all_goals
        intro X
        rw [hZero X, map_zero]
        simp [quantumBaseNormSpace, quantumUnit]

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
most one element. -/
theorem quantum_classical_equiv_iff_subsingleton (n : Type*) [Fintype n] [DecidableEq n] :
    (∃ (m : ℕ) (φ : HermMat n ≃ₗ[ℝ] (Fin m → ℝ)),
      (∀ v, (quantumBaseNormSpace n).cone v ↔ (classicalBaseNormSpace (Fin m)).cone (φ v)) ∧
      (∀ v, (quantumBaseNormSpace n).trace v = (classicalBaseNormSpace (Fin m)).trace (φ v))) ↔
    Subsingleton n := by
  letI := quantum_finiteDimensional n
  exact (all_pairs_joint_iff_classical_of_dualClosed (quantum_dualClosed n)
    (quantum_boundedStates n)).symm.trans (all_pairs_joint_iff_subsingleton n)

end QuantumOperatorLayer
