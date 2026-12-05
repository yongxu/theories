import OperationalSpace.Base
import OperationalSpace.Classicality
import QuantumOperatorLayer.QuantumL3
import QuantumOperatorLayer
import QuantumMultiBody.OperationalBridge
import CausalFlowPhysics.InternalEntropyProduction
import CausalFlowPhysics.DecoherenceAndClassicality
import QuantumOperatorLayer.Dephasing

/-!
# Two-path visibility and detector distinguishability

Row CFP3: the new join is between pointer decoherence, finite-dimensional pure-state
trace distance, and the operational base-norm data-processing inequality.
-/

namespace InevitableLaws

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer QuantumMultiBody OperationalSpace
open OperationalSpace.Models.QuantumL3 CausalFlowPhysics UmegakiDPI LayerJoins

noncomputable def detectorState {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i))
    (ω : DensityState e) (i : Fin 2) : DensityState e :=
  (unitaryKrausChannel (V i) (hV i).1).applyDensity ω

noncomputable def fringeVisibility {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (ω : DensityState e) : ℝ :=
  ‖decoherenceFactor V ω 0 1‖

noncomputable def pathDistinguishability {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i))
    (ω : DensityState e) : ℝ :=
  traceDist (detectorState V hV ω 0) (detectorState V hV ω 1)

noncomputable def pureKetDensity {e : Type*} [Fintype e] [DecidableEq e]
    (χ : e → ℂ) (hχ : star χ ⬝ᵥ χ = 1) : DensityState e :=
  DensityState.pure χ hχ

theorem fringeVisibility_eq_twice_offdiag {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    2 * ‖((stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ketPlusState).mat 0 1‖ =
      fringeVisibility V ω := by
  change 2 * ‖(stinespringLocalChannel (pointerControlledUnitary V)
    (pointerControlledUnitary_isUnitary V hV).1 ω).apply ketPlusState.mat 0 1‖ = _
  rw [pointer_decoherence_entry_law V hV, ketPlusState_mat_entry, norm_mul]
  norm_num [fringeVisibility]
  ring

theorem detector_guessing_probability_le {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (E_det : Effect (quantumBaseNormSpace e)) :
    (E_det.eval (densityToState (detectorState V hV ω 0)) +
      E_det.complement.eval (densityToState (detectorState V hV ω 1))) / 2 ≤
      (1 + pathDistinguishability V hV ω) / 2 := by
  have h := abs_effect_diff_le_baseDist E_det
    (densityToState (detectorState V hV ω 0)) (densityToState (detectorState V hV ω 1))
  rw [quantum_baseDist_eq_traceDist] at h
  rw [Effect.eval_complement]
  have h' := (le_abs_self _).trans h
  change _ ≤ pathDistinguishability V hV ω at h'
  linarith

/-- Reading a spectral function in its diagonal basis. -/
theorem spectral_function_entry {e : Type*} [Fintype e] [DecidableEq e]
    {M : Matrix e e ℂ} (w : SpectralWitness M) (f : ℝ → ℝ) (i : e) :
    (w.Uᴴ * w.funcApply f * w.U) i i = (f (w.eigs i) : ℂ) := by
  have h : w.Uᴴ * w.funcApply f * w.U =
      Matrix.diagonal (fun j => (f (w.eigs j) : ℂ)) := by
    unfold SpectralWitness.funcApply
    calc
      _ = (w.Uᴴ * w.U) * Matrix.diagonal (fun j => (f (w.eigs j) : ℂ)) *
          (w.Uᴴ * w.U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [w.unitary.1, Matrix.one_mul, Matrix.mul_one]
  rw [h, Matrix.diagonal_apply_eq]

/-- A cubic spectral identity and a quadratic trace determine the trace norm. -/
theorem traceNormSplit_of_cubic {e : Type*} [Fintype e] [DecidableEq e]
    (M : Matrix e e ℂ) (hM : IsHermitian M) (a : ℝ)
    (hcubic : M * M * M = (a : ℂ) • M)
    (htrace : (M * M).trace.re = 2 * a) :
    traceNormSplit M = 2 * Real.sqrt a := by
  let w := spectralWitnessOfHermitian hM
  have hsq : w.funcApply (fun x => x * x) = M * M := by
    calc
      _ = w.funcApply id * w.funcApply id := (w.funcApply_mul id id).symm
      _ = _ := by rw [w.funcApply_id]
  have hcube : w.funcApply (fun x => x * x * x) = M * M * M := by
    calc
      _ = w.funcApply (fun x => x * x) * w.funcApply id :=
        (w.funcApply_mul (fun x => x * x) id).symm
      _ = _ := by rw [hsq, w.funcApply_id]
  have heig (i : e) : w.eigs i * w.eigs i * w.eigs i = a * w.eigs i := by
    have h := congrArg (fun X => (w.Uᴴ * X * w.U) i i) hcubic
    dsimp only at h
    rw [← hcube, spectral_function_entry] at h
    have hr : (w.Uᴴ * ((a : ℂ) • M) * w.U) i i = (a : ℂ) * (w.eigs i : ℂ) := by
      have hi0 := spectral_function_entry w id i
      rw [w.funcApply_id] at hi0
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
      change (a : ℂ) * (w.Uᴴ * M * w.U) i i = _
      rw [hi0]
      rfl
    rw [hr, ← Complex.ofReal_mul] at h
    exact Complex.ofReal_inj.mp h
  have hsum : ∑ i, w.eigs i * w.eigs i = 2 * a := by
    rw [← hsq, w.trace_funcApply, Complex.re_sum] at htrace
    simpa only [Complex.ofReal_re] using htrace
  have ha : 0 ≤ a := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_self_nonneg (w.eigs i))
    linarith
  rw [spectral_traceNormSplit w]
  by_cases hz : a = 0
  · have heq (i : e) : w.eigs i = 0 := by
      have hi := heig i
      rw [hz, zero_mul] at hi
      rcases mul_eq_zero.mp hi with h | h
      · exact (mul_self_eq_zero.mp h)
      · exact h
    simp [hz, heq]
  · have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm hz))
    have hs2 := Real.sq_sqrt ha
    have habs (i : e) : |w.eigs i| * Real.sqrt a = w.eigs i * w.eigs i := by
      have hi := heig i
      have hf : w.eigs i * (w.eigs i * w.eigs i - a) = 0 := by nlinarith [hi]
      rcases mul_eq_zero.mp hf with hzero | heq
      · simp [hzero]
      · have hh : |w.eigs i| = Real.sqrt a := by
          have := sq_abs (w.eigs i)
          nlinarith [abs_nonneg (w.eigs i)]
        rw [hh]
        nlinarith
    have ht : (∑ i, |w.eigs i|) * Real.sqrt a = 2 * a := by
      rw [Finset.sum_mul]
      simpa only [habs] using hsum
    apply (mul_right_cancel₀ (ne_of_gt hs))
    calc
      _ = 2 * a := ht
      _ = _ := by nlinarith [hs2]

/-- Composition of two rank-one operators. -/
theorem ketOuter_mul {e : Type*} [Fintype e]
    (u v w x : e → ℂ) :
    Matrix.vecMulVec u (star v) * Matrix.vecMulVec w (star x) =
      (star v ⬝ᵥ w) • Matrix.vecMulVec u (star x) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    Pi.star_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Exact finite-dimensional pure-state trace distance. -/
theorem pure_ket_traceDist_eq_sqrt {e : Type*} [Fintype e] [DecidableEq e]
    (χ₀ χ₁ : e → ℂ) (h₀ : star χ₀ ⬝ᵥ χ₀ = 1) (h₁ : star χ₁ ⬝ᵥ χ₁ = 1) :
    traceDist (pureKetDensity χ₀ h₀) (pureKetDensity χ₁ h₁) =
      Real.sqrt (1 - ‖star χ₁ ⬝ᵥ χ₀‖ ^ 2) := by
  let P := (pureKetDensity χ₀ h₀).mat
  let Q := (pureKetDensity χ₁ h₁).mat
  let z := star χ₁ ⬝ᵥ χ₀
  have hconj : star χ₀ ⬝ᵥ χ₁ = star z := Matrix.star_dotProduct χ₀ χ₁
  have hz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.conj_mul' z
  have hPP : P * P = P := by
    change Matrix.vecMulVec χ₀ (star χ₀) * Matrix.vecMulVec χ₀ (star χ₀) = _
    rw [ketOuter_mul, h₀, one_smul]
    rfl
  have hQQ : Q * Q = Q := by
    change Matrix.vecMulVec χ₁ (star χ₁) * Matrix.vecMulVec χ₁ (star χ₁) = _
    rw [ketOuter_mul, h₁, one_smul]
    rfl
  have hPQP : P * (Q * P) = ((‖z‖ ^ 2 : ℝ) : ℂ) • P := by
    change Matrix.vecMulVec χ₀ (star χ₀) *
      (Matrix.vecMulVec χ₁ (star χ₁) * Matrix.vecMulVec χ₀ (star χ₀)) = _
    rw [ketOuter_mul, Matrix.mul_smul, ketOuter_mul, smul_smul, hconj, mul_comm z, hz]
    rfl
  have hQPQ : Q * (P * Q) = ((‖z‖ ^ 2 : ℝ) : ℂ) • Q := by
    change Matrix.vecMulVec χ₁ (star χ₁) *
      (Matrix.vecMulVec χ₀ (star χ₀) * Matrix.vecMulVec χ₁ (star χ₁)) = _
    rw [ketOuter_mul, Matrix.mul_smul, ketOuter_mul, smul_smul, hconj, hz]
    rfl
  have hcubic : (P - Q) * (P - Q) * (P - Q) =
      (((1 - ‖z‖ ^ 2 : ℝ)) : ℂ) • (P - Q) := by
    simp only [sub_mul, mul_sub, hPP, hQQ, Matrix.mul_assoc, hPQP, hQPQ,
      Complex.ofReal_sub, Complex.ofReal_one, sub_smul, smul_sub, one_smul]
    abel
  have htrPQ : (P * Q).trace = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    change (Matrix.vecMulVec χ₀ (star χ₀) * Matrix.vecMulVec χ₁ (star χ₁)).trace = _
    rw [ketOuter_mul, Matrix.trace_smul, Matrix.trace_vecMulVec, hconj]
    change star z * (χ₀ ⬝ᵥ star χ₁) = _
    rw [dotProduct_comm]
    exact hz
  have htr : ((P - Q) * (P - Q)).trace.re = 2 * (1 - ‖z‖ ^ 2) := by
    rw [sub_mul, mul_sub, mul_sub, hPP, hQQ, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_mul_comm Q P, htrPQ]
    have hp : P.trace = 1 := (pureKetDensity χ₀ h₀).trace_one
    have hq : Q.trace = 1 := (pureKetDensity χ₁ h₁).trace_one
    rw [hp, hq]
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    ring
  have hn := traceNormSplit_of_cubic (P - Q)
    ((pureKetDensity χ₀ h₀).sub_isHermitian (pureKetDensity χ₁ h₁))
    (1 - ‖z‖ ^ 2) hcubic htr
  change (1 / 2 : ℝ) * traceNormSplit (P - Q) = _
  rw [hn]
  dsimp only [z]
  ring

/-- Normalized-vector Cauchy--Schwarz, in the repository's coordinate convention. -/
theorem unit_overlap_sq_le_one {e : Type*} [Fintype e]
    (u v : e → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    ‖star v ⬝ᵥ u‖ ^ 2 ≤ 1 := by
  let z := star v ⬝ᵥ u
  have hc : star u ⬝ᵥ v = star z := Matrix.star_dotProduct u v
  have hn : 0 ≤ (star (u - z • v) ⬝ᵥ (u - z • v)).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg ((u - z • v) i).re, sq_nonneg ((u - z • v) i).im]
  have heq : star (u - z • v) ⬝ᵥ (u - z • v) = 1 - star z * z := by
    simp only [star_sub, star_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
      dotProduct_smul, hu, hv, hc, smul_eq_mul]
    change 1 - star z * z - z * (star z - star z * 1) = _
    ring
  rw [heq, Complex.star_def, Complex.conj_mul', Complex.sub_re, Complex.one_re] at hn
  norm_cast at hn
  linarith

theorem unitary_ket_norm {e : Type*} [Fintype e] [DecidableEq e]
    (U : Matrix e e ℂ) (hU : IsUnitary U) (χ : e → ℂ) (hχ : star χ ⬝ᵥ χ = 1) :
    star (U *ᵥ χ) ⬝ᵥ (U *ᵥ χ) = 1 := by
  rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec, hχ]

theorem unitary_pureKetDensity {e : Type*} [Fintype e] [DecidableEq e]
    (U : Matrix e e ℂ) (hU : IsUnitary U) (χ : e → ℂ) (hχ : star χ ⬝ᵥ χ = 1) :
    (unitaryKrausChannel U hU.1).applyDensity (pureKetDensity χ hχ) =
      pureKetDensity (U *ᵥ χ) (unitary_ket_norm U hU χ hχ) := by
  apply DensityState.ext
  change (unitaryKrausChannel U hU.1).apply (Matrix.vecMulVec χ (star χ)) = _
  rw [unitaryKrausChannel_apply_eq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  change Matrix.vecMulVec (U *ᵥ χ) (star χ ᵥ* Uᴴ) = _
  rw [← Matrix.star_mulVec]
  rfl

theorem pure_detector_overlap {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (χ : e → ℂ) (hχ : star χ ⬝ᵥ χ = 1) :
    star (V 1 *ᵥ χ) ⬝ᵥ (V 0 *ᵥ χ) = decoherenceFactor V (pureKetDensity χ hχ) 0 1 := by
  rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec]
  exact (DensityState.pure_mul_trace ((V 1)ᴴ * V 0) χ hχ).symm

theorem pure_detector_wave_particle_equality {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i))
    (χ : e → ℂ) (hχ : star χ ⬝ᵥ χ = 1) :
    fringeVisibility V (pureKetDensity χ hχ) ^ 2 +
      pathDistinguishability V hV (pureKetDensity χ hχ) ^ 2 = 1 := by
  have hb := unit_overlap_sq_le_one (V 0 *ᵥ χ) (V 1 *ᵥ χ)
    (unitary_ket_norm (V 0) (hV 0) χ hχ) (unitary_ket_norm (V 1) (hV 1) χ hχ)
  unfold pathDistinguishability detectorState
  rw [unitary_pureKetDensity (V 0) (hV 0) χ hχ,
    unitary_pureKetDensity (V 1) (hV 1) χ hχ, pure_ket_traceDist_eq_sqrt]
  rw [pure_detector_overlap V χ hχ] at hb ⊢
  rw [Real.sq_sqrt (sub_nonneg.mpr hb)]
  unfold fringeVisibility
  ring

/-- Vectorization of a finite matrix, with its column index serving as the purifying system. -/
def matrixKet {e : Type*} (L : Matrix e e ℂ) : e × e → ℂ := fun p => L p.1 p.2

theorem matrixKet_overlap {e : Type*} [Fintype e] (A B : Matrix e e ℂ) :
    star (matrixKet B) ⬝ᵥ matrixKet A = (A * Bᴴ).trace := by
  simp only [matrixKet, dotProduct, Pi.star_apply, Fintype.sum_prod_type,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matrixKet_norm {e : Type*} [Fintype e] [DecidableEq e]
    (ω : DensityState e) (L : Matrix e e ℂ) (hL : ω.mat = L * Lᴴ) :
    star (matrixKet L) ⬝ᵥ matrixKet L = 1 := by
  rw [matrixKet_overlap, ← hL, ω.trace_one]

theorem matrixKet_marginal {e : Type*} [Fintype e] [DecidableEq e]
    (ω : DensityState e) (L : Matrix e e ℂ) (hL : ω.mat = L * Lᴴ) :
    partialTraceB_density (pureKetDensity (matrixKet L) (matrixKet_norm ω L hL)) = ω := by
  apply DensityState.ext
  rw [hL]
  ext i j
  rfl

theorem matrixKet_unitary_action {e : Type*} [Fintype e] [DecidableEq e]
    (U L : Matrix e e ℂ) :
    (U ⊗ₖ (1 : Matrix e e ℂ)) *ᵥ matrixKet L = matrixKet (U * L) := by
  ext p
  simp [Matrix.mulVec, dotProduct, matrixKet,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.mul_apply]

theorem detectorState_gram {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i))
    (ω : DensityState e) (L : Matrix e e ℂ) (hL : ω.mat = L * Lᴴ) (i : Fin 2) :
    (detectorState V hV ω i).mat = (V i * L) * (V i * L)ᴴ := by
  change (unitaryKrausChannel (V i) (hV i).1).apply ω.mat = _
  rw [unitaryKrausChannel_apply_eq, hL, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem purified_detector_overlap {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (ω : DensityState e)
    (L : Matrix e e ℂ) (hL : ω.mat = L * Lᴴ) :
    star (matrixKet (V 1 * L)) ⬝ᵥ matrixKet (V 0 * L) = decoherenceFactor V ω 0 1 := by
  rw [matrixKet_overlap, Matrix.conjTranspose_mul]
  unfold decoherenceFactor
  rw [hL]
  calc
    _ = ((V 0 * L * Lᴴ) * (V 1)ᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = ((V 1)ᴴ * (V 0 * L * Lᴴ)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Purification followed by the operational partial-trace DPI. -/
theorem pathDistinguishability_le_sqrt {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    pathDistinguishability V hV ω ≤ Real.sqrt (1 - fringeVisibility V ω ^ 2) ∧
      fringeVisibility V ω ^ 2 ≤ 1 := by
  obtain ⟨L, hL⟩ := ω.psd.exists_gram
  let Ψ (i : Fin 2) := (V i ⊗ₖ (1 : Matrix e e ℂ)) *ᵥ matrixKet L
  have hΨ (i : Fin 2) : star (Ψ i) ⬝ᵥ Ψ i = 1 := by
    simpa only [Ψ, matrixKet_unitary_action] using
      matrixKet_norm (detectorState V hV ω i) (V i * L) (detectorState_gram V hV ω L hL i)
  let ρ (i : Fin 2) := pureKetDensity (Ψ i) (hΨ i)
  have hm (i : Fin 2) : partialTraceB_density (ρ i) = detectorState V hV ω i := by
    dsimp only [ρ, Ψ]
    simp only [matrixKet_unitary_action]
    exact matrixKet_marginal (detectorState V hV ω i) (V i * L) (detectorState_gram V hV ω L hL i)
  have ho : star (Ψ 1) ⬝ᵥ Ψ 0 = decoherenceFactor V ω 0 1 := by
    simpa only [Ψ, matrixKet_unitary_action] using purified_detector_overlap V ω L hL
  have hb := unit_overlap_sq_le_one (Ψ 0) (Ψ 1) (hΨ 0) (hΨ 1)
  rw [ho] at hb
  refine ⟨?_, hb⟩
  have hdpi := l3_kraus_traceDist_dpi_via_baseNorm
    (partialTraceRight (s := e) (e := e)) (ρ 0) (ρ 1)
  rw [partialTraceRight_applyDensity, partialTraceRight_applyDensity, hm, hm] at hdpi
  change pathDistinguishability V hV ω ≤ traceDist (ρ 0) (ρ 1) at hdpi
  dsimp only [ρ] at hdpi
  rw [pure_ket_traceDist_eq_sqrt, ho] at hdpi
  exact hdpi

theorem englert_wave_particle_inequality {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    fringeVisibility V ω ^ 2 + pathDistinguishability V hV ω ^ 2 ≤ 1 := by
  have h := pathDistinguishability_le_sqrt V hV ω
  have hd := traceDist_nonneg (detectorState V hV ω 0) (detectorState V hV ω 1)
  change 0 ≤ pathDistinguishability V hV ω at hd
  have hs := Real.sq_sqrt (sub_nonneg.mpr h.2)
  have hd2 := mul_self_le_mul_self hd h.1
  nlinarith [hd2]

theorem visibility_distinguishability_bounds {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    0 ≤ fringeVisibility V ω ∧ fringeVisibility V ω ≤ 1 ∧
      0 ≤ pathDistinguishability V hV ω ∧ pathDistinguishability V hV ω ≤ 1 := by
  have hv : 0 ≤ fringeVisibility V ω := norm_nonneg _
  have hd : 0 ≤ pathDistinguishability V hV ω := traceDist_nonneg _ _
  have he := englert_wave_particle_inequality V hV ω
  exact ⟨hv, by nlinarith [sq_nonneg (pathDistinguishability V hV ω)],
    hd, by nlinarith [sq_nonneg (fringeVisibility V ω)]⟩

theorem full_which_way_kills_interference {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (hD : pathDistinguishability V hV ω = 1) : fringeVisibility V ω = 0 := by
  have h := englert_wave_particle_inequality V hV ω
  rw [hD] at h
  nlinarith [norm_nonneg (decoherenceFactor V ω 0 1)]

theorem full_interference_forbids_which_way {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (hF : fringeVisibility V ω = 1) :
    pathDistinguishability V hV ω = 0 ∧ detectorState V hV ω 0 = detectorState V hV ω 1 := by
  have h := englert_wave_particle_inequality V hV ω
  rw [hF] at h
  have hd : pathDistinguishability V hV ω = 0 := by nlinarith
  exact ⟨hd, (traceDist_eq_zero_iff _ _).mp hd⟩

theorem cz_detectorState_biased {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin 2) :
    detectorState czFamily czFamily_isUnitary (biasedQubitDiag p hp0 hp1) i =
      biasedQubitDiag p hp0 hp1 := by
  apply DensityState.ext
  change (unitaryKrausChannel (czFamily i) (czFamily_isUnitary i).1).apply _ = _
  rw [unitaryKrausChannel_apply_eq]
  fin_cases i
  · simp [czFamily]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [czFamily, bellPauliZ, biasedQubitDiag, diagState_mat, qubitDist,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem strict_mixed_bath_duality_witness :
    let ω := DensityState.maxMixed (Fin 2)
    fringeVisibility czFamily ω = 0 ∧
      pathDistinguishability czFamily czFamily_isUnitary ω = 0 ∧
      fringeVisibility czFamily ω ^ 2 +
        pathDistinguishability czFamily czFamily_isUnitary ω ^ 2 < 1 := by
  dsimp only
  have hv : fringeVisibility czFamily (DensityState.maxMixed (Fin 2)) = 0 := by
    unfold fringeVisibility
    rw [czFamily_orthogonal_on_maxMixed 0 1 (by decide), norm_zero]
  have hd : pathDistinguishability czFamily czFamily_isUnitary
      (DensityState.maxMixed (Fin 2)) = 0 := by
    unfold pathDistinguishability
    rw [maxMixed_fin2_eq_biasedHalf, cz_detectorState_biased, cz_detectorState_biased, traceDist_self]
  exact ⟨hv, hd, by rw [hv, hd]; norm_num⟩

/-- The strict duality gap accompanies exactly the existing log-two correlation witness. -/
theorem mixed_bath_joint_information :
    quantumMutualInfo ((unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
      (DensityState.kronecker ketPlusState (DensityState.maxMixed (Fin 2)))) = Real.log 2 :=
  cz_einselection_entropy_and_classicality.2.2.2.2.1

theorem biased_bath_duality_witness :
    let ω := biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)
    fringeVisibility czFamily ω = 1 / 2 ∧
      pathDistinguishability czFamily czFamily_isUnitary ω = 0 ∧
      fringeVisibility czFamily ω ^ 2 +
        pathDistinguishability czFamily czFamily_isUnitary ω ^ 2 = 1 / 4 ∧
      fringeVisibility czFamily ω ^ 2 +
        pathDistinguishability czFamily czFamily_isUnitary ω ^ 2 < 1 := by
  dsimp only
  have hv : fringeVisibility czFamily
      (biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)) = 1 / 2 := by
    unfold fringeVisibility
    rw [cz_partial_decoherence_wall.1]
    norm_num
  have hd : pathDistinguishability czFamily czFamily_isUnitary
      (biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)) = 0 := by
    unfold pathDistinguishability
    rw [cz_detectorState_biased, cz_detectorState_biased, traceDist_self]
  exact ⟨hv, hd, by rw [hv, hd]; norm_num, by rw [hv, hd]; norm_num⟩

noncomputable def ketMinusState : DensityState (Fin 2) :=
  pureKetDensity (czFamily 1 *ᵥ ketPlus) (unitary_ket_norm _ (czFamily_isUnitary 1) _ ketPlus_norm)

theorem ketMinusState_mat_entry (i j : Fin 2) :
    ketMinusState.mat i j = if i = j then (1 / 2 : ℂ) else -(1 / 2 : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [ketMinusState, pureKetDensity, DensityState.pure, czFamily, bellPauliZ,
      ketPlus, Matrix.vecMulVec_apply, inv_sqrt_two_inv_C, Function.comp_apply]

theorem pure_bath_saturation_witness :
    detectorState czFamily czFamily_isUnitary ketPlusState 0 = ketPlusState ∧
      detectorState czFamily czFamily_isUnitary ketPlusState 1 = ketMinusState ∧
      pathDistinguishability czFamily czFamily_isUnitary ketPlusState = 1 ∧
      fringeVisibility czFamily ketPlusState = 0 ∧
      fringeVisibility czFamily ketPlusState ^ 2 +
        pathDistinguishability czFamily czFamily_isUnitary ketPlusState ^ 2 = 1 := by
  have h0 : detectorState czFamily czFamily_isUnitary ketPlusState 0 = ketPlusState := by
    apply DensityState.ext
    change (unitaryKrausChannel (czFamily 0) (czFamily_isUnitary 0).1).apply _ = _
    rw [unitaryKrausChannel_apply_eq]
    simp [czFamily]
  have h1 : detectorState czFamily czFamily_isUnitary ketPlusState 1 = ketMinusState :=
    unitary_pureKetDensity _ (czFamily_isUnitary 1) ketPlus ketPlus_norm
  have hv : fringeVisibility czFamily ketPlusState = 0 := by
    unfold fringeVisibility decoherenceFactor
    norm_num [czFamily, bellPauliZ_isHermitian.eq, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_two, bellPauliZ, ketPlusState_mat_entry]
  have he := pure_detector_wave_particle_equality czFamily czFamily_isUnitary ketPlus ketPlus_norm
  change fringeVisibility czFamily ketPlusState ^ 2 +
    pathDistinguishability czFamily czFamily_isUnitary ketPlusState ^ 2 = 1 at he
  have hd : pathDistinguishability czFamily czFamily_isUnitary ketPlusState = 1 := by
    rw [hv] at he
    have hn : 0 ≤ pathDistinguishability czFamily czFamily_isUnitary ketPlusState := traceDist_nonneg _ _
    nlinarith
  exact ⟨h0, h1, hd, hv, he⟩

theorem decoherenceFactor_reverse {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (ω : DensityState e) :
    decoherenceFactor V ω 1 0 = star (decoherenceFactor V ω 0 1) := by
  unfold decoherenceFactor
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ω.isHermitian.eq, Matrix.trace_mul_comm]

theorem zero_visibility_eq_pinch {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (hF : fringeVisibility V ω = 0) (ρ : DensityState (Fin 2)) :
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ = LayerJoins.pinch.applyDensity ρ := by
  have hz : decoherenceFactor V ω 0 1 = 0 := norm_eq_zero.mp hF
  apply (orthogonal_records_eq_pinch V hV ω ?_ ρ).1
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hz
  · change decoherenceFactor V ω 1 0 = 0
    rw [decoherenceFactor_reverse V ω, hz, star_zero]
  · exact (hij rfl).elim

theorem full_which_way_eq_pinch {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (hD : pathDistinguishability V hV ω = 1) (ρ : DensityState (Fin 2)) :
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ = LayerJoins.pinch.applyDensity ρ :=
  zero_visibility_eq_pinch V hV ω (full_which_way_kills_interference V hV ω hD) ρ

/-- Every unit ket defines an operational binary projector effect. -/
noncomputable def pureKetEffect {e : Type*} [Fintype e] [DecidableEq e]
    (χ : e → ℂ) (hχ : star χ ⬝ᵥ χ = 1) : Effect (quantumBaseNormSpace e) :=
  effectOfMatrix (pureKetDensity χ hχ).mat (pureKetDensity χ hχ).psd (by
    apply sharp_isPosSemidef (isHermitian_one.sub (pureKetDensity χ hχ).isHermitian)
    have hs : (pureKetDensity χ hχ).mat * (pureKetDensity χ hχ).mat =
        (pureKetDensity χ hχ).mat := by
      change Matrix.vecMulVec χ (star χ) * Matrix.vecMulVec χ (star χ) = _
      rw [ketOuter_mul, hχ, one_smul]
      rfl
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hs]
    abel)

/-- The screen vector is (|0⟩ + exp(iφ)|1⟩)/√2. -/
noncomputable def screenKet (φ : ℝ) : Fin 2 → ℂ :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ), Complex.exp ((φ : ℂ) * Complex.I) * ((1 / Real.sqrt 2 : ℝ) : ℂ)]

theorem screenKet_norm (φ : ℝ) : star (screenKet φ) ⬝ᵥ screenKet φ = 1 := by
  have hz : star (Complex.exp ((φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    norm_num
  have ha : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) :=
    inv_sqrt_two_sq_C
  simp only [screenKet, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
  calc
    _ = (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) +
        (star (Complex.exp ((φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I)) *
          ((((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) := by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
      ring
    _ = 1 := by rw [hz, ha]; norm_num

noncomputable def screenEffect (φ : ℝ) : Effect (quantumBaseNormSpace (Fin 2)) :=
  pureKetEffect (screenKet φ) (screenKet_norm φ)

noncomputable def screenProb {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) (φ : ℝ) : ℝ :=
  (screenEffect φ).eval (densityToState
    ((stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ketPlusState))

/-- With this screen-ket convention the phase in the probability is +iφ. -/
theorem screenProb_eq {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) (φ : ℝ) :
    screenProb V hV ω φ =
      (1 + (Complex.exp ((φ : ℂ) * Complex.I) * decoherenceFactor V ω 0 1).re) / 2 := by
  let ρ := (stinespringLocalChannel (pointerControlledUnitary V)
    (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ketPlusState
  have entry (i j : Fin 2) : ρ.mat i j = decoherenceFactor V ω i j * (1 / 2 : ℂ) := by
    change (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).apply ketPlusState.mat i j = _
    rw [pointer_decoherence_entry_law V hV, ketPlusState_mat_entry]
  change (((pureKetDensity (screenKet φ) (screenKet_norm φ)).mat * ρ.mat).trace).re = _
  rw [Matrix.trace_mul_comm]
  change (ρ.mat * (DensityState.pure (screenKet φ) (screenKet_norm φ)).mat).trace.re = _
  rw [DensityState.pure_mul_trace ρ.mat (screenKet φ) (screenKet_norm φ)]
  have hz : star (Complex.exp ((φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]; norm_num
  have ha := inv_sqrt_two_sq_C
  have hc : star (screenKet φ) ⬝ᵥ (ρ.mat *ᵥ screenKet φ) =
      (1 + Complex.exp ((φ : ℂ) * Complex.I) * decoherenceFactor V ω 0 1 +
        star (Complex.exp ((φ : ℂ) * Complex.I) * decoherenceFactor V ω 0 1)) / 4 + 1 / 4 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, screenKet, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, entry, decoherenceFactor_diag V hV,
      decoherenceFactor_reverse, star_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
    simp only [Complex.star_def] at hz
    linear_combination
      (1 / 2 : ℂ) * ha +
      (1 / 2 : ℂ) * ((starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I)) * ha +
      (1 / 4 : ℂ) * hz +
      (Complex.exp ((φ : ℂ) * Complex.I) * decoherenceFactor V ω 0 1 / 2) * ha +
      ((starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) * (starRingEnd ℂ) (decoherenceFactor V ω 0 1) / 2) * ha
  rw [hc]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
    Complex.star_def, Complex.conj_re]
  ring

theorem screen_fringe_bound {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) (φ : ℝ) :
    |2 * screenProb V hV ω φ - 1| ≤ fringeVisibility V ω := by
  rw [screenProb_eq]
  have h := Complex.abs_re_le_norm (Complex.exp ((φ : ℂ) * Complex.I) * decoherenceFactor V ω 0 1)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at h
  convert h using 1
  congr 1
  ring

theorem screen_fringe_attained {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    ∃ φ : ℝ, 2 * screenProb V hV ω φ - 1 = fringeVisibility V ω := by
  let c := decoherenceFactor V ω 0 1
  refine ⟨-Complex.arg c, ?_⟩
  rw [screenProb_eq]
  have h : Complex.exp (((-Complex.arg c : ℝ) : ℂ) * Complex.I) * c = (‖c‖ : ℂ) := by
    conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I c]
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  rw [h]
  change 2 * ((1 + ‖c‖) / 2) - 1 = ‖c‖
  ring

/-- Reversing the screen phase gives the alternative minus-sign convention. -/
theorem screenProb_neg_phase {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) (φ : ℝ) :
    screenProb V hV ω (-φ) =
      (1 + (Complex.exp (-(φ : ℂ) * Complex.I) * decoherenceFactor V ω 0 1).re) / 2 := by
  simpa only [Complex.ofReal_neg] using screenProb_eq V hV ω (-φ)

theorem density_has_pure_purification {e : Type*} [Fintype e] [DecidableEq e]
    (ω : DensityState e) :
    ∃ (Ψ : e × e → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1),
      partialTraceB_density (pureKetDensity Ψ hΨ) = ω := by
  obtain ⟨L, hL⟩ := ω.psd.exists_gram
  exact ⟨matrixKet L, matrixKet_norm ω L hL, matrixKet_marginal ω L hL⟩

end InevitableLaws
