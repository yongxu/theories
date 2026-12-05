import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import OperationalSpace.Base
import OperationalSpace.Classicality
import OperationalSpace.SimplexBase
import QuantumOperatorLayer.QuantumOperatorBase
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.QuantumL3
import QuantumOperatorLayer.Dephasing
import ScaleRenormalization.RenormalizationCore

/-!
# ScaleRenormalization — L3 Wave–Particle Complementarity & Quantum→Classical Decoherence RG (`ScaleRenormalization.WaveParticleDecoherenceRG`)

Mathlib-backed `L3` module (axioms `⊆ {Classical.choice, Quot.sound, propext}`, zero `UniversalKernel`
imports) formalizing the Wave–Particle / Coherence–Pointer axis and its qualitative collapse under
coarse-graining RG:
1. **Qubit Wave–Particle Complementarity (`qubitWaveVisibility`, `qubitParticleBias`, `qubit_wave_particle_tradeoff`):**
   Proves `V(ρ)^2 + Z(ρ)^2 ≤ 1` for every `ρ : DensityState (Fin 2)` directly from PSD positivity,
   with pure-pole saturation at `plusState` (`V = 1, Z = 0`) and `ket0State` (`V = 0, Z = 1`).
2. **Continuous-Rate 2-Kraus Dephasing RG Channel (`dephaseChannel η`):**
   Preserves `traceDist` DPI (`l3_kraus_traceDist_dpi_via_baseNorm`), fixes particle pointer bias
   identically (`dephaseChannel_fixes_particle_bias`), and contracts wave visibility by `η^n → 0`
   for `0 ≤ η < 1` (`dephaseChannel_iter_visibility_tendsto_zero`).
3. **Quantum→Classical Algebraic Fixed Point (`pinch_is_rg_idempotent_fixed_point`, `quantum_to_classical_rg_axis_collapse`):**
   At `η = 0`, `dephaseChannel 0` coincides with `LayerJoins.pinch`, is idempotent onto diagonal
   states (`l3_commutative_recovers_l2`), and restores universal joint effect compatibility
   (`l2_all_effects_joint_compatible`, `pinched_effects_joint`) in sharp contrast to micro-scale
   Pauli `X/Z` incompatibility (`pauli_xz_no_joint_povm`, `l3_pauli_not_joint_effect_compatible`).
-/

namespace ScaleRenormalization.WaveParticleDecoherenceRG

open Filter Topology
open scoped Matrix BigOperators ComplexOrder
open OperationalSpace
open OperationalSpace.SimplexBase
open OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer
open LayerJoins

/-! ## 1. Qubit Wave–Particle Complementarity (`V(ρ)^2 + Z(ρ)^2 ≤ 1`) -/

/-- Wave-coherence visibility `V(ρ) := 2 * ‖ρ₀₁‖` of a qubit density state. -/
noncomputable def qubitWaveVisibility (ρ : DensityState (Fin 2)) : ℝ :=
  2 * ‖ρ.mat 0 1‖

/-- Particle Z-population bias `Z(ρ) := |ρ₀₀.re - ρ₁₁.re|` of a qubit density state. -/
noncomputable def qubitParticleBias (ρ : DensityState (Fin 2)) : ℝ :=
  |(ρ.mat 0 0).re - (ρ.mat 1 1).re|

/-- **Qubit Wave–Particle Complementarity (`qubit_wave_particle_tradeoff`):**
For every qubit density state `ρ`, `V(ρ)^2 + Z(ρ)^2 ≤ 1`. -/
theorem qubit_wave_particle_tradeoff (ρ : DensityState (Fin 2)) :
    (qubitWaveVisibility ρ) ^ 2 + (qubitParticleBias ρ) ^ 2 ≤ 1 := by
  let a : ℝ := (ρ.mat 0 0).re
  let b : ℝ := (ρ.mat 1 1).re
  let z : ℂ := ρ.mat 0 1
  have ha : 0 ≤ a := ρ.psd.diag_nonneg 0
  have hb : 0 ≤ b := ρ.psd.diag_nonneg 1
  have h00 : ρ.mat 0 0 = (a : ℂ) :=
    Complex.ext rfl (ρ.isHermitian.diag_im_zero 0)
  have h11 : ρ.mat 1 1 = (b : ℂ) :=
    Complex.ext rfl (ρ.isHermitian.diag_im_zero 1)
  have h10 : ρ.mat 1 0 = star z := ρ.isHermitian.apply_conj 0 1
  have hTr : a + b = 1 := by
    have h := ρ.trace_re
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, a, b] using h
  have hNormSq : ‖z‖ ^ 2 ≤ a * b := by
    by_cases ha0 : a = 0
    · have hz0 : z = 0 := (ρ.psd.apply_eq_zero_of_diag_zero ha0 1).1
      simp [hz0, ha0]
    · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      let v : Fin 2 → ℂ := ![-z, (a : ℂ)]
      have hQuad : 0 ≤ (star v ⬝ᵥ (ρ.mat *ᵥ v)).re := by
        have hNonneg := (isPosSemidef_iff_mathlib.mp ρ.psd).dotProduct_mulVec_nonneg v
        exact (Complex.nonneg_iff.mp hNonneg).1
      have hMulVec0 : (ρ.mat *ᵥ v) 0 = 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, h00, z]
        ring
      have hMulVec1 : (ρ.mat *ᵥ v) 1 = ((a * b - ‖z‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, v, h10, h11]
        have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        calc
          star z * (-z) + (b : ℂ) * (a : ℂ)
              = -(star z * z) + ((a * b : ℝ) : ℂ) := by push_cast; ring
          _ = -((‖z‖ ^ 2 : ℝ) : ℂ) + ((a * b : ℝ) : ℂ) := by rw [hzz]
          _ = ((a * b - ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hDot : (star v ⬝ᵥ (ρ.mat *ᵥ v)).re = a * (a * b - ‖z‖ ^ 2) := by
        simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
          hMulVec0, hMulVec1, mul_zero, zero_add]
        have hv1 : star (v 1) = (a : ℂ) := by
          simp [v]
        rw [hv1, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hDot] at hQuad
      have hDiff : 0 ≤ a * b - ‖z‖ ^ 2 :=
        (mul_nonneg_iff_of_pos_left haPos).mp hQuad
      linarith
  have hVisSq : (qubitWaveVisibility ρ) ^ 2 = 4 * ‖z‖ ^ 2 := by
    unfold qubitWaveVisibility
    ring
  have hBiasSq : (qubitParticleBias ρ) ^ 2 = (a - b) ^ 2 := by
    unfold qubitParticleBias
    exact sq_abs (a - b)
  rw [hVisSq, hBiasSq]
  nlinarith [sq_nonneg (a + b), hTr, hNormSq]

/-- Pure wave pole `plusState` attains maximal visibility `V = 1` and zero particle bias `Z = 0`. -/
theorem ketPlus_wave_pole :
    qubitWaveVisibility plusState = 1 ∧ qubitParticleBias plusState = 0 := by
  unfold qubitWaveVisibility qubitParticleBias
  rw [plusState_mat_eq]
  simp only [projXPlus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor
  · have hNorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    rw [hNorm]
    norm_num
  · norm_num

/-- Pure particle pole `ket0State` attains zero visibility `V = 0` and maximal particle bias `Z = 1`. -/
theorem ket0_particle_pole :
    qubitWaveVisibility ket0State = 0 ∧ qubitParticleBias ket0State = 1 := by
  unfold qubitWaveVisibility qubitParticleBias
  rw [ket0State_mat_eq]
  simp [projZ0]

/-! ## 2. Continuous-Rate 2-Kraus Dephasing RG Channel -/

/-- Explicit 2-Kraus qubit dephasing channel shrinking off-diagonal coherence by `η ∈ [0, 1]`. -/
noncomputable def dephaseChannel (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    KrausChannel Bool (Fin 2) (Fin 2) where
  kraus b := if b
    then ((Real.sqrt ((1 + η) / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    else ((Real.sqrt ((1 - η) / 2) : ℝ) : ℂ) • pauliZ
  tp := by
    have h0 : 0 ≤ (1 + η) / 2 := by linarith
    have h1 : 0 ≤ (1 - η) / 2 := by linarith
    have hr0 : ((Real.sqrt ((1 + η) / 2) : ℝ) : ℂ) *
        star ((Real.sqrt ((1 + η) / 2) : ℝ) : ℂ) = (((1 + η) / 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
    have hr1 : ((Real.sqrt ((1 - η) / 2) : ℝ) : ℂ) *
        star ((Real.sqrt ((1 - η) / 2) : ℝ) : ℂ) = (((1 - η) / 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1]
    have hZsq : pauliZ * pauliZ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, pauliZ, Fin.sum_univ_two]
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, pauliZ_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, hZsq, smul_smul, ← add_smul]
    rw [hr0, hr1]
    have hOne : ((((1 + η) / 2 : ℝ) : ℂ) + (((1 - η) / 2 : ℝ) : ℂ)) = 1 := by
      push_cast
      ring
    rw [hOne, one_smul]

theorem dephaseChannel_apply_entry (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (dephaseChannel η hη0 hη1).apply X 0 0 = X 0 0 ∧
    (dephaseChannel η hη0 hη1).apply X 1 1 = X 1 1 ∧
    (dephaseChannel η hη0 hη1).apply X 0 1 = (η : ℂ) * X 0 1 ∧
    (dephaseChannel η hη0 hη1).apply X 1 0 = (η : ℂ) * X 1 0 := by
  have h0 : 0 ≤ (1 + η) / 2 := by linarith
  have h1 : 0 ≤ (1 - η) / 2 := by linarith
  set r0 : ℂ := ((Real.sqrt ((1 + η) / 2) : ℝ) : ℂ)
  set r1 : ℂ := ((Real.sqrt ((1 - η) / 2) : ℝ) : ℂ)
  have hr0 : r0 * star r0 = (((1 + η) / 2 : ℝ) : ℂ) := by
    change ((Real.sqrt ((1 + η) / 2) : ℝ) : ℂ) * star ((Real.sqrt ((1 + η) / 2) : ℝ) : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  have hr1 : r1 * star r1 = (((1 - η) / 2 : ℝ) : ℂ) := by
    change ((Real.sqrt ((1 - η) / 2) : ℝ) : ℂ) * star ((Real.sqrt ((1 - η) / 2) : ℝ) : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1]
  have hTerm0 : (r0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * X * (r0 • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      (((1 + η) / 2 : ℝ) : ℂ) • X := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, mul_comm (star r0) r0, hr0]
  have hTerm1 : (r1 • pauliZ) * X * (r1 • pauliZ)ᴴ =
      (((1 - η) / 2 : ℝ) : ℂ) • (pauliZ * X * pauliZ) := by
    rw [Matrix.conjTranspose_smul, pauliZ_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, mul_comm (star r1) r1, hr1, Matrix.mul_assoc]
  have hDecomp : (dephaseChannel η hη0 hη1).apply X =
      (((1 + η) / 2 : ℝ) : ℂ) • X + (((1 - η) / 2 : ℝ) : ℂ) • (pauliZ * X * pauliZ) := by
    simp only [KrausChannel.apply, Fintype.sum_bool, dephaseChannel, ↓reduceIte, Bool.false_eq_true]
    change (r0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * X * (r0 • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ +
        (r1 • pauliZ) * X * (r1 • pauliZ)ᴴ = _
    rw [hTerm0, hTerm1]
  have hZ00 : (pauliZ * X * pauliZ) 0 0 = X 0 0 := by
    simp [Matrix.mul_apply, pauliZ, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  have hZ11 : (pauliZ * X * pauliZ) 1 1 = X 1 1 := by
    simp [Matrix.mul_apply, pauliZ, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  have hZ01 : (pauliZ * X * pauliZ) 0 1 = -X 0 1 := by
    simp [Matrix.mul_apply, pauliZ, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  have hZ10 : (pauliZ * X * pauliZ) 1 0 = -X 1 0 := by
    simp [Matrix.mul_apply, pauliZ, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  rw [hDecomp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hZ00]; ring
  · simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hZ11]; ring
  · simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hZ01]; ring
  · simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hZ10]; ring

/-- `n`-step iterated quantum dephasing RG coarse-graining. -/
noncomputable def iterDephase (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (n : Nat) (ρ : DensityState (Fin 2)) : DensityState (Fin 2) :=
  Nat.iterate (dephaseChannel η hη0 hη1).applyDensity n ρ

/-- **Self-Similar Base-Norm DPI (`dephaseChannel_obeys_baseDist_dpi`):**
Each dephasing RG step satisfies quantum trace-distance DPI directly via
`OperationalSpace.Models.QuantumL3.l3_kraus_traceDist_dpi_via_baseNorm`. -/
theorem dephaseChannel_obeys_baseDist_dpi (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ρ σ : DensityState (Fin 2)) :
    traceDist ((dephaseChannel η hη0 hη1).applyDensity ρ)
      ((dephaseChannel η hη0 hη1).applyDensity σ) ≤ traceDist ρ σ :=
  l3_kraus_traceDist_dpi_via_baseNorm (dephaseChannel η hη0 hη1) ρ σ

/-- Single-step visibility contraction `V(Φ_η(ρ)) = η * V(ρ)`. -/
theorem dephaseChannel_step_visibility (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ρ : DensityState (Fin 2)) :
    qubitWaveVisibility ((dephaseChannel η hη0 hη1).applyDensity ρ) =
      η * qubitWaveVisibility ρ := by
  unfold qubitWaveVisibility
  change 2 * ‖(dephaseChannel η hη0 hη1).apply ρ.mat 0 1‖ = η * (2 * ‖ρ.mat 0 1‖)
  rw [(dephaseChannel_apply_entry η hη0 hη1 ρ.mat).2.2.1, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
  ring

/-- Multi-step visibility decay `V(Φ_η^n(ρ)) = η^n * V(ρ)`. -/
theorem dephaseChannel_iter_visibility (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ρ : DensityState (Fin 2)) :
    ∀ n : Nat, qubitWaveVisibility (iterDephase η hη0 hη1 n ρ) =
      η ^ n * qubitWaveVisibility ρ
  | 0 => by simp [iterDephase]
  | n + 1 => by
    rw [iterDephase, Function.iterate_succ_apply']
    change qubitWaveVisibility ((dephaseChannel η hη0 hη1).applyDensity
      (iterDephase η hη0 hη1 n ρ)) = η ^ (n + 1) * qubitWaveVisibility ρ
    rw [dephaseChannel_step_visibility, dephaseChannel_iter_visibility η hη0 hη1 ρ n, pow_succ']
    ring

/-- **Exponential Wave Collapse under RG (`dephaseChannel_iter_visibility_tendsto_zero`):**
For every `0 ≤ η < 1`, wave coherence visibility decays exponentially to `0`. -/
theorem dephaseChannel_iter_visibility_tendsto_zero {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ρ : DensityState (Fin 2)) :
    Tendsto (fun n => qubitWaveVisibility (iterDephase η hη0 hη1.le n ρ)) atTop (𝓝 0) := by
  have hEq : (fun n => qubitWaveVisibility (iterDephase η hη0 hη1.le n ρ)) =
      fun n => η ^ n * qubitWaveVisibility ρ :=
    funext (dephaseChannel_iter_visibility η hη0 hη1.le ρ)
  rw [hEq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hη0 hη1).mul_const (qubitWaveVisibility ρ)

/-- **Particle Pointer Bias Invariance (`dephaseChannel_fixes_particle_bias`):**
Every RG step leaves the Z-population particle bias strictly invariant. -/
theorem dephaseChannel_fixes_particle_bias (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ρ : DensityState (Fin 2)) :
    ∀ n : Nat, qubitParticleBias (iterDephase η hη0 hη1 n ρ) = qubitParticleBias ρ
  | 0 => rfl
  | n + 1 => by
    rw [iterDephase, Function.iterate_succ_apply']
    have ih := dephaseChannel_fixes_particle_bias η hη0 hη1 ρ n
    unfold qubitParticleBias at ih ⊢
    change |((dephaseChannel η hη0 hη1).apply (iterDephase η hη0 hη1 n ρ).mat 0 0).re -
      ((dephaseChannel η hη0 hη1).apply (iterDephase η hη0 hη1 n ρ).mat 1 1).re| = _
    have hEnt := dephaseChannel_apply_entry η hη0 hη1 (iterDephase η hη0 hη1 n ρ).mat
    rw [hEnt.1, hEnt.2.1]
    exact ih

/-! ## 3. Quantum→Classical Algebraic Fixed Point & Axis Collapse -/

/-- At `η = 0`, `dephaseChannel 0` coincides identically with `LayerJoins.pinch` on all matrices. -/
theorem dephase_zero_eq_pinch_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (dephaseChannel 0 le_rfl zero_le_one).apply X = (pinch (n := Fin 2)).apply X := by
  rw [pinch_apply]
  have hEnt := dephaseChannel_apply_entry 0 le_rfl zero_le_one X
  ext i j
  fin_cases i <;> fin_cases j
  · exact hEnt.1
  · simpa [Matrix.diagonal] using hEnt.2.2.1
  · simpa [Matrix.diagonal] using hEnt.2.2.2
  · exact hEnt.2.1

/-- **Idempotent Classical RG Fixed Point (`pinch_is_rg_idempotent_fixed_point`):**
Complete dephasing (`dephaseChannel 0` / `pinch`) is idempotent, maps every state into the
diagonal `ClassicalL2` embedding (`pinch_state`), and restores universal joint effect compatibility. -/
theorem pinch_is_rg_idempotent_fixed_point (ρ : DensityState (Fin 2)) :
    (dephaseChannel 0 le_rfl zero_le_one).applyDensity
      ((dephaseChannel 0 le_rfl zero_le_one).applyDensity ρ) =
    (dephaseChannel 0 le_rfl zero_le_one).applyDensity ρ ∧
    (dephaseChannel 0 le_rfl zero_le_one).applyDensity ρ = diagState (diagDist ρ) ∧
    (∀ e f : Effect (quantumBaseNormSpace (Fin 2)),
      BinaryEffectCompatible (quantumBaseNormSpace (Fin 2))
        (e.pullback (krausPositiveUnitMap (pinch (n := Fin 2))))
        (f.pullback (krausPositiveUnitMap (pinch (n := Fin 2))))) := by
  have hPinch : (dephaseChannel 0 le_rfl zero_le_one).applyDensity ρ = pinch.applyDensity ρ :=
    DensityState.ext (dephase_zero_eq_pinch_apply ρ.mat)
  refine ⟨?_, ?_, pinched_effects_joint⟩
  · apply DensityState.ext
    change (dephaseChannel 0 le_rfl zero_le_one).apply
      ((dephaseChannel 0 le_rfl zero_le_one).apply ρ.mat) =
      (dephaseChannel 0 le_rfl zero_le_one).apply ρ.mat
    rw [dephase_zero_eq_pinch_apply, dephase_zero_eq_pinch_apply, pinch_apply, pinch_apply,
      Matrix.diag_diagonal]
  · rw [hPinch, pinch_state]

/-- **Master L3 Quantum→Classical RG Collapse (`quantum_to_classical_rg_axis_collapse`):**
Unifies the Wave–Particle RG behavior across quantum and classical scales:
1. Base-norm DPI holds self-similarly (`dephaseChannel_obeys_baseDist_dpi`);
2. Micro quantum scale obeys `V^2 + Z^2 ≤ 1`, reaches `V = 1` at `plusState`, and exhibits
   non-commuting Pauli `X/Z` incompatibility (`pauli_xz_no_joint_povm`, `l3_pauli_not_joint_effect_compatible`);
3. Repeated RG coarse-graining (`0 ≤ η < 1`) preserves particle pointer bias `Z`, decays wave
   visibility `V` exponentially to `0`, and lands at `η = 0` on the idempotent classical fixed point
   where all effects become jointly compatible (`l2_all_effects_joint_compatible`, `pinched_effects_joint`). -/
theorem quantum_to_classical_rg_axis_collapse :
    (∀ (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ρ σ : DensityState (Fin 2)),
      traceDist ((dephaseChannel η hη0 hη1).applyDensity ρ)
        ((dephaseChannel η hη0 hη1).applyDensity σ) ≤ traceDist ρ σ) ∧
    (∀ ρ : DensityState (Fin 2), (qubitWaveVisibility ρ) ^ 2 + (qubitParticleBias ρ) ^ 2 ≤ 1) ∧
    qubitWaveVisibility plusState = 1 ∧
    ¬ BinaryEffectCompatible (quantumBaseNormSpace (Fin 2)) projZ0Effect projXPlusEffect ∧
    (∀ {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (ρ : DensityState (Fin 2)),
      Tendsto (fun n => qubitWaveVisibility (iterDephase η hη0 hη1.le n ρ)) atTop (𝓝 0) ∧
      (∀ n, qubitParticleBias (iterDephase η hη0 hη1.le n ρ) = qubitParticleBias ρ)) ∧
    (∀ e f : Effect (classicalBaseNormSpace (Fin 2)),
      BinaryEffectCompatible (classicalBaseNormSpace (Fin 2)) e f) ∧
    (∀ ρ : DensityState (Fin 2),
      (dephaseChannel 0 le_rfl zero_le_one).applyDensity ρ = diagState (diagDist ρ)) :=
  ⟨dephaseChannel_obeys_baseDist_dpi,
   qubit_wave_particle_tradeoff,
   ketPlus_wave_pole.1,
   l3_pauli_not_joint_effect_compatible,
   fun hη0 hη1 ρ => ⟨dephaseChannel_iter_visibility_tendsto_zero hη0 hη1 ρ,
     dephaseChannel_fixes_particle_bias _ hη0 hη1.le ρ⟩,
   l2_all_effects_joint_compatible,
   fun ρ => (pinch_is_rg_idempotent_fixed_point ρ).2.1⟩

end ScaleRenormalization.WaveParticleDecoherenceRG

