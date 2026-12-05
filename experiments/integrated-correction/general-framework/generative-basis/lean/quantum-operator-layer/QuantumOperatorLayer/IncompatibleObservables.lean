import QuantumOperatorLayer.QuantumOperatorBase
import ObservationalChannels.ObservationalFidelity

/-!
# Incompatible Observables, Lüders Disturbance, Robertson Uncertainty, & Commuting Joint Laws (`IncompatibleObservables`)

`Worker M2b`, 26 November 2026. Capability 1 (`R2.1`) of `QuantumOperatorLayer`,
compiled with Lean `v4.30.0-rc2` strictly against `QuantumOperatorLayer.QuantumOperatorBase`,
`ObservationalFidelity`, and the verified prebuilt Mathlib `.olean` whitelist.

Contents:
1. Matrix commutator `comm`, Pauli matrices `pauliX`, `pauliY`, `pauliZ` on `Fin 2`,
   Hermitian/unitary/involutive properties, and `pauli_xz_noncommuting`.
2. **Prop 1A:** `noncommuting_no_common_diagonalization` and `pauli_xz_no_joint_povm`
   (intrinsic PSD impossibility with zero `diagSupport` restriction).
3. **Prop 1B:** `ludersChannel`, `luders_preserves_measured`, `luders_nondisturb_iff_commute`,
   `noncommuting_luders_disturbs`, and `pauli_luders_disturbs_x`.
4. **Prop 1C:** `expect`, `centeredOp`, `obsVar`, `robertson_uncertainty`, and
   `pauli_xy_robertson_attained` (`1 * 1 = 1 > 0`).
5. **Prop 1D & Classical Contrast:** `orthoProjDist`, `commutingJointDist`,
   `commuting_observables_joint_dist`, `classicalProj`, `diagDensity`, and
   `classical_vs_quantum_incompatibility_contrast` linking to
   `ObservationalFidelity.per_query_not_implies_joint_marginal`.
-/

namespace QuantumOperatorLayer

open scoped Matrix BigOperators

/-! ## Section 1: Commutator and Pauli Matrices -/

/-- Matrix commutator `[A, B] := A * B - B * A`. -/
noncomputable def comm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  A * B - B * A

theorem comm_def {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    comm A B = A * B - B * A :=
  rfl

theorem comm_self {n : Type*} [Fintype n] (A : Matrix n n ℂ) : comm A A = 0 :=
  sub_self (A * A)

theorem comm_eq_zero_iff {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    comm A B = 0 ↔ A * B = B * A :=
  sub_eq_zero

theorem comm_antisymm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    comm A B = -comm B A := by
  simp [comm, neg_sub]

theorem isHermitian_I_mul_comm {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    IsHermitian (Complex.I • comm A B) := by
  unfold IsHermitian comm
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hA.eq, hB.eq, Complex.star_def, Complex.conj_I,
    neg_smul, ← smul_neg, neg_sub]

theorem trace_comm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    (comm A B).trace = 0 := by
  rw [comm, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-- Pauli X matrix `[[0, 1], [1, 0]]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Pauli Y matrix `[[0, -i], [i, 0]]`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Pauli Z matrix `[[1, 0], [0, -1]]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

theorem pauliX_isHermitian : IsHermitian pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

theorem pauliY_isHermitian : IsHermitian pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

theorem pauliZ_isHermitian : IsHermitian pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_sq : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_isUnitary : IsUnitary pauliX := by
  refine ⟨?_, ?_⟩ <;> rw [pauliX_isHermitian.eq, pauliX_sq]

theorem pauliY_isUnitary : IsUnitary pauliY := by
  refine ⟨?_, ?_⟩ <;> rw [pauliY_isHermitian.eq, pauliY_sq]

theorem pauliZ_isUnitary : IsUnitary pauliZ := by
  refine ⟨?_, ?_⟩ <;> rw [pauliZ_isHermitian.eq, pauliZ_sq]

theorem comm_pauliX_pauliY : comm pauliX pauliY = (2 * Complex.I) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comm, pauliX, pauliY, pauliZ] <;> ring

theorem comm_pauliX_pauliZ : comm pauliX pauliZ = (-2 * Complex.I) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comm, pauliX, pauliY, pauliZ]
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring

theorem pauli_xz_noncommuting : comm pauliX pauliZ ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [comm, pauliX, pauliZ] at h01
  norm_num at h01

/-! ## Section 2: Prop 1A — No Simultaneous Diagonalization & No Joint POVM -/

/-- Non-commuting observables cannot share a unitary eigenbasis. -/
theorem noncommuting_no_common_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hcomm : comm A B ≠ 0) :
    ¬ ∃ (U : Matrix n n ℂ) (a b : n → ℝ),
      IsUnitary U ∧
      A = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ ∧
      B = U * Matrix.diagonal (fun i => (b i : ℂ)) * Uᴴ := by
  rintro ⟨U, a, b, hU, rfl, rfl⟩
  apply hcomm
  rw [comm_eq_zero_iff]
  calc
    U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (b i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (b i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (a i : ℂ)) *
          Matrix.diagonal (fun i => (b i : ℂ))) * Uᴴ := by
          rw [hU.1, Matrix.mul_one]
    _ = U * (Matrix.diagonal (fun i => (b i : ℂ)) *
          Matrix.diagonal (fun i => (a i : ℂ))) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_comm]
          · simp [Matrix.diagonal_apply_ne _ hij]
    _ = U * (Matrix.diagonal (fun i => (b i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (a i : ℂ))) * Uᴴ := by
          rw [hU.1, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => (b i : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) := by
          simp only [Matrix.mul_assoc]

/-- Computational basis ket `|0⟩`. -/
def ket0 : Fin 2 → ℂ := ![1, 0]

/-- Computational basis ket `|1⟩`. -/
def ket1 : Fin 2 → ℂ := ![0, 1]

/-- Hadamard basis ket `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def plusVec : Fin 2 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]

/-- Hadamard basis ket `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def minusVec : Fin 2 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℂ), -((Real.sqrt 2)⁻¹ : ℂ)]

theorem ket0_norm : star ket0 ⬝ᵥ ket0 = 1 := by
  simp [ket0, dotProduct, Fin.sum_univ_two]

theorem ket1_norm : star ket1 ⬝ᵥ ket1 = 1 := by
  simp [ket1, dotProduct, Fin.sum_univ_two]

theorem plusVec_norm : star plusVec ⬝ᵥ plusVec = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  simp only [plusVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply]
  rw [hconj, hsq]
  norm_num

theorem minusVec_norm : star minusVec ⬝ᵥ minusVec = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  simp only [minusVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply]
  rw [hconj, star_neg, hconj]
  calc
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) +
        (-((Real.sqrt 2 : ℂ)⁻¹)) * (-((Real.sqrt 2 : ℂ)⁻¹))
        = (1 / 2 : ℂ) + (1 / 2 : ℂ) := by rw [neg_mul_neg, hsq]
    _ = 1 := by norm_num

/-- Pure density state `|0⟩⟨0|`. -/
noncomputable def ket0State : DensityState (Fin 2) :=
  DensityState.pure ket0 ket0_norm

/-- Pure density state `|1⟩⟨1|`. -/
noncomputable def ket1State : DensityState (Fin 2) :=
  DensityState.pure ket1 ket1_norm

/-- Pure density state `|+⟩⟨+|`. -/
noncomputable def plusState : DensityState (Fin 2) :=
  DensityState.pure plusVec plusVec_norm

/-- Pauli-Z `+1` eigenprojector `|0⟩⟨0|`. -/
def projZ0 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, 0]

/-- Pauli-Z `-1` eigenprojector `|1⟩⟨1|`. -/
def projZ1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; 0, 1]

/-- Pauli-X `+1` eigenprojector `|+⟩⟨+|`. -/
noncomputable def projXPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]

/-- Pauli-X `-1` eigenprojector `|-⟩⟨-|`. -/
noncomputable def projXMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), (1 / 2 : ℂ)]

theorem ket0State_mat_eq : ket0State.mat = projZ0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ket0State, DensityState.pure, ket0, projZ0]

theorem ket1State_mat_eq : ket1State.mat = projZ1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ket1State, DensityState.pure, ket1, projZ1]

theorem plusState_mat_eq : plusState.mat = projXPlus := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plusState, DensityState.pure, plusVec, projXPlus, hconj, hsq]

/-- Orthogonal projection family for `pauliZ` (`true ↦ |0⟩⟨0|`, `false ↦ |1⟩⟨1|`). -/
def pauliZProj (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b then projZ0 else projZ1

/-- Orthogonal projection family for `pauliX` (`true ↦ |+⟩⟨+|`, `false ↦ |-⟩⟨-|`). -/
noncomputable def pauliXProj (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b then projXPlus else projXMinus

theorem pauliZProj_isOrthoProjFamily : IsOrthoProjFamily pauliZProj := by
  refine ⟨fun b => ?_, ?_, fun j k hjk => ?_⟩
  · cases b <;> refine ⟨?_, ?_⟩ <;> ext i j <;>
      fin_cases i <;> fin_cases j <;>
      simp [pauliZProj, projZ0, projZ1, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliZProj, projZ0, projZ1]
  · cases j <;> cases k
    · exact absurd rfl hjk
    · ext i l; fin_cases i <;> fin_cases l <;>
        simp [pauliZProj, projZ0, projZ1, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i l; fin_cases i <;> fin_cases l <;>
        simp [pauliZProj, projZ0, projZ1, Matrix.mul_apply, Fin.sum_univ_two]
    · exact absurd rfl hjk

theorem pauliXProj_isOrthoProjFamily : IsOrthoProjFamily pauliXProj := by
  refine ⟨fun b => ?_, ?_, fun j k hjk => ?_⟩
  · cases b <;> refine ⟨?_, ?_⟩ <;> ext i j <;>
      fin_cases i <;> fin_cases j <;>
      simp [pauliXProj, projXPlus, projXMinus, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliXProj, projXPlus, projXMinus] <;> norm_num
  · cases j <;> cases k
    · exact absurd rfl hjk
    · ext i l; fin_cases i <;> fin_cases l <;>
        simp [pauliXProj, projXPlus, projXMinus, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i l; fin_cases i <;> fin_cases l <;>
        simp [pauliXProj, projXPlus, projXMinus, Matrix.mul_apply, Fin.sum_univ_two]
    · exact absurd rfl hjk

theorem pauliZ_spectral_sum :
    pauliZ = ∑ b : Bool, (if b then (1 : ℂ) else -1) • pauliZProj b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, pauliZProj, projZ0, projZ1]

theorem pauliX_spectral_sum :
    pauliX = ∑ b : Bool, (if b then (1 : ℂ) else -1) • pauliXProj b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliXProj, projXPlus, projXMinus] <;> norm_num

/-- **Prop 1A (`pauli_xz_no_joint_povm`):**
Without any extrinsic support restriction (`diagSupport`), there is NO joint POVM
`G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ` of PSD matrices whose marginals match
`pauliZ` and `pauliX`. (Note that `∑ ab, G ab = 1` follows automatically from the
`pauliZ` marginal equations.) -/
theorem pauli_xz_no_joint_povm :
    ¬ ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ ab, IsPosSemidef (G ab)) ∧
      G (true, true) + G (true, false) = projZ0 ∧
      G (false, true) + G (false, false) = projZ1 ∧
      G (true, true) + G (false, true) = projXPlus ∧
      G (true, false) + G (false, false) = projXMinus := by
  rintro ⟨G, hPSD, hZ0, hZ1, hX0, _⟩
  have h11_sum : (G (true, true) 1 1).re + (G (true, false) 1 1).re = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) hZ0
    simpa [projZ0] using h
  have h11_tt : (G (true, true) 1 1).re = 0 := by
    have ha := (hPSD (true, true)).diag_nonneg 1
    have hb := (hPSD (true, false)).diag_nonneg 1
    linarith
  have hGtt_01 : G (true, true) 0 1 = 0 :=
    ((hPSD (true, true)).apply_eq_zero_of_diag_zero h11_tt 0).2
  have h00_sum : (G (false, true) 0 0).re + (G (false, false) 0 0).re = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hZ1
    simpa [projZ1] using h
  have h00_ft : (G (false, true) 0 0).re = 0 := by
    have ha := (hPSD (false, true)).diag_nonneg 0
    have hb := (hPSD (false, false)).diag_nonneg 0
    linarith
  have hGft_01 : G (false, true) 0 1 = 0 :=
    ((hPSD (false, true)).apply_eq_zero_of_diag_zero h00_ft 1).1
  have hX0_01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hX0
  simp only [Matrix.add_apply, hGtt_01, hGft_01, add_zero, projXPlus,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hX0_01
  norm_num at hX0_01

/-! ## Section 3: Prop 1B — Lüders Projective Instrument & Exact Non-Disturbance -/

/-- Non-selective Lüders projective measurement map `Φ_P(X) = ∑ k, P k * X * (P k)ᴴ`. -/
noncomputable def ludersApply {n κ : Type*} [Fintype n] [Fintype κ]
    (P : κ → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ k, P k * X * (P k)ᴴ

/-- Lüders projective instrument packaged as a CPTP `KrausChannel`. -/
noncomputable def ludersChannel {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) : KrausChannel κ n n where
  kraus := P
  tp := by
    calc
      ∑ k, (P k)ᴴ * P k = ∑ k, P k * P k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(isHermitian_of_starProjection (hP.1 k)).eq]
      _ = ∑ k, P k := by
        refine Finset.sum_congr rfl fun k _ => (hP.1 k).isIdempotentElem
      _ = 1 := hP.2.1

theorem ludersChannel_apply_eq {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (X : Matrix n n ℂ) :
    (ludersChannel P hP).apply X = ludersApply P X :=
  rfl

theorem luders_adjoint_measured {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (a : κ → ℂ) :
    (ludersChannel P hP).adjoint (∑ j, a j • P j) = ∑ k, a k • P k := by
  simp only [KrausChannel.adjoint, ludersChannel]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(isHermitian_of_starProjection (hP.1 k)).eq, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_eq_single k]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, (hP.1 k).isIdempotentElem,
      (hP.1 k).isIdempotentElem]
  · intro j _ hjk
    rw [Matrix.mul_smul, Matrix.smul_mul, hP.2.2 k j hjk.symm, Matrix.zero_mul, smul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- **Prop 1B (Part 1):** Non-selective Lüders measurement preserves the expectation value
of every observable `A = ∑ k, a k • P k` in the measured spectral family. -/
theorem luders_preserves_measured {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (a : κ → ℂ)
    (X : Matrix n n ℂ) :
    ((∑ k, a k • P k) * (ludersChannel P hP).apply X).trace =
      ((∑ k, a k • P k) * X).trace := by
  rw [← (ludersChannel P hP).trace_adjoint_eq, luders_adjoint_measured]

/-- **Prop 1B (Part 2 — Exact Non-Disturbance Characterization):**
For any Hermitian observable `B`, the Lüders instrument `ludersChannel P hP` preserves
`Tr(B * ρ)` across all density states `ρ` iff `B` commutes with every projection `P k`. -/
theorem luders_nondisturb_iff_commute {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (B : Matrix n n ℂ) (hB : IsHermitian B) :
    (∀ ρ : DensityState n, (B * (ludersChannel P hP).apply ρ.mat).trace = (B * ρ.mat).trace) ↔
      (∀ k, P k * B = B * P k) := by
  constructor
  · intro hnd
    let M : Matrix n n ℂ := (ludersChannel P hP).adjoint B - B
    have hM_herm : IsHermitian M := ((ludersChannel P hP).adjoint_isHermitian hB).sub hB
    have hM_zero : M = 0 := by
      apply hM_herm.eq_zero_of_quadForm_eq_zero
      intro v
      by_cases hv : v = 0
      · subst hv; simp
      · have hv_pos : 0 < (star v ⬝ᵥ v).re := by
          have h := isPosDef_one.2 v hv
          simpa [Matrix.one_mulVec] using h
        let norm_v : ℝ := Real.sqrt (star v ⬝ᵥ v).re
        have hnorm_pos : 0 < norm_v := Real.sqrt_pos.mpr hv_pos
        let inv_norm : ℂ := ((norm_v⁻¹ : ℝ) : ℂ)
        let u : n → ℂ := inv_norm • v
        have hu_norm : star u ⬝ᵥ u = 1 := by
          have hstar : star u = inv_norm • star v := by
            ext i; simp [u, inv_norm]
          have him0 : (star v ⬝ᵥ v).im = 0 := by
            simpa [Matrix.one_mulVec] using (isHermitian_one (n := n)).quadForm_im_zero v
          have hre : ((star v ⬝ᵥ v).re : ℂ) = star v ⬝ᵥ v := Complex.ext rfl him0.symm
          calc
            star u ⬝ᵥ u = inv_norm * inv_norm * (star v ⬝ᵥ v) := by
              rw [hstar, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
              ring
            _ = ((norm_v⁻¹ * norm_v⁻¹ * (star v ⬝ᵥ v).re : ℝ) : ℂ) := by
              rw [← hre]
              dsimp [inv_norm]
              simp [Complex.ofReal_mul]
            _ = 1 := by
              have hsq : norm_v * norm_v = (star v ⬝ᵥ v).re :=
                Real.mul_self_sqrt (le_of_lt hv_pos)
              have hinv : norm_v⁻¹ * norm_v⁻¹ * (norm_v * norm_v) = 1 := by
                field_simp [ne_of_gt hnorm_pos]
              rw [← hsq, hinv, Complex.ofReal_one]
        let ρ : DensityState n := DensityState.pure u hu_norm
        have hρ := hnd ρ
        rw [← (ludersChannel P hP).trace_adjoint_eq] at hρ
        have hM_tr : (M * ρ.mat).trace = 0 := by
          dsimp [M]
          rw [Matrix.sub_mul, Matrix.trace_sub, hρ, sub_self]
        have hu_quad : star u ⬝ᵥ (M *ᵥ u) = 0 := by
          rw [← DensityState.pure_mul_trace M u hu_norm]
          exact hM_tr
        have hv_eq : v = (norm_v : ℂ) • u := by
          change v = (norm_v : ℂ) • (inv_norm • v)
          rw [smul_smul]
          dsimp [inv_norm]
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hnorm_pos),
            Complex.ofReal_one, one_smul]
        have hstar_v : star ((norm_v : ℂ) • u) = (norm_v : ℂ) • star u := by
          ext i; simp
        rw [hv_eq, hstar_v, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, hu_quad, mul_zero, mul_zero, Complex.zero_re]
    have hadj : (ludersChannel P hP).adjoint B = B := sub_eq_zero.mp hM_zero
    intro k
    have hleft : P k * B = P k * B * P k := by
      calc
        P k * B = P k * (ludersChannel P hP).adjoint B := by rw [hadj]
        _ = P k * ∑ j, (P j)ᴴ * B * P j := rfl
        _ = ∑ j, P k * ((P j)ᴴ * B * P j) := Matrix.mul_sum _ _ _
        _ = ∑ j, (P k * P j) * B * P j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(isHermitian_of_starProjection (hP.1 j)).eq]
          simp only [Matrix.mul_assoc]
        _ = P k * B * P k := by
          rw [Finset.sum_eq_single k]
          · rw [(hP.1 k).isIdempotentElem]
          · intro j _ hjk
            rw [hP.2.2 k j hjk.symm, Matrix.zero_mul, Matrix.zero_mul]
          · intro hk
            exact absurd (Finset.mem_univ k) hk
    have hright : B * P k = P k * B * P k := by
      calc
        B * P k = (ludersChannel P hP).adjoint B * P k := by rw [hadj]
        _ = (∑ j, (P j)ᴴ * B * P j) * P k := rfl
        _ = ∑ j, ((P j)ᴴ * B * P j) * P k := Matrix.sum_mul _ _ _
        _ = ∑ j, P j * B * (P j * P k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(isHermitian_of_starProjection (hP.1 j)).eq]
          simp only [Matrix.mul_assoc]
        _ = P k * B * P k := by
          rw [Finset.sum_eq_single k]
          · rw [(hP.1 k).isIdempotentElem]
          · intro j _ hjk
            rw [hP.2.2 j k hjk, Matrix.mul_zero]
          · intro hk
            exact absurd (Finset.mem_univ k) hk
    exact hleft.trans hright.symm
  · intro hcomm ρ
    have hadj : (ludersChannel P hP).adjoint B = B := by
      calc
        (ludersChannel P hP).adjoint B = ∑ k, (P k)ᴴ * B * P k := rfl
        _ = ∑ k, P k * (B * P k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(isHermitian_of_starProjection (hP.1 k)).eq, Matrix.mul_assoc]
        _ = ∑ k, P k * (P k * B) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hcomm k]
        _ = ∑ k, (P k * P k) * B := by
          refine Finset.sum_congr rfl fun k _ => (Matrix.mul_assoc _ _ _).symm
        _ = ∑ k, P k * B := by
          refine Finset.sum_congr rfl fun k _ => by rw [(hP.1 k).isIdempotentElem]
        _ = (∑ k, P k) * B := (Matrix.sum_mul _ _ _).symm
        _ = B := by rw [hP.2.1, Matrix.one_mul]
    rw [← (ludersChannel P hP).trace_adjoint_eq, hadj]

/-- Contrapositive disturbance theorem: if a Hermitian `B` fails to commute with some `P k`,
some state `ρ` has strictly altered `B`-expectation after Lüders measurement of `P`. -/
theorem noncommuting_luders_disturbs {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (B : Matrix n n ℂ) (hB : IsHermitian B) (hnc : ∃ k, comm (P k) B ≠ 0) :
    ∃ ρ : DensityState n, (B * (ludersChannel P hP).apply ρ.mat).trace ≠ (B * ρ.mat).trace := by
  by_contra h
  push Not at h
  have hcomm := (luders_nondisturb_iff_commute P hP B hB).mp h
  obtain ⟨k, hk⟩ := hnc
  exact hk ((comm_eq_zero_iff (P k) B).mpr (hcomm k))

/-- **Prop 1B (Part 3 — Concrete Pauli `(Z, X)` Disturbance Witness):**
On `|+⟩⟨+|`, measuring `pauliX` directly yields expectation `1`, whereas applying the
`pauliZ` Lüders measurement channel collapses `|+⟩⟨+|` to `I₂ / 2` with `pauliX` expectation `0`. -/
theorem pauli_luders_disturbs_x :
    (pauliX * plusState.mat).trace = 1 ∧
    (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace = 0 ∧
    (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace ≠
      (pauliX * plusState.mat).trace := by
  have h1 : (pauliX * plusState.mat).trace = 1 := by
    rw [plusState_mat_eq]
    simp [pauliX, projXPlus, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have h0 : (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply
      plusState.mat).trace = 0 := by
    rw [plusState_mat_eq]
    have hlud : (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply projXPlus =
        !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] := by
      ext i j
      simp_rw [KrausChannel.apply, ludersChannel, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;>
        simp [pauliZProj, projZ0, projZ1, projXPlus, Fin.sum_univ_two]
    rw [hlud]
    simp [pauliX, Matrix.trace, Fin.sum_univ_two]
  refine ⟨h1, h0, ?_⟩
  rw [h0, h1]
  norm_num

/-! ## Section 4: Prop 1C — Robertson Uncertainty Relation -/

/-- Expectation value `Re Tr(ρ A)` of an observable `A` in state `ρ`. -/
noncomputable def expect {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (A : Matrix n n ℂ) : ℝ :=
  (ρ.mat * A).trace.re

/-- Mean-centered observable `Δ_ρ A := A - Tr(ρ A) · I`. -/
noncomputable def centeredOp {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  A - ((expect ρ A : ℂ) • (1 : Matrix n n ℂ))

/-- Quantum variance `Var_ρ(A) := Re Tr(ρ (Δ_ρ A)^2)`. -/
noncomputable def obsVar {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (A : Matrix n n ℂ) : ℝ :=
  (ρ.mat * (centeredOp ρ A * centeredOp ρ A)).trace.re

theorem expect_im_zero {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) {A : Matrix n n ℂ} (hA : IsHermitian A) :
    (ρ.mat * A).trace.im = 0 := by
  obtain ⟨L, hL⟩ := ρ.psd.exists_gram
  rw [hL, Matrix.mul_assoc, Matrix.trace_mul_comm L (Lᴴ * A)]
  exact (hA.conj L).trace_im_zero

theorem centeredOp_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) {A : Matrix n n ℂ} (hA : IsHermitian A) :
    IsHermitian (centeredOp ρ A) :=
  hA.sub (isHermitian_one.smul_real (expect ρ A))

theorem obsVar_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) {A : Matrix n n ℂ} (hA : IsHermitian A) :
    0 ≤ obsVar ρ A := by
  have hΔ : IsHermitian (centeredOp ρ A) := centeredOp_isHermitian ρ hA
  have hsq : centeredOp ρ A * centeredOp ρ A = (centeredOp ρ A)ᴴ * centeredOp ρ A := by
    rw [hΔ.eq]
  unfold obsVar
  rw [hsq]
  exact ρ.psd.trace_mul_nonneg (IsPosSemidef.gram (centeredOp ρ A))

theorem comm_centeredOp {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (A B : Matrix n n ℂ) :
    comm (centeredOp ρ A) (centeredOp ρ B) = comm A B := by
  simp only [comm, centeredOp, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
  rw [mul_comm ((expect ρ B : ℂ)) ((expect ρ A : ℂ))]
  abel

/-- **Prop 1C (`robertson_uncertainty`):**
For every density state `ρ` and Hermitian observables `A, B`,
`(1 / 4) * ‖Tr(ρ [A, B])‖^2 ≤ Var_ρ(A) * Var_ρ(B)`. -/
theorem robertson_uncertainty {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) {A B : Matrix n n ℂ} (hA : IsHermitian A) (hB : IsHermitian B) :
    (1 / 4 : ℝ) * ‖(ρ.mat * comm A B).trace‖ ^ 2 ≤ obsVar ρ A * obsVar ρ B := by
  let ΔA : Matrix n n ℂ := centeredOp ρ A
  let ΔB : Matrix n n ℂ := centeredOp ρ B
  have hΔA : IsHermitian ΔA := centeredOp_isHermitian ρ hA
  have hΔB : IsHermitian ΔB := centeredOp_isHermitian ρ hB
  let C : Matrix n n ℂ := Complex.I • comm ΔA ΔB
  have hC : IsHermitian C := isHermitian_I_mul_comm hΔA hΔB
  have hC_im : (ρ.mat * C).trace.im = 0 := expect_im_zero ρ hC
  have hcomm_eq : comm ΔA ΔB = comm A B := comm_centeredOp ρ A B
  have hz_eq : (ρ.mat * C).trace = Complex.I * (ρ.mat * comm A B).trace := by
    dsimp [C]
    rw [hcomm_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hz_re_zero : (ρ.mat * comm A B).trace.re = 0 := by
    have him : (Complex.I * (ρ.mat * comm A B).trace).im = 0 := by
      rw [← hz_eq]; exact hC_im
    simpa [Complex.mul_im] using him
  have hC_re : (ρ.mat * C).trace.re = -((ρ.mat * comm A B).trace.im) := by
    rw [hz_eq]
    simp [Complex.mul_re]
  have hnorm_sq : ‖(ρ.mat * comm A B).trace‖ ^ 2 = ((ρ.mat * C).trace.re) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re_zero, hC_re]
    ring
  have hquad : ∀ t : ℝ, 0 ≤ obsVar ρ B * t ^ 2 + (ρ.mat * C).trace.re * t + obsVar ρ A := by
    intro t
    let M : Matrix n n ℂ := ΔA + ((t : ℂ) * Complex.I) • ΔB
    have hM_herm_conj : Mᴴ = ΔA - ((t : ℂ) * Complex.I) • ΔB := by
      dsimp [M]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hΔA.eq, hΔB.eq,
        star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        neg_mul, mul_comm Complex.I (t : ℂ), neg_smul, sub_eq_add_neg]
    have hM_sq : Mᴴ * M =
        ΔA * ΔA + (t : ℂ) • C + ((t * t : ℝ) : ℂ) • (ΔB * ΔB) := by
      rw [hM_herm_conj]
      dsimp [M, C, comm]
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hIsq : ((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I) = -((t * t : ℝ) : ℂ) := by
        calc
          ((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)
              = ((t : ℂ) * (t : ℂ)) * (Complex.I * Complex.I) := by ring
          _ = -((t * t : ℝ) : ℂ) := by
            rw [Complex.I_mul_I, Complex.ofReal_mul]; ring
      rw [hIsq, neg_smul]
      calc
        ΔA * ΔA + ((t : ℂ) * Complex.I) • (ΔA * ΔB) -
            (((t : ℂ) * Complex.I) • (ΔB * ΔA) - ((t * t : ℝ) : ℂ) • (ΔB * ΔB))
            = ΔA * ΔA + (((t : ℂ) * Complex.I) • (ΔA * ΔB) -
                ((t : ℂ) * Complex.I) • (ΔB * ΔA)) + ((t * t : ℝ) : ℂ) • (ΔB * ΔB) := by
              abel
        _ = ΔA * ΔA + ((t : ℂ) * Complex.I) • (ΔA * ΔB - ΔB * ΔA) +
              ((t * t : ℝ) : ℂ) • (ΔB * ΔB) := by
            rw [← smul_sub]
        _ = ΔA * ΔA + (t : ℂ) • (Complex.I • (ΔA * ΔB - ΔB * ΔA)) +
              ((t * t : ℝ) : ℂ) • (ΔB * ΔB) := by
            rw [smul_smul]
    have hnonneg : 0 ≤ (ρ.mat * (Mᴴ * M)).trace.re :=
      ρ.psd.trace_mul_nonneg (IsPosSemidef.gram M)
    rw [hM_sq] at hnonneg
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul] at hnonneg
    change 0 ≤ obsVar ρ A + t * (ρ.mat * C).trace.re + (t * t) * obsVar ρ B at hnonneg
    linarith
  have ha0 : 0 ≤ obsVar ρ B := obsVar_nonneg ρ hB
  have hc0 : 0 ≤ obsVar ρ A := obsVar_nonneg ρ hA
  have hdisc : ((ρ.mat * C).trace.re) ^ 2 ≤ 4 * obsVar ρ A * obsVar ρ B := by
    by_cases ha : obsVar ρ B = 0
    · have hb0 : (ρ.mat * C).trace.re = 0 := by
        by_contra hb
        have hbad := hquad (-(obsVar ρ A + 1) / (ρ.mat * C).trace.re)
        rw [ha, zero_mul, zero_add] at hbad
        have hcancel : (ρ.mat * C).trace.re * (-(obsVar ρ A + 1) / (ρ.mat * C).trace.re) =
            -(obsVar ρ A + 1) := by
          field_simp [hb]
        linarith
      rw [ha, hb0]
      norm_num
    · have ha_pos : 0 < obsVar ρ B := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hmin := hquad (-(ρ.mat * C).trace.re / (2 * obsVar ρ B))
      have hcomb : obsVar ρ B * (-(ρ.mat * C).trace.re / (2 * obsVar ρ B)) ^ 2 +
          (ρ.mat * C).trace.re * (-(ρ.mat * C).trace.re / (2 * obsVar ρ B)) + obsVar ρ A =
          (4 * obsVar ρ A * obsVar ρ B - ((ρ.mat * C).trace.re) ^ 2) / (4 * obsVar ρ B) := by
        field_simp [ne_of_gt ha_pos]
        ring
      rw [hcomb] at hmin
      have hnum : 0 ≤ 4 * obsVar ρ A * obsVar ρ B - ((ρ.mat * C).trace.re) ^ 2 := by
        exact (div_nonneg_iff.mp hmin).elim (fun h => h.1)
          (fun h => absurd h.2 (not_le_of_gt (by positivity)))
      linarith
  rw [hnorm_sq]
  linarith

/-- **Prop 1C (Sharpness Witness — `pauli_xy_robertson_attained`):**
On `|0⟩⟨0|` with `(pauliX, pauliY)`, `Var(X) = 1`, `Var(Y) = 1`, and the Robertson
lower bound `(1/4)‖Tr(|0⟩⟨0| [X, Y])‖² = 1 > 0` is strictly positive and attained. -/
theorem pauli_xy_robertson_attained :
    obsVar ket0State pauliX = 1 ∧
    obsVar ket0State pauliY = 1 ∧
    (1 / 4 : ℝ) * ‖(ket0State.mat * comm pauliX pauliY).trace‖ ^ 2 = 1 ∧
    obsVar ket0State pauliX * obsVar ket0State pauliY =
      (1 / 4 : ℝ) * ‖(ket0State.mat * comm pauliX pauliY).trace‖ ^ 2 := by
  have hexX : expect ket0State pauliX = 0 := by
    simp [expect, ket0State_mat_eq, projZ0, pauliX, Matrix.trace, Fin.sum_univ_two]
  have hexY : expect ket0State pauliY = 0 := by
    simp [expect, ket0State_mat_eq, projZ0, pauliY, Matrix.trace, Fin.sum_univ_two]
  have hvarX : obsVar ket0State pauliX = 1 := by
    simp [obsVar, centeredOp, hexX, pauliX_sq, ket0State_mat_eq, projZ0, Matrix.trace,
      Fin.sum_univ_two]
  have hvarY : obsVar ket0State pauliY = 1 := by
    simp [obsVar, centeredOp, hexY, pauliY_sq, ket0State_mat_eq, projZ0, Matrix.trace,
      Fin.sum_univ_two]
  have hrhs : (1 / 4 : ℝ) * ‖(ket0State.mat * comm pauliX pauliY).trace‖ ^ 2 = 1 := by
    have htr : (ket0State.mat * comm pauliX pauliY).trace = 2 * Complex.I := by
      rw [comm_pauliX_pauliY, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ket0State_mat_eq]
      have htz : (projZ0 * pauliZ).trace = 1 := by
        simp [projZ0, pauliZ, Matrix.trace, Fin.sum_univ_two]
      rw [htz, mul_one]
    rw [htr]
    have hnorm : ‖(2 * Complex.I : ℂ)‖ = 2 := by
      rw [norm_mul, Complex.norm_I, mul_one]
      norm_num
    rw [hnorm]
    norm_num
  refine ⟨hvarX, hvarY, hrhs, ?_⟩
  rw [hvarX, hvarY, hrhs, mul_one]

/-! ## Section 5: Prop 1D — Commuting Observables Joint `FinDist` & Classical Contrast -/

/-- Born probability distribution `a ↦ Re Tr(ρ P_a)` induced by an orthogonal projection
family `P` on state `ρ`. -/
noncomputable def orthoProjDist {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (P : ι → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (ρ : DensityState n) :
    ObservationalFidelity.FinDist ι where
  w a := (ρ.mat * P a).trace.re
  nonneg a := ρ.psd.trace_mul_nonneg (isPosSemidef_of_starProjection (hP.1 a))
  sum_eq_one := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hP.2.1, Matrix.mul_one,
      ρ.trace_re]

/-- Product of two pointwise-commuting orthogonal projection families is an orthogonal
projection family on `ι × κ`. -/
theorem orthoProjFamily_prod {n ι κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [Fintype κ]
    (P : ι → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (Q : κ → Matrix n n ℂ) (hQ : IsOrthoProjFamily Q)
    (hcomm : ∀ a b, P a * Q b = Q b * P a) :
    IsOrthoProjFamily (fun ab : ι × κ => P ab.1 * Q ab.2) := by
  refine ⟨fun ab => ?_, ?_, fun ab₁ ab₂ hne => ?_⟩
  · refine ⟨?_, ?_⟩
    · change (P ab.1 * Q ab.2) * (P ab.1 * Q ab.2) = P ab.1 * Q ab.2
      calc
        (P ab.1 * Q ab.2) * (P ab.1 * Q ab.2)
            = P ab.1 * (Q ab.2 * P ab.1) * Q ab.2 := by simp only [Matrix.mul_assoc]
        _ = P ab.1 * (P ab.1 * Q ab.2) * Q ab.2 := by rw [hcomm ab.1 ab.2]
        _ = (P ab.1 * P ab.1) * (Q ab.2 * Q ab.2) := by simp only [Matrix.mul_assoc]
        _ = P ab.1 * Q ab.2 := by
          rw [(hP.1 ab.1).isIdempotentElem, (hQ.1 ab.2).isIdempotentElem]
    · change (P ab.1 * Q ab.2)ᴴ = P ab.1 * Q ab.2
      rw [Matrix.conjTranspose_mul, (isHermitian_of_starProjection (hP.1 ab.1)).eq,
        (isHermitian_of_starProjection (hQ.1 ab.2)).eq, hcomm ab.1 ab.2]
  · rw [Fintype.sum_prod_type]
    calc
      ∑ a : ι, ∑ b : κ, P a * Q b
          = ∑ a : ι, P a * ∑ b : κ, Q b :=
            Finset.sum_congr rfl fun a _ => (Matrix.mul_sum _ _ _).symm
      _ = (∑ a : ι, P a) * (∑ b : κ, Q b) := (Matrix.sum_mul _ _ _).symm
      _ = 1 := by rw [hP.2.1, hQ.2.1, Matrix.one_mul]
  · have hmul : (P ab₁.1 * Q ab₁.2) * (P ab₂.1 * Q ab₂.2) =
        (P ab₁.1 * P ab₂.1) * (Q ab₁.2 * Q ab₂.2) := by
      calc
        (P ab₁.1 * Q ab₁.2) * (P ab₂.1 * Q ab₂.2)
            = P ab₁.1 * (Q ab₁.2 * P ab₂.1) * Q ab₂.2 := by simp only [Matrix.mul_assoc]
        _ = P ab₁.1 * (P ab₂.1 * Q ab₁.2) * Q ab₂.2 := by rw [hcomm ab₂.1 ab₁.2]
        _ = (P ab₁.1 * P ab₂.1) * (Q ab₁.2 * Q ab₂.2) := by simp only [Matrix.mul_assoc]
    rw [hmul]
    by_cases h1 : ab₁.1 = ab₂.1
    · have h2 : ab₁.2 ≠ ab₂.2 := fun h2 => hne (Prod.ext h1 h2)
      rw [hQ.2.2 ab₁.2 ab₂.2 h2, Matrix.mul_zero]
    · rw [hP.2.2 ab₁.1 ab₂.1 h1, Matrix.zero_mul]

/-- Joint Born distribution on `ι × κ` for commuting orthogonal projection families `P, Q`. -/
noncomputable def commutingJointDist {n ι κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [Fintype κ]
    (P : ι → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (Q : κ → Matrix n n ℂ) (hQ : IsOrthoProjFamily Q)
    (hcomm : ∀ a b, P a * Q b = Q b * P a)
    (ρ : DensityState n) :
    ObservationalFidelity.FinDist (ι × κ) :=
  orthoProjDist (fun ab : ι × κ => P ab.1 * Q ab.2)
    (orthoProjFamily_prod P hP Q hQ hcomm) ρ

/-- **Prop 1D (`commuting_observables_joint_dist`):**
For any commuting orthogonal projection families `P, Q` and any state `ρ`,
`commutingJointDist P hP Q hQ hcomm ρ` has exact `Prod.fst` / `Prod.snd` marginals equal
to `orthoProjDist P hP ρ` and `orthoProjDist Q hQ ρ`, and `ludersChannel P hP` leaves
every `Q b` expectation invariant. -/
theorem commuting_observables_joint_dist {n ι κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [Fintype κ]
    (P : ι → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (Q : κ → Matrix n n ℂ) (hQ : IsOrthoProjFamily Q)
    (hcomm : ∀ a b, P a * Q b = Q b * P a)
    (ρ : DensityState n) :
    ObservationalFidelity.pushforward Prod.fst (commutingJointDist P hP Q hQ hcomm ρ) =
      orthoProjDist P hP ρ ∧
    ObservationalFidelity.pushforward Prod.snd (commutingJointDist P hP Q hQ hcomm ρ) =
      orthoProjDist Q hQ ρ ∧
    ∀ b : κ, (Q b * (ludersChannel P hP).apply ρ.mat).trace = (Q b * ρ.mat).trace := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · refine ObservationalFidelity.FinDist.ext fun a₀ => ?_
    dsimp only [ObservationalFidelity.pushforward, FiniteProb.pushforward,
      commutingJointDist, orthoProjDist]
    rw [Fintype.sum_prod_type]
    calc
      ∑ a : ι, ∑ b : κ, (if a = a₀ then (ρ.mat * (P a * Q b)).trace.re else 0)
          = ∑ b : κ, (ρ.mat * (P a₀ * Q b)).trace.re := by
            rw [Finset.sum_eq_single a₀]
            · simp
            · intro a _ ha
              exact Finset.sum_eq_zero fun b _ => if_neg ha
            · intro ha
              exact absurd (Finset.mem_univ a₀) ha
      _ = (ρ.mat * (P a₀ * ∑ b : κ, Q b)).trace.re := by
            rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.mul_sum]
      _ = (ρ.mat * P a₀).trace.re := by rw [hQ.2.1, Matrix.mul_one]
  · refine ObservationalFidelity.FinDist.ext fun b₀ => ?_
    dsimp only [ObservationalFidelity.pushforward, FiniteProb.pushforward,
      commutingJointDist, orthoProjDist]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      ∑ b : κ, ∑ a : ι, (if b = b₀ then (ρ.mat * (P a * Q b)).trace.re else 0)
          = ∑ a : ι, (ρ.mat * (P a * Q b₀)).trace.re := by
            rw [Finset.sum_eq_single b₀]
            · simp
            · intro b _ hb
              exact Finset.sum_eq_zero fun a _ => if_neg hb
            · intro hb
              exact absurd (Finset.mem_univ b₀) hb
      _ = (ρ.mat * ((∑ a : ι, P a) * Q b₀)).trace.re := by
            rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.sum_mul]
      _ = (ρ.mat * Q b₀).trace.re := by rw [hP.2.1, Matrix.one_mul]
  · intro b
    exact (luders_nondisturb_iff_commute P hP (Q b) (isHermitian_of_starProjection (hQ.1 b))).mpr
      (fun a => hcomm a b) ρ

/-- Diagonal classical projection family associated with a classical query `q : V → O`. -/
def classicalProj {V O : Type*} [DecidableEq V] [DecidableEq O]
    (q : V → O) (o : O) : Matrix V V ℂ :=
  Matrix.diagonal fun v => if q v = o then (1 : ℂ) else 0

theorem classicalProj_isOrthoProjFamily {V O : Type*} [Fintype V] [DecidableEq V]
    [Fintype O] [DecidableEq O] (q : V → O) :
    IsOrthoProjFamily (classicalProj q) := by
  refine ⟨fun o => ⟨?_, ?_⟩, ?_, fun o₁ o₂ hne => ?_⟩
  · change classicalProj q o * classicalProj q o = classicalProj q o
    rw [classicalProj, Matrix.diagonal_mul_diagonal]
    ext v₁ v₂
    by_cases hv : v₁ = v₂
    · subst hv; simp
    · simp [Matrix.diagonal_apply_ne _ hv]
  · change (classicalProj q o)ᴴ = classicalProj q o
    ext v₁ v₂
    by_cases hv : v₁ = v₂
    · subst hv
      simp [classicalProj, Matrix.conjTranspose_apply]
    · simp [classicalProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hv,
        Matrix.diagonal_apply_ne _ (Ne.symm hv)]
  · ext v₁ v₂
    simp only [classicalProj, Matrix.sum_apply]
    by_cases hv : v₁ = v₂
    · subst hv
      simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hv, Matrix.one_apply_ne hv]
  · rw [classicalProj, classicalProj, Matrix.diagonal_mul_diagonal]
    ext v₁ v₂
    by_cases hv : v₁ = v₂
    · subst hv
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
      by_cases h1 : q v₁ = o₁
      · simp [h1, hne]
      · simp [h1]
    · simp [Matrix.diagonal_apply_ne _ hv]

theorem classicalProj_comm {V O₁ O₂ : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq O₁] [DecidableEq O₂] (q₁ : V → O₁) (q₂ : V → O₂) :
    ∀ o₁ o₂, classicalProj q₁ o₁ * classicalProj q₂ o₂ =
      classicalProj q₂ o₂ * classicalProj q₁ o₁ := by
  intro o₁ o₂
  rw [classicalProj, classicalProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext v
  ring

/-- Embed a classical `ObservationalFidelity.FinDist V` as a diagonal `DensityState V`. -/
noncomputable def diagDensity {V : Type*} [Fintype V] [DecidableEq V]
    (μ : ObservationalFidelity.FinDist V) : DensityState V where
  mat := Matrix.diagonal fun v => (μ.w v : ℂ)
  psd := IsPosSemidef.diagonal μ.nonneg
  trace_one := by
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, μ.sum_eq_one, Complex.ofReal_one]

theorem orthoProjDist_classicalProj_diagDensity {V O : Type*} [Fintype V] [DecidableEq V]
    [Fintype O] [DecidableEq O] (q : V → O) (μ : ObservationalFidelity.FinDist V) :
    orthoProjDist (classicalProj q) (classicalProj_isOrthoProjFamily q) (diagDensity μ) =
      ObservationalFidelity.pushforward q μ := by
  refine ObservationalFidelity.FinDist.ext fun o => ?_
  dsimp only [orthoProjDist, diagDensity, classicalProj, ObservationalFidelity.pushforward,
    FiniteProb.pushforward]
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

theorem luders_classicalProj_diagDensity {V O : Type*} [Fintype V] [DecidableEq V]
    [Fintype O] [DecidableEq O] (q : V → O) (μ : ObservationalFidelity.FinDist V) :
    (ludersChannel (classicalProj q) (classicalProj_isOrthoProjFamily q)).apply
      (diagDensity μ).mat = (diagDensity μ).mat := by
  ext v₁ v₂
  simp only [KrausChannel.apply, ludersChannel, classicalProj, diagDensity,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.sum_apply]
  by_cases hv : v₁ = v₂
  · subst hv
    simp only [Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single (q v₁)]
    · simp
    · intro o _ ho
      simp [Ne.symm ho]
    · intro hmem
      exact absurd (Finset.mem_univ (q v₁)) hmem
  · simp [Matrix.diagonal_apply_ne _ hv]

/-- **Classical vs. Quantum Incompatibility Contrast:**
1. Classical observables on `V` commute identically (`classicalProj_comm`) and their
   unrestricted joint Born distribution equals `pushforward (fun v => (q₁ v, q₂ v)) μ`;
   classical joint-marginal incompatibility (`ObservationalFidelity.per_query_not_implies_joint_marginal`)
   requires the extrinsic `diagSupport` restriction.
2. Quantum observables `(pauliZ, pauliX)` fail to commute (`comm pauliX pauliZ ≠ 0`),
   admit NO joint PSD POVM (`pauli_xz_no_joint_povm`) without any extrinsic support constraint,
   and measuring `pauliZ` via `ludersChannel` strictly disturbs `pauliX` on `|+⟩⟨+|` (`1 ≠ 0`). -/
theorem classical_vs_quantum_incompatibility_contrast :
    -- (1) Unrestricted classical queries commute, admit exact joint Born law, and ideal measurement is non-disturbing
    (∀ {V O₁ O₂ : Type*} [Fintype V] [DecidableEq V] [Fintype O₁] [DecidableEq O₁]
        [Fintype O₂] [DecidableEq O₂]
        (q₁ : V → O₁) (q₂ : V → O₂) (μ : ObservationalFidelity.FinDist V),
      (∀ o₁ o₂, classicalProj q₁ o₁ * classicalProj q₂ o₂ =
        classicalProj q₂ o₂ * classicalProj q₁ o₁) ∧
      commutingJointDist (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
        (classicalProj q₂) (classicalProj_isOrthoProjFamily q₂)
        (classicalProj_comm q₁ q₂) (diagDensity μ) =
        ObservationalFidelity.pushforward (fun v => (q₁ v, q₂ v)) μ ∧
      (ludersChannel (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)).apply
        (diagDensity μ).mat = (diagDensity μ).mat) ∧
    -- (2) Extrinsic classical multi-query separation (from ObservationalFidelity)
    (∃ ν₁ : ObservationalFidelity.FinDist (Bool × Bool),
      ObservationalFidelity.diagSupport ν₁ ∧
      ObservationalFidelity.tvDist (ObservationalFidelity.pushforward Prod.fst ν₁)
        ObservationalFidelity.fourFifthsBool = 0) ∧
    (∀ ν : ObservationalFidelity.FinDist (Bool × Bool),
      ObservationalFidelity.diagSupport ν →
      (3 / 5 : ℝ) ≤
        ObservationalFidelity.tvDist (ObservationalFidelity.pushforward Prod.fst ν)
          ObservationalFidelity.fourFifthsBool +
        ObservationalFidelity.tvDist (ObservationalFidelity.pushforward Prod.snd ν)
          ObservationalFidelity.oneFifthBool) ∧
    -- (3) Intrinsic quantum incompatibility without any support restriction
    (comm pauliX pauliZ ≠ 0 ∧
      (¬ ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ ab, IsPosSemidef (G ab)) ∧
        G (true, true) + G (true, false) = projZ0 ∧
        G (false, true) + G (false, false) = projZ1 ∧
        G (true, true) + G (false, true) = projXPlus ∧
        G (true, false) + G (false, false) = projXMinus) ∧
      (pauliX * plusState.mat).trace = 1 ∧
      (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace = 0) := by
  refine ⟨?_, ObservationalFidelity.per_query_not_implies_joint_marginal.1,
    ObservationalFidelity.per_query_not_implies_joint_marginal.2.2,
    pauli_xz_noncommuting, pauli_xz_no_joint_povm,
    pauli_luders_disturbs_x.1, pauli_luders_disturbs_x.2.1⟩
  intro V O₁ O₂ _ _ _ _ _ _ q₁ q₂ μ
  refine ⟨classicalProj_comm q₁ q₂, ?_, luders_classicalProj_diagDensity q₁ μ⟩
  refine ObservationalFidelity.FinDist.ext fun o => ?_
  dsimp only [commutingJointDist, orthoProjDist, classicalProj, diagDensity,
    ObservationalFidelity.pushforward, FiniteProb.pushforward]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h1 : q₁ v = o.1 <;> by_cases h2 : q₂ v = o.2
  · simp [h1, h2]
  · simp [Prod.ext_iff, h1, h2]
  · simp [Prod.ext_iff, h1, h2]
  · simp [Prod.ext_iff, h1, h2]

/-! ## Joint POVM Compatibility & Universal Projective Non-Disturbance (from `UniversalKernel`) -/

/-- Two binary/projected observables `(P₀, P₁)` and `(Q₀, Q₁)` form a `JointPOVMCompatiblePair`
when a single 4-outcome positive semidefinite POVM recovers all four operator marginals. -/
def JointPOVMCompatiblePair {n : Type*} [Fintype n] (P₀ P₁ Q₀ Q₁ : Matrix n n ℂ) : Prop :=
  ∃ G : Bool × Bool → Matrix n n ℂ,
    (∀ ab, IsPosSemidef (G ab)) ∧
    G (true, true) + G (true, false) = P₀ ∧
    G (false, true) + G (false, false) = P₁ ∧
    G (true, true) + G (false, true) = Q₀ ∧
    G (true, false) + G (false, false) = Q₁

/-- Any two commuting orthogonal projections admit a joint PSD operator table and exact joint
state marginals on every `ρ`. -/
theorem l3_commuting_joint_compatible {n ι κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [Fintype κ]
    (P : ι → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (Q : κ → Matrix n n ℂ) (hQ : IsOrthoProjFamily Q)
    (hcomm : ∀ a b, P a * Q b = Q b * P a)
    (ρ : DensityState n) :
    ObservationalFidelity.pushforward Prod.fst (commutingJointDist P hP Q hQ hcomm ρ) =
      orthoProjDist P hP ρ ∧
    ObservationalFidelity.pushforward Prod.snd (commutingJointDist P hP Q hQ hcomm ρ) =
      orthoProjDist Q hQ ρ :=
  let h := commuting_observables_joint_dist P hP Q hQ hcomm ρ
  ⟨h.1, h.2.1⟩

/-- **Tier +1 Separation 1 (`l3_pauli_not_joint_povm_compatible`):**
Non-commuting Pauli observables `Z` and `X` violate `JointPOVMCompatiblePair`. -/
theorem l3_pauli_not_joint_povm_compatible :
    ¬ JointPOVMCompatiblePair projZ0 projZ1 projXPlus projXMinus :=
  pauli_xz_no_joint_povm

/-- A projective family `(P, hP)` is universally `ProjectiveNonDisturbing` when its Lüders
instrument leaves every Hermitian observable's expectation invariant on every state `ρ`. -/
def ProjectiveNonDisturbing {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) : Prop :=
  ∀ (B : Matrix n n ℂ), IsHermitian B → ∀ ρ : DensityState n,
    (B * (ludersChannel P hP).apply ρ.mat).trace = (B * ρ.mat).trace

/-- A single Hermitian observable `B` is left undisturbed by `P` iff `B` commutes with all `P k`. -/
theorem l3_nondisturb_iff_commutes {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (B : Matrix n n ℂ) (hB : IsHermitian B) :
    (∀ ρ : DensityState n, (B * (ludersChannel P hP).apply ρ.mat).trace = (B * ρ.mat).trace) ↔
      (∀ k, P k * B = B * P k) :=
  luders_nondisturb_iff_commute P hP B hB

end QuantumOperatorLayer
