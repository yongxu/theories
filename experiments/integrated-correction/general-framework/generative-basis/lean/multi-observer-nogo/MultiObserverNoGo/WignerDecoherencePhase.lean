import MultiObserverNoGo.LocalFriendliness
import OperationalSpace.Models.QuantumL3
import CausalFlowPhysics.DecoherenceAndClassicality
import CausalFlowPhysics.InternalEntropyProduction
import InevitableLaws.WaveParticleComplementarity

/-!
# Wigner's Friend Decoherence–Visibility–Broadcastability Phase Bridge (`WignerDecoherencePhase`)

Part of `MultiObserverNoGo` (Row `CFP4`, 4 December 2026). Constructs explicit finite-dimensional
3-qubit (1-Friend) and 4-qubit (2-Friend) Extended Wigner's Friend quantum protocols and proves the
exact quantitative phase laws linking superobserver reversal to `CFP1` environment overlaps
(`decoherenceFactor`) and `CFP3` Englert complementarity (`fringeVisibility`, `pathDistinguishability`):

1. **1-Friend Protocol (`(S₁, C) × S₂`):**
   - `oneFriend_quantum_chsh_exact`: `oneFriendQuantumCHSH V hV ω = √2 * (1 + (c₀₁).re)`.
   - `oneFriend_quantum_chsh_le_visibility`: `|oneFriendQuantumCHSH V hV ω| ≤ √2 * (1 + V)`.
   - `oneFriend_isolated_violates_lf` & `oneFriend_quantum_refutes_lf`: isolated friend (`V = 1`)
     achieves `2√2 > 2`, refuting every `OneFriendModel` (`AOE + LocalAgency`).
   - `oneFriend_lf_violation_threshold`: `√2 * (1 + η) > 2 ↔ √2 - 1 < η` (`η ≥ 0`).
   - `oneFriend_englert_broadcastability_restores_lf`: via `InevitableLaws.englert_wave_particle_inequality`,
     if environmental path distinguishability satisfies `D ≥ √(2√2 - 2)`, then `|CHSH| ≤ 2`.
2. **2-Friend Protocol (`(S₁, C) × (S₂, D)`):**
   - `twoFriend_quantum_chsh_exact`: exact general complex bath law
     `((1 + cA.re) * (1 + cB.re)) / √2 - cA.im * cB.im`, specializing to `(1 + η_A)(1 + η_B)/√2`
     whenever either bath overlap is real (`twoFriend_quantum_chsh_real`).
   - `twoFriend_isolated_violates_lf` & `twoFriend_quantum_refutes_lf`: isolated friends achieve `2√2 > 2`.
   - `twoFriend_one_sided_full_decoherence_kills_lf`: full orthogonal decoherence on one friend
     (`cA = 0`) bounds `|CHSH| ≤ √2 < 2` regardless of how isolated the second friend remains.
   - `biased_bath_separates_oneFriend_and_twoFriend`: `CFP1`'s `(3/4, 1/4)` biased bath (`η = 1/2`)
     yields `3√2 / 2 > 2` in 1-Friend (still violates LF) vs. `9 / (4√2) < 2` in 2-Friend (restores LF).
3. **Thermodynamic Accounting Bridge (`wigner_reversal_entropy_accounting_bridge`):**
   - Joins friend coupling (`Σ = I = log 2 > 0`) and superobserver disentangling reversal
     (`Σ = -log 2 < 0`) directly to `CausalFlowPhysics`.

All declarations are named and non-private, avoid `lemma`/`class`/`instance`/`opaque`/`partial`/
`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, and depend only on Lean's standard axioms.
-/

namespace MultiObserverNoGo

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer QuantumMultiBody OperationalSpace
open OperationalSpace.Models.QuantumL3 CausalFlowPhysics InevitableLaws

/-! ## Section 1: Elementary `√2` & `1/√2` Arithmetic Helpers -/

theorem sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 :=
  Real.sqrt_pos.mpr (by norm_num)

theorem sqrt_two_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

theorem sqrt_two_pow_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

theorem inv_sqrt_two_sq_real : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
  rw [one_div_mul_one_div, sqrt_two_sq]

theorem inv_sqrt_two_sq_complex :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, inv_sqrt_two_sq_real]
  norm_num

/-! ## Section 2: CNOT Measurement Unitary & Middle-Qubit Bath Coupling -/

/-- Controlled-`X` (CNOT) target unitary family: `0 ↦ I`, `1 ↦ X`. -/
def cnotFamily : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => bellPauliX

theorem cnotFamily_isUnitary (i : Fin 2) : IsUnitary (cnotFamily i) := by
  have hfin : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hfin with rfl | rfl
  · exact isUnitary_one
  · exact ⟨by dsimp [cnotFamily]; rw [bellPauliX_isHermitian.eq, bellPauliX_sq],
           by dsimp [cnotFamily]; rw [bellPauliX_isHermitian.eq, bellPauliX_sq]⟩

/-- Two-qubit CNOT unitary on `Fin 2 × Fin 2` built directly from
`CausalFlowPhysics.pointerControlledUnitary`. -/
def cnotUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pointerControlledUnitary cnotFamily

theorem cnotUnitary_isUnitary : IsUnitary cnotUnitary :=
  pointerControlledUnitary_isUnitary cnotFamily cnotFamily_isUnitary

theorem cnotUnitary_hermitian : cnotUnitaryᴴ = cnotUnitary := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnotUnitary, pointerControlledUnitary, cnotFamily, bellPauliX, Matrix.conjTranspose_apply]

/-- Initial 3-qubit state `|Φ⁺⟩_{S₁ S₂} ⊗ |0⟩_C`, arranged as `(S₁, C) × S₂`. -/
noncomputable def bellWithFriendInitKet : (Fin 2 × Fin 2) × Fin 2 → ℂ
  | ((0, 0), 0) => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  | ((1, 0), 1) => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  | _ => 0

/-- Coherent post-CNOT 3-qubit GHZ state `(|0,0,0⟩ + |1,1,1⟩)/√2` on `(S₁, C) × S₂`. -/
noncomputable def ghzThreeQubitKet : (Fin 2 × Fin 2) × Fin 2 → ℂ
  | ((0, 0), 0) => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  | ((1, 1), 1) => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  | _ => 0

theorem bellWithFriendInitKet_norm :
    star bellWithFriendInitKet ⬝ᵥ bellWithFriendInitKet = 1 := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    bellWithFriendInitKet, Complex.star_def, Complex.conj_ofReal,
    mul_zero, add_zero, zero_add, inv_sqrt_two_sq_complex]
  norm_num

theorem ghzThreeQubitKet_norm :
    star ghzThreeQubitKet ⬝ᵥ ghzThreeQubitKet = 1 := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    ghzThreeQubitKet, Complex.star_def, Complex.conj_ofReal,
    mul_zero, add_zero, zero_add, inv_sqrt_two_sq_complex]
  norm_num

/-- Applying `CNOT_{S₁ → C} ⊗ I_{S₂}` maps `|Φ⁺⟩_{S₁ S₂} ⊗ |0⟩_C` to `|GHZ⟩`. -/
theorem cnot_maps_bellWithFriendInit_to_ghz :
    (cnotUnitary ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ bellWithFriendInitKet =
      ghzThreeQubitKet := by
  ext ⟨⟨s₁, c⟩, s₂⟩
  fin_cases s₁ <;> fin_cases c <;> fin_cases s₂ <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      cnotUnitary, pointerControlledUnitary, cnotFamily,
      bellPauliX, bellWithFriendInitKet, ghzThreeQubitKet]

/-- Pure GHZ density state `|GHZ⟩⟨GHZ|` on `(S₁, C) × S₂`. -/
noncomputable def ghzThreeQubitState : DensityState ((Fin 2 × Fin 2) × Fin 2) :=
  DensityState.pure ghzThreeQubitKet ghzThreeQubitKet_norm

/-- Unitary coupling between Charlie's memory qubit `C` (the middle index `p.1.2`) and an
arbitrary finite environment `e` via unitary family `V : Fin 2 → Matrix e e ℂ`,
built directly from `CausalFlowPhysics.pointerControlledUnitary`. -/
def middleFriendBathUnitary {e : Type*} (V : Fin 2 → Matrix e e ℂ) :
    Matrix (((Fin 2 × Fin 2) × Fin 2) × e) (((Fin 2 × Fin 2) × Fin 2) × e) ℂ :=
  pointerControlledUnitary (fun p : (Fin 2 × Fin 2) × Fin 2 => V p.1.2)

theorem middleFriendBathUnitary_isUnitary {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) :
    IsUnitary (middleFriendBathUnitary V) :=
  pointerControlledUnitary_isUnitary (fun p : (Fin 2 × Fin 2) × Fin 2 => V p.1.2)
    (fun p => hV p.1.2)

/-- Reduced 3-qubit density state on `(S₁, C) × S₂` after Charlie's memory `C` couples to
environment `(V, ω)` and the environment is traced out. -/
noncomputable def postFriendDephasedState {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    DensityState ((Fin 2 × Fin 2) × Fin 2) :=
  (stinespringLocalChannel (middleFriendBathUnitary V)
    (middleFriendBathUnitary_isUnitary V hV).1 ω).applyDensity ghzThreeQubitState

/-- Exact entrywise decoherence law on `postFriendDephasedState`. -/
theorem postFriendDephasedState_mat_entry {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (p q : (Fin 2 × Fin 2) × Fin 2) :
    (postFriendDephasedState V hV ω).mat p q =
      decoherenceFactor V ω p.1.2 q.1.2 * ghzThreeQubitState.mat p q :=
  pointer_decoherence_entry_law (fun r : (Fin 2 × Fin 2) × Fin 2 => V r.1.2)
    (fun r => hV r.1.2) ω ghzThreeQubitState.mat p q

/-! ## Section 3: 1-Friend Born Probabilities & Exact Decoherence Phase Law -/

/-- Alice's binary observable in the 1-Friend protocol on `(S₁, C)`:
- `x = 0`: reads Charlie's pointer `1 ⊗ Z`;
- `x = 1`: reverses CNOT and measures `X ⊗ 1`, i.e., `cnotUnitary * (X ⊗ 1) * cnotUnitaryᴴ`. -/
noncomputable def oneFriendAliceObs : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | 0 => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ bellPauliZ
  | 1 => cnotUnitary * (bellPauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnotUnitaryᴴ

/-- Bob's binary observable `B₀ = (Z+X)/√2`, `B₁ = (Z-X)/√2`. -/
noncomputable def oneFriendBobObs : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => chshB₀
  | 1 => chshB₁

theorem oneFriendAliceObs_involution (x : Fin 2) :
    IsHermitian (oneFriendAliceObs x) ∧ oneFriendAliceObs x * oneFriendAliceObs x = 1 := by
  fin_cases x
  · constructor
    · ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [oneFriendAliceObs, Matrix.conjTranspose_apply, bellPauliZ]
    · ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [oneFriendAliceObs, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          bellPauliZ]
  · constructor
    · ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [oneFriendAliceObs, cnotUnitary, pointerControlledUnitary, cnotFamily,
          bellPauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    · ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [oneFriendAliceObs, cnotUnitary, pointerControlledUnitary, cnotFamily,
          bellPauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]

theorem oneFriendBobObs_involution (y : Fin 2) :
    IsHermitian (oneFriendBobObs y) ∧ oneFriendBobObs y * oneFriendBobObs y = 1 := by
  fin_cases y
  · exact chshB₀_involution
  · exact chshB₁_involution

/-- Signed outcome projector `(1 + s * M) / 2` for a Hermitian involution `M`. -/
noncomputable def involutionOutcomeProj {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (a : Bool) : Matrix n n ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + (outcomeSign a : ℂ) • M)

theorem involutionOutcomeProj_psd {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : IsHermitian M ∧ M * M = 1) (a : Bool) :
    IsPosSemidef (involutionOutcomeProj M a) := by
  cases a
  · have h : involutionOutcomeProj M false = ((1 / 2 : ℝ) : ℂ) • (1 - M) := by
      ext i j
      simp [involutionOutcomeProj, outcomeSign, sub_eq_add_neg]
    rw [h]
    exact (IsPosSemidef.one_sub_of_one_sub_sq hM.1
      (by rw [hM.2, sub_self]; exact isPosSemidef_zero)).smul_nonneg (by norm_num)
  · have h : involutionOutcomeProj M true = ((1 / 2 : ℝ) : ℂ) • (1 + M) := by
      ext i j
      simp [involutionOutcomeProj, outcomeSign]
    rw [h]
    exact (IsPosSemidef.one_add_of_one_sub_sq hM.1
      (by rw [hM.2, sub_self]; exact isPosSemidef_zero)).smul_nonneg (by norm_num)

theorem involutionOutcomeProj_sum {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    involutionOutcomeProj M true + involutionOutcomeProj M false = 1 := by
  ext i j
  simp [involutionOutcomeProj, outcomeSign]
  ring

theorem involutionOutcomeProj_signed {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    outcomeSign true • involutionOutcomeProj M true +
      outcomeSign false • involutionOutcomeProj M false = M := by
  ext i j
  simp [involutionOutcomeProj, outcomeSign]
  ring

/-- Exact Born probability table `P(a, b | x, y)` of the 1-Friend quantum protocol with bath `(V, ω)`. -/
noncomputable def oneFriendQuantumProb {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (x y : Fin 2) (a b : Bool) : ℝ :=
  ((involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
    involutionOutcomeProj (oneFriendBobObs y) b) *
    (postFriendDephasedState V hV ω).mat).trace.re

/-- Observable quantum correlator `⟨A_x ⊗ B_y⟩` on `postFriendDephasedState`. -/
noncomputable def oneFriendQuantumCorr {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (x y : Fin 2) : ℝ :=
  ((oneFriendAliceObs x ⊗ₖ oneFriendBobObs y) *
    (postFriendDephasedState V hV ω).mat).trace.re

/-- Quantum CHSH score `S_1F` of the 1-Friend protocol under bath `(V, ω)`. -/
noncomputable def oneFriendQuantumCHSH {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) : ℝ :=
  oneFriendQuantumCorr V hV ω 0 0 + oneFriendQuantumCorr V hV ω 0 1 +
    oneFriendQuantumCorr V hV ω 1 0 - oneFriendQuantumCorr V hV ω 1 1

theorem oneFriendQuantumProb_corr_eq {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (x y : Fin 2) :
    (∑ a : Bool, ∑ b : Bool,
      oneFriendQuantumProb V hV ω x y a b * (outcomeSign a * outcomeSign b)) =
      oneFriendQuantumCorr V hV ω x y := by
  have hobs :
      ∑ a : Bool, ∑ b : Bool,
        ((outcomeSign a * outcomeSign b : ℝ) : ℂ) •
          (involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
            involutionOutcomeProj (oneFriendBobObs y) b) =
      oneFriendAliceObs x ⊗ₖ oneFriendBobObs y := by
    ext ⟨p, q⟩ ⟨r, s⟩
    simp [involutionOutcomeProj, outcomeSign]
    ring
  calc
    ∑ a : Bool, ∑ b : Bool,
        oneFriendQuantumProb V hV ω x y a b * (outcomeSign a * outcomeSign b)
        = ∑ a : Bool, ∑ b : Bool,
            (((outcomeSign a * outcomeSign b : ℝ) : ℂ) •
              (involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
                involutionOutcomeProj (oneFriendBobObs y) b) *
              (postFriendDephasedState V hV ω).mat).trace.re := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
          rfl
    _ = ((∑ a : Bool, ∑ b : Bool,
            ((outcomeSign a * outcomeSign b : ℝ) : ℂ) •
              (involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
                involutionOutcomeProj (oneFriendBobObs y) b)) *
          (postFriendDephasedState V hV ω).mat).trace.re := by
          simp_rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
    _ = oneFriendQuantumCorr V hV ω x y := by
          rw [hobs]
          rfl

theorem decoherenceFactor_conj_symm {s e : Type*} [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (ω : DensityState e) (i j : s) :
    decoherenceFactor V ω j i = star (decoherenceFactor V ω i j) := by
  unfold decoherenceFactor
  have h1 : (((V j)ᴴ * V i * ω.mat)ᴴ).trace = ((V i)ᴴ * V j * ω.mat).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ω.isHermitian.eq, Matrix.trace_mul_comm]
  rw [← h1, Matrix.trace_conjTranspose, Complex.star_def]

theorem oneFriendQuantumCorr_00 {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    oneFriendQuantumCorr V hV ω 0 0 = 1 / Real.sqrt 2 := by
  unfold oneFriendQuantumCorr
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    postFriendDephasedState_mat_entry]
  have hd0 := decoherenceFactor_diag V hV ω 0
  have hd1 := decoherenceFactor_diag V hV ω 1
  simp only [oneFriendAliceObs, oneFriendBobObs, chshB₀, Matrix.kronecker_apply,
    bellPauliZ, bellPauliX, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, ghzThreeQubitState, DensityState.pure, ghzThreeQubitKet,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    hd0, hd1]
  norm_num [inv_sqrt_two_sq_complex]
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  field_simp
  calc
    Real.sqrt 2 ^ 4 * (1 + 1) = (Real.sqrt 2 ^ 2) ^ 2 * 2 := by ring
    _ = 2 ^ 2 * 2 := by rw [sqrt_two_pow_sq]
    _ = 2 ^ 3 := by norm_num

theorem oneFriendQuantumCorr_01 {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    oneFriendQuantumCorr V hV ω 0 1 = 1 / Real.sqrt 2 := by
  unfold oneFriendQuantumCorr
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    postFriendDephasedState_mat_entry]
  have hd0 := decoherenceFactor_diag V hV ω 0
  have hd1 := decoherenceFactor_diag V hV ω 1
  simp only [oneFriendAliceObs, oneFriendBobObs, chshB₁, Matrix.kronecker_apply,
    bellPauliZ, bellPauliX, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, ghzThreeQubitState, DensityState.pure, ghzThreeQubitKet,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    hd0, hd1]
  norm_num [inv_sqrt_two_sq_complex]
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  field_simp
  calc
    Real.sqrt 2 ^ 4 * (1 + 1) = (Real.sqrt 2 ^ 2) ^ 2 * 2 := by ring
    _ = 2 ^ 2 * 2 := by rw [sqrt_two_pow_sq]
    _ = 2 ^ 3 := by norm_num

theorem oneFriendQuantumCorr_10 {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    oneFriendQuantumCorr V hV ω 1 0 = (decoherenceFactor V ω 0 1).re / Real.sqrt 2 := by
  have hcoeff : Real.sqrt 2 ^ 3 * (1 / 4 : ℝ) = (Real.sqrt 2)⁻¹ := by
    have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
    field_simp
    calc
      Real.sqrt 2 ^ 3 * Real.sqrt 2 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [sqrt_two_pow_sq]; norm_num
  unfold oneFriendQuantumCorr
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    postFriendDephasedState_mat_entry]
  have hc10 : decoherenceFactor V ω 1 0 = star (decoherenceFactor V ω 0 1) :=
    decoherenceFactor_conj_symm V ω 0 1
  simp only [oneFriendAliceObs, oneFriendBobObs, chshB₀, cnotUnitary, pointerControlledUnitary,
    cnotFamily, Matrix.kronecker_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    bellPauliX, bellPauliZ, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, ghzThreeQubitState, DensityState.pure, ghzThreeQubitKet,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Fintype.sum_prod_type, Fin.sum_univ_two, hc10]
  norm_num [inv_sqrt_two_sq_complex]
  ring_nf
  norm_num
  rw [← hcoeff]
  ring

theorem oneFriendQuantumCorr_11 {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    oneFriendQuantumCorr V hV ω 1 1 = -(decoherenceFactor V ω 0 1).re / Real.sqrt 2 := by
  have hcoeff : Real.sqrt 2 ^ 3 * (1 / 4 : ℝ) = (Real.sqrt 2)⁻¹ := by
    have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
    field_simp
    calc
      Real.sqrt 2 ^ 3 * Real.sqrt 2 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [sqrt_two_pow_sq]; norm_num
  unfold oneFriendQuantumCorr
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    postFriendDephasedState_mat_entry]
  have hc10 : decoherenceFactor V ω 1 0 = star (decoherenceFactor V ω 0 1) :=
    decoherenceFactor_conj_symm V ω 0 1
  simp only [oneFriendAliceObs, oneFriendBobObs, chshB₁, cnotUnitary, pointerControlledUnitary,
    cnotFamily, Matrix.kronecker_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    bellPauliX, bellPauliZ, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, ghzThreeQubitState, DensityState.pure, ghzThreeQubitKet,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Fintype.sum_prod_type, Fin.sum_univ_two, hc10]
  norm_num [inv_sqrt_two_sq_complex]
  ring_nf
  norm_num
  rw [← hcoeff]
  ring

/-- **Exact 1-Friend Decoherence Phase Law (`oneFriend_quantum_chsh_exact`):**
In the 3-qubit Extended Wigner's Friend protocol with friend memory coupled to bath `(V, ω)`,
the superobserver CHSH score is `√2 * (1 + Re(c₀₁))`. -/
theorem oneFriend_quantum_chsh_exact {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    oneFriendQuantumCHSH V hV ω = Real.sqrt 2 * (1 + (decoherenceFactor V ω 0 1).re) := by
  unfold oneFriendQuantumCHSH
  rw [oneFriendQuantumCorr_00, oneFriendQuantumCorr_01,
    oneFriendQuantumCorr_10, oneFriendQuantumCorr_11]
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  field_simp
  rw [sqrt_two_pow_sq]
  ring

/-- Alternative sign-flipped 1-Friend CHSH score
`S'_1F = E₀₀ + E₀₁ - E₁₀ + E₁₁ = √2 * (1 - Re(c₀₁))`
(governing the phase-flipped branch `c₀₁ = -1`). -/
noncomputable def oneFriendQuantumCHSHAlt {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) : ℝ :=
  oneFriendQuantumCorr V hV ω 0 0 + oneFriendQuantumCorr V hV ω 0 1 -
    oneFriendQuantumCorr V hV ω 1 0 + oneFriendQuantumCorr V hV ω 1 1

theorem oneFriend_quantum_chsh_alt_exact {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    oneFriendQuantumCHSHAlt V hV ω = Real.sqrt 2 * (1 - (decoherenceFactor V ω 0 1).re) := by
  unfold oneFriendQuantumCHSHAlt
  rw [oneFriendQuantumCorr_00, oneFriendQuantumCorr_01,
    oneFriendQuantumCorr_10, oneFriendQuantumCorr_11]
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  field_simp
  rw [sqrt_two_pow_sq]
  ring

/-- Universal visibility bound for the sign-flipped CHSH score `S'_1F`. -/
theorem oneFriend_quantum_chsh_alt_le_visibility {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    |oneFriendQuantumCHSHAlt V hV ω| ≤ Real.sqrt 2 * (1 + fringeVisibility V ω) := by
  rw [oneFriend_quantum_chsh_alt_exact]
  have hre : |(decoherenceFactor V ω 0 1).re| ≤ fringeVisibility V ω :=
    Complex.abs_re_le_norm (decoherenceFactor V ω 0 1)
  have h1 : |1 - (decoherenceFactor V ω 0 1).re| ≤ 1 + fringeVisibility V ω := by
    rw [abs_le]
    have hre' := abs_le.mp hre
    constructor <;> linarith
  calc
    |Real.sqrt 2 * (1 - (decoherenceFactor V ω 0 1).re)| =
        |Real.sqrt 2| * |1 - (decoherenceFactor V ω 0 1).re| := abs_mul _ _
    _ = Real.sqrt 2 * |1 - (decoherenceFactor V ω 0 1).re| := by
        rw [abs_of_pos sqrt_two_pos]
    _ ≤ Real.sqrt 2 * (1 + fringeVisibility V ω) := by
        exact mul_le_mul_of_nonneg_left h1 sqrt_two_pos.le

/-- Universal visibility bound: for every bath `(V, ω)`, `|S_1F| ≤ √2 * (1 + fringeVisibility V ω)`. -/
theorem oneFriend_quantum_chsh_le_visibility {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) :
    |oneFriendQuantumCHSH V hV ω| ≤ Real.sqrt 2 * (1 + fringeVisibility V ω) := by
  rw [oneFriend_quantum_chsh_exact]
  have hre : |(decoherenceFactor V ω 0 1).re| ≤ fringeVisibility V ω :=
    Complex.abs_re_le_norm (decoherenceFactor V ω 0 1)
  have h1 : |1 + (decoherenceFactor V ω 0 1).re| ≤ 1 + fringeVisibility V ω := by
    have htri := abs_add_le 1 (decoherenceFactor V ω 0 1).re
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at htri
    linarith
  rw [abs_mul, abs_of_nonneg sqrt_two_pos.le]
  exact mul_le_mul_of_nonneg_left h1 sqrt_two_pos.le

/-- Trivial isolated 1-dimensional environment (`V = I`, `ω = |0⟩⟨0|`). -/
def isolatedBathFamily : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ => 1

theorem isolatedBathFamily_isUnitary (i : Fin 2) : IsUnitary (isolatedBathFamily i) :=
  isUnitary_one

noncomputable def isolatedBathState : DensityState (Fin 1) :=
  DensityState.maxMixed (Fin 1)

/-- Coherent isolated 1-Friend protocol achieves Tsirelson's bound `2√2 > 2`. -/
theorem oneFriend_isolated_violates_lf :
    oneFriendQuantumCHSH isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState =
      2 * Real.sqrt 2 ∧
    (2 : ℝ) < oneFriendQuantumCHSH isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState := by
  have hc : decoherenceFactor isolatedBathFamily isolatedBathState 0 1 = 1 := by
    simp [decoherenceFactor, isolatedBathFamily, isolatedBathState, DensityState.maxMixed]
  have hchsh : oneFriendQuantumCHSH isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState =
      2 * Real.sqrt 2 := by
    rw [oneFriend_quantum_chsh_exact, hc]
    norm_num
    ring
  refine ⟨hchsh, ?_⟩
  rw [hchsh]
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [sqrt_two_sq, sqrt_two_pos]
  linarith

/-- **Physical No-Go (`oneFriend_quantum_refutes_lf`):**
No `OneFriendModel` (`AOE + LocalAgency`) can reproduce the observable Born probabilities
`oneFriendQuantumProb` of the isolated 1-Friend Wigner protocol. -/
theorem oneFriend_quantum_refutes_lf (m : OneFriendModel)
    (hmatch : ∀ x y a b,
      (∑ c : Bool, m.prob x y a b c) =
        oneFriendQuantumProb isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState x y a b) :
    False := by
  have hcorr (x y : Fin 2) :
      m.corr x y =
        oneFriendQuantumCorr isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState x y := by
    rw [← oneFriendQuantumProb_corr_eq]
    unfold OneFriendModel.corr
    calc
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob x y a b c * (outcomeSign a * outcomeSign b)
          = ∑ a : Bool, ∑ b : Bool, (∑ c : Bool, m.prob x y a b c) * (outcomeSign a * outcomeSign b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hmatch x y a b]
  have hmchsh : m.chsh =
      oneFriendQuantumCHSH isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState := by
    unfold OneFriendModel.chsh oneFriendQuantumCHSH
    rw [hcorr 0 0, hcorr 0 1, hcorr 1 0, hcorr 1 1]
  have hle := (abs_le.mp (oneFriend_lf_chsh_le_two m)).2
  linarith [oneFriend_isolated_violates_lf.2, hmchsh]

/-- Exact 1-Friend critical coherence threshold `η_c = √2 - 1`. -/
theorem oneFriend_lf_violation_threshold (η : ℝ) :
    2 < Real.sqrt 2 * (1 + η) ↔ Real.sqrt 2 - 1 < η := by
  have hpos : 0 < Real.sqrt 2 := sqrt_two_pos
  have hsq : Real.sqrt 2 * (1 + (Real.sqrt 2 - 1)) = 2 := by
    nlinarith [sqrt_two_sq]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- **Englert–Local-Friendliness Broadcastability Wall (`oneFriend_englert_broadcastability_restores_lf`):**
Joining `InevitableLaws.englert_wave_particle_inequality` (`V² + D² ≤ 1`), whenever the friend's
memory leaks distinguishability `D ≥ √(2√2 - 2)` into the environment, `|S_1F| ≤ 2` is restored. -/
theorem oneFriend_englert_broadcastability_restores_lf {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (hD : Real.sqrt (2 * Real.sqrt 2 - 2) ≤ pathDistinguishability V hV ω) :
    |oneFriendQuantumCHSH V hV ω| ≤ 2 := by
  have h0 : 0 ≤ 2 * Real.sqrt 2 - 2 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
  have hD0 : 0 ≤ Real.sqrt (2 * Real.sqrt 2 - 2) := Real.sqrt_nonneg _
  have hDsq : 2 * Real.sqrt 2 - 2 ≤ pathDistinguishability V hV ω ^ 2 := by
    have hmul := mul_self_le_mul_self hD0 hD
    rw [Real.mul_self_sqrt h0, ← sq] at hmul
    exact hmul
  have heng := englert_wave_particle_inequality V hV ω
  have hVsq : fringeVisibility V ω ^ 2 ≤ (Real.sqrt 2 - 1) ^ 2 := by
    nlinarith [sqrt_two_sq]
  have hVnonneg : 0 ≤ fringeVisibility V ω := norm_nonneg _
  have hrhs : 0 ≤ Real.sqrt 2 - 1 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
  have hVle : fringeVisibility V ω ≤ Real.sqrt 2 - 1 := by
    nlinarith [hVsq]
  have hchsh := oneFriend_quantum_chsh_le_visibility V hV ω
  have hbound : Real.sqrt 2 * (1 + fringeVisibility V ω) ≤ 2 := by
    nlinarith [sqrt_two_sq, sqrt_two_pos]
  exact hchsh.trans hbound

/-- Both fixed-setting CHSH signs (`S_1F` for `c₀₁ = +1` and `S'_1F` for `c₀₁ = -1`) are closed at
or below the Local-Friendliness threshold `2` once bath distinguishability reaches `√(2√2 - 2)`. -/
theorem oneFriend_englert_closes_both_chsh {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (hD : Real.sqrt (2 * Real.sqrt 2 - 2) ≤ pathDistinguishability V hV ω) :
    |oneFriendQuantumCHSH V hV ω| ≤ 2 ∧ |oneFriendQuantumCHSHAlt V hV ω| ≤ 2 := by
  have hS := oneFriend_englert_broadcastability_restores_lf V hV ω hD
  have h0 : 0 ≤ 2 * Real.sqrt 2 - 2 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
  have hD0 : 0 ≤ Real.sqrt (2 * Real.sqrt 2 - 2) := Real.sqrt_nonneg _
  have hDsq : 2 * Real.sqrt 2 - 2 ≤ pathDistinguishability V hV ω ^ 2 := by
    have hmul := mul_self_le_mul_self hD0 hD
    rw [Real.mul_self_sqrt h0, ← sq] at hmul
    exact hmul
  have heng := englert_wave_particle_inequality V hV ω
  have hVsq : fringeVisibility V ω ^ 2 ≤ (Real.sqrt 2 - 1) ^ 2 := by
    nlinarith [sqrt_two_sq]
  have hVnonneg : 0 ≤ fringeVisibility V ω := norm_nonneg _
  have hrhs : 0 ≤ Real.sqrt 2 - 1 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
  have hVle : fringeVisibility V ω ≤ Real.sqrt 2 - 1 := by
    nlinarith [hVsq]
  have halt := oneFriend_quantum_chsh_alt_le_visibility V hV ω
  have hbound : Real.sqrt 2 * (1 + fringeVisibility V ω) ≤ 2 := by
    nlinarith [sqrt_two_sq, sqrt_two_pos]
  exact ⟨hS, halt.trans hbound⟩

/-! ## Section 4: Two-Friend Decoherence Phase Law & `CFP1` Biased-Bath Separation -/

/-- Matrix coefficients `c = √((2 + √2)/4)` and `s = √((2 - √2)/4)` for the `π/8` Bob rotation
diagonalizing `chshB₀ = (Z + X)/√2` and `chshB₁ = (Z - X)/√2`. -/
noncomputable def rotCosPi8 : ℝ := Real.sqrt ((2 + Real.sqrt 2) / 4)
noncomputable def rotSinPi8 : ℝ := Real.sqrt ((2 - Real.sqrt 2) / 4)

theorem rotCosPi8_sq : rotCosPi8 ^ 2 = (2 + Real.sqrt 2) / 4 := by
  unfold rotCosPi8
  exact Real.sq_sqrt (by positivity)

theorem rotSinPi8_sq : rotSinPi8 ^ 2 = (2 - Real.sqrt 2) / 4 := by
  unfold rotSinPi8
  have hle : Real.sqrt 2 ≤ 2 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
  exact Real.sq_sqrt (by linarith)

theorem rotCos_mul_rotSin : 2 * rotCosPi8 * rotSinPi8 = 1 / Real.sqrt 2 := by
  have hpos1 : 0 ≤ rotCosPi8 := Real.sqrt_nonneg _
  have hpos2 : 0 ≤ rotSinPi8 := Real.sqrt_nonneg _
  have hsq : (2 * rotCosPi8 * rotSinPi8) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    calc
      (2 * rotCosPi8 * rotSinPi8) ^ 2 = 4 * (rotCosPi8 ^ 2 * rotSinPi8 ^ 2) := by ring
      _ = 4 * (((2 + Real.sqrt 2) / 4) * ((2 - Real.sqrt 2) / 4)) := by
        rw [rotCosPi8_sq, rotSinPi8_sq]
      _ = (4 - (Real.sqrt 2) ^ 2) / 4 := by ring
      _ = 1 / 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      _ = (1 / Real.sqrt 2) ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hposL : 0 ≤ 2 * rotCosPi8 * rotSinPi8 := by positivity
  have hposR : 0 ≤ 1 / Real.sqrt 2 := by positivity
  nlinarith

/-- Symmetric unitary rotating `Z ↦ B₀` and `X ↦ B₁`. -/
noncomputable def bobBasisRot : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(rotCosPi8 : ℂ), (rotSinPi8 : ℂ); (rotSinPi8 : ℂ), -(rotCosPi8 : ℂ)]

theorem bobBasisRot_isHermitian : IsHermitian bobBasisRot := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bobBasisRot, Matrix.conjTranspose_apply]

theorem bobBasisRot_sq : bobBasisRot * bobBasisRot = 1 := by
  have hcs : rotCosPi8 ^ 2 + rotSinPi8 ^ 2 = 1 := by
    rw [rotCosPi8_sq, rotSinPi8_sq]; ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp [bobBasisRot, Matrix.mul_apply, Fin.sum_univ_two]
    norm_cast
    linarith [hcs]
  · simp [bobBasisRot, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [bobBasisRot, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [bobBasisRot, Matrix.mul_apply, Fin.sum_univ_two]
    norm_cast
    linarith [hcs]

theorem bobBasisRot_isUnitary : IsUnitary bobBasisRot :=
  ⟨by rw [bobBasisRot_isHermitian.eq, bobBasisRot_sq],
   by rw [bobBasisRot_isHermitian.eq, bobBasisRot_sq]⟩

theorem rotCosPi8_sq_sub_sin_sq : rotCosPi8 ^ 2 - rotSinPi8 ^ 2 = 1 / Real.sqrt 2 := by
  rw [rotCosPi8_sq, rotSinPi8_sq]
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  field_simp
  nlinarith [sqrt_two_sq]

theorem bobBasisRot_conj_Z_eq_B0 :
    bobBasisRot * bellPauliZ * bobBasisRotᴴ = chshB₀ := by
  have hinv_eq : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
    have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
    field_simp
    exact sqrt_two_pow_sq.symm
  have hdiff_half : rotCosPi8 * rotCosPi8 - rotSinPi8 * rotSinPi8 = Real.sqrt 2 / 2 := by
    rw [← sq, ← sq, rotCosPi8_sq_sub_sin_sq, hinv_eq]
  have hcs2_half : 2 * rotCosPi8 * rotSinPi8 = Real.sqrt 2 / 2 := by
    rw [rotCos_mul_rotSin, hinv_eq]
  rw [bobBasisRot_isHermitian.eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bobBasisRot, bellPauliZ, chshB₀, bellPauliX, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> linarith [hdiff_half, hcs2_half]

theorem bobBasisRot_conj_X_eq_B1 :
    bobBasisRot * bellPauliX * bobBasisRotᴴ = chshB₁ := by
  have hinv_eq : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
    have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
    field_simp
    exact sqrt_two_pow_sq.symm
  have hdiff_half : rotCosPi8 * rotCosPi8 - rotSinPi8 * rotSinPi8 = Real.sqrt 2 / 2 := by
    rw [← sq, ← sq, rotCosPi8_sq_sub_sin_sq, hinv_eq]
  have hcs2_half : 2 * rotCosPi8 * rotSinPi8 = Real.sqrt 2 / 2 := by
    rw [rotCos_mul_rotSin, hinv_eq]
  rw [bobBasisRot_isHermitian.eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bobBasisRot, bellPauliZ, chshB₁, bellPauliX, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> linarith [hdiff_half, hcs2_half]

/-- 4-qubit coherent state `|Ψ_2F⟩` on `(S₁, C) × (S₂, D)` after Charlie couples in `Z` and
Debbie couples in `B₀ = bobBasisRot * Z * bobBasisRotᴴ`. -/
noncomputable def twoFriendCoherentKet : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ
  | ((i, c), (j, d)) =>
      if i = c ∧ j = d then ((1 / Real.sqrt 2 : ℝ) : ℂ) * bobBasisRot i j else 0

theorem twoFriendCoherentKet_norm :
    star twoFriendCoherentKet ⬝ᵥ twoFriendCoherentKet = 1 := by
  have hcs : rotCosPi8 ^ 2 + rotSinPi8 ^ 2 = 1 := by
    rw [rotCosPi8_sq, rotSinPi8_sq]; ring
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, sqrt_two_pow_sq]; norm_num
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    twoFriendCoherentKet, bobBasisRot]
  norm_num [inv_sqrt_two_sq_complex]
  calc
    _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * (rotCosPi8 : ℂ) ^ 2 * 2 +
          ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * (rotSinPi8 : ℂ) ^ 2 * 2 := by ring
    _ = (1 / 2 : ℂ) * (rotCosPi8 : ℂ) ^ 2 * 2 + (1 / 2 : ℂ) * (rotSinPi8 : ℂ) ^ 2 * 2 := by
          rw [hinv]
    _ = (rotCosPi8 : ℂ) ^ 2 + (rotSinPi8 : ℂ) ^ 2 := by ring
    _ = 1 := by norm_cast

/-- Pure 4-qubit coherent state density matrix `|Ψ_2F⟩⟨Ψ_2F|` on `(S₁, C) × (S₂, D)`. -/
noncomputable def twoFriendCoherentState :
    DensityState ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  DensityState.pure twoFriendCoherentKet twoFriendCoherentKet_norm

/-- Helper: tensor product of two unitary matrices is unitary. -/
theorem kronecker_isUnitary {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    {U : Matrix a a ℂ} {V : Matrix b b ℂ} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U ⊗ₖ V) := by
  have hct : (U ⊗ₖ V)ᴴ = Uᴴ ⊗ₖ Vᴴ := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Matrix.conjTranspose_apply]
  constructor
  · rw [hct, ← Matrix.mul_kronecker_mul, hU.1, hV.1, Matrix.one_kronecker_one]
  · rw [hct, ← Matrix.mul_kronecker_mul, hU.2, hV.2, Matrix.one_kronecker_one]

/-- Joint 2-wing controlled environment unitary coupling `C` to `eA` via `V_A` and `D` to `eB`
via `V_B`, built directly from `CausalFlowPhysics.pointerControlledUnitary`. -/
def twoFriendBathUnitary {eA eB : Type*}
    (V_A : Fin 2 → Matrix eA eA ℂ) (V_B : Fin 2 → Matrix eB eB ℂ) :
    Matrix (((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) × (eA × eB))
           (((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) × (eA × eB)) ℂ :=
  pointerControlledUnitary (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => V_A p.1.2 ⊗ₖ V_B p.2.2)

theorem twoFriendBathUnitary_isUnitary {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (hVA : ∀ i, IsUnitary (V_A i))
    (V_B : Fin 2 → Matrix eB eB ℂ) (hVB : ∀ i, IsUnitary (V_B i)) :
    IsUnitary (twoFriendBathUnitary V_A V_B) :=
  pointerControlledUnitary_isUnitary
    (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => V_A p.1.2 ⊗ₖ V_B p.2.2)
    (fun p => kronecker_isUnitary (hVA p.1.2) (hVB p.2.2))

/-- Reduced 4-qubit `DensityState` after both friends couple to `(V_A, ω_A)` and `(V_B, ω_B)`. -/
noncomputable def twoFriendDephasedState {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (hVA : ∀ i, IsUnitary (V_A i)) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (hVB : ∀ i, IsUnitary (V_B i)) (ω_B : DensityState eB) :
    DensityState ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  (stinespringLocalChannel (twoFriendBathUnitary V_A V_B)
    (twoFriendBathUnitary_isUnitary V_A hVA V_B hVB).1
    (DensityState.kronecker ω_A ω_B)).applyDensity twoFriendCoherentState

/-- Post-decoherence 4-qubit density matrix of the 2-Friend protocol with independent baths
`(V_A, ω_A)` on Charlie (`c`) and `(V_B, ω_B)` on Debbie (`d`). -/
noncomputable def twoFriendDephasedMat {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (ω_B : DensityState eB) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun p q =>
    decoherenceFactor V_A ω_A p.1.2 q.1.2 * decoherenceFactor V_B ω_B p.2.2 q.2.2 *
      (twoFriendCoherentKet p * star (twoFriendCoherentKet q))

/-- The Stinespring reduced 4-qubit density matrix equals `twoFriendDephasedMat` identically. -/
theorem twoFriendDephasedState_mat_eq {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (hVA : ∀ i, IsUnitary (V_A i)) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (hVB : ∀ i, IsUnitary (V_B i)) (ω_B : DensityState eB) :
    (twoFriendDephasedState V_A hVA ω_A V_B hVB ω_B).mat =
      twoFriendDephasedMat V_A ω_A V_B ω_B := by
  ext p q
  have hlaw := pointer_decoherence_entry_law
    (fun r : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => V_A r.1.2 ⊗ₖ V_B r.2.2)
    (fun r => kronecker_isUnitary (hVA r.1.2) (hVB r.2.2))
    (DensityState.kronecker ω_A ω_B) twoFriendCoherentState.mat p q
  change (stinespringLocalChannel (twoFriendBathUnitary V_A V_B)
      (twoFriendBathUnitary_isUnitary V_A hVA V_B hVB).1
      (DensityState.kronecker ω_A ω_B)).apply twoFriendCoherentState.mat p q =
    twoFriendDephasedMat V_A ω_A V_B ω_B p q
  have hlaw' : (stinespringLocalChannel (twoFriendBathUnitary V_A V_B)
      (twoFriendBathUnitary_isUnitary V_A hVA V_B hVB).1
      (DensityState.kronecker ω_A ω_B)).apply twoFriendCoherentState.mat p q =
      decoherenceFactor (fun r : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => V_A r.1.2 ⊗ₖ V_B r.2.2)
        (DensityState.kronecker ω_A ω_B) p q * twoFriendCoherentState.mat p q := hlaw
  rw [hlaw']
  unfold twoFriendDephasedMat decoherenceFactor
  simp only [Matrix.of_apply, twoFriendCoherentState, DensityState.pure, Matrix.vecMulVec_apply,
    Pi.star_apply]
  congr 1
  have hct : (V_A q.1.2 ⊗ₖ V_B q.2.2)ᴴ = (V_A q.1.2)ᴴ ⊗ₖ (V_B q.2.2)ᴴ := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Matrix.conjTranspose_apply]
  change (((V_A q.1.2 ⊗ₖ V_B q.2.2)ᴴ * (V_A p.1.2 ⊗ₖ V_B p.2.2) *
      (ω_A.mat ⊗ₖ ω_B.mat)).trace) =
    ((V_A q.1.2)ᴴ * V_A p.1.2 * ω_A.mat).trace * ((V_B q.2.2)ᴴ * V_B p.2.2 * ω_B.mat).trace
  rw [hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.kronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

/-- Superobserver observables in the 2-Friend protocol: `x = 0` reads `Z_C`, `x = 1` reverses
`CNOT_{S₁→C}` and reads `X_{S₁}`; `y = 0` reads `Z_D`, `y = 1` reverses `CNOT_{S₂→D}` and reads `X`
in the rotated `B₁` basis. -/
noncomputable def twoFriendQuantumCorr {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (ω_B : DensityState eB)
    (x y : Fin 2) : ℝ :=
  ((oneFriendAliceObs x ⊗ₖ oneFriendAliceObs y) *
    twoFriendDephasedMat V_A ω_A V_B ω_B).trace.re

noncomputable def twoFriendQuantumCHSH {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (ω_B : DensityState eB) : ℝ :=
  twoFriendQuantumCorr V_A ω_A V_B ω_B 0 0 + twoFriendQuantumCorr V_A ω_A V_B ω_B 0 1 +
    twoFriendQuantumCorr V_A ω_A V_B ω_B 1 0 - twoFriendQuantumCorr V_A ω_A V_B ω_B 1 1

theorem twoFriendQuantumCorr_00 {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (hVA : ∀ i, IsUnitary (V_A i)) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (hVB : ∀ i, IsUnitary (V_B i)) (ω_B : DensityState eB) :
    twoFriendQuantumCorr V_A ω_A V_B ω_B 0 0 = 1 / Real.sqrt 2 := by
  have hdA0 := decoherenceFactor_diag V_A hVA ω_A 0
  have hdA1 := decoherenceFactor_diag V_A hVA ω_A 1
  have hdB0 := decoherenceFactor_diag V_B hVB ω_B 0
  have hdB1 := decoherenceFactor_diag V_B hVB ω_B 1
  unfold twoFriendQuantumCorr twoFriendDephasedMat
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.of_apply, oneFriendAliceObs, Matrix.kronecker_apply, bellPauliZ, Matrix.one_apply,
    twoFriendCoherentKet, bobBasisRot, hdA0, hdA1, hdB0, hdB1]
  norm_num [inv_sqrt_two_sq_complex]
  calc
    _ = Real.sqrt 2 ^ 2 / 2 * (rotCosPi8 ^ 2 - rotSinPi8 ^ 2) := by ring
    _ = 2 / 2 * (1 / Real.sqrt 2) := by rw [sqrt_two_pow_sq, rotCosPi8_sq_sub_sin_sq]
    _ = (Real.sqrt 2)⁻¹ := by simp [one_div]

theorem twoFriendQuantumCorr_01 {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (hVA : ∀ i, IsUnitary (V_A i)) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (ω_B : DensityState eB) :
    twoFriendQuantumCorr V_A ω_A V_B ω_B 0 1 = (decoherenceFactor V_B ω_B 0 1).re / Real.sqrt 2 := by
  have hdA0 := decoherenceFactor_diag V_A hVA ω_A 0
  have hdA1 := decoherenceFactor_diag V_A hVA ω_A 1
  have hcB10 : decoherenceFactor V_B ω_B 1 0 = star (decoherenceFactor V_B ω_B 0 1) :=
    decoherenceFactor_conj_symm V_B ω_B 0 1
  unfold twoFriendQuantumCorr twoFriendDephasedMat
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.of_apply, oneFriendAliceObs, cnotUnitary, pointerControlledUnitary, cnotFamily,
    Matrix.kronecker_apply, bellPauliZ, bellPauliX, Matrix.one_apply, Matrix.conjTranspose_apply,
    twoFriendCoherentKet, bobBasisRot, hdA0, hdA1, hcB10]
  norm_num [inv_sqrt_two_sq_complex]
  calc
    _ = (Real.sqrt 2 ^ 2 / 2) * (2 * rotCosPi8 * rotSinPi8) *
          (decoherenceFactor V_B ω_B 0 1).re := by ring
    _ = (2 / 2) * (1 / Real.sqrt 2) * (decoherenceFactor V_B ω_B 0 1).re := by
          rw [sqrt_two_pow_sq, rotCos_mul_rotSin]
    _ = (decoherenceFactor V_B ω_B 0 1).re / Real.sqrt 2 := by ring

theorem twoFriendQuantumCorr_10 {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (hVB : ∀ i, IsUnitary (V_B i)) (ω_B : DensityState eB) :
    twoFriendQuantumCorr V_A ω_A V_B ω_B 1 0 = (decoherenceFactor V_A ω_A 0 1).re / Real.sqrt 2 := by
  have hdB0 := decoherenceFactor_diag V_B hVB ω_B 0
  have hdB1 := decoherenceFactor_diag V_B hVB ω_B 1
  have hcA10 : decoherenceFactor V_A ω_A 1 0 = star (decoherenceFactor V_A ω_A 0 1) :=
    decoherenceFactor_conj_symm V_A ω_A 0 1
  unfold twoFriendQuantumCorr twoFriendDephasedMat
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.of_apply, oneFriendAliceObs, cnotUnitary, pointerControlledUnitary, cnotFamily,
    Matrix.kronecker_apply, bellPauliZ, bellPauliX, Matrix.one_apply, Matrix.conjTranspose_apply,
    twoFriendCoherentKet, bobBasisRot, hdB0, hdB1, hcA10]
  norm_num [inv_sqrt_two_sq_complex]
  calc
    _ = (Real.sqrt 2 ^ 2 / 2) * (2 * rotCosPi8 * rotSinPi8) *
          (decoherenceFactor V_A ω_A 0 1).re := by ring
    _ = (2 / 2) * (1 / Real.sqrt 2) * (decoherenceFactor V_A ω_A 0 1).re := by
          rw [sqrt_two_pow_sq, rotCos_mul_rotSin]
    _ = (decoherenceFactor V_A ω_A 0 1).re / Real.sqrt 2 := by ring

theorem twoFriendQuantumCorr_11 {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (ω_B : DensityState eB) :
    twoFriendQuantumCorr V_A ω_A V_B ω_B 1 1 =
      -(decoherenceFactor V_A ω_A 0 1).re * (decoherenceFactor V_B ω_B 0 1).re / Real.sqrt 2 +
        (decoherenceFactor V_A ω_A 0 1).im * (decoherenceFactor V_B ω_B 0 1).im := by
  have hcA10 : decoherenceFactor V_A ω_A 1 0 = star (decoherenceFactor V_A ω_A 0 1) :=
    decoherenceFactor_conj_symm V_A ω_A 0 1
  have hcB10 : decoherenceFactor V_B ω_B 1 0 = star (decoherenceFactor V_B ω_B 0 1) :=
    decoherenceFactor_conj_symm V_B ω_B 0 1
  have hcs : rotCosPi8 ^ 2 + rotSinPi8 ^ 2 = 1 := by
    rw [rotCosPi8_sq, rotSinPi8_sq]; ring
  have hdiff := rotCosPi8_sq_sub_sin_sq
  unfold twoFriendQuantumCorr twoFriendDephasedMat
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.of_apply, oneFriendAliceObs, cnotUnitary, pointerControlledUnitary, cnotFamily,
    Matrix.kronecker_apply, bellPauliX, Matrix.one_apply, Matrix.conjTranspose_apply,
    twoFriendCoherentKet, bobBasisRot, hcA10, hcB10]
  norm_num [inv_sqrt_two_sq_complex]
  calc
    _ = -((decoherenceFactor V_A ω_A 0 1).re * (decoherenceFactor V_B ω_B 0 1).re) *
            ((Real.sqrt 2 ^ 2 * (rotCosPi8 ^ 2 - rotSinPi8 ^ 2)) / 2) +
          (decoherenceFactor V_A ω_A 0 1).im * (decoherenceFactor V_B ω_B 0 1).im *
            ((Real.sqrt 2 ^ 2 * (rotCosPi8 ^ 2 + rotSinPi8 ^ 2)) / 2) := by
          have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
          field_simp
          ring
    _ = _ := by
          rw [sqrt_two_pow_sq, hdiff, hcs]
          ring

/-- **Exact 2-Friend Decoherence Phase Law (`twoFriend_quantum_chsh_exact`):**
For general complex baths `(V_A, ω_A)` and `(V_B, ω_B)`, the 2-Friend CHSH score is
`((1 + cA.re) * (1 + cB.re)) / √2 - cA.im * cB.im`. -/
theorem twoFriend_quantum_chsh_exact {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (hVA : ∀ i, IsUnitary (V_A i)) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (hVB : ∀ i, IsUnitary (V_B i)) (ω_B : DensityState eB) :
    twoFriendQuantumCHSH V_A ω_A V_B ω_B =
      (1 + (decoherenceFactor V_A ω_A 0 1).re) * (1 + (decoherenceFactor V_B ω_B 0 1).re) /
        Real.sqrt 2 -
      (decoherenceFactor V_A ω_A 0 1).im * (decoherenceFactor V_B ω_B 0 1).im := by
  unfold twoFriendQuantumCHSH
  rw [twoFriendQuantumCorr_00 V_A hVA ω_A V_B hVB ω_B,
    twoFriendQuantumCorr_01 V_A hVA ω_A V_B ω_B,
    twoFriendQuantumCorr_10 V_A ω_A V_B hVB ω_B,
    twoFriendQuantumCorr_11 V_A ω_A V_B ω_B]
  ring

/-- When either bath overlap is real (e.g. diagonal baths), the 2-Friend CHSH formula simplifies to
`(1 + η_A) * (1 + η_B) / √2`. -/
theorem twoFriend_quantum_chsh_real {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (hVA : ∀ i, IsUnitary (V_A i)) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (hVB : ∀ i, IsUnitary (V_B i)) (ω_B : DensityState eB)
    (hreal : (decoherenceFactor V_A ω_A 0 1).im = 0 ∨ (decoherenceFactor V_B ω_B 0 1).im = 0) :
    twoFriendQuantumCHSH V_A ω_A V_B ω_B =
      (1 + (decoherenceFactor V_A ω_A 0 1).re) * (1 + (decoherenceFactor V_B ω_B 0 1).re) /
        Real.sqrt 2 := by
  rw [twoFriend_quantum_chsh_exact V_A hVA ω_A V_B hVB ω_B]
  rcases hreal with hA | hB
  · simp [hA]
  · simp [hB]

/-- Isolated 2-Friend protocol attains Tsirelson's bound `2√2 > 2`. -/
theorem twoFriend_isolated_violates_lf :
    twoFriendQuantumCHSH isolatedBathFamily isolatedBathState
      isolatedBathFamily isolatedBathState = 2 * Real.sqrt 2 ∧
    (2 : ℝ) < twoFriendQuantumCHSH isolatedBathFamily isolatedBathState
      isolatedBathFamily isolatedBathState := by
  have hc : decoherenceFactor isolatedBathFamily isolatedBathState 0 1 = 1 := by
    simp [decoherenceFactor, isolatedBathFamily, isolatedBathState, DensityState.maxMixed]
  have heq : twoFriendQuantumCHSH isolatedBathFamily isolatedBathState
      isolatedBathFamily isolatedBathState = 2 * Real.sqrt 2 := by
    rw [twoFriend_quantum_chsh_exact isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState
      isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState, hc]
    simp only [Complex.one_re, Complex.one_im]
    have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
    field_simp
    rw [sqrt_two_pow_sq]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
  linarith

/-- Polynomial characterization of the symmetric 2-Friend threshold:
`(1 + η)^2 / √2 > 2 ↔ (1 + η)^4 > 8`. -/
theorem twoFriend_symmetric_threshold (η : ℝ) :
    2 < (1 + η) ^ 2 / Real.sqrt 2 ↔ 8 < (1 + η) ^ 4 := by
  have hpos : 0 < Real.sqrt 2 := sqrt_two_pos
  have h1 : 2 < (1 + η) ^ 2 / Real.sqrt 2 ↔ 2 * Real.sqrt 2 < (1 + η) ^ 2 := by
    rw [lt_div_iff₀ hpos]
  rw [h1]
  have hnonneg : 0 ≤ (1 + η) ^ 2 := sq_nonneg _
  have h2pos : 0 < 2 * Real.sqrt 2 := by positivity
  constructor
  · intro h
    have hm := mul_self_lt_mul_self h2pos.le h
    calc
      8 = (2 * Real.sqrt 2) * (2 * Real.sqrt 2) := by
        nlinarith [sqrt_two_sq]
      _ < (1 + η) ^ 2 * (1 + η) ^ 2 := hm
      _ = (1 + η) ^ 4 := by ring
  · intro h
    by_contra hle
    have hle' : (1 + η) ^ 2 ≤ 2 * Real.sqrt 2 := le_of_not_gt hle
    have hm := mul_self_le_mul_self hnonneg hle'
    have h8 : (1 + η) ^ 4 ≤ 8 := by
      calc
        (1 + η) ^ 4 = (1 + η) ^ 2 * (1 + η) ^ 2 := by ring
        _ ≤ (2 * Real.sqrt 2) * (2 * Real.sqrt 2) := hm
        _ = 8 := by nlinarith [sqrt_two_sq]
    linarith

/-- Born probability table of the 2-Friend quantum protocol with baths `(V_A, ω_A)` and `(V_B, ω_B)`. -/
noncomputable def twoFriendQuantumProb {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (ω_B : DensityState eB)
    (x y : Fin 2) (a b : Bool) : ℝ :=
  ((involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
    involutionOutcomeProj (oneFriendAliceObs y) b) *
    twoFriendDephasedMat V_A ω_A V_B ω_B).trace.re

theorem twoFriendQuantumProb_nonneg {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (hVA : ∀ i, IsUnitary (V_A i)) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (hVB : ∀ i, IsUnitary (V_B i)) (ω_B : DensityState eB)
    (x y : Fin 2) (a b : Bool) :
    0 ≤ twoFriendQuantumProb V_A ω_A V_B ω_B x y a b := by
  unfold twoFriendQuantumProb
  rw [← twoFriendDephasedState_mat_eq V_A hVA ω_A V_B hVB ω_B]
  have hpa := involutionOutcomeProj_psd (oneFriendAliceObs x) (oneFriendAliceObs_involution x) a
  have hpb := involutionOutcomeProj_psd (oneFriendAliceObs y) (oneFriendAliceObs_involution y) b
  exact (hpa.kronecker hpb).trace_mul_nonneg
    (twoFriendDephasedState V_A hVA ω_A V_B hVB ω_B).psd

theorem twoFriendQuantumProb_sum_one {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (hVA : ∀ i, IsUnitary (V_A i)) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (hVB : ∀ i, IsUnitary (V_B i)) (ω_B : DensityState eB)
    (x y : Fin 2) :
    (∑ a : Bool, ∑ b : Bool, twoFriendQuantumProb V_A ω_A V_B ω_B x y a b) = 1 := by
  have h1 :
      ∑ a : Bool, ∑ b : Bool,
        involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
          involutionOutcomeProj (oneFriendAliceObs y) b =
      (1 : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
        ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) := by
    ext ⟨p, q⟩ ⟨r, s⟩
    simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.kronecker_apply,
      involutionOutcomeProj, outcomeSign, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hp : p = r <;> by_cases hq : q = s <;> simp [hp, hq] <;> ring
  unfold twoFriendQuantumProb
  rw [← twoFriendDephasedState_mat_eq V_A hVA ω_A V_B hVB ω_B]
  simp_rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, h1, Matrix.one_mul]
  exact (twoFriendDephasedState V_A hVA ω_A V_B hVB ω_B).trace_re

/-- Stinespring reduced-state CHSH identity joining `twoFriendDephasedState` directly to
`twoFriend_quantum_chsh_exact`. -/
theorem twoFriendDephasedState_quantum_chsh_exact {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (hVA : ∀ i, IsUnitary (V_A i)) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (hVB : ∀ i, IsUnitary (V_B i)) (ω_B : DensityState eB) :
    ((oneFriendAliceObs 0 ⊗ₖ oneFriendAliceObs 0) *
        (twoFriendDephasedState V_A hVA ω_A V_B hVB ω_B).mat).trace.re +
      ((oneFriendAliceObs 0 ⊗ₖ oneFriendAliceObs 1) *
        (twoFriendDephasedState V_A hVA ω_A V_B hVB ω_B).mat).trace.re +
      ((oneFriendAliceObs 1 ⊗ₖ oneFriendAliceObs 0) *
        (twoFriendDephasedState V_A hVA ω_A V_B hVB ω_B).mat).trace.re -
      ((oneFriendAliceObs 1 ⊗ₖ oneFriendAliceObs 1) *
        (twoFriendDephasedState V_A hVA ω_A V_B hVB ω_B).mat).trace.re =
      (1 + (decoherenceFactor V_A ω_A 0 1).re) * (1 + (decoherenceFactor V_B ω_B 0 1).re) /
        Real.sqrt 2 -
      (decoherenceFactor V_A ω_A 0 1).im * (decoherenceFactor V_B ω_B 0 1).im := by
  simp only [twoFriendDephasedState_mat_eq]
  exact twoFriend_quantum_chsh_exact V_A hVA ω_A V_B hVB ω_B

theorem twoFriendQuantumProb_corr_eq {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (ω_B : DensityState eB)
    (x y : Fin 2) :
    (∑ a : Bool, ∑ b : Bool,
      twoFriendQuantumProb V_A ω_A V_B ω_B x y a b * (outcomeSign a * outcomeSign b)) =
      twoFriendQuantumCorr V_A ω_A V_B ω_B x y := by
  have hobs :
      ∑ a : Bool, ∑ b : Bool,
        ((outcomeSign a * outcomeSign b : ℝ) : ℂ) •
          (involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
            involutionOutcomeProj (oneFriendAliceObs y) b) =
      oneFriendAliceObs x ⊗ₖ oneFriendAliceObs y := by
    ext ⟨p, q⟩ ⟨r, s⟩
    simp [involutionOutcomeProj, outcomeSign]
    ring
  calc
    ∑ a : Bool, ∑ b : Bool,
        twoFriendQuantumProb V_A ω_A V_B ω_B x y a b * (outcomeSign a * outcomeSign b)
        = ∑ a : Bool, ∑ b : Bool,
            (((outcomeSign a * outcomeSign b : ℝ) : ℂ) •
              (involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
                involutionOutcomeProj (oneFriendAliceObs y) b) *
              twoFriendDephasedMat V_A ω_A V_B ω_B).trace.re := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
          rfl
    _ = ((∑ a : Bool, ∑ b : Bool,
            ((outcomeSign a * outcomeSign b : ℝ) : ℂ) •
              (involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
                involutionOutcomeProj (oneFriendAliceObs y) b)) *
          twoFriendDephasedMat V_A ω_A V_B ω_B).trace.re := by
          simp_rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
    _ = twoFriendQuantumCorr V_A ω_A V_B ω_B x y := by
          rw [hobs]
          rfl

/-- **2-Friend Physical No-Go (`twoFriend_quantum_refutes_lf`):**
No `TwoFriendModel` (`AOE + LocalAgency`) can reproduce the observable Born probabilities
`twoFriendQuantumProb` of the isolated 2-Friend Wigner protocol. -/
theorem twoFriend_quantum_refutes_lf (m : TwoFriendModel)
    (hmatch : ∀ x y a b,
      (∑ c : Bool, ∑ d : Bool, m.prob x y a b c d) =
        twoFriendQuantumProb isolatedBathFamily isolatedBathState
          isolatedBathFamily isolatedBathState x y a b) :
    False := by
  have hcorr (x y : Fin 2) :
      m.corr x y =
        twoFriendQuantumCorr isolatedBathFamily isolatedBathState
          isolatedBathFamily isolatedBathState x y := by
    rw [← twoFriendQuantumProb_corr_eq]
    unfold TwoFriendModel.corr
    calc
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
          m.prob x y a b c d * (outcomeSign a * outcomeSign b)
          = ∑ a : Bool, ∑ b : Bool,
              (∑ c : Bool, ∑ d : Bool, m.prob x y a b c d) * (outcomeSign a * outcomeSign b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp_rw [Finset.sum_mul]
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hmatch x y a b]
  have hmchsh : m.chsh =
      twoFriendQuantumCHSH isolatedBathFamily isolatedBathState
        isolatedBathFamily isolatedBathState := by
    unfold TwoFriendModel.chsh twoFriendQuantumCHSH
    rw [hcorr 0 0, hcorr 0 1, hcorr 1 0, hcorr 1 1]
  have hle := (abs_le.mp (twoFriend_lf_chsh_le_two m)).2
  linarith [twoFriend_isolated_violates_lf.2, hmchsh]

/-- **One-Sided Decoherence Kill (`twoFriend_one_sided_full_decoherence_kills_lf`):**
If Charlie's memory undergoes complete orthogonal dephasing (`cA = 0`), then regardless of how
coherent or isolated Debbie's laboratory remains (`hVB`), `|S_2F| ≤ √2 < 2`. -/
theorem twoFriend_one_sided_full_decoherence_kills_lf {eA eB : Type*}
    [Fintype eA] [DecidableEq eA] [Fintype eB] [DecidableEq eB]
    (V_A : Fin 2 → Matrix eA eA ℂ) (hVA : ∀ i, IsUnitary (V_A i)) (ω_A : DensityState eA)
    (V_B : Fin 2 → Matrix eB eB ℂ) (hVB : ∀ i, IsUnitary (V_B i)) (ω_B : DensityState eB)
    (hA0 : decoherenceFactor V_A ω_A 0 1 = 0) :
    |twoFriendQuantumCHSH V_A ω_A V_B ω_B| ≤ Real.sqrt 2 ∧
      |twoFriendQuantumCHSH V_A ω_A V_B ω_B| < 2 := by
  have hBle : ‖decoherenceFactor V_B ω_B 0 1‖ ≤ 1 :=
    (visibility_distinguishability_bounds V_B hVB ω_B).2.1
  have heq : twoFriendQuantumCHSH V_A ω_A V_B ω_B =
      (1 + (decoherenceFactor V_B ω_B 0 1).re) / Real.sqrt 2 := by
    rw [twoFriend_quantum_chsh_exact V_A hVA ω_A V_B hVB ω_B, hA0]
    simp
  have hre : |(decoherenceFactor V_B ω_B 0 1).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans hBle
  have hlo : 0 ≤ 1 + (decoherenceFactor V_B ω_B 0 1).re := by linarith [(abs_le.mp hre).1]
  have hhi : 1 + (decoherenceFactor V_B ω_B 0 1).re ≤ 2 := by linarith [(abs_le.mp hre).2]
  have hle_sqrt2 : |twoFriendQuantumCHSH V_A ω_A V_B ω_B| ≤ Real.sqrt 2 := by
    rw [heq, abs_div, abs_of_nonneg hlo, abs_of_nonneg sqrt_two_pos.le]
    have hdiv : (1 + (decoherenceFactor V_B ω_B 0 1).re) / Real.sqrt 2 ≤ 2 / Real.sqrt 2 :=
      div_le_div_of_nonneg_right hhi sqrt_two_pos.le
    have h2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
      have hne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
      field_simp
      exact sqrt_two_pow_sq.symm
    linarith
  refine ⟨hle_sqrt2, ?_⟩
  have hsqrt2 : Real.sqrt 2 < 2 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
  linarith

/-- **Biased-Bath 1-Friend vs. 2-Friend Separation (`biased_bath_separates_oneFriend_and_twoFriend`):**
Using `CausalFlowPhysics.czFamily` on the `(3/4, 1/4)` biased bath (`cz_partial_decoherence_wall`,
`c₀₁ = 1/2`):
- 1-Friend scores `3√2 / 2 > 2` (still violates Local Friendliness);
- 2-Friend (both wings coupled to `(3/4, 1/4)`) scores `9 / (4√2) < 2` (within the fixed-setting 2-Friend CHSH bound). -/
theorem biased_bath_separates_oneFriend_and_twoFriend :
    let ω := UmegakiDPI.biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)
    oneFriendQuantumCHSH czFamily czFamily_isUnitary ω = 3 * Real.sqrt 2 / 2 ∧
    2 < oneFriendQuantumCHSH czFamily czFamily_isUnitary ω ∧
    twoFriendQuantumCHSH czFamily ω czFamily ω = 9 / (4 * Real.sqrt 2) ∧
    twoFriendQuantumCHSH czFamily ω czFamily ω < 2 := by
  dsimp only
  let ω := UmegakiDPI.biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)
  have hc : decoherenceFactor czFamily ω 0 1 = ((1 / 2 : ℝ) : ℂ) := by
    have h := (czFamily_decoherenceFactor_diag (3 / 4) (by norm_num) (by norm_num)).1
    convert h using 2
    norm_num
  have h1F : oneFriendQuantumCHSH czFamily czFamily_isUnitary ω = 3 * Real.sqrt 2 / 2 := by
    rw [oneFriend_quantum_chsh_exact, hc]
    norm_num
    ring
  have h1F_gt : 2 < oneFriendQuantumCHSH czFamily czFamily_isUnitary ω := by
    rw [h1F]
    have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by
      calc
        (4 : ℝ) ^ 2 = 16 := by norm_num
        _ < 18 := by norm_num
        _ = 9 * 2 := by norm_num
        _ = 9 * (Real.sqrt 2 * Real.sqrt 2) := by rw [sqrt_two_sq]
        _ = (3 * Real.sqrt 2) ^ 2 := by ring
    nlinarith [sqrt_two_pos]
  have h2F : twoFriendQuantumCHSH czFamily ω czFamily ω = 9 / (4 * Real.sqrt 2) := by
    rw [twoFriend_quantum_chsh_exact czFamily czFamily_isUnitary ω czFamily czFamily_isUnitary ω, hc]
    norm_num
    ring
  have h2F_lt : twoFriendQuantumCHSH czFamily ω czFamily ω < 2 := by
    rw [h2F]
    rw [div_lt_iff₀ (by positivity)]
    have hsq : (9 : ℝ) ^ 2 < (8 * Real.sqrt 2) ^ 2 := by
      calc
        (9 : ℝ) ^ 2 = 81 := by norm_num
        _ < 128 := by norm_num
        _ = 64 * 2 := by norm_num
        _ = 64 * (Real.sqrt 2 * Real.sqrt 2) := by rw [sqrt_two_sq]
        _ = (8 * Real.sqrt 2) ^ 2 := by ring
    nlinarith [sqrt_two_pos]
  exact ⟨h1F, h1F_gt, h2F, h2F_lt⟩

/-! ## Section 5: Thermodynamic Reeb–Wolf Accounting Bridge (`CFP1` Join) -/

/-- **Thermodynamic Accounting Bridge (`wigner_reversal_entropy_accounting_bridge`):**
Directly pairs two separate initialized `CausalFlowPhysics` benchmark protocols:
1. Pointer recording (`|+⟩ ⊗ I/2 → CZ`) creates local Reeb–Wolf entropy production
   `Σ = I(S':E') = log 2 > 0` and completely damps coherence (`D = 0`) (`cz_einselection_entropy_and_classicality`).
2. Bell-correlated erasure (`bellPhiPlus → bellDisentangleU`) consumes pre-existing Bell
   mutual information `I(S:E) = 2 log 2` across a unitary transition with `Σ = -log 2 < 0`
   (`past_hypothesis_necessary_bell_countermodel`). -/
theorem wigner_reversal_entropy_accounting_bridge :
    (let ω := DensityState.maxMixed (Fin 2)
     let ρ' := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
       (DensityState.kronecker ketPlusState ω)
     localEntropyProduction ketPlusState (partialTraceB_density ρ') (partialTraceA_density ρ') ω =
       Real.log 2 ∧
     quantumMutualInfo ρ' = Real.log 2 ∧
     0 < localEntropyProduction ketPlusState (partialTraceB_density ρ') (partialTraceA_density ρ') ω) ∧
    (let ρInit := bellPhiPlus
     let ω := DensityState.maxMixed (Fin 2)
     let ρFinal := (unitaryKrausChannel bellDisentangleU bellDisentangleU_isUnitary.1).applyDensity ρInit
     localEntropyProduction (partialTraceB_density ρInit)
       (partialTraceB_density ρFinal) (partialTraceA_density ρFinal) ω = -Real.log 2 ∧
     localEntropyProduction (partialTraceB_density ρInit)
       (partialTraceB_density ρFinal) (partialTraceA_density ρFinal) ω < 0) := by
  have h1 := cz_einselection_entropy_and_classicality
  have h2 := past_hypothesis_necessary_bell_countermodel
  exact ⟨⟨h1.2.2.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2⟩, h2⟩

end MultiObserverNoGo
