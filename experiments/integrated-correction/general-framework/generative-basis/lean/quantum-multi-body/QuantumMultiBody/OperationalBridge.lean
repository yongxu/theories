import QuantumMultiBody.HeisenbergWeyl
import QuantumMultiBody.MultiQubitPauli
import OperationalSpace.Base
import OperationalSpace.Classicality
import OperationalSpace.Models.QuantumL3
import QuantumOperatorLayer.QuantumOperatorBase
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.SubalgebraBoundary
import Becoming.Kernel.Modal

/-!
# Operational & Subalgebra Join (`QuantumMultiBody.OperationalBridge`)

3 December 2026 (Row `SB1`). Joins the harvested `QuantumMultiBody` results (`HeisenbergWeyl`
and `MultiQubitPauli`) directly into the live `OperationalSpace` + `QuantumOperatorLayer` +
`Becoming.Kernel.Modal` map:

1. **Unitary Channels & Exact Operational Base-Distance Isometry:**
   - `unitaryKrausChannel`, `unitaryOperationalChannel`, and `unitary_preserves_baseDist`:
     derives two-sided base-distance preservation directly from `OperationalChannel.baseDist_dpi`,
     instantiated for both Heisenberg–Weyl `phasePointMat` (`heisenbergWeyl_channel_preserves_baseDist`)
     and `n`-qubit `pauliNMat` (`pauliN_channel_preserves_baseDist`).
2. **All-Prime Quantum Measurement Disturbance (`heisenbergWeyl_clock_luders_disturbs_shift_eigenstate`):**
   - For every prime `p` (`[Fact p.Prime]`), lifts computational-basis clock projectors `clockProj p`
     to `QuantumL3.ludersInstrument`, constructs the uniform shift-eigenstate `uniformQuditState p`
     and its rank-1 projector `uniformQuditEffect p`, and proves `¬ InstrumentNonDisturbing`
     in every prime dimension `p` (generalizing `l3_pauliZ_instrument_disturbs`).
3. **Complete Visibility vs. Multi-Qubit Subsystem Commutant Blindness:**
   - `multibody_complete_visibility_vs_subsystem_commutant_blindness`: pairs Schur's trivial commutant
     on prime Heisenberg–Weyl algebras (`heisenbergWeyl_trivial_commutant`) with `(n+1)`-qubit
     disjoint-support commutativity (`pauliN_disjoint_support_commute`), `SubalgebraBoundary`
     commutant drain blindness (`commutant_drain_blind_to_local`), and widening healing
     (`widening_subalgebra_heals_blindness` + `pauliN_span_top`).
4. **Firewall 2 (`quantum_multibody_firewall_not_entails`):**
   - Proves via `Becoming.Kernel.Modal.ParamIndep.cannot_entail` that operator-algebraic
     irreducibility, spanning, and disturbance entail no external normative target.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, contain zero disallowed market words,
and depend only on Lean's three standard axioms via Mathlib.
-/

namespace QuantumMultiBody

open scoped Matrix BigOperators
open OperationalSpace
open OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer
open Becoming

/-! ## Section 1: Unitary Kraus Channels & Base-Distance Isometry -/

/-- Package any left-unitary matrix `U` (`Uᴴ * U = 1`) as a single-Kraus CPTP `KrausChannel`. -/
def unitaryKrausChannel {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) : KrausChannel (Fin 1) n n where
  kraus _ := U
  tp := by simp [hU]

/-- Operational channel on `quantumBaseNormSpace n` induced by `unitaryKrausChannel`. -/
noncomputable def unitaryOperationalChannel {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    OperationalChannel (quantumBaseNormSpace n) (quantumBaseNormSpace n) :=
  krausOperationalChannel (unitaryKrausChannel U hU)

theorem unitaryKrausChannel_inv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (X : Matrix n n ℂ) :
    (unitaryKrausChannel Uᴴ (by simpa using hU2)).apply ((unitaryKrausChannel U hU1).apply X) = X := by
  simp only [KrausChannel.apply, unitaryKrausChannel, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.conjTranspose_conjTranspose]
  calc
    Uᴴ * (U * X * Uᴴ) * U = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = 1 * X * 1 := by rw [hU1]
    _ = X := by simp

/-- **Unitary Base-Distance Isometry (`unitary_preserves_baseDist`):**
Every unitary operational channel preserves `baseDist` (and `traceDist`) identically via two-sided
`OperationalChannel.baseDist_dpi`. -/
theorem unitary_preserves_baseDist {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (ρ σ : DensityState n) :
    (quantumBaseNormSpace n).baseDist
        ((unitaryOperationalChannel U hU.1).applyState (densityToState ρ)).val
        ((unitaryOperationalChannel U hU.1).applyState (densityToState σ)).val =
      (quantumBaseNormSpace n).baseDist (densityToState ρ).val (densityToState σ).val ∧
    traceDist ((unitaryKrausChannel U hU.1).applyDensity ρ)
        ((unitaryKrausChannel U hU.1).applyDensity σ) =
      traceDist ρ σ := by
  let Φ := unitaryOperationalChannel U hU.1
  let Ψ := unitaryOperationalChannel Uᴴ (by simpa using hU.2)
  have hDown : (quantumBaseNormSpace n).baseDist
      (Φ.applyState (densityToState ρ)).val (Φ.applyState (densityToState σ)).val ≤
      (quantumBaseNormSpace n).baseDist (densityToState ρ).val (densityToState σ).val :=
    Φ.baseDist_dpi (densityToState ρ) (densityToState σ)
  have hUp : (quantumBaseNormSpace n).baseDist (densityToState ρ).val (densityToState σ).val ≤
      (quantumBaseNormSpace n).baseDist
        (Φ.applyState (densityToState ρ)).val (Φ.applyState (densityToState σ)).val := by
    have hDpi := Ψ.baseDist_dpi (Φ.applyState (densityToState ρ)) (Φ.applyState (densityToState σ))
    have hρ : Ψ.applyState (Φ.applyState (densityToState ρ)) = densityToState ρ := by
      apply State.ext; apply Subtype.ext
      exact unitaryKrausChannel_inv_apply U hU.1 hU.2 ρ.mat
    have hσ : Ψ.applyState (Φ.applyState (densityToState σ)) = densityToState σ := by
      apply State.ext; apply Subtype.ext
      exact unitaryKrausChannel_inv_apply U hU.1 hU.2 σ.mat
    simpa [hρ, hσ] using hDpi
  have hBase := le_antisymm hDown hUp
  refine ⟨hBase, ?_⟩
  rw [← quantum_baseDist_eq_traceDist, ← quantum_baseDist_eq_traceDist]
  simpa [Φ, unitaryOperationalChannel, krausOperationalChannel_applyState] using hBase

/-- Heisenberg–Weyl phase-point channels preserve `baseDist` and `traceDist` identically. -/
theorem heisenbergWeyl_channel_preserves_baseDist (p : ℕ) [Fact p.Prime]
    (χ : AdditivePhase p) (a b : ZMod p) (ρ σ : DensityState (ZMod p)) :
    (quantumBaseNormSpace (ZMod p)).baseDist
        ((unitaryOperationalChannel (phasePointMat χ a b)
          (phasePointMat_unitary χ a b).1).applyState (densityToState ρ)).val
        ((unitaryOperationalChannel (phasePointMat χ a b)
          (phasePointMat_unitary χ a b).1).applyState (densityToState σ)).val =
      (quantumBaseNormSpace (ZMod p)).baseDist (densityToState ρ).val (densityToState σ).val :=
  (unitary_preserves_baseDist (phasePointMat χ a b) (phasePointMat_unitary χ a b) ρ σ).1

/-- Multi-qubit Pauli unitary channels preserve `baseDist` and `traceDist` identically. -/
theorem pauliN_channel_preserves_baseDist (n : ℕ) (w : Fin n → PauliBase)
    (ρ σ : DensityState (Fin (2 ^ n))) :
    (quantumBaseNormSpace (Fin (2 ^ n))).baseDist
        ((unitaryOperationalChannel (pauliNMat w)
          (pauliNMat_unitary w).1).applyState (densityToState ρ)).val
        ((unitaryOperationalChannel (pauliNMat w)
          (pauliNMat_unitary w).1).applyState (densityToState σ)).val =
      (quantumBaseNormSpace (Fin (2 ^ n))).baseDist (densityToState ρ).val (densityToState σ).val :=
  (unitary_preserves_baseDist (pauliNMat w) (pauliNMat_unitary w) ρ σ).1

/-! ## Section 2: All-Prime Clock Lüders Measurement Disturbance -/

/-- Computational-basis (clock eigenbasis) rank-1 projector `|k⟩⟨k|` on `ZMod p`. -/
def clockProj (p : ℕ) [DecidableEq (ZMod p)] (k : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.single k k 1

theorem clockProj_apply {p : ℕ} [DecidableEq (ZMod p)] (k i j : ZMod p) :
    clockProj p k i j = if k = i ∧ k = j then 1 else 0 :=
  rfl

theorem clockProj_isOrthoProjFamily (p : ℕ) [NeZero p] [Fintype (ZMod p)] [DecidableEq (ZMod p)] :
    IsOrthoProjFamily (clockProj p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      ext i j
      simp only [Matrix.mul_apply, clockProj_apply]
      rw [Finset.sum_eq_single k]
      · by_cases hi : k = i
        · subst hi
          by_cases hj : k = j
          · subst hj; simp
          · simp [hj]
        · simp [hi]
      · intro b _ hb
        simp [hb.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
      ext i j
      rw [Matrix.conjTranspose_apply]
      simp only [clockProj_apply]
      by_cases h : k = j ∧ k = i
      · simp [h]
      · have h' : ¬ (k = i ∧ k = j) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [h, h']
  · ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst j
      rw [Finset.sum_eq_single i]
      · simp [clockProj_apply]
      · intro k _ hki
        simp [clockProj_apply, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · have h1 : (1 : Matrix (ZMod p) (ZMod p) ℂ) i j = 0 := Matrix.one_apply_ne hij
      rw [h1]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k = i
      · subst k; simp [clockProj_apply, hij]
      · simp [clockProj_apply, hki]
  · intro j k hjk
    ext a b
    simp only [Matrix.mul_apply, Matrix.zero_apply, clockProj_apply]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hjc : j = c
    · subst c; simp [Ne.symm hjk]
    · simp [hjc]

/-- Clock-basis Lüders instrument on `quantumBaseNormSpace (ZMod p)`. -/
noncomputable def clockLudersInstrument (p : ℕ) [NeZero p] [Fintype (ZMod p)]
    [DecidableEq (ZMod p)] :
    OperationalInstrument (quantumBaseNormSpace (ZMod p)) (ZMod p) :=
  ludersInstrument (clockProj p) (clockProj_isOrthoProjFamily p)

/-- Uniform shift-eigenstate vector `v_k = 1 / √p` on `ZMod p`. -/
noncomputable def uniformQuditVec (p : ℕ) : ZMod p → ℂ :=
  fun _ => ((1 / Real.sqrt (p : ℝ) : ℝ) : ℂ)

theorem uniformQuditVec_norm_one (p : ℕ) [Fact p.Prime] :
    star (uniformQuditVec p) ⬝ᵥ uniformQuditVec p = 1 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  simp only [dotProduct, uniformQuditVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hp_pos)]
  have hEq : ((p : ℝ) : ℂ) * ((1 / (p : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt hp_pos), Complex.ofReal_one]
  exact hEq

/-- Uniform pure shift-eigenstate `|ψ₊⟩⟨ψ₊|` in dimension `p`. -/
noncomputable def uniformQuditState (p : ℕ) [Fact p.Prime] : DensityState (ZMod p) :=
  DensityState.pure (uniformQuditVec p) (uniformQuditVec_norm_one p)

theorem uniformQuditState_proj (p : ℕ) [Fact p.Prime] :
    IsStarProjection (uniformQuditState p).mat := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨?_, (uniformQuditState p).isHermitian⟩
  rw [IsIdempotentElem]
  ext i j
  simp only [uniformQuditState, DensityState.pure, Matrix.mul_apply, Matrix.vecMulVec_apply,
    uniformQuditVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  calc
    ((p : ℕ) : ℂ) *
        (((1 / Real.sqrt (p : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          (((1 / Real.sqrt (p : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (p : ℝ) : ℝ) : ℂ)))
        = (((p : ℝ) * ((1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ))) *
            ((1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ))) : ℝ) : ℂ) := by
          push_cast; ring
    _ = (((1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) : ℝ) : ℂ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hp_pos),
            mul_one_div_cancel (ne_of_gt hp_pos), one_mul]
    _ = ((1 / Real.sqrt (p : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (p : ℝ) : ℝ) : ℂ) := by
          push_cast; ring

/-- Operational binary effect testing the uniform shift `+1`-eigenstate `|ψ₊⟩⟨ψ₊|`. -/
noncomputable def uniformQuditEffect (p : ℕ) [Fact p.Prime] :
    Effect (quantumBaseNormSpace (ZMod p)) :=
  effectOfMatrix (uniformQuditState p).mat
    (uniformQuditState p).psd
    (isPosSemidef_of_starProjection (uniformQuditState_proj p).one_sub)

theorem clockProj_mul_conj_apply {p : ℕ} [Fintype (ZMod p)] [DecidableEq (ZMod p)]
    (k : ZMod p) (M : Matrix (ZMod p) (ZMod p) ℂ) (i j : ZMod p) :
    (clockProj p k * M * (clockProj p k)ᴴ) i j = if k = i ∧ k = j then M i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [Matrix.conjTranspose_apply, clockProj_apply]
      by_cases hi : k = i
      · subst hi
        by_cases hj : k = j
        · subst hj; simp
        · simp [hj]
      · simp [hi]
    · intro b _ hb
      simp [clockProj_apply, hb.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro b _ hb
    simp [Matrix.conjTranspose_apply, clockProj_apply, hb.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

theorem clockLuders_on_uniformQuditState (p : ℕ) [Fact p.Prime] :
    (ludersChannel (clockProj p) (clockProj_isOrthoProjFamily p)).apply (uniformQuditState p).mat =
      ((1 / (p : ℝ) : ℝ) : ℂ) • (1 : Matrix (ZMod p) (ZMod p) ℂ) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  ext i j
  rw [ludersChannel_apply_eq, ludersApply, Matrix.sum_apply]
  simp only [clockProj_mul_conj_apply]
  by_cases hij : i = j
  · subst j
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        uniformQuditState, DensityState.pure, Matrix.vecMulVec_apply, uniformQuditVec,
        Pi.star_apply, Complex.star_def, Complex.conj_ofReal, and_self, ↓reduceIte]
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hp_pos)]
    · intro k _ hki
      simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have h1 : (((1 / (p : ℝ) : ℝ) : ℂ) • (1 : Matrix (ZMod p) (ZMod p) ℂ)) i j = 0 := by
      simp [hij]
    rw [h1]
    apply Finset.sum_eq_zero
    intro k _
    have hnot : ¬ (k = i ∧ k = j) := fun ⟨h1', h2'⟩ => hij (h1'.symm.trans h2')
    simp [hnot]

/-- **All-Prime Quantum Disturbance (`heisenbergWeyl_clock_luders_disturbs_shift_eigenstate`):**
In every prime dimension `p`, measuring the computational-basis clock observables via
`clockLudersInstrument p` strictly disturbs the uniform shift-eigenstate `uniformQuditState p`
(dropping `uniformQuditEffect p` from `1` to `1 / p < 1`), refuting `InstrumentNonDisturbing`. -/
theorem heisenbergWeyl_clock_luders_disturbs_shift_eigenstate (p : ℕ) [Fact p.Prime] :
    (uniformQuditEffect p).eval (densityToState (uniformQuditState p)) = 1 ∧
    (uniformQuditEffect p).eval
      ((clockLudersInstrument p).totalChannel.applyState (densityToState (uniformQuditState p))) =
      (1 / (p : ℝ)) ∧
    ¬ InstrumentNonDisturbing (quantumBaseNormSpace (ZMod p)) (clockLudersInstrument p) := by
  have hp_two : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hPre : (uniformQuditEffect p).eval (densityToState (uniformQuditState p)) = 1 := by
    change ((uniformQuditState p).mat * (uniformQuditState p).mat).trace.re = 1
    rw [(uniformQuditState_proj p).isIdempotentElem, (uniformQuditState p).trace_re]
  have hPost :
      (uniformQuditEffect p).eval
        ((clockLudersInstrument p).totalChannel.applyState (densityToState (uniformQuditState p))) =
      (1 / (p : ℝ)) := by
    change ((uniformQuditState p).mat *
      ((clockLudersInstrument p).totalChannel.map (densityToState (uniformQuditState p)).val).1).trace.re =
      (1 / (p : ℝ))
    rw [clockLudersInstrument, ludersInstrument_totalChannel_apply]
    change ((uniformQuditState p).mat *
      (ludersChannel (clockProj p) (clockProj_isOrthoProjFamily p)).apply
        (uniformQuditState p).mat).trace.re = (1 / (p : ℝ))
    rw [clockLuders_on_uniformQuditState p, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, (uniformQuditState p).trace_one, smul_eq_mul, mul_one, Complex.ofReal_re]
  refine ⟨hPre, hPost, fun hND => ?_⟩
  have hEq := hND (uniformQuditEffect p) (densityToState (uniformQuditState p))
  rw [hPre, hPost] at hEq
  have hLt : (1 / (p : ℝ)) < 1 := by
    rw [div_lt_one hp_pos]
    exact_mod_cast (by omega : 1 < p)
  linarith

/-! ## Section 3: Complete Visibility vs. Multi-Qubit Subsystem Commutant Blindness -/

/-- **Complete Visibility vs. Multi-Qubit Subsystem Commutant Blindness
(`multibody_complete_visibility_vs_subsystem_commutant_blindness`):**
Contrasts:
1. *(Complete prime visibility)*: on `ZMod p`, any operator commuting with all primitive
   Heisenberg–Weyl phase-point operators is scalar (`heisenbergWeyl_trivial_commutant`).
2. *(Multi-qubit locality & subsystem blindness)*: on `n + 1` qubits (`1 ≤ n`), every tail
   Pauli (`w 0 = .I`) commutes with every head-qubit Pauli (`singleSlotPauli 0 b`), instantiating
   `SubalgebraBoundary.commutant_drain_blind_to_local` where a non-central commutant operator
   drains `1 → 0` invisibly to the local subalgebra.
3. *(Widening healing)*: widening to the full `(n + 1)`-qubit Pauli algebra (`pauliN_span_top`)
   and `SubalgebraBoundary.widening_subalgebra_heals_blindness` restores alarm detection and
   `OpenComposition.InterfaceContract`. -/
theorem multibody_complete_visibility_vs_subsystem_commutant_blindness
    (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (κA κA' : Type) [Fintype κA] [DecidableEq κA] [Fintype κA'] [DecidableEq κA']
    (scale : ℕ) (warnA warnA' : ℕ) (threshA : ℝ) :
    (∀ A : Matrix (ZMod p) (ZMod p) ℂ,
      (∀ a b : ZMod p,
        A * phasePointMat (AdditivePhase.primitiveComplex p) a b =
          phasePointMat (AdditivePhase.primitiveComplex p) a b * A) →
      ∃ c : ℂ, A = c • (1 : Matrix (ZMod p) (ZMod p) ℂ)) ∧
    (∀ (b : PauliBase) (w : Fin (n + 1) → PauliBase), w 0 = .I →
      pauliNMat (singleSlotPauli (0 : Fin (n + 1)) b) * pauliNMat w =
        pauliNMat w * pauliNMat (singleSlotPauli (0 : Fin (n + 1)) b)) ∧
    (Submodule.span ℂ (Set.range (@pauliNMat (n + 1))) = ⊤) ∧
    (let I : Unit → Type := fun _ => Fin 2
     let J : Unit → Type := fun _ => Fin (2 ^ n)
     let j₀ : J () := ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩
     let j₁ : J () := ⟨1, Nat.one_lt_pow (Nat.ne_of_gt hn) (by decide : 1 < 2)⟩
     let hne : j₀ ≠ j₁ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
     (∃ (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
        (ρ : DensityState (SectorIdx I J))
        (Ψ : DistA' I J ((_ : Unit) × J ())),
        IsHermitian B ∧
        B ∈ commutantSubalgebra I J ∧
        B ∉ centerAlgebra I J ∧
        (B * ρ.mat).trace.re = 1 ∧
        (B * Ψ.val.apply ρ.mat).trace.re = 0) ∧
     (let B := drainWitnessOp I J () j₀ j₁
      let Ψ := commutantPinchChannel I J
      let ρ := drainWitnessState I J () hne
      let safeState := Ψ.val.applyDensity ρ
      let Cw := widenedLocalComponent I J κA scale B safeState
      let C' := inducedCommutantComponent I J κA' scale 0 warnA' 1
      Cw.emitAlarm (Ψ.val.applyDensity ρ, 0) (Cw.drawInt (Ψ.val.applyDensity ρ, 0)) = true ∧
      Nonempty (Becoming.OpenComposition.InterfaceContract
        (Becoming.OpenComposition.OpenComponent.compose Cw C') ((ρ, 0), (ρ, 0))))) := by
  refine ⟨heisenbergWeyl_trivial_commutant p, ?_, pauliN_span_top (n + 1), ?_⟩
  · intro b w hw0
    refine pauliN_disjoint_support_commute _ _ fun i => ?_
    refine Fin.cases (Or.inr hw0) (fun j => Or.inl ?_) i
    simp [singleSlotPauli, Fin.succ_ne_zero]
  · intro I J j₀ j₁ hne
    have hBlind := commutant_drain_blind_to_local I J κA scale
      (localSubalgebra I J).one_mem warnA threshA () hne
    rcases (widening_subalgebra_heals_blindness I J κA κA' scale warnA' () hne).2 with
      ⟨_, _, _, _, halarm, hiface⟩
    refine ⟨?_, ⟨halarm, hiface⟩⟩
    rcases hBlind with ⟨B, ρ, Ψ, hH, hC, hNC, _, _, _, _, h1, h0⟩
    exact ⟨B, ρ, Ψ, hH, hC, hNC, h1, h0⟩

/-! ## Section 4: Firewall 2 & Unified Synthesis -/

/-- Structural multi-body operator law independent of any evaluative parameter `v : Bool`. -/
def multiBodyOperatorLaw (p n : ℕ) (_v : Bool) : Prop :=
  p.Prime ∧
  (∀ [Fact p.Prime] [NeZero p] (A : Matrix (ZMod p) (ZMod p) ℂ),
    (∀ a b : ZMod p,
      A * phasePointMat (AdditivePhase.primitiveComplex p) a b =
        phasePointMat (AdditivePhase.primitiveComplex p) a b * A) →
    ∃ c : ℂ, A = c • (1 : Matrix (ZMod p) (ZMod p) ℂ)) ∧
  Submodule.span ℂ (Set.range (@pauliNMat n)) = ⊤

/-- **Firewall 2 (`quantum_multibody_firewall_not_entails`):**
Prime Heisenberg–Weyl irreducibility and `n`-qubit Pauli full operator span never entail an
evaluative target `Target : Bool → Prop` that admits a counter-parameter. -/
theorem quantum_multibody_firewall_not_entails (p n : ℕ) [Fact p.Prime]
    (Target : Bool → Prop) {v₀ : Bool} (hFails : ¬ Target v₀) :
    ¬ (∀ p' v, multiBodyOperatorLaw p' n v → Target v) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hInd : Becoming.Kernel.Modal.ParamIndep (fun p' v => multiBodyOperatorLaw p' n v) :=
    fun _ _ _ holds => holds
  have hHolds : multiBodyOperatorLaw p n true :=
    ⟨Fact.out, fun A hComm => heisenbergWeyl_trivial_commutant p A hComm, pauliN_span_top n⟩
  exact hInd.cannot_entail hHolds hFails

end QuantumMultiBody
