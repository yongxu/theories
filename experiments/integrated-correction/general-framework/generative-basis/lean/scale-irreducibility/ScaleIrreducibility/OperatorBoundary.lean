import ScaleIrreducibility.ContinuousMargin
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.SubalgebraBoundary
import QuantumOperatorLayer.BellBlindness
import QuantumOperatorLayer.QuantumCommutativeBridge

/-!
# Non-Commutative Operator Boundaries & Commutative Recovery (`OperatorBoundary`)

AI-written (27 November 2026). Tier B (`L3`) extension joining `ScaleIrreducibility.Core` and
`ScaleIrreducibility.ContinuousMargin` onto `QuantumOperatorLayer`:
- **Universal `L3` survival:** `ApproxSummary`, metric packing bit bounds, `quantum_noncommuting_anti_ranking`,
  and `quantum_mixed_state_hedges_half_and_capped` (`0 → 1 / 2`, capped at `1 / 2`).
- **Break 1 (`l3_simultaneous_readout_break`):** commuting classical readouts admit joint Born law and
  non-disturbing Lüders channels, whereas non-commuting Pauli `(Z, X)` blocks joint POVMs and disturbs.
- **Break 2 (`l3_local_and_basis_summary_fails`, `l3_entangled_scale_lift_strict_separation`):**
  bipartite local marginals + computational-basis joint law cannot distinguish `|Φ+⟩` from `|Φ-⟩`
  within any tolerance `< 1` (`|1 - (-1)| = 2`), and CHSH reaches `2√2 > 2`.
- **Break 3 (`l3_subalgebra_center_scale_jump`, `l3_commutant_blindness_and_widening`):**
  Type I edge-mode centers scale `(m + 1) ^ k < (m + 1) ^ (k + 1)`, while local subalgebra `A`
  stays blind to commutant `A'` drains until subalgebra widening heals blindness.
- **Exact recovery (`l3_commutative_recovers_l2`):** diagonal states recover TV metrics and
  separable CHSH `≤ 2`, and `I = J = Unit` collapses `A = A'`.
-/

namespace Becoming.ScaleIrreducibility.OperatorBoundary

open scoped Matrix Kronecker BigOperators
open Becoming.ScaleIrreducibility
open Becoming.ScaleIrreducibility.ContinuousMargin
open QuantumOperatorLayer
open ObservationalFidelity

/-! ## Section 1: Universal Quantum Margin, Anti-Ranking, & Mixed Hedging Cap -/

/-- Quantum contextual expected value `Re Tr(E c * ρ)` on `DensityState n`. -/
noncomputable def qMargin {C n : Type*} [Fintype n] [DecidableEq n]
    (E : C → Matrix n n ℂ) (c : C) (ρ : DensityState n) : ℝ :=
  (E c * ρ.mat).trace.re

theorem quantum_approxSummary_iff_fiber_diameter {C Q n : Type*} [Fintype n] [DecidableEq n]
    (E : C → Matrix n n ℂ) (q : DensityState n → Q) {ε : ℝ} (hε : 0 ≤ ε) :
    ApproxSummary (qMargin E) q ε ↔
      ∀ ρ σ, q ρ = q σ → ∀ c, |qMargin E c ρ - qMargin E c σ| ≤ 2 * ε :=
  approxSummary_iff_fiber_diameter (qMargin E) q hε

theorem quantum_approxSummary_card_and_bit_bound {C Q n : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq Q] (E : C → Matrix n n ℂ) (q : DensityState n → Q) {ε : ℝ} (hε : 0 ≤ ε)
    (xs : Finset (DensityState n)) (codes : Finset Q)
    (hSep : ∀ ρ ∈ xs, ∀ σ ∈ xs, ρ ≠ σ → ∃ c, 2 * ε < |qMargin E c ρ - qMargin E c σ|)
    (hCover : ∀ ρ ∈ xs, q ρ ∈ codes)
    (hApprox : ApproxSummary (qMargin E) q ε) :
    xs.card ≤ codes.card ∧ (1 ≤ xs.card → bits (xs.card : ℝ) ≤ bits (codes.card : ℝ)) :=
  approxSummary_card_and_bit_bound (qMargin E) q hε xs codes hSep hCover hApprox

/-- Non-commuting `|0⟩` and `|+⟩` witness `L3` anti-ranking across `(Z0, X+)`. -/
theorem quantum_noncommuting_anti_ranking (le : DensityState (Fin 2) → DensityState (Fin 2) → Prop)
    (total : ∀ ρ σ, le ρ σ ∨ le σ ρ) :
    ¬ (∀ c ρ σ, le ρ σ →
      qMargin (fun b : Bool => if b then projXPlus else projZ0) c ρ ≤
        qMargin (fun b : Bool => if b then projXPlus else projZ0) c σ) := by
  let E : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun b => if b then projXPlus else projZ0
  have hZ_ket0 : qMargin E false ket0State = 1 := by
    simp [qMargin, E, ket0State_mat_eq, projZ0, Matrix.trace, Fin.sum_univ_two]
  have hZ_plus : qMargin E false plusState = 1 / 2 := by
    simp [qMargin, E, plusState_mat_eq, projZ0, projXPlus, Matrix.trace, Fin.sum_univ_two]
  have hX_plus : qMargin E true plusState = 1 := by
    simp [qMargin, E, plusState_mat_eq, projXPlus, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hX_ket0 : qMargin E true ket0State = 1 / 2 := by
    simp [qMargin, E, ket0State_mat_eq, projZ0, projXPlus, Matrix.trace, Fin.sum_univ_two]
  intro hSafe
  cases total ket0State plusState with
  | inl h0P =>
      have hLe := hSafe false ket0State plusState h0P
      rw [hZ_ket0, hZ_plus] at hLe
      linarith
  | inr hP0 =>
      have hLe := hSafe true plusState ket0State hP0
      rw [hX_plus, hX_ket0] at hLe
      linarith

/-- Quantum `Z`-basis hedging law: pure eigenstates have `min = 0`, maximally mixed marginals
achieve `1 / 2 > 0`, and EVERY `ρ : DensityState (Fin 2)` satisfies `min ≤ 1 / 2`. -/
theorem quantum_mixed_state_hedges_half_and_capped :
    min (qMargin pauliZProj true ket0State) (qMargin pauliZProj false ket0State) = 0 ∧
    min (qMargin pauliZProj true ket1State) (qMargin pauliZProj false ket1State) = 0 ∧
    qMargin pauliZProj true (partialTraceA_density bellPhiPlus) = 1 / 2 ∧
    qMargin pauliZProj false (partialTraceA_density bellPhiPlus) = 1 / 2 ∧
    (0 : ℝ) < min (qMargin pauliZProj true (partialTraceA_density bellPhiPlus))
        (qMargin pauliZProj false (partialTraceA_density bellPhiPlus)) ∧
    (∀ ρ : DensityState (Fin 2),
      min (qMargin pauliZProj true ρ) (qMargin pauliZProj false ρ) ≤ 1 / 2) := by
  have h0T : qMargin pauliZProj true ket0State = 1 := by
    simp [qMargin, pauliZProj, ket0State_mat_eq, projZ0, Matrix.trace, Fin.sum_univ_two]
  have h0F : qMargin pauliZProj false ket0State = 0 := by
    simp [qMargin, pauliZProj, ket0State_mat_eq, projZ0, projZ1, Matrix.trace, Fin.sum_univ_two]
  have h1T : qMargin pauliZProj true ket1State = 0 := by
    simp [qMargin, pauliZProj, ket1State_mat_eq, projZ0, projZ1, Matrix.trace, Fin.sum_univ_two]
  have h1F : qMargin pauliZProj false ket1State = 1 := by
    simp [qMargin, pauliZProj, ket1State_mat_eq, projZ1, Matrix.trace, Fin.sum_univ_two]
  have hMixT : qMargin pauliZProj true (partialTraceA_density bellPhiPlus) = 1 / 2 := by
    have hMat : (partialTraceA_density bellPhiPlus).mat =
        ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := partialTraceA_bellPhiPlus
    simp [qMargin, hMat, pauliZProj, projZ0, Matrix.trace, Fin.sum_univ_two]
  have hMixF : qMargin pauliZProj false (partialTraceA_density bellPhiPlus) = 1 / 2 := by
    have hMat : (partialTraceA_density bellPhiPlus).mat =
        ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := partialTraceA_bellPhiPlus
    simp [qMargin, hMat, pauliZProj, projZ1, Matrix.trace, Fin.sum_univ_two]
  refine ⟨?_, ?_, hMixT, hMixF, ?_, ?_⟩
  · rw [h0T, h0F]; norm_num
  · rw [h1T, h1F]; norm_num
  · rw [hMixT, hMixF]; norm_num
  · intro ρ
    have hSum : qMargin pauliZProj true ρ + qMargin pauliZProj false ρ = 1 := by
      dsimp only [qMargin, pauliZProj]
      rw [if_pos rfl, if_neg Bool.false_ne_true, ← Complex.add_re, ← Matrix.trace_add,
        ← Matrix.add_mul]
      have hProj : projZ0 + projZ1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [projZ0, projZ1]
      rw [hProj, Matrix.one_mul]
      exact ρ.trace_re
    cases le_total (qMargin pauliZProj true ρ) (qMargin pauliZProj false ρ) with
    | inl hle => rw [min_eq_left hle]; linarith
    | inr hge => rw [min_eq_right hge]; linarith

/-! ## Section 2: `L2 → L3` Break 1 — Simultaneous Context Readout Breaks -/

/-- `L2 → L3` Break 1: Classical commuting readouts admit exact joint distributions and ideal
non-disturbing Lüders channels, whereas non-commuting Pauli `(Z, X)` admits no joint POVM and
strictly disturbs `pauliX` on `|+⟩⟨+|`. -/
theorem l3_simultaneous_readout_break :
    (∀ {V O₁ O₂ : Type} [Fintype V] [DecidableEq V] [Fintype O₁] [DecidableEq O₁]
        [Fintype O₂] [DecidableEq O₂] (q₁ : V → O₁) (q₂ : V → O₂) (μ : FinDist V),
      (∀ o₁ o₂, classicalProj q₁ o₁ * classicalProj q₂ o₂ =
        classicalProj q₂ o₂ * classicalProj q₁ o₁) ∧
      commutingJointDist (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
        (classicalProj q₂) (classicalProj_isOrthoProjFamily q₂)
        (classicalProj_comm q₁ q₂) (diagDensity μ) =
        pushforward (fun v => (q₁ v, q₂ v)) μ ∧
      (ludersChannel (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)).apply
        (diagDensity μ).mat = (diagDensity μ).mat) ∧
    (comm pauliX pauliZ ≠ 0 ∧
      (¬ ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ ab, IsPosSemidef (G ab)) ∧
        G (true, true) + G (true, false) = projZ0 ∧
        G (false, true) + G (false, false) = projZ1 ∧
        G (true, true) + G (false, true) = projXPlus ∧
        G (true, false) + G (false, false) = projXMinus) ∧
      (pauliX * plusState.mat).trace = 1 ∧
      (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace = 0) :=
  ⟨fun q₁ q₂ μ => classical_vs_quantum_incompatibility_contrast.1 q₁ q₂ μ,
   pauli_xz_noncommuting, pauli_xz_no_joint_povm,
   pauli_luders_disturbs_x.1, pauli_luders_disturbs_x.2.1⟩

/-! ## Section 3: `L2 → L3` Break 2 — Entangled Scale-Lift Defeats Local + Classical-Basis Summaries -/

/-- Bipartite local marginals plus `Z ⊗ Z` classical joint distribution. -/
noncomputable def localAndBasisSummary (ρ : DensityState (Fin 2 × Fin 2)) :
    DensityState (Fin 2) × DensityState (Fin 2) × FinDist (Bool × Bool) :=
  (partialTraceA_density ρ, partialTraceB_density ρ, compBasisJointDist ρ)

theorem localAndBasisSummary_bell_eq :
    localAndBasisSummary bellPhiPlus = localAndBasisSummary bellPhiMinus := by
  have hA : partialTraceA_density bellPhiPlus = partialTraceA_density bellPhiMinus :=
    DensityState.ext (partialTraceA_bellPhiPlus.trans partialTraceA_bellPhiMinus.symm)
  have hB : partialTraceB_density bellPhiPlus = partialTraceB_density bellPhiMinus :=
    DensityState.ext (partialTraceB_bellPhiPlus.trans partialTraceB_bellPhiMinus.symm)
  have hJ : compBasisJointDist bellPhiPlus = compBasisJointDist bellPhiMinus :=
    bellPhiPlus_compBasisJointDist.trans bellPhiMinus_compBasisJointDist.symm
  dsimp only [localAndBasisSummary]
  rw [hA, hB, hJ]

/-- No `ε`-approximate summary with `ε < 1` factoring through `localAndBasisSummary` can track
the global `X ⊗ X` correlation across `|Φ+⟩` and `|Φ-⟩` (`|1 - (-1)| = 2`). -/
theorem l3_local_and_basis_summary_fails {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ¬ ApproxSummary (fun (_ : Unit) (ρ : DensityState (Fin 2 × Fin 2)) =>
        qMargin (fun _ : Unit => bellPauliX ⊗ₖ bellPauliX) () ρ)
      localAndBasisSummary ε := by
  intro hApprox
  have hDiam := (approxSummary_iff_fiber_diameter
    (fun (_ : Unit) (ρ : DensityState (Fin 2 × Fin 2)) =>
      qMargin (fun _ : Unit => bellPauliX ⊗ₖ bellPauliX) () ρ)
    localAndBasisSummary hε0).mp hApprox
    bellPhiPlus bellPhiMinus localAndBasisSummary_bell_eq ()
  have hPlus : qMargin (fun _ : Unit => bellPauliX ⊗ₖ bellPauliX) () bellPhiPlus = 1 := by
    dsimp only [qMargin]
    rw [Matrix.trace_mul_comm, bellPhiPlus_trace_XX]
    norm_num
  have hMinus : qMargin (fun _ : Unit => bellPauliX ⊗ₖ bellPauliX) () bellPhiMinus = -1 := by
    dsimp only [qMargin]
    rw [Matrix.trace_mul_comm, bellPhiMinus_trace_XX]
    norm_num
  rw [hPlus, hMinus] at hDiam
  norm_num at hDiam
  linarith

/-- Full `L2 → L3` Break 2 separation: `|Φ+⟩` and `|Φ-⟩` share identical local marginals and
classical computational-basis joint laws, yet stay orthogonal (`traceDist = 1`), break all `< 1`
local+basis summaries, violate LHV/separable CHSH `≤ 2` with `2 * √2`, and forbid separability. -/
theorem l3_entangled_scale_lift_strict_separation :
    localAndBasisSummary bellPhiPlus = localAndBasisSummary bellPhiMinus ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ε < 1 →
      ¬ ApproxSummary (fun (_ : Unit) (ρ : DensityState (Fin 2 × Fin 2)) =>
          qMargin (fun _ : Unit => bellPauliX ⊗ₖ bellPauliX) () ρ)
        localAndBasisSummary ε) ∧
    (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
    ¬ IsSeparable bellPhiPlus :=
  ⟨localAndBasisSummary_bell_eq, bell_traceDist_eq_one,
   fun hε0 hε1 => l3_local_and_basis_summary_fails hε0 hε1,
   bell_chsh_eq_two_sqrt_two.1, bell_chsh_eq_two_sqrt_two.2, bell_not_separable⟩

/-! ## Section 4: `L2 → L3` Break 3 — Type I Edge-Mode Scale-Lift & Commutant Blindness -/

/-- Type I edge-mode center dimension scales exponentially (`(m + 1) ^ k → (m + 1) ^ (k + 1)`)
and strictly jumps at every scale `k → k + 1` whenever `1 ≤ m`. -/
theorem l3_subalgebra_center_scale_jump (k m : Nat) (hm : 1 ≤ m) :
    Module.finrank ℂ (centerAlgebra (Λ := Fin ((m + 1) ^ k)) (fun _ => Unit) (fun _ => Unit)) =
      (m + 1) ^ k ∧
    Module.finrank ℂ (centerAlgebra (Λ := Fin ((m + 1) ^ (k + 1))) (fun _ => Unit) (fun _ => Unit)) =
      (m + 1) ^ (k + 1) ∧
    Module.finrank ℂ (centerAlgebra (Λ := Fin ((m + 1) ^ k)) (fun _ => Unit) (fun _ => Unit)) <
      Module.finrank ℂ (centerAlgebra (Λ := Fin ((m + 1) ^ (k + 1))) (fun _ => Unit) (fun _ => Unit)) := by
  have hK : Module.finrank ℂ
      (centerAlgebra (Λ := Fin ((m + 1) ^ k)) (fun _ => Unit) (fun _ => Unit)) =
      (m + 1) ^ k := by
    rw [center_finrank_eq, Fintype.card_fin]
  have hK1 : Module.finrank ℂ
      (centerAlgebra (Λ := Fin ((m + 1) ^ (k + 1))) (fun _ => Unit) (fun _ => Unit)) =
      (m + 1) ^ (k + 1) := by
    rw [center_finrank_eq, Fintype.card_fin]
  have hPowPos : 0 < (m + 1) ^ k := Nat.pow_pos (Nat.succ_pos m)
  have hOneLtM : 1 < m + 1 := Nat.succ_lt_succ hm
  have hPowLt : (m + 1) ^ k < (m + 1) ^ (k + 1) := by
    rw [Nat.pow_succ]
    calc (m + 1) ^ k = (m + 1) ^ k * 1 := (Nat.mul_one _).symm
      _ < (m + 1) ^ k * (m + 1) := Nat.mul_lt_mul_of_pos_left hOneLtM hPowPos
  refine ⟨hK, hK1, ?_⟩
  rw [hK, hK1]
  exact hPowLt

/-- Type I commutant drains remain invisible to local algebra `A` until boundary widening adjoins
the witness operator to `A`, expelling the drain from `A₂'` and restoring alarm detection. -/
theorem l3_commutant_blindness_and_widening :
    (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ]
        (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
        [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
        (κA : Type) [Fintype κA] [DecidableEq κA]
        {HA : Matrix (SectorIdx I J) (SectorIdx I J) ℂ}, HA ∈ localSubalgebra I J →
        ∀ (α₀ : Λ) {j₀ j₁ : J α₀}, j₀ ≠ j₁ →
        ∃ (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) (ρ : DensityState (SectorIdx I J))
          (Ψ : DistA' I J ((α : Λ) × J α)),
          IsHermitian B ∧ B ∈ commutantSubalgebra I J ∧ B ∉ centerAlgebra I J ∧
          ((B * (Ψ.val.applyDensity ρ).mat).trace ≠ (B * ρ.mat).trace) ∧
          ((HA * (Ψ.val.applyDensity ρ).mat).trace = (HA * ρ.mat).trace)) ∧
    (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ]
        (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
        [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
        (κA κA' : Type) [Fintype κA] [DecidableEq κA] [Fintype κA'] [DecidableEq κA']
        (scale : ℕ) (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁),
      let B := drainWitnessOp I J α₀ j₀ j₁
      let A₂ := localSubalgebra I J ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
      let Ψ := commutantPinchChannel I J
      let ρ := drainWitnessState I J α₀ hne
      let safeState := Ψ.val.applyDensity ρ
      localSubalgebra I J ≤ A₂ ∧
      B ∈ A₂ ∧
      Ψ.val.kraus ⟨α₀, j₀⟩ ∉ StarSubalgebra.centralizer ℂ (A₂ : Set _) ∧
      (widenedLocalComponent I J κA scale B safeState).emitAlarm (Ψ.val.applyDensity ρ, 0)
        ((widenedLocalComponent I J κA scale B safeState).drawInt (Ψ.val.applyDensity ρ, 0)) = true) := by
  refine ⟨?_, ?_⟩
  · intro Λ _ _ I J _ _ _ _ _ _ κA _ _ HA hHA α₀ j₀ j₁ hne
    obtain ⟨B, ρ, Ψ, hHerm, hMem, hNotCtr, hPres, _, _, _, hB1, hB0⟩ :=
      commutant_drain_blind_to_local I J κA 1 hHA 0 0 α₀ hne
    have hDiff : (B * (Ψ.val.applyDensity ρ).mat).trace ≠ (B * ρ.mat).trace := by
      intro hEq
      have hRe := congrArg Complex.re hEq
      change (B * Ψ.val.apply ρ.mat).trace.re = (B * ρ.mat).trace.re at hRe
      rw [hB0, hB1] at hRe
      norm_num at hRe
    exact ⟨B, ρ, Ψ, hHerm, hMem, hNotCtr, hDiff, hPres HA hHA⟩
  · intro Λ _ _ I J _ _ _ _ _ _ κA κA' _ _ _ _ scale α₀ j₀ j₁ hne
    have hW := (widening_subalgebra_heals_blindness I J κA κA' scale 0 α₀ hne).2
    dsimp only at hW ⊢
    exact ⟨hW.1, hW.2.1, hW.2.2.2.1, hW.2.2.2.2.1⟩

/-! ## Section 5: Exact `L3 → L2` Classical Commutative Recovery -/

/-- When observables are diagonal (`diagState`) or Type I sectors collapse to `I = Unit, J = Unit`,
`traceDist` equals `tvDist`, all diagonal bipartite states satisfy CHSH `≤ 2`, and `A = A'`. -/
theorem l3_commutative_recovers_l2 :
    (∀ {U : Type} [Fintype U] [DecidableEq U] (p q : FinDist U),
      traceDist (diagState p) (diagState q) = tvDist p q) ∧
    (∀ (p : FinDist (Fin 2 × Fin 2)) (ρ : DensityState (Fin 2 × Fin 2)),
      IsSeparable (diagState p) ∧ |((diagState p).mat * bellChshOp).trace.re| ≤ 2 ∧
      IsSeparable (compBasisDiagState ρ) ∧ |((compBasisDiagState ρ).mat * bellChshOp).trace.re| ≤ 2) ∧
    (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ]
        (ρ : DensityState (SectorIdx (fun _ : Λ => Unit) (fun _ : Λ => Unit))),
      localSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) =
        commutantSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) ∧
      (condExpChannel (fun _ : Λ => Unit) (fun _ : Λ => Unit)).apply ρ.mat =
        Matrix.diagonal (fun p => ((edgeLaw (fun _ : Λ => Unit) (fun _ : Λ => Unit) ρ).w p.1 : ℂ))) :=
  ⟨fun p q => diagState_traceDist_eq_tvDist p q,
   fun p ρ =>
    let hd := diagonal_state_obeys_chsh_two p ρ
    ⟨hd.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1⟩,
   fun ρ => unitUnit_full_classical ρ⟩

end Becoming.ScaleIrreducibility.OperatorBoundary
