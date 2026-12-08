import MultiObserverQRFGluing.RelationalGluingCore
import QuantumOperatorLayer.QuantumOperatorBase
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.PartialTrace
import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Mathlib.Tactic

/-!
# Indefinite Causal Superposition & Quantum Switch Dynamics (`MultiObserverQRFGluing.CausalSuperpositionDynamics`)

Formalizes the Quantum Switch / indefinite causal order unitary on `ℂ² ⊗ H`
(`Matrix (Fin 2 × H) (Fin 2 × H) ℂ`) and connects its order-swap commutator `[U_B, U_A]` to
Pillar 3 crossed-branch anti-scalarity (`Becoming.Kernel.Enriched.total_refutes_crossed_relations`)
and corridor decoherence:

1. **Quantum Switch Operator & Exact Unitarity (`sw2_quantum_switch_unitary_without_scalar_order`):**
   - `sw2QuantumSwitch U_A U_B := |0⟩⟨0| ⊗ (U_B U_A) + |1⟩⟨1| ⊗ (U_A U_B)` is strictly unitary
     (`IsUnitary`), preserves Hilbert vector inner products / norms, and defines a CPTP
     `KrausChannel` on `DensityState (Fin 2 × H)` whenever `U_A, U_B` are unitary.
   - Paired via `Becoming.Kernel.Enriched.total_refutes_crossed_relations`, coherent causal
     branches `(orderAB, orderBA)` refute any uniform scalar total preorder (`¬ SafeOrder`,
     `¬ NestedProfiles`).
2. **Commutator Witness Equivalence & Concrete Pauli Witness (`sw2_indefinite_order_distinguishable_iff_noncommuting`):**
   - `sw2OrderSwapCommutator U_A U_B := U_B * U_A - U_A * U_B` vanishes iff `U_A * U_B = U_B * U_A`,
     iff `sw2QuantumSwitch U_A U_B = 1 ⊗ (U_B * U_A)`, iff the `|+⟩ → |-⟩` postselected control
     branch vanishes on all target vectors `v : H → ℂ`.
   - Concrete `2×2` Pauli witness `(pauliX, pauliY)` with `pauliX * pauliY ≠ pauliY * pauliX`
     and explicit nonzero `|-⟩` control amplitude on `|0⟩`.
3. **Corridor Decoherence Recovery (`sw2_corridor_decoherence_recovers_definite_order`):**
   - Applying the control-qubit Z-dephasing CPTP channel `sw2ControlDephaseChannel` (and its
     convex interpolation `t ∈ [0, 1]` at `t = 1`) eliminates all off-diagonal causal-order
     coherence (`Tr((pauliX ⊗ 1) ρ_dephased) = 0`) and reduces the switched state to an exact
     classical convex mixture of definite causal orders `U_B U_A` and `U_A U_B`.

**Explicit Scope & Limitations (`Not proved`):**
- Models finite-dimensional `ℂ² ⊗ H` quantum-switch unitaries and control-qubit dephasing; does
  not prove continuous spacetime causal-structure emergence or 4D quantum-gravity dynamics.
-/

namespace MultiObserverQRFGluing

open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open QuantumOperatorLayer
open scoped Matrix Kronecker BigOperators

noncomputable section

/-! ## Section 1: Quantum Switch Operator on `ℂ² ⊗ H` & Order-Swap Commutator -/

/-- Quantum Switch unitary on `ℂ² ⊗ H` (`Fin 2 × H`):
`S = |0⟩⟨0| ⊗ (U_B U_A) + |1⟩⟨1| ⊗ (U_A U_B)`. -/
def sw2QuantumSwitch {H : Type*} [Fintype H] [DecidableEq H]
    (U_A U_B : Matrix H H ℂ) : Matrix (Fin 2 × H) (Fin 2 × H) ℂ :=
  projZ0 ⊗ₖ (U_B * U_A) + projZ1 ⊗ₖ (U_A * U_B)

/-- Order-swap commutator `[U_B, U_A] := U_B * U_A - U_A * U_B`. -/
def sw2OrderSwapCommutator {H : Type*} [Fintype H] [DecidableEq H]
    (U_A U_B : Matrix H H ℂ) : Matrix H H ℂ :=
  U_B * U_A - U_A * U_B

/-- Product preparation `|+⟩ ⊗ v` on `Fin 2 × H`. -/
def sw2PlusPrep {H : Type*} (v : H → ℂ) : Fin 2 × H → ℂ :=
  fun ix => plusVec ix.1 * v ix.2

/-- Control-qubit `⟨-| ⊗ I_H` postselection projection on `Fin 2 × H → ℂ`. -/
def sw2MinusPostselect {H : Type*} (w : Fin 2 × H → ℂ) : H → ℂ :=
  fun x => ∑ i : Fin 2, star (minusVec i) * w (i, x)

theorem sw2_projZ0_herm : projZ0ᴴ = projZ0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projZ0]

theorem sw2_projZ1_herm : projZ1ᴴ = projZ1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projZ1]

theorem sw2_projZ0_sq : projZ0 * projZ0 = projZ0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projZ0, Matrix.mul_apply, Fin.sum_univ_two]

theorem sw2_projZ1_sq : projZ1 * projZ1 = projZ1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projZ1, Matrix.mul_apply, Fin.sum_univ_two]

theorem sw2_projZ0_mul_projZ1 : projZ0 * projZ1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projZ0, projZ1, Matrix.mul_apply, Fin.sum_univ_two]

theorem sw2_projZ1_mul_projZ0 : projZ1 * projZ0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projZ0, projZ1, Matrix.mul_apply, Fin.sum_univ_two]

theorem sw2_projZ0_add_projZ1 : projZ0 + projZ1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projZ0, projZ1]

theorem sw2_isUnitary_mul {H : Type*} [Fintype H] [DecidableEq H]
    {A B : Matrix H H ℂ} (hA : IsUnitary A) (hB : IsUnitary B) : IsUnitary (A * B) := by
  refine ⟨?_, ?_⟩
  · calc
      (A * B)ᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Bᴴ * 1 * B := by rw [hA.1]
      _ = 1 := by rw [Matrix.mul_one, hB.1]
  · calc
      (A * B) * (A * B)ᴴ = A * (B * Bᴴ) * Aᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = A * 1 * Aᴴ := by rw [hB.2]
      _ = 1 := by rw [Matrix.mul_one, hA.2]

theorem sw2_kronecker_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.conjTranspose_apply, star_mul']

theorem sw2_kronecker_zero_left {m n : Type*} (B : Matrix n n ℂ) :
    (0 : Matrix m m ℂ) ⊗ₖ B = 0 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp

/-- Exact unitarity of `sw2QuantumSwitch U_A U_B` for arbitrary unitary `U_A, U_B`. -/
theorem sw2_quantumSwitch_isUnitary {H : Type*} [Fintype H] [DecidableEq H]
    {U_A U_B : Matrix H H ℂ} (hA : IsUnitary U_A) (hB : IsUnitary U_B) :
    IsUnitary (sw2QuantumSwitch U_A U_B) := by
  have hBA : IsUnitary (U_B * U_A) := sw2_isUnitary_mul hB hA
  have hAB : IsUnitary (U_A * U_B) := sw2_isUnitary_mul hA hB
  have hAdj : (sw2QuantumSwitch U_A U_B)ᴴ =
      projZ0 ⊗ₖ (U_B * U_A)ᴴ + projZ1 ⊗ₖ (U_A * U_B)ᴴ := by
    unfold sw2QuantumSwitch
    rw [Matrix.conjTranspose_add, sw2_kronecker_conjTranspose, sw2_kronecker_conjTranspose,
      sw2_projZ0_herm, sw2_projZ1_herm]
  refine ⟨?_, ?_⟩
  · rw [hAdj]
    unfold sw2QuantumSwitch
    simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, sw2_projZ0_sq, sw2_projZ1_sq,
      sw2_projZ0_mul_projZ1, sw2_projZ1_mul_projZ0, sw2_kronecker_zero_left, hBA.1, hAB.1]
    rw [add_zero, zero_add, ← Matrix.add_kronecker, sw2_projZ0_add_projZ1,
      Matrix.one_kronecker_one]
  · rw [hAdj]
    unfold sw2QuantumSwitch
    simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, sw2_projZ0_sq, sw2_projZ1_sq,
      sw2_projZ0_mul_projZ1, sw2_projZ1_mul_projZ0, sw2_kronecker_zero_left, hBA.2, hAB.2]
    rw [add_zero, zero_add, ← Matrix.add_kronecker, sw2_projZ0_add_projZ1,
      Matrix.one_kronecker_one]

/-- Exact Hilbert norm / inner-product preservation for any unitary operator on `Fin 2 × H`. -/
theorem sw2_quantumSwitch_norm_preserved {H : Type*} [Fintype H] [DecidableEq H]
    {U_A U_B : Matrix H H ℂ} (hA : IsUnitary U_A) (hB : IsUnitary U_B)
    (ψ : Fin 2 × H → ℂ) :
    star (sw2QuantumSwitch U_A U_B *ᵥ ψ) ⬝ᵥ (sw2QuantumSwitch U_A U_B *ᵥ ψ) =
      star ψ ⬝ᵥ ψ := by
  have hU := (sw2_quantumSwitch_isUnitary hA hB).1
  calc
    star (sw2QuantumSwitch U_A U_B *ᵥ ψ) ⬝ᵥ (sw2QuantumSwitch U_A U_B *ᵥ ψ)
        = (star ψ ᵥ* (sw2QuantumSwitch U_A U_B)ᴴ) ⬝ᵥ (sw2QuantumSwitch U_A U_B *ᵥ ψ) := by
      rw [Matrix.star_mulVec]
    _ = star ψ ⬝ᵥ ((sw2QuantumSwitch U_A U_B)ᴴ *ᵥ (sw2QuantumSwitch U_A U_B *ᵥ ψ)) := by
      rw [← Matrix.dotProduct_mulVec (star ψ) (sw2QuantumSwitch U_A U_B)ᴴ]
    _ = star ψ ⬝ᵥ (((sw2QuantumSwitch U_A U_B)ᴴ * sw2QuantumSwitch U_A U_B) *ᵥ ψ) := by
      rw [Matrix.mulVec_mulVec]
    _ = star ψ ⬝ᵥ ((1 : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) *ᵥ ψ) := by rw [hU]
    _ = star ψ ⬝ᵥ ψ := by rw [Matrix.one_mulVec]

/-- CPTP `KrausChannel` realization of the Quantum Switch unitary on `DensityState (Fin 2 × H)`. -/
def sw2SwitchChannel {H : Type*} [Fintype H] [DecidableEq H]
    {U_A U_B : Matrix H H ℂ} (hA : IsUnitary U_A) (hB : IsUnitary U_B) :
    KrausChannel Unit (Fin 2 × H) (Fin 2 × H) where
  kraus _ := sw2QuantumSwitch U_A U_B
  tp := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    exact (sw2_quantumSwitch_isUnitary hA hB).1

/-- Branch-relative causal-order viability on superposed Quantum Switch control branches. -/
inductive Sw2ControlBranch where
  | ctrlZero
  | ctrlOne

def sw2CausalOrderLive : Sw2ControlBranch → CausalOrderBranch → Prop
  | .ctrlZero, .orderAB => True
  | .ctrlZero, .orderBA => False
  | .ctrlOne, .orderAB => False
  | .ctrlOne, .orderBA => True

/-- **Pillar 4 Theorem 1 (`sw2_quantum_switch_unitary_without_scalar_order`):**
The Quantum Switch `sw2QuantumSwitch U_A U_B` is strictly unitary (`IsUnitary`), preserves all
Hilbert vector norms and `DensityState` traces via `sw2SwitchChannel`, while its superposed
control branches `(ctrlZero, ctrlOne)` cross on `(orderAB, orderBA)` and therefore refute every
scalar total preorder via `Becoming.Kernel.Enriched.total_refutes_crossed_relations`. -/
theorem sw2_quantum_switch_unitary_without_scalar_order {H : Type*} [Fintype H] [DecidableEq H]
    {U_A U_B : Matrix H H ℂ} (hA : IsUnitary U_A) (hB : IsUnitary U_B) :
    IsUnitary (sw2QuantumSwitch U_A U_B) ∧
    (∀ ψ : Fin 2 × H → ℂ,
      star (sw2QuantumSwitch U_A U_B *ᵥ ψ) ⬝ᵥ (sw2QuantumSwitch U_A U_B *ᵥ ψ) = star ψ ⬝ᵥ ψ) ∧
    (∀ ρ : DensityState (Fin 2 × H),
      ((sw2SwitchChannel hA hB).applyDensity ρ).mat.trace = 1) ∧
    ((∀ (P : TotalPreorder CausalOrderBranch), ¬ SafeOrder sw2CausalOrderLive P.le) ∧
      ¬ NestedProfiles sw2CausalOrderLive) := by
  refine ⟨sw2_quantumSwitch_isUnitary hA hB, sw2_quantumSwitch_norm_preserved hA hB, ?_, ?_⟩
  · intro ρ
    exact ((sw2SwitchChannel hA hB).applyDensity ρ).trace_one
  · refine ⟨fun P hSafe => total_refutes_crossed_relations sw2CausalOrderLive P.le P.total
      (c := .ctrlZero) (d := .ctrlOne) (a := .orderAB) (b := .orderBA)
      trivial (fun h => h) trivial (fun h => h) hSafe, ?_⟩
    intro hNest
    obtain ⟨P, hSafe⟩ := (total_safe_iff_nested sw2CausalOrderLive).mpr hNest
    exact total_refutes_crossed_relations sw2CausalOrderLive P.le P.total
      (c := .ctrlZero) (d := .ctrlOne) (a := .orderAB) (b := .orderBA)
      trivial (fun h => h) trivial (fun h => h) hSafe

/-! ## Section 2: Commutator Distinguishability & Concrete Pauli Witness -/

/-- Exact `|+⟩ → |-⟩` postselected Quantum Switch amplitude equals `(1/2) [U_B, U_A] v`. -/
theorem sw2_minus_postselect_eq_half_commutator {H : Type*} [Fintype H] [DecidableEq H]
    (U_A U_B : Matrix H H ℂ) (v : H → ℂ) :
    sw2MinusPostselect (sw2QuantumSwitch U_A U_B *ᵥ sw2PlusPrep v) =
      ((1 / 2 : ℂ) • sw2OrderSwapCommutator U_A U_B) *ᵥ v := by
  have hsq : star ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    rw [hconj, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext x
  simp only [sw2MinusPostselect, sw2QuantumSwitch, sw2PlusPrep,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.kronecker_apply,
    projZ0, projZ1, Fintype.sum_prod_type]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, one_mul]
  simp only [minusVec, plusVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, star_neg]
  have hS0 : star ((Real.sqrt 2 : ℂ)⁻¹) * ∑ y : H, (U_B * U_A) x y * ((Real.sqrt 2 : ℂ)⁻¹ * v y) =
      (1 / 2 : ℂ) * ∑ y : H, (U_B * U_A) x y * v y := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc star ((Real.sqrt 2 : ℂ)⁻¹) * ((U_B * U_A) x y * ((Real.sqrt 2 : ℂ)⁻¹ * v y))
        = (star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹) * ((U_B * U_A) x y * v y) := by ring
      _ = (1 / 2 : ℂ) * ((U_B * U_A) x y * v y) := by rw [hsq]
  have hS1 : (-star ((Real.sqrt 2 : ℂ)⁻¹)) * ∑ y : H, (U_A * U_B) x y * ((Real.sqrt 2 : ℂ)⁻¹ * v y) =
      -((1 / 2 : ℂ) * ∑ y : H, (U_A * U_B) x y * v y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc (-star ((Real.sqrt 2 : ℂ)⁻¹)) * ((U_A * U_B) x y * ((Real.sqrt 2 : ℂ)⁻¹ * v y))
        = -((star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹) * ((U_A * U_B) x y * v y)) := by ring
      _ = -((1 / 2 : ℂ) * ((U_A * U_B) x y * v y)) := by rw [hsq]
  rw [hS0, hS1, ← sub_eq_add_neg]
  simp only [sw2OrderSwapCommutator, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => by ring

theorem sw2_factor_iff_comm {H : Type*} [Fintype H] [DecidableEq H]
    (U_A U_B : Matrix H H ℂ) :
    sw2QuantumSwitch U_A U_B = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (U_B * U_A) ↔
      U_A * U_B = U_B * U_A := by
  constructor
  · intro hEq
    ext x y
    have hEntry := congrArg (fun M : Matrix (Fin 2 × H) (Fin 2 × H) ℂ => M (1, x) (1, y)) hEq
    simpa [sw2QuantumSwitch, projZ0, projZ1, Matrix.kronecker_apply] using hEntry
  · intro hComm
    unfold sw2QuantumSwitch
    rw [hComm, ← Matrix.add_kronecker, sw2_projZ0_add_projZ1]

/-- **Pillar 4 Theorem 2 (`sw2_indefinite_order_distinguishable_iff_noncommuting`):**
Indefinite causal order is distinguishable from definite causal order iff `[U_B, U_A] ≠ 0`
(equivalently `U_A * U_B ≠ U_B * U_A`), iff the Quantum Switch fails to factorize as
`1 ⊗ (U_B U_A)`, iff the `|+⟩ → |-⟩` postselected amplitude is nonzero on some target vector;
moreover `(pauliX, pauliY)` provides an explicit `2×2` unitary witness on `|0⟩`. -/
theorem sw2_indefinite_order_distinguishable_iff_noncommuting {H : Type*} [Fintype H]
    [DecidableEq H] (U_A U_B : Matrix H H ℂ) :
    ((sw2OrderSwapCommutator U_A U_B ≠ 0 ↔ U_A * U_B ≠ U_B * U_A) ∧
     (U_A * U_B ≠ U_B * U_A ↔
       sw2QuantumSwitch U_A U_B ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (U_B * U_A)) ∧
     (U_A * U_B ≠ U_B * U_A ↔
       ∃ v : H → ℂ, sw2MinusPostselect (sw2QuantumSwitch U_A U_B *ᵥ sw2PlusPrep v) ≠ 0)) ∧
    (IsUnitary pauliX ∧ IsUnitary pauliY ∧
     sw2OrderSwapCommutator pauliX pauliY ≠ 0 ∧
     pauliX * pauliY ≠ pauliY * pauliX ∧
     sw2MinusPostselect (sw2QuantumSwitch pauliX pauliY *ᵥ sw2PlusPrep ket0) ≠ 0) := by
  have hCommNe : sw2OrderSwapCommutator U_A U_B ≠ 0 ↔ U_A * U_B ≠ U_B * U_A := by
    unfold sw2OrderSwapCommutator
    rw [ne_eq, ne_eq, sub_eq_zero, eq_comm]
  have hFactorNe : U_A * U_B ≠ U_B * U_A ↔
      sw2QuantumSwitch U_A U_B ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (U_B * U_A) :=
    (sw2_factor_iff_comm U_A U_B).not.symm
  have hVecNe : U_A * U_B ≠ U_B * U_A ↔
      ∃ v : H → ℂ, sw2MinusPostselect (sw2QuantumSwitch U_A U_B *ᵥ sw2PlusPrep v) ≠ 0 := by
    simp only [sw2_minus_postselect_eq_half_commutator]
    rw [← hCommNe]
    constructor
    · intro hNe
      by_contra hAll
      push Not at hAll
      apply hNe
      ext i j
      have hv := congrFun (hAll (Pi.single j 1)) i
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hv
      have hHalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hv).resolve_left hHalf
    · rintro ⟨v, hv⟩ hZero
      apply hv
      rw [hZero, smul_zero, Matrix.zero_mulVec]
  have hPauliXY : pauliX * pauliY = Complex.I • pauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hPauliYX : pauliY * pauliX = (-Complex.I) • pauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hPauliComm : sw2OrderSwapCommutator pauliX pauliY = (-2 * Complex.I) • pauliZ := by
    unfold sw2OrderSwapCommutator
    rw [hPauliYX, hPauliXY]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ] <;> ring
  have hPauliCommNe : sw2OrderSwapCommutator pauliX pauliY ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h0
    rw [hPauliComm] at h00
    simp [pauliZ] at h00
  have hPauliMulNe : pauliX * pauliY ≠ pauliY * pauliX := by
    intro hEq
    apply hPauliCommNe
    unfold sw2OrderSwapCommutator
    rw [hEq, sub_self]
  have hKet0Ne :
      sw2MinusPostselect (sw2QuantumSwitch pauliX pauliY *ᵥ sw2PlusPrep ket0) ≠ 0 := by
    rw [sw2_minus_postselect_eq_half_commutator, hPauliComm]
    intro h0
    have hVal := congrFun h0 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliZ, ket0,
      Fin.isValue, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero,
      Pi.zero_apply] at hVal
    have hNegI : (-Complex.I : ℂ) = 0 := by
      calc
        (-Complex.I : ℂ) = (1 / 2 : ℂ) * (-2 * Complex.I) := by ring
        _ = 0 := hVal
    exact Complex.I_ne_zero (neg_eq_zero.mp hNegI)
  exact ⟨⟨hCommNe, hFactorNe, hVecNe⟩,
    pauliX_isUnitary, pauliY_isUnitary, hPauliCommNe, hPauliMulNe, hKet0Ne⟩

/-! ## Section 3: Corridor Decoherence Recovers Classical Definite Causal Order -/

/-- Control-qubit Z-basis dephasing CPTP channel on `ℂ² ⊗ H` (`Fin 2 × H`). -/
def sw2ControlDephaseChannel (H : Type*) [Fintype H] [DecidableEq H] :
    KrausChannel (Fin 2) (Fin 2 × H) (Fin 2 × H) where
  kraus i := (if i = 0 then projZ0 else projZ1) ⊗ₖ (1 : Matrix H H ℂ)
  tp := by
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [sw2_kronecker_conjTranspose, sw2_kronecker_conjTranspose,
      sw2_projZ0_herm, sw2_projZ1_herm, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      sw2_projZ0_sq, sw2_projZ1_sq, Matrix.one_mul,
      ← Matrix.add_kronecker, sw2_projZ0_add_projZ1, Matrix.one_kronecker_one]

/-- Partial corridor decoherence interpolating `(1 - t) • ρ + t • Φ_deph(ρ)` on Hermitian
matrices (`t ∈ [0, 1]`). -/
def sw2PartialControlDephase {H : Type*} [Fintype H] [DecidableEq H]
    (t : ℝ) (M : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) : Matrix (Fin 2 × H) (Fin 2 × H) ℂ :=
  ((1 - t : ℝ) : ℂ) • M + (t : ℂ) • (sw2ControlDephaseChannel H).apply M

theorem sw2_projZ0_sandwich (A : Matrix (Fin 2) (Fin 2) ℂ) :
    projZ0 * A * projZ0 = (A 0 0) • projZ0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul];
     simp [projZ0])

theorem sw2_projZ1_sandwich (A : Matrix (Fin 2) (Fin 2) ℂ) :
    projZ1 * A * projZ1 = (A 1 1) • projZ1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul];
     simp [projZ1])

theorem sw2_density_diag_nonneg (ρ : DensityState (Fin 2)) (i : Fin 2) :
    0 ≤ (ρ.mat i i).re := by
  have h := ρ.psd.2 (Pi.single i 1)
  have hEq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (ρ.mat *ᵥ Pi.single i 1) = ρ.mat i i := by
    simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]
  rw [hEq] at h
  exact h

theorem sw2_density_diag_real (ρ : DensityState (Fin 2)) (i : Fin 2) :
    ((ρ.mat i i).re : ℂ) = ρ.mat i i := by
  have hIm : (ρ.mat i i).im = 0 := ρ.isHermitian.diag_im_zero i
  exact Complex.ext rfl hIm.symm

theorem sw2_density_diag_sum (ρ : DensityState (Fin 2)) :
    (ρ.mat 0 0).re + (ρ.mat 1 1).re = 1 := by
  have hTr := congrArg Complex.re ρ.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re,
    Complex.one_re] at hTr
  exact hTr

/-- **Pillar 4 Theorem 3 (`sw2_corridor_decoherence_recovers_definite_order`):**
Control-basis corridor decoherence (`sw2ControlDephaseChannel H`, or `sw2PartialControlDephase 1`)
projects any Quantum Switch output `S (ρ_ctrl ⊗ ρ_sys) Sᴴ` onto the exact classical convex
mixture of definite causal orders `U_B U_A` (weight `p₀ = ρ_00`) and `U_A U_B` (weight `p₁ = ρ_11`),
as a `DensityState.mix`, while erasing `pauliX ⊗ 1` causal-order coherence (`trace = 0`). -/
theorem sw2_corridor_decoherence_recovers_definite_order {H : Type*} [Fintype H] [DecidableEq H]
    {U_A U_B : Matrix H H ℂ} (hA : IsUnitary U_A) (hB : IsUnitary U_B)
    (ρ_ctrl : DensityState (Fin 2)) (ρ_sys : DensityState H) :
    let swOut := (sw2SwitchChannel hA hB).applyDensity (ρ_ctrl.kronecker ρ_sys)
    let dephOut := (sw2ControlDephaseChannel H).applyDensity swOut
    let branchAB : DensityState H :=
      ⟨(U_B * U_A) * ρ_sys.mat * (U_B * U_A)ᴴ,
       ρ_sys.psd.conj_right (U_B * U_A),
       by
         calc ((U_B * U_A) * ρ_sys.mat * (U_B * U_A)ᴴ).trace
             = ((U_B * U_A) * (ρ_sys.mat * (U_B * U_A)ᴴ)).trace := by rw [Matrix.mul_assoc]
           _ = ((ρ_sys.mat * (U_B * U_A)ᴴ) * (U_B * U_A)).trace := Matrix.trace_mul_comm _ _
           _ = (ρ_sys.mat * ((U_B * U_A)ᴴ * (U_B * U_A))).trace := by rw [Matrix.mul_assoc]
           _ = ρ_sys.mat.trace := by rw [(sw2_isUnitary_mul hB hA).1, Matrix.mul_one]
           _ = 1 := ρ_sys.trace_one⟩
    let branchBA : DensityState H :=
      ⟨(U_A * U_B) * ρ_sys.mat * (U_A * U_B)ᴴ,
       ρ_sys.psd.conj_right (U_A * U_B),
       by
         calc ((U_A * U_B) * ρ_sys.mat * (U_A * U_B)ᴴ).trace
             = ((U_A * U_B) * (ρ_sys.mat * (U_A * U_B)ᴴ)).trace := by rw [Matrix.mul_assoc]
           _ = ((ρ_sys.mat * (U_A * U_B)ᴴ) * (U_A * U_B)).trace := Matrix.trace_mul_comm _ _
           _ = (ρ_sys.mat * ((U_A * U_B)ᴴ * (U_A * U_B))).trace := by rw [Matrix.mul_assoc]
           _ = ρ_sys.mat.trace := by rw [(sw2_isUnitary_mul hA hB).1, Matrix.mul_one]
           _ = 1 := ρ_sys.trace_one⟩
    let w : Fin 2 → ℝ := fun i => if i = 0 then (ρ_ctrl.mat 0 0).re else (ρ_ctrl.mat 1 1).re
    (∃ hwNonneg : ∀ i, 0 ≤ w i, ∃ hwSum : ∑ i, w i = 1,
      dephOut = DensityState.mix w hwNonneg hwSum
        (fun i => if i = 0 then ket0State.kronecker branchAB else ket1State.kronecker branchBA)) ∧
    sw2PartialControlDephase 1 swOut.mat = dephOut.mat ∧
    ((pauliX ⊗ₖ (1 : Matrix H H ℂ)) * dephOut.mat).trace = 0 := by
  intro swOut dephOut branchAB branchBA w
  have hwNonneg : ∀ i : Fin 2, 0 ≤ w i := by
    intro i; fin_cases i
    · exact sw2_density_diag_nonneg ρ_ctrl 0
    · exact sw2_density_diag_nonneg ρ_ctrl 1
  have hwSum : ∑ i : Fin 2, w i = 1 := by
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, w]
    exact sw2_density_diag_sum ρ_ctrl
  have hDephEq : dephOut.mat =
      (ρ_ctrl.mat 0 0) • (projZ0 ⊗ₖ ((U_B * U_A) * ρ_sys.mat * (U_B * U_A)ᴴ)) +
      (ρ_ctrl.mat 1 1) • (projZ1 ⊗ₖ ((U_A * U_B) * ρ_sys.mat * (U_A * U_B)ᴴ)) := by
    change (sw2ControlDephaseChannel H).apply
      ((sw2SwitchChannel hA hB).apply (ρ_ctrl.mat ⊗ₖ ρ_sys.mat)) = _
    have hSwMat : (sw2SwitchChannel hA hB).apply (ρ_ctrl.mat ⊗ₖ ρ_sys.mat) =
        (projZ0 * ρ_ctrl.mat * projZ0) ⊗ₖ ((U_B * U_A) * ρ_sys.mat * (U_B * U_A)ᴴ) +
        (projZ0 * ρ_ctrl.mat * projZ1) ⊗ₖ ((U_B * U_A) * ρ_sys.mat * (U_A * U_B)ᴴ) +
        (projZ1 * ρ_ctrl.mat * projZ0) ⊗ₖ ((U_A * U_B) * ρ_sys.mat * (U_B * U_A)ᴴ) +
        (projZ1 * ρ_ctrl.mat * projZ1) ⊗ₖ ((U_A * U_B) * ρ_sys.mat * (U_A * U_B)ᴴ) := by
      simp only [sw2SwitchChannel, KrausChannel.apply, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, sw2QuantumSwitch]
      rw [Matrix.conjTranspose_add, sw2_kronecker_conjTranspose, sw2_kronecker_conjTranspose,
        sw2_projZ0_herm, sw2_projZ1_herm]
      simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul]
      abel
    rw [hSwMat, (sw2ControlDephaseChannel H).apply_add, (sw2ControlDephaseChannel H).apply_add,
      (sw2ControlDephaseChannel H).apply_add]
    have hTerm : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix H H ℂ),
        (sw2ControlDephaseChannel H).apply (A ⊗ₖ B) =
          (projZ0 * A * projZ0 + projZ1 * A * projZ1) ⊗ₖ B := by
      intro A B
      simp only [sw2ControlDephaseChannel, KrausChannel.apply, Fin.sum_univ_two, Fin.isValue,
        ↓reduceIte, one_ne_zero]
      rw [sw2_kronecker_conjTranspose, sw2_kronecker_conjTranspose,
        sw2_projZ0_herm, sw2_projZ1_herm, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_kronecker]
    rw [hTerm, hTerm, hTerm, hTerm]
    simp only [Matrix.mul_assoc]
    have h00 : projZ0 * (projZ0 * (ρ_ctrl.mat * (projZ0 * projZ0))) = (ρ_ctrl.mat 0 0) • projZ0 := by
      rw [sw2_projZ0_sq, ← Matrix.mul_assoc, sw2_projZ0_sq, ← Matrix.mul_assoc, sw2_projZ0_sandwich]
    have h01z0 : projZ0 * (projZ0 * (ρ_ctrl.mat * (projZ1 * projZ0))) = 0 := by
      rw [sw2_projZ1_mul_projZ0, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have h01z1 : projZ1 * (projZ0 * (ρ_ctrl.mat * (projZ1 * projZ1))) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sw2_projZ1_mul_projZ0, Matrix.zero_mul,
        Matrix.zero_mul]
    have h10z0 : projZ0 * (projZ1 * (ρ_ctrl.mat * (projZ0 * projZ0))) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sw2_projZ0_mul_projZ1, Matrix.zero_mul,
        Matrix.zero_mul]
    have h10z1 : projZ1 * (projZ1 * (ρ_ctrl.mat * (projZ0 * projZ1))) = 0 := by
      rw [sw2_projZ0_mul_projZ1, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have h11 : projZ1 * (projZ1 * (ρ_ctrl.mat * (projZ1 * projZ1))) = (ρ_ctrl.mat 1 1) • projZ1 := by
      rw [sw2_projZ1_sq, ← Matrix.mul_assoc, sw2_projZ1_sq, ← Matrix.mul_assoc, sw2_projZ1_sandwich]
    have h00z1 : projZ1 * (projZ0 * (ρ_ctrl.mat * (projZ0 * projZ1))) = 0 := by
      rw [sw2_projZ0_mul_projZ1, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have h11z0 : projZ0 * (projZ1 * (ρ_ctrl.mat * (projZ1 * projZ0))) = 0 := by
      rw [sw2_projZ1_mul_projZ0, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    rw [h00, h00z1, h01z0, h01z1, h10z0, h10z1, h11z0, h11]
    simp only [add_zero, zero_add, sw2_kronecker_zero_left, Matrix.smul_kronecker]
  refine ⟨⟨hwNonneg, hwSum, ?_⟩, ?_, ?_⟩
  · apply DensityState.ext
    rw [hDephEq]
    simp only [DensityState.mix, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, w,
      DensityState.kronecker, ket0State_mat_eq, ket1State_mat_eq, sw2_density_diag_real]
    rfl
  · simp only [sw2PartialControlDephase, sub_self, Complex.ofReal_zero, Complex.ofReal_one,
      zero_smul, one_smul, zero_add]
    rfl
  · rw [hDephEq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker]
    have hTrX0 : (pauliX * projZ0).trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_two, pauliX, projZ0]
    have hTrX1 : (pauliX * projZ1).trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_two, pauliX, projZ1]
    rw [hTrX0, hTrX1]
    simp

end

end MultiObserverQRFGluing
