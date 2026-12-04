import OperationalSpace.Models.QuantumL3
import CausalFlowPhysics.DecoherenceAndClassicality
import CausalSpaceProjection.SpaceHierarchy
import CausalSpaceProjection.ProjectionTaxonomy
import Becoming.Kernel.Modal

/-!
# Frauchiger–Renner (2018) on an Explicit 4-Qubit Unitary Memory-Register Model

Part of `MultiObserverNoGo` (Row `CFP4`, 4 December 2026). Formalizes the Frauchiger–Renner
extended Wigner's friend paradox with **explicit friend memory registers** on 4 qubits
`(R, Fbar) × (S, F)` (`(Fin 2 × Fin 2) × (Fin 2 × Fin 2)`):

1. **4-Qubit Unitary Circuit Construction (`frFourQubitKet`):**
   - Coin `R` prepared in `√(1/3)|0⟩ + √(2/3)|1⟩`;
   - Friend `Fbar` records `R` into `Fbar` via `CNOT`;
   - Controlled preparation maps `Fbar = 0 ↦ |0⟩_S`, `Fbar = 1 ↦ |+⟩_S` (`hadamardU`);
   - Friend `F` records `S` into `F` via `CNOT`.
   - `fr_four_qubit_eq_hardy_embed`: proves exact state equality with the 4-qubit encoded Hardy ket
     `(|00⟩|00⟩ + |11⟩|00⟩ + |11⟩|11⟩)/√3`.
2. **Exact Born-Probability Theorems on the 4-Qubit State:**
   - `fr_ok_ok_prob_eq_one_twelfth`: `P(wbar = ok, w = ok) = 1 / 12 > 0`;
   - `fr_three_zero_transitions`: bundles the three exact zero-amplitude transitions encoding
     `r = 1 ⇒ w = fail`, `r = 0 ∧ z = 1` vanishes (`z = 1 ⇒ r = 1`), and `wbar = ok ⇒ z = 1`.
3. **Run-Conditional Epistemic Reconstruction `hRun → (Q) → (C) → (S) → False` (`frauchiger_renner_nogo`):**
   Given an occurring `(ok, ok)` run (`certain .Wbar .wbarOk ∧ certain .W .wOk`, motivated physically
   by `fr_ok_ok_prob_eq_one_twelfth`), flattened Quantum Soundness `(Q)`, Cross-Agent Consistency
   `(C)`, and Single-Outcome `(S)` are mutually inconsistent.
4. **Perspectival Escape & Measurement Disturbance (`fr_perspectival_model_satisfies_Q_and_S`,
   `fr_superobserver_basis_disturbs_friend`, `fr_lab_proj_noncommutes_with_pointer`):**
   Constructs a truth-table witness satisfying `(Q)` non-vacuously and `(S)` globally where only
   cross-agent transfer `(C)` fails, alongside non-commuting superobserver/pointer projectors and
   `CausalSpaceProjection.stage4_strictly_separated_from_stage3_decoherence`.

All declarations are named and non-private, avoid `lemma`/`class`/`instance`/`opaque`/`partial`/
`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, and depend only on Lean's standard axioms.
-/

namespace MultiObserverNoGo

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer OperationalSpace OperationalSpace.Models.QuantumL3
open CausalFlowPhysics CausalSpaceProjection

/-! ## Section 1: Explicit 4-Qubit Unitary Memory-Register Construction -/

/-- CNOT measurement unitary `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ X` on `Fin 2 × Fin 2`. -/
def frCnotUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pointerControlledUnitary (fun i : Fin 2 => match i with | 0 => 1 | 1 => bellPauliX)

theorem frCnotUnitary_isUnitary : IsUnitary frCnotUnitary := by
  refine pointerControlledUnitary_isUnitary _ fun i => ?_
  fin_cases i
  · exact isUnitary_one
  · exact ⟨by rw [bellPauliX_isHermitian.eq, bellPauliX_sq],
           by rw [bellPauliX_isHermitian.eq, bellPauliX_sq]⟩

/-- Initial 4-qubit state `(√(1/3)|0⟩ + √(2/3)|1⟩)_R ⊗ |0⟩_Fbar ⊗ |0⟩_S ⊗ |0⟩_F`. -/
noncomputable def frInit4Ket : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ
  | ((0, 0), (0, 0)) => ((1 / Real.sqrt 3 : ℝ) : ℂ)
  | ((1, 0), (0, 0)) => ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ)
  | _ => 0

/-- Controlled Hadamard unitary preparing spin `S` conditional on `Fbar` (`0 ↦ I`, `1 ↦ hadamardU`),
leaving `R` and `F` untouched. -/
noncomputable def frPrepUnitary :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 ∧ p.2.2 = q.2.2 then
      (if p.1.2 = 0 then (if p.2.1 = q.2.1 then 1 else 0) else hadamardU p.2.1 q.2.1)
    else 0

theorem frPrepUnitary_isUnitary : IsUnitary frPrepUnitary := by
  have hH := hadamardU_isUnitary
  constructor
  · ext ⟨⟨r₁, fb₁⟩, ⟨s₁, f₁⟩⟩ ⟨⟨r₂, fb₂⟩, ⟨s₂, f₂⟩⟩
    simp only [frPrepUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hrf : r₁ = r₂ ∧ fb₁ = fb₂ ∧ f₁ = f₂
    · rcases hrf with ⟨rfl, rfl, rfl⟩
      have hsum :
          (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            star (if a = r₁ ∧ b = fb₁ ∧ d = f₁ then
              (if b = 0 then (if c = s₁ then (1 : ℂ) else 0) else hadamardU c s₁) else 0) *
            (if a = r₁ ∧ b = fb₁ ∧ d = f₁ then
              (if b = 0 then (if c = s₂ then (1 : ℂ) else 0) else hadamardU c s₂) else 0)) =
          ∑ c : Fin 2,
            star (if fb₁ = 0 then (if c = s₁ then (1 : ℂ) else 0) else hadamardU c s₁) *
            (if fb₁ = 0 then (if c = s₂ then (1 : ℂ) else 0) else hadamardU c s₂) := by
        rw [Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single fb₁]
          · refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single f₁]
            · simp
            · intro d _ hd; simp [hd]
            · intro hf; exact absurd (Finset.mem_univ f₁) hf
          · intro b _ hb; simp [hb]
          · intro hfb; exact absurd (Finset.mem_univ fb₁) hfb
        · intro a _ ha; simp [ha]
        · intro hr; exact absurd (Finset.mem_univ r₁) hr
      rw [hsum]
      fin_cases fb₁
      · fin_cases s₁ <;> fin_cases s₂ <;> simp
      · have hu := congrFun (congrFun hH.1 s₁) s₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
    · have hneq : ((r₁, fb₁), (s₁, f₁)) ≠ ((r₂, fb₂), (s₂, f₂)) := by
        intro h
        exact hrf ⟨congrArg (fun x => x.1.1) h, congrArg (fun x => x.1.2) h,
          congrArg (fun x => x.2.2) h⟩
      rw [if_neg hneq]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      by_cases h1 : a = r₁ ∧ b = fb₁ ∧ d = f₁
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        have h2 : ¬ (a = r₂ ∧ b = fb₂ ∧ d = f₂) := fun ⟨hr, hfb, hf⟩ => hrf ⟨hr, hfb, hf⟩
        simp [h2]
      · simp [h1]
  · ext ⟨⟨r₁, fb₁⟩, ⟨s₁, f₁⟩⟩ ⟨⟨r₂, fb₂⟩, ⟨s₂, f₂⟩⟩
    simp only [frPrepUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hrf : r₁ = r₂ ∧ fb₁ = fb₂ ∧ f₁ = f₂
    · rcases hrf with ⟨rfl, rfl, rfl⟩
      have hsum :
          (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            (if r₁ = a ∧ fb₁ = b ∧ f₁ = d then
              (if fb₁ = 0 then (if s₁ = c then (1 : ℂ) else 0) else hadamardU s₁ c) else 0) *
            star (if r₁ = a ∧ fb₁ = b ∧ f₁ = d then
              (if fb₁ = 0 then (if s₂ = c then (1 : ℂ) else 0) else hadamardU s₂ c) else 0)) =
          ∑ c : Fin 2,
            (if fb₁ = 0 then (if s₁ = c then (1 : ℂ) else 0) else hadamardU s₁ c) *
            star (if fb₁ = 0 then (if s₂ = c then (1 : ℂ) else 0) else hadamardU s₂ c) := by
        rw [Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single fb₁]
          · refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single f₁]
            · simp
            · intro d _ hd; simp [hd.symm]
            · intro hf; exact absurd (Finset.mem_univ f₁) hf
          · intro b _ hb; simp [hb.symm]
          · intro hfb; exact absurd (Finset.mem_univ fb₁) hfb
        · intro a _ ha; simp [ha.symm]
        · intro hr; exact absurd (Finset.mem_univ r₁) hr
      rw [hsum]
      fin_cases fb₁
      · fin_cases s₁ <;> fin_cases s₂ <;> simp
      · have hu := congrFun (congrFun hH.2 s₁) s₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
    · have hneq : ((r₁, fb₁), (s₁, f₁)) ≠ ((r₂, fb₂), (s₂, f₂)) := by
        intro h
        exact hrf ⟨congrArg (fun x => x.1.1) h, congrArg (fun x => x.1.2) h,
          congrArg (fun x => x.2.2) h⟩
      rw [if_neg hneq]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      by_cases h1 : r₁ = a ∧ fb₁ = b ∧ f₁ = d
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        have h2 : ¬ (r₂ = r₁ ∧ fb₂ = fb₁ ∧ f₂ = f₁) := fun ⟨hr, hfb, hf⟩ =>
          hrf ⟨hr.symm, hfb.symm, hf.symm⟩
        simp [h2]
      · simp [h1]

/-- Complete 4-qubit Frauchiger–Renner state after `CNOT_{R→Fbar}`, `frPrepUnitary`, and `CNOT_{S→F}`. -/
noncomputable def frFourQubitKet : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ :=
  ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ frCnotUnitary) *ᵥ
    (frPrepUnitary *ᵥ
      ((frCnotUnitary ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *ᵥ frInit4Ket))

/-- Isometric 4-qubit embedding of the 2-qubit Hardy state `(|00⟩|00⟩ + |11⟩|00⟩ + |11⟩|11⟩)/√3`. -/
noncomputable def frHardyEmbedKet : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ
  | ((0, 0), (0, 0)) => ((1 / Real.sqrt 3 : ℝ) : ℂ)
  | ((1, 1), (0, 0)) => ((1 / Real.sqrt 3 : ℝ) : ℂ)
  | ((1, 1), (1, 1)) => ((1 / Real.sqrt 3 : ℝ) : ℂ)
  | _ => 0

theorem fr_sqrt_two_mul_inv_sqrt_two_div_three :
    ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp

/-- **Explicit 4-Qubit Isometric Reduction (`fr_four_qubit_eq_hardy_embed`):**
The explicit 4-qubit unitary circuit (`CNOT_{R→Fbar} → Ctrl-H → CNOT_{S→F}`) equals `frHardyEmbedKet`. -/
theorem fr_four_qubit_eq_hardy_embed : frFourQubitKet = frHardyEmbedKet := by
  have hstep1 :
      ((frCnotUnitary ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *ᵥ frInit4Ket) =
      fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
        match p with
        | ((0, 0), (0, 0)) => ((1 / Real.sqrt 3 : ℝ) : ℂ)
        | ((1, 1), (0, 0)) => ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ)
        | _ => 0 := by
    ext ⟨⟨r, fb⟩, ⟨s, f⟩⟩
    fin_cases r <;> fin_cases fb <;> fin_cases s <;> fin_cases f <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        frCnotUnitary, pointerControlledUnitary, bellPauliX, frInit4Ket]
  have hstep2 :
      frPrepUnitary *ᵥ ((frCnotUnitary ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *ᵥ frInit4Ket) =
      fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
        match p with
        | ((0, 0), (0, 0)) => ((1 / Real.sqrt 3 : ℝ) : ℂ)
        | ((1, 1), (0, 0)) => ((1 / Real.sqrt 3 : ℝ) : ℂ)
        | ((1, 1), (1, 0)) => ((1 / Real.sqrt 3 : ℝ) : ℂ)
        | _ => 0 := by
    have hmul2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ) / Real.sqrt 3) = (Real.sqrt 3 : ℂ)⁻¹ := by
      have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    rw [hstep1]
    ext ⟨⟨r, fb⟩, ⟨s, f⟩⟩
    fin_cases r <;> fin_cases fb <;> fin_cases s <;> fin_cases f
    all_goals
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        frPrepUnitary, hadamardU]
    all_goals
      try exact hmul2
  unfold frFourQubitKet
  rw [hstep2]
  ext ⟨⟨r, fb⟩, ⟨s, f⟩⟩
  fin_cases r <;> fin_cases fb <;> fin_cases s <;> fin_cases f <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      frCnotUnitary, pointerControlledUnitary, bellPauliX, frHardyEmbedKet]

theorem frFourQubitKet_norm : star frFourQubitKet ⬝ᵥ frFourQubitKet = 1 := by
  rw [fr_four_qubit_eq_hardy_embed]
  have hs3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    frHardyEmbedKet, Complex.star_def, Complex.conj_ofReal, mul_zero,
    add_zero, zero_add, hs3]
  norm_num

/-! ## Section 2: Exact Superobserver Measurement Projections & Four Born Checks -/

/-- Superobserver `ok` lab state `(|0,0⟩ - |1,1⟩)/√2` on `(R, Fbar)` or `(S, F)`. -/
noncomputable def frLabOkKet : Fin 2 × Fin 2 → ℂ
  | (0, 0) => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  | (1, 1) => -((1 / Real.sqrt 2 : ℝ) : ℂ)
  | _ => 0

theorem fr_inv_sqrt2_sq :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- **Exact `1/12` Occurrence Probability (`fr_ok_ok_prob_eq_one_twelfth`):**
`P(Wbar = ok, W = ok) = |⟨ok_Lbar, ok_L | Ψ_FR⟩|^2 = 1 / 12 > 0`. -/
theorem fr_ok_ok_prob_eq_one_twelfth :
    let amp := star (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
      frLabOkKet p.1 * frLabOkKet p.2) ⬝ᵥ frFourQubitKet
    ‖amp‖ ^ 2 = (1 / 12 : ℝ) ∧ (0 : ℝ) < ‖amp‖ ^ 2 := by
  dsimp only
  rw [fr_four_qubit_eq_hardy_embed]
  have hamp :
      star (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
        frLabOkKet p.1 * frLabOkKet p.2) ⬝ᵥ frHardyEmbedKet =
      ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) := by
    have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      frLabOkKet, frHardyEmbedKet, Complex.star_def, map_neg, Complex.conj_ofReal, star_mul',
      mul_zero, add_zero, zero_add]
    push_cast
    ring_nf
    rw [hinv2]
    ring
  rw [hamp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hval : (1 / (2 * Real.sqrt 3) : ℝ) ^ 2 = 1 / 12 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hval]
  exact ⟨rfl, by norm_num⟩

/-- **Three Zero-Amplitude Transition Chains:**
1. `r = 1 ∧ w = ok` has amplitude `0` (`r = t ⇒ w = fail`);
2. `r = 0 ∧ z = 1` has amplitude `0` (`z = ↑ ⇒ r = t`);
3. `wbar = ok ∧ z = 0` has amplitude `0` (`wbar = ok ⇒ z = ↑`). -/
theorem fr_three_zero_transitions :
    (star (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
      (if p.1 = (1, 1) then (1 : ℂ) else 0) * frLabOkKet p.2) ⬝ᵥ frFourQubitKet = 0) ∧
    frFourQubitKet ((0, 0), (1, 1)) = 0 ∧
    (star (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
      frLabOkKet p.1 * (if p.2 = (0, 0) then (1 : ℂ) else 0)) ⬝ᵥ frFourQubitKet = 0) := by
  rw [fr_four_qubit_eq_hardy_embed]
  refine ⟨?_, rfl, ?_⟩
  · simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, frLabOkKet, frHardyEmbedKet]
  · simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, frLabOkKet, frHardyEmbedKet]

/-! ## Section 3: Epistemic No-Go `(Q) ∧ (C) ∧ (S) → False` & Perspectival Escape -/

inductive FRAgent where
  | Fbar
  | F
  | Wbar
  | W
  deriving DecidableEq

inductive FRClaim where
  | rTail
  | zUp
  | wbarOk
  | wFail
  | wOk
  deriving DecidableEq

/-- Assumption `(Q)`: quantum soundness against the verified 4-qubit zero-amplitude transitions. -/
def FRQuantumSoundness (certain : FRAgent → FRClaim → Prop) : Prop :=
  (certain .Wbar .wbarOk → certain .Wbar .zUp) ∧
  (certain .F .zUp → certain .F .rTail) ∧
  (certain .Fbar .rTail → certain .Fbar .wFail)

/-- Assumption `(C)`: cross-agent consistency (if `a₁` trusts `a₂` and `a₂` is certain of `p`,
then `a₁` is certain of `p`). -/
def FRConsistency (certain : FRAgent → FRClaim → Prop) : Prop :=
  (certain .Wbar .zUp → certain .F .zUp) ∧
  (certain .F .rTail → certain .Fbar .rTail) ∧
  (certain .Fbar .wFail → certain .W .wFail)

/-- Assumption `(S)`: single-outcome consistency on the occurring `(ok, ok)` run. -/
def FRSingleOutcome (certain : FRAgent → FRClaim → Prop) : Prop :=
  ∀ a : FRAgent, ¬ (certain a .wOk ∧ certain a .wFail)

/-- **Frauchiger–Renner No-Go (`frauchiger_renner_nogo`):**
On any occurring `(wbar = ok, w = ok)` run (`prob = 1/12 > 0`), `(Q)`, `(C)`, and `(S)` cannot
all hold simultaneously. -/
theorem frauchiger_renner_nogo (certain : FRAgent → FRClaim → Prop)
    (hRun : certain .Wbar .wbarOk ∧ certain .W .wOk)
    (hQ : FRQuantumSoundness certain)
    (hC : FRConsistency certain)
    (hS : FRSingleOutcome certain) :
    False := by
  have hz : certain .Wbar .zUp := hQ.1 hRun.1
  have hzF : certain .F .zUp := hC.1 hz
  have hrF : certain .F .rTail := hQ.2.1 hzF
  have hrFb : certain .Fbar .rTail := hC.2.1 hrF
  have hwfFb : certain .Fbar .wFail := hQ.2.2 hrFb
  have hwfW : certain .W .wFail := hC.2.2 hwfFb
  exact hS .W ⟨hRun.2, hwfW⟩

/-- Non-vacuous perspectival certainty predicate where every agent's own `(Q)` inference holds
from an inhabited observation inside its perspective, `(S)` holds globally, and only `(C)` fails. -/
def perspectivalCertain : FRAgent → FRClaim → Prop
  | .Wbar, .wbarOk => True
  | .Wbar, .zUp => True
  | .F, .zUp => True
  | .F, .rTail => True
  | .Fbar, .rTail => True
  | .Fbar, .wFail => True
  | .W, .wOk => True
  | _, _ => False

/-- **Perspectival Escape Witness (`fr_perspectival_model_satisfies_Q_and_S`):**
Every `(Q)` implication has a non-vacuously true antecedent, `(S)` holds for every agent,
the occurring `(wbar = ok, w = ok)` run holds, and ONLY cross-agent consistency `(C)` fails. -/
theorem fr_perspectival_model_satisfies_Q_and_S :
    (perspectivalCertain .Wbar .wbarOk ∧ perspectivalCertain .W .wOk) ∧
    (perspectivalCertain .F .zUp ∧ perspectivalCertain .Fbar .rTail) ∧
    FRQuantumSoundness perspectivalCertain ∧
    FRSingleOutcome perspectivalCertain ∧
    ¬ FRConsistency perspectivalCertain := by
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_, ?_, ?_⟩
  · exact ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  · intro a ⟨h1, h2⟩
    cases a <;> simp [perspectivalCertain] at h1 h2
  · intro hC
    exact hC.2.2 trivial

/-- **Superobserver Basis Disturbance (`fr_superobserver_basis_disturbs_friend`):**
Measuring `W` in the `{|ok⟩, |fail⟩}` basis on `S` (or `(S, F)`) fails to commute with the friend's
`Z` pointer basis `{|0⟩, |1⟩}`, turning `|+⟩`'s `X`-plus probability from `1` to `1/2` and
separating Stage-3 decoherence from Stage-4 conditional branches (`ProjectionTaxonomy`). -/
theorem fr_superobserver_basis_disturbs_friend :
    ‖star frLabOkKet ⬝ᵥ (fun p : Fin 2 × Fin 2 => if p = (0, 0) then (1 : ℂ) else 0)‖ ^ 2 =
      (1 / 2 : ℝ) ∧
    projXPlusEffect.eval (densityToState plusState) = 1 ∧
    projXPlusEffect.eval
      (pauliZLudersInstrument.totalChannel.applyState (densityToState plusState)) = 1 / 2 ∧
    traceDist (LayerJoins.pinch.applyDensity ketPlusState) (plusZBranch true) = 1 / 2 := by
  have hov :
      ‖star frLabOkKet ⬝ᵥ (fun p : Fin 2 × Fin 2 => if p = (0, 0) then (1 : ℂ) else 0)‖ ^ 2 =
        (1 / 2 : ℝ) := by
    have hdot :
        star frLabOkKet ⬝ᵥ (fun p : Fin 2 × Fin 2 => if p = (0, 0) then (1 : ℂ) else 0) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      simp [dotProduct, frLabOkKet]
    rw [hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hd := l3_pauliZ_instrument_disturbs_plusState
  have hs := stage4_strictly_separated_from_stage3_decoherence
  exact ⟨hov, hd.1, hd.2.1, (hs.2.2.2.2.2.1 true).2⟩

/-- Explicit projector non-commutativity `[|ok⟩⟨ok|, |0,0⟩⟨0,0|] ≠ 0` on the friend's 2-qubit lab. -/
theorem fr_lab_proj_noncommutes_with_pointer :
    let pOk : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.vecMulVec frLabOkKet (star frLabOkKet)
    let ptr0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun i j => if i = (0, 0) ∧ j = (0, 0) then 1 else 0
    pOk * ptr0 ≠ ptr0 * pOk := by
  intro pOk ptr0 hcomm
  have h10 := congrFun (congrFun hcomm (1, 1)) (0, 0)
  simp only [pOk, ptr0, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.of_apply,
    frLabOkKet, Complex.star_def, Complex.conj_ofReal, Fintype.sum_prod_type, Fin.sum_univ_two] at h10
  norm_num at h10

end MultiObserverNoGo
