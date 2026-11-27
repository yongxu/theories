import GenerativeViability.Core
import QuantumOperatorLayer.QuantumOperatorBase
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.SubalgebraBoundary
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Dynamic Subalgebra Boundary & Disturbance (`GenerativeViability.DynamicSubalgebraBoundary`)

AI-written (Stage 2B, 27 November 2026) on branch `feat/generative-viability-core-20261127`.
Layer 3 (`L3`) bridge leaf connecting `GenerativeViability.Core` (`L1`) to
`QuantumOperatorLayer` (`QuantumOperatorBase`, `IncompatibleObservables`, `SubalgebraBoundary`):

1. **Operational Subalgebra Worst-Case Outcome Headroom (`subalgebraHeadroom`, `ExtNat`):**
   Minimizes over `A`-measurable finite POVMs (`MeasurablePOVM`) on a nonempty outcome set `κ`
   and response maps `resp : κ → Rem` (`∀ k, resp k ∈ remedies`) the worst-case positive-probability
   outcome debit across `states`, returning `.inf` whenever the feasible set is empty
   (`subalgebraHeadroom_eq_inf_of_remedies_nil`).
2. **Operational Widening (`operational_subalgebra_widening_lowers_burden` & `operational_widening_qubit_witness`):**
   On `A₀ := localSubalgebra I J` with multiplicity block `j₀ ≠ j₁ : J α₀`, `B := drainWitnessOp`,
   and `A₁ := A₀ ⊔ StarAlgebra.adjoin ℂ {B}`, coherent states `ρ₊` (`drainWitnessState`) and `ρ₋`
   (`drainMinusState`) satisfy `E_{A₀} ρ₊ = E_{A₀} ρ₋`, forcing `V_{A₀}^{wc} = .fin d`, while
   orthogonal projections `P₊, P₋ ∈ A₁` give `V_{A₁}^{wc} = .fin 0` and
   `V_{A₁}^{wc} + ifaceDraw_L3 A₁ < V_{A₀}^{wc} + ifaceDraw_L3 A₀` whenever `Δiface < d`.
   `operational_widening_qubit_witness` evaluates the exact distinguishing projection family
   `P₁ = witnessProjFamily` against commuting `M = B` via `projMeasTotalBurden`.
3. **Commutative Reduction to L1 (`commutative_subalgebra_reduces_to_partition`):**
   On sector-pure diagonal states `diagPure : Λ → DensityState (SectorIdx (fun _ => Unit) J)`
   (`edgeLaw (diagPure λ) = diracDist λ`), `V_A^{wc}` equals the maximum over occupied sectors of
   L1 singleton-fiber `Core.fiberHeadroom` with `0` Lüders disturbance.
4. **Compatible-Set Lüders Disturbance (`luders_disturbance_enters_ifaceDraw` & `incompatible_probe_raises_l3_burden`):**
   `maxDisturbDraw` vanishes for commuting observables (`luders_nondisturb_iff_commute`) and is
   at least `scale` on `(pauliZProj, pauliX, plusState)`, raising `projMeasTotalBurden` over
   commuting `(pauliZProj, pauliZ, plusState)` whenever `0 < scale`.
-/

namespace GenerativeViability

open Becoming
open QuantumOperatorLayer
open scoped Matrix BigOperators

/-! ## 1. `A`-Measurable POVMs, Operational Headroom `V_A^{wc}`, and `ifaceDraw_L3` -/

structure MeasurablePOVM {n : Type*} [Fintype n] [DecidableEq n]
    (A : Set (Matrix n n ℂ)) (κ : Type) [Fintype κ] where
  elem : κ → Matrix n n ℂ
  mem : ∀ k, elem k ∈ A
  psd : ∀ k, IsPosSemidef (elem k)
  sum_one : ∑ k, elem k = 1

noncomputable def povmStateDebit {n Rem : Type} [Fintype n] [DecidableEq n]
    (remDebit : DensityState n → Rem → ℕ) {κ : Type} [Fintype κ]
    (E : κ → Matrix n n ℂ) (resp : κ → Rem) (ρ : DensityState n) : ℕ :=
  open Classical in
  Finset.sup (Finset.univ.filter (fun k => 0 < (E k * ρ.mat).trace.re))
    (fun k => remDebit ρ (resp k))

noncomputable def povmWorstDebit {n Rem : Type} [Fintype n] [DecidableEq n]
    (states : List (DensityState n)) (remDebit : DensityState n → Rem → ℕ)
    {κ : Type} [Fintype κ] (E : κ → Matrix n n ℂ) (resp : κ → Rem) : ℕ :=
  open Classical in
  states.toFinset.sup (povmStateDebit remDebit E resp)

noncomputable def subalgebraHeadroom {n Rem : Type} [Fintype n] [DecidableEq n]
    (A : Set (Matrix n n ℂ)) (states : List (DensityState n))
    (remedies : List Rem) (remDebit : DensityState n → Rem → ℕ) :
    Becoming.EndogenousHeadroomDP.ExtNat :=
  open Classical in
  let S := { v : ℕ | ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (P : MeasurablePOVM A κ)
    (resp : κ → Rem), (∀ k, resp k ∈ remedies) ∧ v = povmWorstDebit states remDebit P.elem resp }
  if S.Nonempty then .fin (sInf S) else .inf

noncomputable def maxDisturbDraw {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (M : Matrix n n ℂ) (compat : List (DensityState n)) (scale : ℕ) : ℕ :=
  open Classical in
  compat.toFinset.sup (fun ρ =>
    Nat.ceil ((scale : ℝ) * |(M * (ludersChannel P hP).apply ρ.mat - M * ρ.mat).trace.re|))

noncomputable def ifaceDraw_L3 {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (A : StarSubalgebra ℂ (Matrix n n ℂ))
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (M : Matrix n n ℂ) (compat : List (DensityState n)) (scale : ℕ) : ℕ :=
  Module.finrank ℂ A + maxDisturbDraw P hP M compat scale

noncomputable def projMeasTotalBurden {n Rem κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]
    (A : StarSubalgebra ℂ (Matrix n n ℂ))
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (resp : κ → Rem) (states : List (DensityState n))
    (remDebit : DensityState n → Rem → ℕ)
    (M : Matrix n n ℂ) (compat : List (DensityState n)) (scale : ℕ) :
    Becoming.EndogenousHeadroomDP.ExtNat :=
  Becoming.EndogenousHeadroomDP.extAdd
    (.fin (povmWorstDebit states remDebit P resp))
    (.fin (ifaceDraw_L3 A P hP M compat scale))

theorem exists_pos_outcome_of_povm {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]
    {A : Set (Matrix n n ℂ)} (P : MeasurablePOVM A κ) (ρ : DensityState n) :
    ∃ k : κ, 0 < (P.elem k * ρ.mat).trace.re := by
  have hSum : ∑ k : κ, (P.elem k * ρ.mat).trace.re = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, P.sum_one, Matrix.one_mul, ρ.trace_re]
  by_contra hAll
  push Not at hAll
  have hLe : ∑ k : κ, (P.elem k * ρ.mat).trace.re ≤ 0 :=
    Finset.sum_nonpos fun k _ => hAll k
  linarith

theorem le_povmStateDebit_of_pos {n Rem κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]
    (remDebit : DensityState n → Rem → ℕ) (E : κ → Matrix n n ℂ) (resp : κ → Rem)
    (ρ : DensityState n) {k : κ} (hk : 0 < (E k * ρ.mat).trace.re) :
    remDebit ρ (resp k) ≤ povmStateDebit remDebit E resp ρ := by
  classical
  unfold povmStateDebit
  exact Finset.le_sup (f := fun j => remDebit ρ (resp j))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

theorem povmStateDebit_le_iff {n Rem κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]
    (remDebit : DensityState n → Rem → ℕ) (E : κ → Matrix n n ℂ) (resp : κ → Rem)
    (ρ : DensityState n) (d : ℕ) :
    povmStateDebit remDebit E resp ρ ≤ d ↔
      ∀ k : κ, 0 < (E k * ρ.mat).trace.re → remDebit ρ (resp k) ≤ d := by
  classical
  unfold povmStateDebit
  simp [Finset.sup_le_iff]

theorem le_povmWorstDebit_of_mem {n Rem κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]
    (states : List (DensityState n)) (remDebit : DensityState n → Rem → ℕ)
    (E : κ → Matrix n n ℂ) (resp : κ → Rem) {ρ : DensityState n} (hρ : ρ ∈ states) :
    povmStateDebit remDebit E resp ρ ≤ povmWorstDebit states remDebit E resp := by
  classical
  unfold povmWorstDebit
  exact Finset.le_sup (List.mem_toFinset.mpr hρ)

theorem povmWorstDebit_le_iff {n Rem κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]
    (states : List (DensityState n)) (remDebit : DensityState n → Rem → ℕ)
    (E : κ → Matrix n n ℂ) (resp : κ → Rem) (d : ℕ) :
    povmWorstDebit states remDebit E resp ≤ d ↔
      ∀ ρ ∈ states, povmStateDebit remDebit E resp ρ ≤ d := by
  classical
  unfold povmWorstDebit
  simp [Finset.sup_le_iff]

theorem subalgebraHeadroom_eq_inf_of_remedies_nil {n Rem : Type} [Fintype n] [DecidableEq n]
    (A : Set (Matrix n n ℂ)) (states : List (DensityState n))
    (remDebit : DensityState n → Rem → ℕ) :
    subalgebraHeadroom A states ([] : List Rem) remDebit = .inf := by
  classical
  unfold subalgebraHeadroom
  rw [if_neg]
  rintro ⟨_, κ, _, hNe, _, resp, hResp, _⟩
  exact List.not_mem_nil (hResp (Classical.arbitrary κ))

theorem subalgebraHeadroom_le_of_witness {n Rem κ : Type} [Fintype n] [DecidableEq n]
    [Fintype κ] [Nonempty κ]
    {A : Set (Matrix n n ℂ)} {states : List (DensityState n)}
    {remedies : List Rem} {remDebit : DensityState n → Rem → ℕ}
    (P : MeasurablePOVM A κ) (resp : κ → Rem) (hResp : ∀ k, resp k ∈ remedies)
    {d : ℕ} (hd : povmWorstDebit states remDebit P.elem resp ≤ d) :
    Becoming.EndogenousHeadroomDP.ExtLe
      (subalgebraHeadroom A states remedies remDebit) (.fin d) := by
  classical
  let S := { v : ℕ | ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (P : MeasurablePOVM A κ)
    (resp : κ → Rem), (∀ k, resp k ∈ remedies) ∧ v = povmWorstDebit states remDebit P.elem resp }
  have hMem : povmWorstDebit states remDebit P.elem resp ∈ S :=
    ⟨κ, inferInstance, inferInstance, P, resp, hResp, rfl⟩
  have hNe : S.Nonempty := ⟨_, hMem⟩
  change Becoming.EndogenousHeadroomDP.ExtLe (if S.Nonempty then .fin (sInf S) else .inf) (.fin d)
  rw [if_pos hNe]
  exact (Becoming.CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_trans (Nat.sInf_le hMem) hd)

theorem le_subalgebraHeadroom_of_all {n Rem : Type} [Fintype n] [DecidableEq n]
    {A : StarSubalgebra ℂ (Matrix n n ℂ)} {states : List (DensityState n)}
    {remedies : List Rem} {remDebit : DensityState n → Rem → ℕ}
    {r₀ : Rem} (hr₀ : r₀ ∈ remedies) {d : ℕ}
    (hAll : ∀ (κ : Type) [Fintype κ] [Nonempty κ]
        (P : MeasurablePOVM (A : Set (Matrix n n ℂ)) κ) (resp : κ → Rem),
      (∀ k, resp k ∈ remedies) → d ≤ povmWorstDebit states remDebit P.elem resp) :
    Becoming.EndogenousHeadroomDP.ExtLe (.fin d)
      (subalgebraHeadroom (A : Set (Matrix n n ℂ)) states remedies remDebit) := by
  classical
  let P₁ : MeasurablePOVM (A : Set (Matrix n n ℂ)) Unit :=
    { elem := fun _ => 1
      mem := fun _ => A.one_mem
      psd := fun _ => isPosSemidef_one
      sum_one := by rw [Finset.univ_unique, Finset.sum_singleton] }
  let S := { v : ℕ | ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ)
    (P : MeasurablePOVM (A : Set (Matrix n n ℂ)) κ) (resp : κ → Rem),
    (∀ k, resp k ∈ remedies) ∧ v = povmWorstDebit states remDebit P.elem resp }
  have hNe : S.Nonempty :=
    ⟨_, Unit, inferInstance, inferInstance, P₁, fun _ => r₀, fun _ => hr₀, rfl⟩
  change Becoming.EndogenousHeadroomDP.ExtLe (.fin d)
    (if S.Nonempty then .fin (sInf S) else .inf)
  rw [if_pos hNe]
  refine (Becoming.CoreHelpers.natBle_true_iff _ _).mpr (le_csInf hNe ?_)
  rintro v ⟨κ, _, _, P, resp, hResp, rfl⟩
  exact hAll κ P resp hResp

/-! ## 2. Compatible-Set Lüders Disturbance (`luders_disturbance_enters_ifaceDraw`) -/

theorem maxDisturbDraw_eq_zero_of_commute {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (M : Matrix n n ℂ) (hM : QuantumOperatorLayer.IsHermitian M)
    (hComm : ∀ k, P k * M = M * P k) (compat : List (DensityState n)) (scale : ℕ) :
    maxDisturbDraw P hP M compat scale = 0 := by
  classical
  have hnd := (luders_nondisturb_iff_commute P hP M hM).mpr hComm
  unfold maxDisturbDraw
  refine Nat.le_zero.mp (Finset.sup_le fun ρ _ => ?_)
  rw [Matrix.trace_sub, hnd ρ, sub_self, Complex.zero_re, abs_zero, mul_zero, Nat.ceil_zero]

theorem luders_disturbance_enters_ifaceDraw {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (A : StarSubalgebra ℂ (Matrix n n ℂ))
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (M : Matrix n n ℂ) (compat : List (DensityState n)) (scale : ℕ) :
    (QuantumOperatorLayer.IsHermitian M → (∀ k, P k * M = M * P k) →
      maxDisturbDraw P hP M compat scale = 0 ∧
      ifaceDraw_L3 A P hP M compat scale = Module.finrank ℂ A) ∧
    (∀ (A₂ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (compat₂ : List (DensityState (Fin 2))),
      plusState ∈ compat₂ →
      scale ≤ maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat₂ scale ∧
      Module.finrank ℂ A₂ + scale ≤
        ifaceDraw_L3 A₂ pauliZProj pauliZProj_isOrthoProjFamily pauliX compat₂ scale) := by
  refine ⟨fun hM hComm => ?_, fun A₂ compat₂ hMem => ?_⟩
  · have hz := maxDisturbDraw_eq_zero_of_commute P hP M hM hComm compat scale
    exact ⟨hz, by unfold ifaceDraw_L3; rw [hz, add_zero]⟩
  · classical
    have hDisturb : scale ≤ maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat₂ scale := by
      have h1 : (pauliX * plusState.mat).trace = 1 := pauli_luders_disturbs_x.1
      have h0 : (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace = 0 :=
        pauli_luders_disturbs_x.2.1
      have hShift : |(pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat -
          pauliX * plusState.mat).trace.re| = 1 := by
        rw [Matrix.trace_sub, h0, h1, zero_sub, Complex.neg_re, Complex.one_re, abs_neg, abs_one]
      have hCeil : Nat.ceil ((scale : ℝ) *
          |(pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat -
            pauliX * plusState.mat).trace.re|) = scale := by
        rw [hShift, mul_one, Nat.ceil_natCast]
      calc
        scale = Nat.ceil ((scale : ℝ) *
            |(pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat -
              pauliX * plusState.mat).trace.re|) := hCeil.symm
        _ ≤ maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat₂ scale := by
          unfold maxDisturbDraw
          exact Finset.le_sup
            (f := fun ρ : DensityState (Fin 2) => Nat.ceil ((scale : ℝ) *
              |(pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply ρ.mat -
                pauliX * ρ.mat).trace.re|))
            (List.mem_toFinset.mpr hMem)
    exact ⟨hDisturb, Nat.add_le_add_left hDisturb _⟩

theorem incompatible_probe_raises_l3_burden {Rem : Type}
    (A : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (resp : Bool → Rem) (states : List (DensityState (Fin 2)))
    (remDebit : DensityState (Fin 2) → Rem → ℕ)
    (compat : List (DensityState (Fin 2))) (hPlus : plusState ∈ compat) (scale : ℕ) :
    maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliZ compat scale = 0 ∧
    projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily resp states remDebit
      pauliZ compat scale =
      .fin (povmWorstDebit states remDebit pauliZProj resp + Module.finrank ℂ A) ∧
    scale ≤ maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale ∧
    Module.finrank ℂ A + scale ≤
      ifaceDraw_L3 A pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale ∧
    Becoming.EndogenousHeadroomDP.ExtLe
      (.fin (povmWorstDebit states remDebit pauliZProj resp + (Module.finrank ℂ A + scale)))
      (projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily resp states remDebit
        pauliX compat scale) ∧
    (0 < scale →
      ExtLt
        (projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily resp states remDebit
          pauliZ compat scale)
        (projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily resp states remDebit
          pauliX compat scale)) := by
  have hCommZ : ∀ b : Bool, pauliZProj b * pauliZ = pauliZ * pauliZProj b := by
    intro b
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauliZ, pauliZProj, projZ0, projZ1]
  have hZ := (luders_disturbance_enters_ifaceDraw A pauliZProj pauliZProj_isOrthoProjFamily
    pauliZ compat scale).1 pauliZ_isHermitian hCommZ
  have hX := (luders_disturbance_enters_ifaceDraw A pauliZProj pauliZProj_isOrthoProjFamily
    pauliX compat scale).2 A compat hPlus
  have hLe : Becoming.EndogenousHeadroomDP.ExtLe
      (.fin (povmWorstDebit states remDebit pauliZProj resp + (Module.finrank ℂ A + scale)))
      (projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily resp states remDebit
        pauliX compat scale) := by
    unfold projMeasTotalBurden
    exact (Becoming.CoreHelpers.natBle_true_iff _ _).mpr (Nat.add_le_add_left hX.2 _)
  have hZVal : projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily resp states remDebit
      pauliZ compat scale =
      .fin (povmWorstDebit states remDebit pauliZProj resp + Module.finrank ℂ A) := by
    unfold projMeasTotalBurden
    rw [hZ.2]
    rfl
  refine ⟨hZ.1, hZVal, hX.1, hX.2, hLe, fun hPos => ?_⟩
  rw [hZVal]
  unfold projMeasTotalBurden
  exact (extLt_fin_iff _ _).mpr (by omega)

/-! ## 3. Operational Subalgebra Widening on `(ρ₊, ρ₋)` -/

noncomputable def drainMinusState {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) : DensityState (SectorIdx I J) :=
  let i₀ := Classical.arbitrary (I α₀)
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let v : SectorIdx I J → ℂ :=
    fun p => if p = ⟨α₀, (i₀, j₀)⟩ then c else if p = ⟨α₀, (i₀, j₁)⟩ then -c else 0
  have hv : star v ⬝ᵥ v = 1 := by
    have hne_p : (⟨α₀, (i₀, j₀)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := by
      intro h
      have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
      exact hne (congrArg Prod.snd hp)
    have hsum : (∑ p : SectorIdx I J, star (v p) * v p) =
        star (v ⟨α₀, (i₀, j₀)⟩) * v ⟨α₀, (i₀, j₀)⟩ +
          star (v ⟨α₀, (i₀, j₁)⟩) * v ⟨α₀, (i₀, j₁)⟩ := by
      have hp01 : (⟨α₀, (i₀, j₀)⟩ : SectorIdx I J) ∈ (Finset.univ : Finset (SectorIdx I J)) :=
        Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ _ hp01]
      have hp1_mem : (⟨α₀, (i₀, j₁)⟩ : SectorIdx I J) ∈
          (Finset.univ.erase ⟨α₀, (i₀, j₀)⟩ : Finset (SectorIdx I J)) :=
        Finset.mem_erase.mpr ⟨hne_p.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hp1_mem]
      have hrest : ∑ p ∈ (Finset.univ.erase ⟨α₀, (i₀, j₀)⟩).erase ⟨α₀, (i₀, j₁)⟩,
          star (v p) * v p = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have h1 : p ≠ ⟨α₀, (i₀, j₁)⟩ := (Finset.mem_erase.mp hp).1
        have h0 : p ≠ ⟨α₀, (i₀, j₀)⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        simp [v, h0, h1]
      rw [hrest, add_zero]
    change (∑ p : SectorIdx I J, star (v p) * v p) = 1
    rw [hsum]
    simp only [v, if_pos rfl, if_neg hne_p.symm, if_true, Complex.star_def, c,
      map_neg, Complex.conj_ofReal, neg_mul_neg, ← Complex.ofReal_mul]
    norm_cast
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  DensityState.pure v hv

theorem condExpChannel_drainWitness_eq_drainMinus {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    (condExpChannel I J).apply (drainWitnessState I J α₀ hne).mat =
      (condExpChannel I J).apply (drainMinusState I J α₀ hne).mat := by
  rw [condExpChannel_apply_eq, condExpChannel_apply_eq]
  congr 1
  ext α i i'
  simp only [Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [drainWitnessState, drainMinusState, DensityState.pure, Matrix.of_apply]
  let i₀ := Classical.arbitrary (I α₀)
  have h1 : (if (⟨α, (i, k)⟩ : SectorIdx I J) = ⟨α₀, (i₀, j₀)⟩ ∨
        (⟨α, (i, k)⟩ : SectorIdx I J) = ⟨α₀, (i₀, j₁)⟩
      then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
      star (if (⟨α, (i', k)⟩ : SectorIdx I J) = ⟨α₀, (i₀, j₀)⟩ ∨
          (⟨α, (i', k)⟩ : SectorIdx I J) = ⟨α₀, (i₀, j₁)⟩
        then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) =
      (if (⟨α, (i, k)⟩ : SectorIdx I J) = ⟨α₀, (i₀, j₀)⟩
        then ((1 / Real.sqrt 2 : ℝ) : ℂ)
        else if (⟨α, (i, k)⟩ : SectorIdx I J) = ⟨α₀, (i₀, j₁)⟩
        then -((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
      star (if (⟨α, (i', k)⟩ : SectorIdx I J) = ⟨α₀, (i₀, j₀)⟩
        then ((1 / Real.sqrt 2 : ℝ) : ℂ)
        else if (⟨α, (i', k)⟩ : SectorIdx I J) = ⟨α₀, (i₀, j₁)⟩
        then -((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) := by
    by_cases hα : α = α₀
    · subst hα
      by_cases hi : i = i₀ <;> by_cases hi' : i' = i₀ <;>
        by_cases hk0 : k = j₀ <;> by_cases hk1 : k = j₁
      all_goals
        try exact absurd (hk0.symm.trans hk1) hne
      all_goals
        simp [i₀, hi, hi', hk0, hk1, hne, Ne.symm hne]
    · have hA0 : (⟨α, (i, k)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₀)⟩ := fun h => hα (congrArg Sigma.fst h)
      have hA1 : (⟨α, (i, k)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := fun h => hα (congrArg Sigma.fst h)
      have hB0 : (⟨α, (i', k)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₀)⟩ := fun h => hα (congrArg Sigma.fst h)
      have hB1 : (⟨α, (i', k)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := fun h => hα (congrArg Sigma.fst h)
      simp [hA0, hA1, hB0, hB1]
  exact h1

theorem localSubalgebra_indistinguishable_plus_minus {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁)
    {E : Matrix (SectorIdx I J) (SectorIdx I J) ℂ} (hE : E ∈ localSubalgebra I J) :
    (E * (drainWitnessState I J α₀ hne).mat).trace =
      (E * (drainMinusState I J α₀ hne).mat).trace := by
  rw [← condExpChannel_preserves_expectation I J hE (drainWitnessState I J α₀ hne).mat,
    condExpChannel_drainWitness_eq_drainMinus I J α₀ hne,
    condExpChannel_preserves_expectation I J hE (drainMinusState I J α₀ hne).mat]

theorem drainWitnessOp_sq_eq {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    drainWitnessOp I J α₀ j₀ j₁ * drainWitnessOp I J α₀ j₀ j₁ =
      commutantElem I J α₀ j₀ j₀ + commutantElem I J α₀ j₁ j₁ := by
  let B := drainWitnessOp I J α₀ j₀ j₁
  ext p q
  rcases p with ⟨α, i, j⟩
  rcases q with ⟨β, i', j'⟩
  by_cases hαβ : α = β
  · subst hαβ
    by_cases hα₀ : α = α₀
    · subst hα₀
      simp only [Matrix.mul_apply, Matrix.add_apply]
      rw [Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single α]
      · by_cases hii : i = i'
        · subst hii
          rw [Finset.sum_eq_single i]
          · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
            have hj1_mem : j₁ ∈ Finset.univ.erase j₀ :=
              Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₁⟩
            rw [← Finset.add_sum_erase _ _ hj1_mem]
            have hz : ∑ l ∈ (Finset.univ.erase j₀).erase j₁,
                B ⟨α, (i, j)⟩ ⟨α, (i, l)⟩ * B ⟨α, (i, l)⟩ ⟨α, (i, j')⟩ = 0 := by
              refine Finset.sum_eq_zero fun l hl => ?_
              have hl1 : l ≠ j₁ := (Finset.mem_erase.mp hl).1
              have hl0 : l ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              simp only [B, drainWitnessOp, Matrix.add_apply, commutantElem_apply_same]
              by_cases h1 : j = j₀ ∧ l = j₁
              · exact absurd h1.2 hl1
              · by_cases h2 : j = j₁ ∧ l = j₀
                · exact absurd h2.2 hl0
                · simp [h1, h2]
            rw [hz, add_zero]
            simp only [drainWitnessOp, Matrix.add_apply, commutantElem_apply_same]
            by_cases hj0 : j = j₀ <;> by_cases hj1 : j = j₁ <;>
              by_cases hj0' : j' = j₀ <;> by_cases hj1' : j' = j₁ <;>
              simp [hj0, hj1, hj0', hj1', hne, Ne.symm hne]
          · intro k _ hk
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [drainWitnessOp, commutantElem_apply_same, hk.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · simp only [commutantElem_apply_same, hii, false_and, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          by_cases hik : i = k
          · subst hik; simp [drainWitnessOp, commutantElem_apply_same, hii]
          · simp [drainWitnessOp, commutantElem_apply_same, hik]
      · intro γ _ hγα
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
        simp [drainWitnessOp, commutantElem_apply_ne_right I J hγα]
      · intro hα; exact absurd (Finset.mem_univ α) hα
    · simp only [Matrix.add_apply, drainWitnessOp]
      rw [commutantElem_apply_ne_left I J hα₀, commutantElem_apply_ne_left I J hα₀, add_zero]
      simp only [Matrix.mul_apply]
      rw [Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun x _ => ?_
      simp only [Matrix.add_apply]
      rw [commutantElem_apply_ne_left I J hα₀, commutantElem_apply_ne_left I J hα₀, add_zero, zero_mul]
  · simp only [Matrix.mul_apply, Matrix.add_apply]
    have hl : (∑ x : SectorIdx I J, B ⟨α, (i, j)⟩ x * B x ⟨β, (i', j')⟩) = 0 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases hγα : γ = α₀
      · subst hγα
        by_cases hβγ : β = γ
        · have hα₀ : α ≠ γ := fun h => hαβ (h.trans hβγ.symm)
          simp [B, drainWitnessOp, commutantElem_apply_ne_left I J hα₀]
        · simp [B, drainWitnessOp, commutantElem_apply_ne_right I J hβγ]
      · simp [B, drainWitnessOp, commutantElem_apply_ne_right I J hγα]
    rw [hl]
    simp [commutantElem, commutantOp_apply_ne I J _ hαβ]

theorem drainWitnessOp_cube_eq {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    drainWitnessOp I J α₀ j₀ j₁ *
        (drainWitnessOp I J α₀ j₀ j₁ * drainWitnessOp I J α₀ j₀ j₁) =
      drainWitnessOp I J α₀ j₀ j₁ := by
  let B := drainWitnessOp I J α₀ j₀ j₁
  rw [drainWitnessOp_sq_eq I J α₀ hne]
  ext p q
  rcases p with ⟨α, i, j⟩
  rcases q with ⟨β, i', j'⟩
  by_cases hα : α = α₀
  · subst α
    by_cases hβ : β = α₀
    · subst β
      simp only [Matrix.mul_apply, Matrix.add_apply]
      rw [Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single α₀]
      · by_cases hii : i = i'
        · subst hii
          rw [Finset.sum_eq_single i]
          · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
            have hj1_mem : j₁ ∈ Finset.univ.erase j₀ :=
              Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₁⟩
            rw [← Finset.add_sum_erase _ _ hj1_mem]
            have hz : ∑ l ∈ (Finset.univ.erase j₀).erase j₁,
                B ⟨α₀, (i, j)⟩ ⟨α₀, (i, l)⟩ *
                  (commutantElem I J α₀ j₀ j₀ ⟨α₀, (i, l)⟩ ⟨α₀, (i, j')⟩ +
                   commutantElem I J α₀ j₁ j₁ ⟨α₀, (i, l)⟩ ⟨α₀, (i, j')⟩) = 0 := by
              refine Finset.sum_eq_zero fun l hl => ?_
              have hl1 : l ≠ j₁ := (Finset.mem_erase.mp hl).1
              have hl0 : l ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              simp [commutantElem_apply_same, hl0, hl1]
            rw [hz, add_zero]
            simp only [drainWitnessOp, Matrix.add_apply, commutantElem_apply_same]
            by_cases hj0 : j = j₀ <;> by_cases hj1 : j = j₁ <;>
              by_cases hj0' : j' = j₀ <;> by_cases hj1' : j' = j₁ <;>
              simp [hj0, hj1, hj0', hj1', hne, Ne.symm hne]
          · intro k _ hk
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [drainWitnessOp, commutantElem_apply_same, hk.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · dsimp only [B]
          simp only [drainWitnessOp, Matrix.add_apply, commutantElem_apply_same, hii, false_and,
            ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          by_cases hik : i = k
          · subst hik; simp [hii]
          · simp [hik]
      · intro γ _ hγα
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
        simp [drainWitnessOp, commutantElem_apply_ne_right I J hγα]
      · intro hα'; exact absurd (Finset.mem_univ α₀) hα'
    · simp only [Matrix.mul_apply, Matrix.add_apply]
      rw [Fintype.sum_sigma]
      have hz : ∑ γ : Λ, ∑ x : I γ × J γ,
          B ⟨α₀, (i, j)⟩ ⟨γ, x⟩ *
            (commutantElem I J α₀ j₀ j₀ ⟨γ, x⟩ ⟨β, (i', j')⟩ +
             commutantElem I J α₀ j₁ j₁ ⟨γ, x⟩ ⟨β, (i', j')⟩) = 0 := by
        refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun x _ => ?_
        by_cases hγα : γ = α₀
        · subst γ
          simp [commutantElem_apply_ne_right I J hβ]
        · dsimp only [B, drainWitnessOp]
          simp [commutantElem_apply_ne_right I J hγα]
      rw [hz]
      simp [drainWitnessOp, commutantElem_apply_ne_right I J hβ]
  · simp only [Matrix.mul_apply, Matrix.add_apply]
    have hz : ∑ x : SectorIdx I J,
        B ⟨α, (i, j)⟩ x *
          (commutantElem I J α₀ j₀ j₀ x ⟨β, (i', j')⟩ +
           commutantElem I J α₀ j₁ j₁ x ⟨β, (i', j')⟩) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      dsimp only [B, drainWitnessOp]
      simp [commutantElem_apply_ne_left I J hα]
    rw [hz]
    simp only [drainWitnessOp, Matrix.add_apply]
    rw [commutantElem_apply_ne_left I J hα, commutantElem_apply_ne_left I J hα, add_zero]

noncomputable def witnessProjPlus {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (j₀ j₁ : J α₀) : Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  (1 / 2 : ℂ) • (drainWitnessOp I J α₀ j₀ j₁ * drainWitnessOp I J α₀ j₀ j₁ +
    drainWitnessOp I J α₀ j₀ j₁)

noncomputable def witnessProjMinus {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (j₀ j₁ : J α₀) : Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  1 - witnessProjPlus I J α₀ j₀ j₁

theorem witnessProjPlus_isStarProjection {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    IsStarProjection (witnessProjPlus I J α₀ j₀ j₁) := by
  let B := drainWitnessOp I J α₀ j₀ j₁
  have hB3 : B * (B * B) = B := drainWitnessOp_cube_eq I J α₀ hne
  have hB3' : (B * B) * B = B := by rw [Matrix.mul_assoc, hB3]
  have hB4 : (B * B) * (B * B) = B * B := by rw [Matrix.mul_assoc B B (B * B), hB3]
  have hBh : Bᴴ = B := (drainWitnessOp_isHermitian I J α₀ j₀ j₁).eq
  refine ⟨?_, ?_⟩
  · change witnessProjPlus I J α₀ j₀ j₁ * witnessProjPlus I J α₀ j₀ j₁ =
      witnessProjPlus I J α₀ j₀ j₁
    unfold witnessProjPlus
    change ((1 / 2 : ℂ) • (B * B + B)) * ((1 / 2 : ℂ) • (B * B + B)) =
      (1 / 2 : ℂ) • (B * B + B)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_add, add_mul, add_mul, hB4, hB3, hB3']
    have hEq : B * B + B + (B + B * B) = (2 : ℂ) • (B * B + B) := by
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hEq, smul_smul]
    rw [show (1 / 2 : ℂ) * (1 / 2) * 2 = 1 / 2 by norm_num]
  · change star (witnessProjPlus I J α₀ j₀ j₁) = witnessProjPlus I J α₀ j₀ j₁
    rw [Matrix.star_eq_conjTranspose]
    unfold witnessProjPlus
    change ((1 / 2 : ℂ) • (B * B + B))ᴴ = (1 / 2 : ℂ) • (B * B + B)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hBh]
    simp

theorem witnessProjPlus_mem_widened {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (j₀ j₁ : J α₀) :
    witnessProjPlus I J α₀ j₀ j₁ ∈
      localSubalgebra I J ⊔ StarAlgebra.adjoin ℂ ({drainWitnessOp I J α₀ j₀ j₁} : Set _) := by
  let B := drainWitnessOp I J α₀ j₀ j₁
  let A₁ := localSubalgebra I J ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
  have hB : B ∈ A₁ := StarSubalgebra.mem_sup_right (StarAlgebra.self_mem_adjoin_singleton ℂ B)
  exact A₁.smul_mem (A₁.add_mem (A₁.mul_mem hB hB) hB) (1 / 2 : ℂ)

theorem witnessProjMinus_mem_widened {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (j₀ j₁ : J α₀) :
    witnessProjMinus I J α₀ j₀ j₁ ∈
      localSubalgebra I J ⊔ StarAlgebra.adjoin ℂ ({drainWitnessOp I J α₀ j₀ j₁} : Set _) :=
  sub_mem (one_mem (localSubalgebra I J ⊔ StarAlgebra.adjoin ℂ ({drainWitnessOp I J α₀ j₀ j₁} : Set _)))
    (witnessProjPlus_mem_widened I J α₀ j₀ j₁)

theorem drainWitnessOp_mul_plus_trace {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    (drainWitnessOp I J α₀ j₀ j₁ * (drainWitnessState I J α₀ hne).mat).trace = 1 := by
  let i₀ := Classical.arbitrary (I α₀)
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let v : SectorIdx I J → ℂ :=
    fun p => if p = ⟨α₀, (i₀, j₀)⟩ ∨ p = ⟨α₀, (i₀, j₁)⟩ then c else 0
  have hne_p : (⟨α₀, (i₀, j₀)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := by
    intro h
    have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
    exact hne (congrArg Prod.snd hp)
  have hPure : star v ⬝ᵥ v = 1 := by
    have hp01 : (⟨α₀, (i₀, j₀)⟩ : SectorIdx I J) ∈ (Finset.univ : Finset (SectorIdx I J)) :=
      Finset.mem_univ _
    change (∑ p : SectorIdx I J, star (v p) * v p) = 1
    rw [← Finset.add_sum_erase Finset.univ _ hp01]
    have hp1_mem : (⟨α₀, (i₀, j₁)⟩ : SectorIdx I J) ∈
        (Finset.univ.erase ⟨α₀, (i₀, j₀)⟩ : Finset (SectorIdx I J)) :=
      Finset.mem_erase.mpr ⟨hne_p.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hp1_mem]
    have hrest : ∑ p ∈ (Finset.univ.erase ⟨α₀, (i₀, j₀)⟩).erase ⟨α₀, (i₀, j₁)⟩,
        star (v p) * v p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have h1 : p ≠ ⟨α₀, (i₀, j₁)⟩ := (Finset.mem_erase.mp hp).1
      have h0 : p ≠ ⟨α₀, (i₀, j₀)⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      simp [v, h0, h1]
    rw [hrest, add_zero]
    simp only [v, true_or, or_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, c]
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hQuad : (drainWitnessOp I J α₀ j₀ j₁ * (drainWitnessState I J α₀ hne).mat).trace =
      star v ⬝ᵥ (drainWitnessOp I J α₀ j₀ j₁ *ᵥ v) :=
    DensityState.pure_mul_trace (drainWitnessOp I J α₀ j₀ j₁) v hPure
  rw [hQuad]
  have hMulVec : ∀ p : SectorIdx I J,
      (drainWitnessOp I J α₀ j₀ j₁ *ᵥ v) p = v p := by
    intro p
    rcases p with ⟨α, i, j⟩
    simp only [Matrix.mulVec, dotProduct, drainWitnessOp, Matrix.add_apply]
    by_cases hα : α = α₀
    · subst α
      by_cases hi : i = i₀
      · subst i
        by_cases hj0 : j = j₀
        · subst j
          rw [Finset.sum_eq_single ⟨α₀, (i₀, j₁)⟩]
          · simp [v, commutantElem_apply_same, hne]
          · intro q _ hq
            rcases q with ⟨γ, k, l⟩
            by_cases hγα : γ = α₀
            · subst γ
              by_cases hk : i₀ = k
              · by_cases hl : j₁ = l
                · subst k; subst l; exact absurd rfl hq
                · simp [commutantElem_apply_same, hne, hk, Ne.symm hl]
              · simp [commutantElem_apply_same, hne, hk]
            · rw [commutantElem_apply_ne_right I J hγα, commutantElem_apply_ne_right I J hγα,
                add_zero, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · by_cases hj1 : j = j₁
          · subst j
            rw [Finset.sum_eq_single ⟨α₀, (i₀, j₀)⟩]
            · simp [v, commutantElem_apply_same, hne.symm]
            · intro q _ hq
              rcases q with ⟨γ, k, l⟩
              by_cases hγα : γ = α₀
              · subst γ
                by_cases hk : i₀ = k
                · by_cases hl : j₀ = l
                  · subst k; subst l; exact absurd rfl hq
                  · simp [commutantElem_apply_same, Ne.symm hne, hk, Ne.symm hl]
                · simp [commutantElem_apply_same, Ne.symm hne, hk]
              · rw [commutantElem_apply_ne_right I J hγα, commutantElem_apply_ne_right I J hγα,
                  add_zero, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [v, hj0, hj1]
            refine Finset.sum_eq_zero fun q _ => ?_
            rcases q with ⟨γ, k, l⟩
            by_cases hγα : γ = α₀
            · subst γ; simp [commutantElem_apply_same, hj0, hj1]
            · rw [commutantElem_apply_ne_right I J hγα, commutantElem_apply_ne_right I J hγα,
                add_zero, zero_mul]; simp
      · simp [v, hi]
        refine Finset.sum_eq_zero fun q _ => ?_
        rcases q with ⟨γ, k, l⟩
        by_cases hγα : γ = α₀
        · subst γ
          simp only [commutantElem_apply_same]
          by_cases hik : k = i₀
          · subst k; simp [hi]
          · have hne0 : (⟨α₀, (k, l)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₀)⟩ := fun h =>
              hik (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
            have hne1 : (⟨α₀, (k, l)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := fun h =>
              hik (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
            simp [hne0, hne1]
        · rw [commutantElem_apply_ne_right I J hγα, commutantElem_apply_ne_right I J hγα,
            add_zero, zero_mul]; simp
    · simp [v, hα]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [commutantElem_apply_ne_left I J hα, commutantElem_apply_ne_left I J hα, add_zero, zero_mul]; simp
  have hVecEq : drainWitnessOp I J α₀ j₀ j₁ *ᵥ v = v := funext hMulVec
  rw [hVecEq]
  exact hPure

theorem drainWitnessOp_mul_minus_trace {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    (drainWitnessOp I J α₀ j₀ j₁ * (drainMinusState I J α₀ hne).mat).trace = -1 := by
  let i₀ := Classical.arbitrary (I α₀)
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let v : SectorIdx I J → ℂ :=
    fun p => if p = ⟨α₀, (i₀, j₀)⟩ then c else if p = ⟨α₀, (i₀, j₁)⟩ then -c else 0
  have hne_p : (⟨α₀, (i₀, j₀)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := by
    intro h
    have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
    exact hne (congrArg Prod.snd hp)
  have hPure : star v ⬝ᵥ v = 1 := by
    have hp01 : (⟨α₀, (i₀, j₀)⟩ : SectorIdx I J) ∈ (Finset.univ : Finset (SectorIdx I J)) :=
      Finset.mem_univ _
    change (∑ p : SectorIdx I J, star (v p) * v p) = 1
    rw [← Finset.add_sum_erase Finset.univ _ hp01]
    have hp1_mem : (⟨α₀, (i₀, j₁)⟩ : SectorIdx I J) ∈
        (Finset.univ.erase ⟨α₀, (i₀, j₀)⟩ : Finset (SectorIdx I J)) :=
      Finset.mem_erase.mpr ⟨hne_p.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hp1_mem]
    have hrest : ∑ p ∈ (Finset.univ.erase ⟨α₀, (i₀, j₀)⟩).erase ⟨α₀, (i₀, j₁)⟩,
        star (v p) * v p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have h1 : p ≠ ⟨α₀, (i₀, j₁)⟩ := (Finset.mem_erase.mp hp).1
      have h0 : p ≠ ⟨α₀, (i₀, j₀)⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      simp [v, h0, h1]
    rw [hrest, add_zero]
    simp only [v, if_pos rfl, if_neg hne_p.symm, if_true, Complex.star_def, c,
      map_neg, Complex.conj_ofReal, neg_mul_neg, ← Complex.ofReal_mul]
    norm_cast
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hQuad : (drainWitnessOp I J α₀ j₀ j₁ * (drainMinusState I J α₀ hne).mat).trace =
      star v ⬝ᵥ (drainWitnessOp I J α₀ j₀ j₁ *ᵥ v) :=
    DensityState.pure_mul_trace (drainWitnessOp I J α₀ j₀ j₁) v hPure
  rw [hQuad]
  have hMulVec : ∀ p : SectorIdx I J,
      (drainWitnessOp I J α₀ j₀ j₁ *ᵥ v) p = -v p := by
    intro p
    rcases p with ⟨α, i, j⟩
    simp only [Matrix.mulVec, dotProduct, drainWitnessOp, Matrix.add_apply]
    by_cases hα : α = α₀
    · subst α
      by_cases hi : i = i₀
      · subst i
        by_cases hj0 : j = j₀
        · subst j
          rw [Finset.sum_eq_single ⟨α₀, (i₀, j₁)⟩]
          · simp [v, commutantElem_apply_same, hne, hne_p.symm]
          · intro q _ hq
            rcases q with ⟨γ, k, l⟩
            by_cases hγα : γ = α₀
            · subst γ
              by_cases hk : i₀ = k
              · by_cases hl : j₁ = l
                · subst k; subst l; exact absurd rfl hq
                · simp [commutantElem_apply_same, hne, hk, Ne.symm hl]
              · simp [commutantElem_apply_same, hne, hk]
            · rw [commutantElem_apply_ne_right I J hγα, commutantElem_apply_ne_right I J hγα,
                add_zero, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · by_cases hj1 : j = j₁
          · subst j
            rw [Finset.sum_eq_single ⟨α₀, (i₀, j₀)⟩]
            · simp [v, commutantElem_apply_same, hne.symm]
            · intro q _ hq
              rcases q with ⟨γ, k, l⟩
              by_cases hγα : γ = α₀
              · subst γ
                by_cases hk : i₀ = k
                · by_cases hl : j₀ = l
                  · subst k; subst l; exact absurd rfl hq
                  · simp [commutantElem_apply_same, Ne.symm hne, hk, Ne.symm hl]
                · simp [commutantElem_apply_same, Ne.symm hne, hk]
              · rw [commutantElem_apply_ne_right I J hγα, commutantElem_apply_ne_right I J hγα,
                  add_zero, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [v, hj0, hj1]
            refine Finset.sum_eq_zero fun q _ => ?_
            rcases q with ⟨γ, k, l⟩
            by_cases hγα : γ = α₀
            · subst γ; simp [commutantElem_apply_same, hj0, hj1]
            · rw [commutantElem_apply_ne_right I J hγα, commutantElem_apply_ne_right I J hγα,
                add_zero, zero_mul]; simp
      · simp [v, hi]
        refine Finset.sum_eq_zero fun q _ => ?_
        rcases q with ⟨γ, k, l⟩
        by_cases hγα : γ = α₀
        · subst γ
          simp only [commutantElem_apply_same]
          by_cases hik : k = i₀
          · subst k; simp [hi]
          · have hne0 : (⟨α₀, (k, l)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₀)⟩ := fun h =>
              hik (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
            have hne1 : (⟨α₀, (k, l)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := fun h =>
              hik (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
            simp [hne0, hne1]
        · rw [commutantElem_apply_ne_right I J hγα, commutantElem_apply_ne_right I J hγα,
            add_zero, zero_mul]; simp
    · simp [v, hα]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [commutantElem_apply_ne_left I J hα, commutantElem_apply_ne_left I J hα, add_zero, zero_mul]; simp
  have hVecEq : drainWitnessOp I J α₀ j₀ j₁ *ᵥ v = -v := funext hMulVec
  rw [hVecEq, dotProduct_neg, hPure]

theorem drainWitnessOp_sq_mul_states_trace {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    ((drainWitnessOp I J α₀ j₀ j₁ * drainWitnessOp I J α₀ j₀ j₁) *
      (drainWitnessState I J α₀ hne).mat).trace = 1 ∧
    ((drainWitnessOp I J α₀ j₀ j₁ * drainWitnessOp I J α₀ j₀ j₁) *
      (drainMinusState I J α₀ hne).mat).trace = 1 := by
  have hAssoc : ∀ X : Matrix (SectorIdx I J) (SectorIdx I J) ℂ,
      (drainWitnessOp I J α₀ j₀ j₁ * drainWitnessOp I J α₀ j₀ j₁) * X =
        drainWitnessOp I J α₀ j₀ j₁ * (drainWitnessOp I J α₀ j₀ j₁ * X) :=
    fun X => Matrix.mul_assoc _ _ X
  have h1 : (drainWitnessOp I J α₀ j₀ j₁ * (drainWitnessOp I J α₀ j₀ j₁ *
      (drainWitnessState I J α₀ hne).mat)).trace = 1 := by
    rw [← Matrix.mul_assoc]
    rw [drainWitnessOp_sq_eq I J α₀ hne]
    simp only [Matrix.add_mul, Matrix.trace_add]
    have hD : ∀ (j : J α₀) (v : SectorIdx I J → ℂ),
        (commutantElem I J α₀ j j * (Matrix.of fun p q => v p * star (v q))).trace =
          ∑ i : I α₀, star (v ⟨α₀, (i, j)⟩) * v ⟨α₀, (i, j)⟩ := by
      intro j v
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      rw [Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single α₀]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single ⟨α₀, (i, j)⟩]
          · simp [commutantElem_apply_same, mul_comm]
          · intro x _ hx
            rcases x with ⟨γ, k, m⟩
            by_cases hγ : γ = α₀
            · subst γ
              have hik : i ≠ k ∨ j ≠ m := by
                by_contra hb; push Not at hb; exact hx (by rw [hb.1, hb.2])
              rcases hik with hik | hjm
              · simp [commutantElem_apply_same, hik]
              · simp [commutantElem_apply_same, hjm.symm]
            · rw [commutantElem_apply_ne_right I J hγ, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro l _ hl
          refine Finset.sum_eq_zero fun x _ => ?_
          rcases x with ⟨γ, k, m⟩
          by_cases hγ : γ = α₀
          · subst γ; simp [commutantElem_apply_same, hl]
          · rw [commutantElem_apply_ne_right I J hγ, zero_mul]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro γ _ hγα
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ =>
          Finset.sum_eq_zero fun x _ => ?_
        rw [commutantElem_apply_ne_left I J hγα, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ α₀) hm
    let i₀ := Classical.arbitrary (I α₀)
    let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let vp : SectorIdx I J → ℂ :=
      fun p => if p = ⟨α₀, (i₀, j₀)⟩ ∨ p = ⟨α₀, (i₀, j₁)⟩ then c else 0
    have hDp0 : (commutantElem I J α₀ j₀ j₀ * (drainWitnessState I J α₀ hne).mat).trace = 1 / 2 := by
      change (commutantElem I J α₀ j₀ j₀ * (Matrix.of fun p q => vp p * star (vp q))).trace = 1 / 2
      rw [hD j₀ vp, Finset.sum_eq_single i₀]
      · simp only [vp, true_or, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, c]
        rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        norm_num
      · intro i _ hi
        have hne0 : (⟨α₀, (i, j₀)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₀)⟩ := by
          intro h; exact hi (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
        have hne1 : (⟨α₀, (i, j₀)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := by
          intro h; exact hi (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
        simp [vp, hne0, hne1]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    have hDp1 : (commutantElem I J α₀ j₁ j₁ * (drainWitnessState I J α₀ hne).mat).trace = 1 / 2 := by
      change (commutantElem I J α₀ j₁ j₁ * (Matrix.of fun p q => vp p * star (vp q))).trace = 1 / 2
      rw [hD j₁ vp, Finset.sum_eq_single i₀]
      · simp only [vp, or_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, c]
        rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        norm_num
      · intro i _ hi
        have hne0 : (⟨α₀, (i, j₁)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₀)⟩ := by
          intro h; exact hi (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
        have hne1 : (⟨α₀, (i, j₁)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := by
          intro h; exact hi (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
        simp [vp, hne0, hne1]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    rw [hDp0, hDp1]
    norm_num
  have h2 : ((drainWitnessOp I J α₀ j₀ j₁ * drainWitnessOp I J α₀ j₀ j₁) *
      (drainMinusState I J α₀ hne).mat).trace = 1 := by
    rw [drainWitnessOp_sq_eq I J α₀ hne]
    simp only [Matrix.add_mul, Matrix.trace_add]
    have hD : ∀ (j : J α₀) (v : SectorIdx I J → ℂ),
        (commutantElem I J α₀ j j * (Matrix.of fun p q => v p * star (v q))).trace =
          ∑ i : I α₀, star (v ⟨α₀, (i, j)⟩) * v ⟨α₀, (i, j)⟩ := by
      intro j v
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      rw [Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single α₀]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single ⟨α₀, (i, j)⟩]
          · simp [commutantElem_apply_same, mul_comm]
          · intro x _ hx
            rcases x with ⟨γ, k, m⟩
            by_cases hγ : γ = α₀
            · subst γ
              have hik : i ≠ k ∨ j ≠ m := by
                by_contra hb; push Not at hb; exact hx (by rw [hb.1, hb.2])
              rcases hik with hik | hjm
              · simp [commutantElem_apply_same, hik]
              · simp [commutantElem_apply_same, hjm.symm]
            · rw [commutantElem_apply_ne_right I J hγ, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro l _ hl
          refine Finset.sum_eq_zero fun x _ => ?_
          rcases x with ⟨γ, k, m⟩
          by_cases hγ : γ = α₀
          · subst γ; simp [commutantElem_apply_same, hl]
          · rw [commutantElem_apply_ne_right I J hγ, zero_mul]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro γ _ hγα
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ =>
          Finset.sum_eq_zero fun x _ => ?_
        rw [commutantElem_apply_ne_left I J hγα, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ α₀) hm
    let i₀ := Classical.arbitrary (I α₀)
    let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let vm : SectorIdx I J → ℂ :=
      fun p => if p = ⟨α₀, (i₀, j₀)⟩ then c else if p = ⟨α₀, (i₀, j₁)⟩ then -c else 0
    have hDm0 : (commutantElem I J α₀ j₀ j₀ * (drainMinusState I J α₀ hne).mat).trace = 1 / 2 := by
      change (commutantElem I J α₀ j₀ j₀ * (Matrix.of fun p q => vm p * star (vm q))).trace = 1 / 2
      rw [hD j₀ vm, Finset.sum_eq_single i₀]
      · simp only [vm, if_pos rfl, Complex.star_def, Complex.conj_ofReal, c]
        norm_cast
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        norm_num
      · intro i _ hi
        have hne0 : (⟨α₀, (i, j₀)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₀)⟩ := by
          intro h; exact hi (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
        have hne1 : (⟨α₀, (i, j₀)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := by
          intro h; exact hi (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
        simp [vm, hne0, hne1]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    have hDm1 : (commutantElem I J α₀ j₁ j₁ * (drainMinusState I J α₀ hne).mat).trace = 1 / 2 := by
      change (commutantElem I J α₀ j₁ j₁ * (Matrix.of fun p q => vm p * star (vm q))).trace = 1 / 2
      rw [hD j₁ vm, Finset.sum_eq_single i₀]
      · have hne_p : (⟨α₀, (i₀, j₁)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₀)⟩ := by
          intro h; exact hne.symm (congrArg Prod.snd (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
        simp only [vm, if_neg hne_p, if_true, Complex.star_def, c]
        rw [map_neg, Complex.conj_ofReal, neg_mul_neg, ← Complex.ofReal_mul]
        norm_cast
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        norm_num
      · intro i _ hi
        have hne0 : (⟨α₀, (i, j₁)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₀)⟩ := by
          intro h; exact hi (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
        have hne1 : (⟨α₀, (i, j₁)⟩ : SectorIdx I J) ≠ ⟨α₀, (i₀, j₁)⟩ := by
          intro h; exact hi (congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
        simp [vm, hne0, hne1]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    rw [hDm0, hDm1]
    norm_num
  exact ⟨by simpa [Matrix.mul_assoc] using h1, h2⟩

noncomputable def witnessRemDebit {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (j₀ j₁ : J α₀) (d : ℕ)
    (ρ : DensityState (SectorIdx I J)) (r : Bool) : ℕ :=
  open Classical in
  if 0 ≤ (drainWitnessOp I J α₀ j₀ j₁ * ρ.mat).trace.re then
    if r then d else 0
  else
    if r then 0 else d

noncomputable def witnessProjFamily {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (j₀ j₁ : J α₀) : Bool → Matrix (SectorIdx I J) (SectorIdx I J) ℂ :=
  fun b => if b then witnessProjPlus I J α₀ j₀ j₁ else witnessProjMinus I J α₀ j₀ j₁

theorem witnessProjFamily_isOrthoProjFamily {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    IsOrthoProjFamily (witnessProjFamily I J α₀ j₀ j₁) := by
  have hPlus : IsStarProjection (witnessProjPlus I J α₀ j₀ j₁) :=
    witnessProjPlus_isStarProjection I J α₀ hne
  have hMinus : IsStarProjection (witnessProjMinus I J α₀ j₀ j₁) := hPlus.one_sub
  refine ⟨?_, ?_, ?_⟩
  · intro b
    cases b
    · exact hMinus
    · exact hPlus
  · simp [witnessProjFamily, witnessProjMinus]
  · intro b₁ b₂ hneB
    cases b₁ <;> cases b₂
    · exact absurd rfl hneB
    · change witnessProjMinus I J α₀ j₀ j₁ * witnessProjPlus I J α₀ j₀ j₁ = 0
      unfold witnessProjMinus
      rw [Matrix.sub_mul, Matrix.one_mul, hPlus.1, sub_self]
    · change witnessProjPlus I J α₀ j₀ j₁ * witnessProjMinus I J α₀ j₀ j₁ = 0
      unfold witnessProjMinus
      rw [Matrix.mul_sub, Matrix.mul_one, hPlus.1, sub_self]
    · exact absurd rfl hneB

theorem witnessProjFamily_commutes_drainWitnessOp {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (j₀ j₁ : J α₀) (b : Bool) :
    witnessProjFamily I J α₀ j₀ j₁ b * drainWitnessOp I J α₀ j₀ j₁ =
      drainWitnessOp I J α₀ j₀ j₁ * witnessProjFamily I J α₀ j₀ j₁ b := by
  let B := drainWitnessOp I J α₀ j₀ j₁
  have hPlusComm : witnessProjPlus I J α₀ j₀ j₁ * B = B * witnessProjPlus I J α₀ j₀ j₁ := by
    unfold witnessProjPlus
    change ((1 / 2 : ℂ) • (B * B + B)) * B = B * ((1 / 2 : ℂ) • (B * B + B))
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.mul_assoc]
  cases b
  · change (1 - witnessProjPlus I J α₀ j₀ j₁) * B = B * (1 - witnessProjPlus I J α₀ j₀ j₁)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPlusComm]
  · exact hPlusComm

theorem operational_subalgebra_widening_lowers_burden {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) (d : ℕ) :
    let A₀ := localSubalgebra I J
    let B := drainWitnessOp I J α₀ j₀ j₁
    let A₁ := A₀ ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
    let rhoP := drainWitnessState I J α₀ hne
    let rhoM := drainMinusState I J α₀ hne
    let states := [rhoP, rhoM]
    let remedies := [false, true]
    let remDebit := witnessRemDebit I J α₀ j₀ j₁ d
    (condExpChannel I J).apply rhoP.mat = (condExpChannel I J).apply rhoM.mat ∧
    subalgebraHeadroom (A₀ : Set _) states remedies remDebit = .fin d ∧
    subalgebraHeadroom (A₁ : Set _) states remedies remDebit = .fin 0 ∧
    (∀ {κ₀ κ₁ : Type} [Fintype κ₀] [Fintype κ₁]
        (P₀ : κ₀ → Matrix (SectorIdx I J) (SectorIdx I J) ℂ) (hP₀ : IsOrthoProjFamily P₀)
        (M₀ : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) (compat₀ : List (DensityState (SectorIdx I J))) (scale₀ : ℕ)
        (P₁ : κ₁ → Matrix (SectorIdx I J) (SectorIdx I J) ℂ) (hP₁ : IsOrthoProjFamily P₁)
        (M₁ : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) (compat₁ : List (DensityState (SectorIdx I J))) (scale₁ : ℕ),
      ifaceDraw_L3 A₁ P₁ hP₁ M₁ compat₁ scale₁ <
        ifaceDraw_L3 A₀ P₀ hP₀ M₀ compat₀ scale₀ + d →
      ExtLt
        (Becoming.EndogenousHeadroomDP.extAdd
          (subalgebraHeadroom (A₁ : Set _) states remedies remDebit)
          (.fin (ifaceDraw_L3 A₁ P₁ hP₁ M₁ compat₁ scale₁)))
        (Becoming.EndogenousHeadroomDP.extAdd
          (subalgebraHeadroom (A₀ : Set _) states remedies remDebit)
          (.fin (ifaceDraw_L3 A₀ P₀ hP₀ M₀ compat₀ scale₀)))) := by
  intro A₀ B A₁ rhoP rhoM states remedies remDebit
  have hCond : (condExpChannel I J).apply rhoP.mat = (condExpChannel I J).apply rhoM.mat :=
    condExpChannel_drainWitness_eq_drainMinus I J α₀ hne
  have hBPlus : (B * rhoP.mat).trace.re = 1 := by
    rw [drainWitnessOp_mul_plus_trace I J α₀ hne, Complex.one_re]
  have hBMinus : (B * rhoM.mat).trace.re = -1 := by
    rw [drainWitnessOp_mul_minus_trace I J α₀ hne, Complex.neg_re, Complex.one_re]
  have hDebPlusF : remDebit rhoP false = 0 := by
    simp [remDebit, witnessRemDebit, B, hBPlus]
  have hDebPlusT : remDebit rhoP true = d := by
    simp [remDebit, witnessRemDebit, B, hBPlus]
  have hDebMinusF : remDebit rhoM false = d := by
    simp [remDebit, witnessRemDebit, B, hBMinus]
  have hDebMinusT : remDebit rhoM true = 0 := by
    simp [remDebit, witnessRemDebit, B, hBMinus]
  have hHeadA₀ : subalgebraHeadroom (A₀ : Set _) states remedies remDebit = .fin d := by
    refine extLe_antisymm ?_ ?_
    · let P₀ : MeasurablePOVM (A₀ : Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ)) Unit :=
        { elem := fun _ => 1
          mem := fun _ => A₀.one_mem
          psd := fun _ => isPosSemidef_one
          sum_one := by rw [Finset.univ_unique, Finset.sum_singleton] }
      refine subalgebraHeadroom_le_of_witness P₀ (fun _ => false) (fun _ => .head _) ?_
      rw [povmWorstDebit_le_iff]
      intro ρ hρ
      rw [povmStateDebit_le_iff]
      intro _ _
      rcases List.mem_cons.mp hρ with rfl | hρ1
      · rw [hDebPlusF]; exact Nat.zero_le d
      · rw [List.mem_singleton.mp hρ1, hDebMinusF]
    · refine le_subalgebraHeadroom_of_all (A := A₀) (states := states) (remedies := remedies)
        (remDebit := remDebit) (.head _) fun κ _ _ P resp _ => ?_
      obtain ⟨k₀, hk₀⟩ := exists_pos_outcome_of_povm P rhoP
      have hk₀Minus : 0 < (P.elem k₀ * rhoM.mat).trace.re := by
        have hEq := localSubalgebra_indistinguishable_plus_minus I J α₀ hne (P.mem k₀)
        rw [← hEq]
        exact hk₀
      cases hR : resp k₀
      · have h1 := le_povmStateDebit_of_pos remDebit P.elem resp rhoM hk₀Minus
        rw [hR, hDebMinusF] at h1
        exact Nat.le_trans h1 (le_povmWorstDebit_of_mem states remDebit P.elem resp (.tail _ (.head _)))
      · have h1 := le_povmStateDebit_of_pos remDebit P.elem resp rhoP hk₀
        rw [hR, hDebPlusT] at h1
        exact Nat.le_trans h1 (le_povmWorstDebit_of_mem states remDebit P.elem resp (.head _))
  have hHeadA₁ : subalgebraHeadroom (A₁ : Set _) states remedies remDebit = .fin 0 := by
    refine extLe_antisymm ?_ (extLe_fin_zero _)
    let P₁ : MeasurablePOVM (A₁ : Set _) Bool :=
      { elem := witnessProjFamily I J α₀ j₀ j₁
        mem := fun b => by
          cases b
          · exact witnessProjMinus_mem_widened I J α₀ j₀ j₁
          · exact witnessProjPlus_mem_widened I J α₀ j₀ j₁
        psd := fun b => by
          cases b
          · exact isPosSemidef_of_starProjection (witnessProjPlus_isStarProjection I J α₀ hne).one_sub
          · exact isPosSemidef_of_starProjection (witnessProjPlus_isStarProjection I J α₀ hne)
        sum_one := by
          simp [witnessProjFamily, witnessProjMinus] }
    refine subalgebraHeadroom_le_of_witness P₁ (fun b => !b)
      (fun b => by cases b <;> simp [remedies]) ?_
    have hSq := drainWitnessOp_sq_mul_states_trace I J α₀ hne
    have hTrPlusT : (witnessProjPlus I J α₀ j₀ j₁ * rhoP.mat).trace.re = 1 := by
      unfold witnessProjPlus
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
        hSq.1, drainWitnessOp_mul_plus_trace I J α₀ hne]
      norm_num
    have hTrPlusF : (witnessProjMinus I J α₀ j₀ j₁ * rhoP.mat).trace.re = 0 := by
      unfold witnessProjMinus
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
        rhoP.trace_re, hTrPlusT, sub_self]
    have hTrMinusT : (witnessProjPlus I J α₀ j₀ j₁ * rhoM.mat).trace.re = 0 := by
      unfold witnessProjPlus
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
        hSq.2, drainWitnessOp_mul_minus_trace I J α₀ hne]
      norm_num
    have hTrMinusF : (witnessProjMinus I J α₀ j₀ j₁ * rhoM.mat).trace.re = 1 := by
      unfold witnessProjMinus
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
        rhoM.trace_re, hTrMinusT, sub_zero]
    rw [povmWorstDebit_le_iff]
    intro ρ hρ
    rw [povmStateDebit_le_iff]
    intro b hb
    rcases List.mem_cons.mp hρ with rfl | hρ1
    · cases b
      · change (witnessProjMinus I J α₀ j₀ j₁ * rhoP.mat).trace.re > 0 at hb
        linarith [hTrPlusF]
      · simp [hDebPlusF]
    · rw [List.mem_singleton.mp hρ1] at hb ⊢
      cases b
      · simp [hDebMinusT]
      · change (witnessProjPlus I J α₀ j₀ j₁ * rhoM.mat).trace.re > 0 at hb
        linarith [hTrMinusT]
  refine ⟨hCond, hHeadA₀, hHeadA₁, fun P₀ hP₀ M₀ compat₀ scale₀ P₁ hP₁ M₁ compat₁ scale₁ hIface => ?_⟩
  rw [hHeadA₁, hHeadA₀]
  exact (extLt_fin_iff _ _).mpr (by omega)

theorem operational_widening_qubit_witness :
    let I : Unit → Type := fun _ => Unit
    let J : Unit → Type := fun _ => Bool
    let A₀ := localSubalgebra I J
    let B := drainWitnessOp I J () false true
    let A₁ := A₀ ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
    let rhoP := drainWitnessState I J () (Bool.noConfusion : false ≠ true)
    let rhoM := drainMinusState I J () (Bool.noConfusion : false ≠ true)
    let states := [rhoP, rhoM]
    let remedies := [false, true]
    let remDebit := witnessRemDebit I J () false true 4
    let P₀ := centralProj I J
    let hP₀ := centralProj_isOrthoProjFamily I J
    let P₁ := witnessProjFamily I J () false true
    let hP₁ := witnessProjFamily_isOrthoProjFamily I J () (Bool.noConfusion : false ≠ true)
    subalgebraHeadroom (A₀ : Set _) states remedies remDebit = .fin 4 ∧
    subalgebraHeadroom (A₁ : Set _) states remedies remDebit = .fin 0 ∧
    ExtLt
      (projMeasTotalBurden A₁ P₁ hP₁ (fun b => !b) states remDebit B states 1)
      (projMeasTotalBurden A₀ P₀ hP₀ (fun _ => false) states remDebit B states 1) ∧
    ExtLt
      (Becoming.EndogenousHeadroomDP.extAdd
        (subalgebraHeadroom (A₁ : Set _) states remedies remDebit)
        (.fin (ifaceDraw_L3 A₁ P₁ hP₁ B states 1)))
      (Becoming.EndogenousHeadroomDP.extAdd
        (subalgebraHeadroom (A₀ : Set _) states remedies remDebit)
        (.fin (ifaceDraw_L3 A₀ P₀ hP₀ B states 1))) := by
  intro I J A₀ B A₁ rhoP rhoM states remedies remDebit P₀ hP₀ P₁ hP₁
  have hMain := operational_subalgebra_widening_lowers_burden I J () (Bool.noConfusion : false ≠ true) 4
  have hBherm : QuantumOperatorLayer.IsHermitian B :=
    drainWitnessOp_isHermitian I J () false true
  have hComm₀ : ∀ α : Unit, P₀ α * B = B * P₀ α := by
    intro α
    have hMemB : B ∈ StarSubalgebra.centralizer ℂ (A₀ : Set _) := by
      rw [typeI_commutant_eq I J]
      exact drainWitnessOp_mem_commutant I J () false true
    rw [StarSubalgebra.mem_centralizer_iff] at hMemB
    exact (hMemB (P₀ α) (centralProj_mem_local I J α)).1
  have hComm₁ : ∀ b : Bool, P₁ b * B = B * P₁ b :=
    witnessProjFamily_commutes_drainWitnessOp I J () false true
  have hDist₀ : maxDisturbDraw P₀ hP₀ B states 1 = 0 :=
    maxDisturbDraw_eq_zero_of_commute P₀ hP₀ B hBherm hComm₀ states 1
  have hDist₁ : maxDisturbDraw P₁ hP₁ B states 1 = 0 :=
    maxDisturbDraw_eq_zero_of_commute P₁ hP₁ B hBherm hComm₁ states 1
  have hRankA₁ : Module.finrank ℂ A₁ ≤ 4 := by
    have hSub : Module.finrank ℂ A₁ ≤ Module.finrank ℂ (Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :=
      Submodule.finrank_le (A₁.toSubmodule)
    have hMat : Module.finrank ℂ (Matrix (SectorIdx I J) (SectorIdx I J) ℂ) = 4 := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one]
      have hCard : Fintype.card (SectorIdx I J) = 2 := by
        simp [SectorIdx, I, J]
      rw [hCard]
    omega
  have hRankA₀ : 1 ≤ Module.finrank ℂ A₀ := by
    have hOneNe : (1 : A₀) ≠ 0 := by
      intro h
      have hMat := congrArg Subtype.val h
      change (1 : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) = 0 at hMat
      have h00 := congrFun (congrFun hMat ⟨(), ((), false)⟩) ⟨(), ((), false)⟩
      simp at h00
    have hNontriv : Nontrivial A₀ := ⟨⟨1, 0, hOneNe⟩⟩
    have hFin : Module.Finite ℂ A₀ :=
      Module.Finite.of_injective A₀.toSubmodule.subtype Subtype.val_injective
    exact Nat.pos_of_ne_zero Module.finrank_pos.ne'
  have hIfaceLt : ifaceDraw_L3 A₁ P₁ hP₁ B states 1 < ifaceDraw_L3 A₀ P₀ hP₀ B states 1 + 4 := by
    unfold ifaceDraw_L3
    rw [hDist₀, hDist₁, add_zero, add_zero]
    omega
  have hSq := drainWitnessOp_sq_mul_states_trace I J () (Bool.noConfusion : false ≠ true)
  have hBPlus : (B * rhoP.mat).trace.re = 1 := by
    rw [drainWitnessOp_mul_plus_trace I J () (Bool.noConfusion : false ≠ true), Complex.one_re]
  have hBMinus : (B * rhoM.mat).trace.re = -1 := by
    rw [drainWitnessOp_mul_minus_trace I J () (Bool.noConfusion : false ≠ true), Complex.neg_re, Complex.one_re]
  have hDebPlusF : remDebit rhoP false = 0 := by simp [remDebit, witnessRemDebit, B, hBPlus]
  have hDebMinusF : remDebit rhoM false = 4 := by simp [remDebit, witnessRemDebit, B, hBMinus]
  have hDebMinusT : remDebit rhoM true = 0 := by simp [remDebit, witnessRemDebit, B, hBMinus]
  have hWorst₁ : povmWorstDebit states remDebit P₁ (fun b => !b) = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    have hTrPlusT : (witnessProjPlus I J () false true * rhoP.mat).trace.re = 1 := by
      unfold witnessProjPlus
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
        hSq.1, drainWitnessOp_mul_plus_trace I J () (Bool.noConfusion : false ≠ true)]
      norm_num
    have hTrPlusF : (witnessProjMinus I J () false true * rhoP.mat).trace.re = 0 := by
      unfold witnessProjMinus
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
        rhoP.trace_re, hTrPlusT, sub_self]
    have hTrMinusT : (witnessProjPlus I J () false true * rhoM.mat).trace.re = 0 := by
      unfold witnessProjPlus
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
        hSq.2, drainWitnessOp_mul_minus_trace I J () (Bool.noConfusion : false ≠ true)]
      norm_num
    rw [povmWorstDebit_le_iff]
    intro ρ hρ
    rw [povmStateDebit_le_iff]
    intro b hb
    rcases List.mem_cons.mp hρ with rfl | hρ1
    · cases b
      · change (witnessProjMinus I J () false true * rhoP.mat).trace.re > 0 at hb
        linarith [hTrPlusF]
      · simp [hDebPlusF]
    · rw [List.mem_singleton.mp hρ1] at hb ⊢
      cases b
      · simp [hDebMinusT]
      · change (witnessProjPlus I J () false true * rhoM.mat).trace.re > 0 at hb
        linarith [hTrMinusT]
  have hWorst₀ : povmWorstDebit states remDebit P₀ (fun _ => false) = 4 := by
    refine le_antisymm ?_ ?_
    · rw [povmWorstDebit_le_iff]
      intro ρ hρ
      rw [povmStateDebit_le_iff]
      intro _ _
      rcases List.mem_cons.mp hρ with rfl | hρ1
      · rw [hDebPlusF]; exact Nat.zero_le 4
      · rw [List.mem_singleton.mp hρ1, hDebMinusF]
    · have hCentPos : 0 < (P₀ () * rhoM.mat).trace.re := by
        have hSum : ∑ α : Unit, (P₀ α * rhoM.mat).trace.re = 1 := by
          rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hP₀.2.1, Matrix.one_mul, rhoM.trace_re]
        rw [Finset.univ_unique, Finset.sum_singleton] at hSum
        linarith
      have h1 := le_povmStateDebit_of_pos remDebit P₀ (fun _ => false) rhoM hCentPos
      rw [hDebMinusF] at h1
      exact le_trans h1 (le_povmWorstDebit_of_mem states remDebit P₀ (fun _ => false) (.tail _ (.head _)))
  refine ⟨hMain.2.1, hMain.2.2.1, ?_,
    hMain.2.2.2 P₀ hP₀ B states 1 P₁ hP₁ B states 1 hIfaceLt⟩
  unfold projMeasTotalBurden
  rw [hWorst₁, hWorst₀]
  exact (extLt_fin_iff _ _).mpr (by omega)

/-! ## 4. Commutative Reduction to L1 (`commutative_subalgebra_reduces_to_partition`) -/

noncomputable def diagPure {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (J : Λ → Type) [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (x : Λ) : DensityState (SectorIdx (fun _ => Unit) J) :=
  let j₀ := Classical.arbitrary (J x)
  let v : SectorIdx (fun _ => Unit) J → ℂ :=
    fun p => if p = ⟨x, ((), j₀)⟩ then 1 else 0
  have hv : star v ⬝ᵥ v = 1 := by
    change (∑ p : SectorIdx (fun _ => Unit) J, star (v p) * v p) = 1
    rw [Finset.sum_eq_single ⟨x, ((), j₀)⟩]
    · simp [v]
    · intro p _ hp
      simp [v, hp]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  DensityState.pure v hv

theorem edgeLaw_diagPure {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (J : Λ → Type) [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    [∀ α, Nonempty (J α)] (x : Λ) :
    edgeLaw (fun _ => Unit) J (diagPure J x) = ObservationalFidelity.diracDist x := by
  refine ObservationalFidelity.FinDist.ext fun α => ?_
  change (centralProj (fun _ => Unit) J α * (diagPure J x).mat).trace.re =
    if α = x then 1 else 0
  rw [centralProj_mul_trace_eq_sum]
  dsimp only [diagPure, DensityState.pure, Matrix.vecMulVec_apply]
  by_cases hα : α = x
  · subst α
    simp only [Fintype.sum_unique]
    rw [Finset.sum_eq_single (Classical.arbitrary (J x))]
    · simp
    · intro j _ hj
      have hne : (⟨x, ((), j)⟩ : SectorIdx (fun _ => Unit) J) ≠
          ⟨x, ((), Classical.arbitrary (J x))⟩ := by
        intro h
        exact hj (congrArg Prod.snd (eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2))
      simp [hne]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · rw [if_neg hα]
    rw [Finset.sum_eq_zero, Complex.zero_re]
    intro _ _
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : (⟨α, ((), j)⟩ : SectorIdx (fun _ => Unit) J) ≠
        ⟨x, ((), Classical.arbitrary (J x))⟩ := fun h => hα (congrArg Sigma.fst h)
    simp [hne]

noncomputable def sectorPartition (Λ : Type) [Fintype Λ] : Partition Λ :=
  ⟨fun x => (Fintype.equivFin Λ x).val, Fintype.card Λ⟩

theorem sectorPartition_separates (Λ : Type) [Fintype Λ] :
    ∀ x y : Λ, (sectorPartition Λ).obs x = (sectorPartition Λ).obs y → x = y := by
  intro x y h
  exact (Fintype.equivFin Λ).injective (Fin.ext h)

theorem l3ListToFinsetNonempty {U : Type*} [DecidableEq U] {l : List U} (hNe : l ≠ []) :
    l.toFinset.Nonempty := by
  cases l with
  | nil => exact absurd rfl hNe
  | cons a _ => exact ⟨a, List.mem_toFinset.mpr (.head _)⟩

theorem l3LeFoldExtMin_of_all {α : Type} {f : α → Becoming.EndogenousHeadroomDP.ExtNat}
    {c : Becoming.EndogenousHeadroomDP.ExtNat} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → Becoming.EndogenousHeadroomDP.ExtLe c (f x)) →
      Becoming.EndogenousHeadroomDP.ExtLe c (Becoming.EndogenousHeadroomDP.foldExtMin xs f)
  | [], _ => by cases c <;> rfl
  | x :: xs, hall => by
    unfold Becoming.EndogenousHeadroomDP.foldExtMin
    dsimp only [List.foldr]
    unfold Becoming.EndogenousHeadroomDP.extMin
    split_ifs
    · exact hall x (.head _)
    · exact l3LeFoldExtMin_of_all (fun y hy => hall y (.tail x hy))

theorem l3FoldExtMax_eq_fin_sup' {U : Type} [DecidableEq U]
    (l : List U) (hNe : l ≠ []) (f : U → Nat) :
    Becoming.EndogenousHeadroomDP.foldExtMax l (fun y => .fin (f y)) =
      .fin (l.toFinset.sup' (l3ListToFinsetNonempty hNe) f) := by
  apply extLe_antisymm
  · refine Becoming.EndogenousHeadroomDP.foldExtMax_le_of_all (extLe_fin_zero _) fun y hy => ?_
    exact (Becoming.CoreHelpers.natBle_true_iff _ _).mpr
      (Finset.le_sup' f (List.mem_toFinset.mpr hy))
  · obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_mem_eq_sup' (l3ListToFinsetNonempty hNe) f
    rw [hmax]
    exact Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
      (f := fun y => Becoming.EndogenousHeadroomDP.ExtNat.fin (f y))
      (List.mem_toFinset.mp hy₀)

theorem l3FoldExtMin_eq_fin_inf' {Act : Type} [DecidableEq Act]
    (l : List Act) (hNe : l ≠ []) (f : Act → Nat) :
    Becoming.EndogenousHeadroomDP.foldExtMin l (fun a => .fin (f a)) =
      .fin (l.toFinset.inf' (l3ListToFinsetNonempty hNe) f) := by
  apply extLe_antisymm
  · obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' (l3ListToFinsetNonempty hNe) f
    rw [hmin]
    exact Becoming.EndogenousHeadroomDP.foldExtMin_le_of_mem
      (f := fun a => Becoming.EndogenousHeadroomDP.ExtNat.fin (f a))
      (List.mem_toFinset.mp ha₀)
  · refine l3LeFoldExtMin_of_all fun a ha => ?_
    exact (Becoming.CoreHelpers.natBle_true_iff _ _).mpr
      (Finset.inf'_le f (List.mem_toFinset.mpr ha))

theorem fiberHeadroom_singleton_eq {Λ Rem : Type}
    (xs : List Λ) (remedies : List Rem)
    (stepDraw : Λ → Rem → ℕ) (O : Partition Λ)
    (hSep : ∀ x ∈ xs, ∀ y ∈ xs, O.obs x = O.obs y → x = y)
    {x : Λ} (hx : x ∈ xs) :
    fiberHeadroom xs remedies (fun y r => .fin (stepDraw y r)) O (O.obs x) =
      Becoming.EndogenousHeadroomDP.foldExtMin remedies (fun r => .fin (stepDraw x r)) := by
  rw [fiberHeadroom_eq_foldExtMin]
  apply extLe_antisymm
  · refine foldExtMin_mono_on fun r _ => ?_
    refine Becoming.EndogenousHeadroomDP.foldExtMax_le_of_all (extLe_fin_zero _) fun y hy => ?_
    obtain ⟨hyXs, hyObs⟩ := mem_fiber_iff.mp hy
    rw [hSep y hyXs x hx hyObs]
    exact Becoming.EndogenousHeadroomDP.extLe_refl _
  · refine foldExtMin_mono_on fun r _ => ?_
    exact Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
      (f := fun y => Becoming.EndogenousHeadroomDP.ExtNat.fin (stepDraw y r))
      (mem_fiber_iff.mpr ⟨hx, rfl⟩)

theorem commutative_subalgebra_reduces_to_partition {Λ Rem : Type}
    [Fintype Λ] [DecidableEq Λ] [DecidableEq Rem]
    (J : Λ → Type) [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (xs : List Λ) (hNe : xs ≠ [])
    (remedies : List Rem) (hRem : remedies ≠ []) (fallback : Rem) (hFb : fallback ∈ remedies)
    (stepDraw : Λ → Rem → ℕ)
    (remDebit : DensityState (SectorIdx (fun _ => Unit) J) → Rem → ℕ)
    (hMatch : ∀ x r, remDebit (diagPure J x) r = stepDraw x r)
    (O_sector : Partition Λ)
    (hSep : ∀ x ∈ xs, ∀ y ∈ xs, O_sector.obs x = O_sector.obs y → x = y) :
    let A := localSubalgebra (fun _ => Unit) J
    let states := xs.map (diagPure J)
    (∀ x : Λ, edgeLaw (fun _ => Unit) J (diagPure J x) = ObservationalFidelity.diracDist x) ∧
    (subalgebraHeadroom (A : Set _) states remedies remDebit =
      Becoming.EndogenousHeadroomDP.foldExtMax xs
        (fun x => fiberHeadroom xs remedies (fun y r => .fin (stepDraw y r))
          O_sector (O_sector.obs x))) ∧
    (∀ (M : Matrix (SectorIdx (fun _ => Unit) J) (SectorIdx (fun _ => Unit) J) ℂ)
       (scale : ℕ),
      M ∈ A → QuantumOperatorLayer.IsHermitian M →
      maxDisturbDraw (centralProj (fun _ => Unit) J)
        (centralProj_isOrthoProjFamily (fun _ => Unit) J) M states scale = 0 ∧
      ifaceDraw_L3 A (centralProj (fun _ => Unit) J)
        (centralProj_isOrthoProjFamily (fun _ => Unit) J) M states scale =
        Module.finrank ℂ A) := by
  intro A states
  have hNonemptyLam : Nonempty Λ := match xs, hNe with
    | x :: _, _ => ⟨x⟩
  have hRemNonempty : remedies.toFinset.Nonempty := l3ListToFinsetNonempty hRem
  have hXsNonempty : xs.toFinset.Nonempty := l3ListToFinsetNonempty hNe
  let minRem : Λ → ℕ := fun x => remedies.toFinset.inf' hRemNonempty (fun r => stepDraw x r)
  have hFibMin : ∀ x ∈ xs,
      fiberHeadroom xs remedies (fun y r => .fin (stepDraw y r)) O_sector (O_sector.obs x) =
        .fin (minRem x) := by
    intro x hx
    rw [fiberHeadroom_singleton_eq xs remedies stepDraw O_sector hSep hx]
    exact l3FoldExtMin_eq_fin_inf' remedies hRem (fun r => stepDraw x r)
  have hFoldCongr : Becoming.EndogenousHeadroomDP.foldExtMax xs
        (fun x => fiberHeadroom xs remedies (fun y r => .fin (stepDraw y r))
          O_sector (O_sector.obs x)) =
      .fin (xs.toFinset.sup' hXsNonempty minRem) := by
    rw [← l3FoldExtMax_eq_fin_sup' xs hNe minRem]
    apply extLe_antisymm
    · refine Becoming.EndogenousHeadroomDP.foldExtMax_le_of_all
        (Becoming.EndogenousHeadroomDP.fin_zero_le_foldExtMax _ _) fun x hx => ?_
      rw [hFibMin x hx]
      exact Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
        (f := fun y => Becoming.EndogenousHeadroomDP.ExtNat.fin (minRem y)) hx
    · refine Becoming.EndogenousHeadroomDP.foldExtMax_le_of_all
        (Becoming.EndogenousHeadroomDP.fin_zero_le_foldExtMax _ _) fun x hx => ?_
      rw [← hFibMin x hx]
      exact Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
        (f := fun y => fiberHeadroom xs remedies (fun y' r => .fin (stepDraw y' r))
          O_sector (O_sector.obs y)) hx
  have hSubEq : subalgebraHeadroom (A : Set _) states remedies remDebit =
      .fin (xs.toFinset.sup' hXsNonempty minRem) := by
    refine extLe_antisymm ?_ ?_
    · let P_cent : MeasurablePOVM (A : Set _) Λ :=
        { elem := centralProj (fun _ => Unit) J
          mem := fun α => centralProj_mem_local (fun _ => Unit) J α
          psd := fun α => isPosSemidef_of_starProjection (centralProj_isStarProjection _ J α)
          sum_one := (centralProj_isOrthoProjFamily (fun _ => Unit) J).2.1 }
      let resp : Λ → Rem := fun α =>
        Becoming.EndogenousHeadroomDP.pickMin (fun r => .fin (stepDraw α r)) fallback remedies
      have hRespMem : ∀ α, resp α ∈ remedies :=
        fun α => Becoming.EndogenousHeadroomDP.pickMin_mem _ fallback hRem
      have hRespVal : ∀ α, stepDraw α (resp α) = minRem α := by
        intro α
        have hMinLe := Becoming.EndogenousHeadroomDP.pickMin_le
          (fun r => .fin (stepDraw α r)) fallback hRem
        rw [l3FoldExtMin_eq_fin_inf' remedies hRem (fun r => stepDraw α r)] at hMinLe
        have hLe : stepDraw α (resp α) ≤ minRem α :=
          (Becoming.CoreHelpers.natBle_true_iff _ _).mp hMinLe
        have hGe : minRem α ≤ stepDraw α (resp α) :=
          Finset.inf'_le (fun r => stepDraw α r) (List.mem_toFinset.mpr (hRespMem α))
        exact le_antisymm hLe hGe
      letI : Nonempty Λ := hNonemptyLam
      refine subalgebraHeadroom_le_of_witness (states := states) (remDebit := remDebit)
        P_cent resp hRespMem ?_
      rw [povmWorstDebit_le_iff]
      intro ρ hρ
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hρ
      rw [povmStateDebit_le_iff]
      intro α hPos
      have hEdge : (P_cent.elem α * (diagPure J x).mat).trace.re =
          (edgeLaw (fun _ => Unit) J (diagPure J x)).w α := rfl
      rw [hEdge, edgeLaw_diagPure] at hPos
      have hαx : α = x := by
        by_contra hne
        simp [ObservationalFidelity.diracDist, FiniteProb.diracDist, hne] at hPos
      subst hαx
      rw [hMatch α (resp α), hRespVal α]
      exact Finset.le_sup' minRem (List.mem_toFinset.mpr hx)
    · refine le_subalgebraHeadroom_of_all (A := A) (states := states) (remedies := remedies)
        (remDebit := remDebit) hFb fun κ _ _ P resp hRespMem => ?_
      rw [Finset.sup'_le_iff]
      intro x hx'
      have hx : x ∈ xs := List.mem_toFinset.mp hx'
      obtain ⟨k₀, hk₀⟩ := exists_pos_outcome_of_povm P (diagPure J x)
      have h1 : minRem x ≤ remDebit (diagPure J x) (resp k₀) := by
        rw [hMatch x (resp k₀)]
        exact Finset.inf'_le (fun r => stepDraw x r) (List.mem_toFinset.mpr (hRespMem k₀))
      exact le_trans h1
        (le_trans (le_povmStateDebit_of_pos remDebit P.elem resp (diagPure J x) hk₀)
          (le_povmWorstDebit_of_mem states remDebit P.elem resp (List.mem_map_of_mem hx)))
  refine ⟨edgeLaw_diagPure J, by rw [hSubEq, hFoldCongr], fun M scale hM hMherm => ?_⟩
  have hComm : ∀ α : Λ, centralProj (fun _ => Unit) J α * M =
      M * centralProj (fun _ => Unit) J α :=
    fun α => unitLocal_commutative J (centralProj_mem_local (fun _ => Unit) J α) hM
  have hz := maxDisturbDraw_eq_zero_of_commute (centralProj (fun _ => Unit) J)
    (centralProj_isOrthoProjFamily (fun _ => Unit) J) M hMherm hComm states scale
  exact ⟨hz, by unfold ifaceDraw_L3; rw [hz, add_zero]⟩

end GenerativeViability
