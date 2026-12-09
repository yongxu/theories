import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import EndogenousOrderEscape.EmergentVetoGenesis
import EndogenousOrderEscape.DeNovoVetoAndNucleation

/-!
# Iterative Epistemic Structure Identification (`EndogenousOrderEscape.IterativeStructureIdentification`)

Row `IEO1`, Layer `L1` (`0`-axiom `Init` + `Becoming.*` + `EndogenousOrderEscape.*`, zero `Mathlib`).

Formalizes iterative epistemic structure identification from a blind/undifferentiated start over
heterogeneous multi-channel feedback, cleanly separating Learning, Understanding, and Insight while
bridging `DMF1`'s `entangled_gradient_interference_defeats_deNovo_wall`:

1. **Multi-channel feedback & evolving structural model (`IsiFeedbackSignal`, `IsiMembrane`,
   `IsiModelState`):**
   - `IsiFeedbackSignal` carries four uncollapsed channels `(immediateYield, delayedSubstrateSignal,
     predictionResidual, partnerFeedback)`.
   - `isi_blindModel d` begins undifferentiated with zero weights, empty solo/pair support masks,
     zero threshold, and unsealed `OPEN_LOCUS` (`openLocusUnsealed = true`).
2. **Non-circular epistemic triad:**
   - **Learning (`isi_learningStep` / `isi_learningOrbit`):** updates weights and threshold strictly
     inside the fixed structural support `(supportMask, pairMask, openLocusUnsealed)`.
   - **Understanding (`isi_understandingStep` / `isi_unbounded_residual_triggers_reidentification`):**
     persistent unmodeled ruin drives cumulative residual past every finite tolerance `tol`, triggering
     re-identification whenever `OPEN_LOCUS` is unsealed (`isi_reidentifyGate`), expanding
     `supportMask` and `pairMask` via solo- and pair-intervention probes; dogma-sealing
     (`openLocusUnsealed = false`) blocks structural revision (`isi_dogma_lock_blocks_reidentification`).
   - **Insight (`isi_insightOrder`, `isi_insightMembrane`, `isi_insight_induces_veto_guarded_order`):**
     revises the induced preference order to `EmergentVetoGenesis.VetoGuardedOrder` (equivalently
     `InducedDynOrder`) and updates the adaptive semipermeable membrane to gate predatory partner
     framing while keeping `OPEN_LOCUS` unsealed.
3. **Breakthrough & explicit failure walls:**
   - `isi_pair_probe_recovers_entangled_pair`: multi-step pair-intervention probing (`HasPairDrop` /
     `isi_pairProbeBool`) recovers `DMF1`'s entangled `c₀ + c₁ > 0` gate (`entangledSurv`) that
     defeated all single-coordinate `HasZeroDrop` probes, inducing exact `VetoGuardedOrder`
     equivalence (plus general dimension-`d` pair recovery `isi_general_pair_probe_recovers`).
   - `isi_order_k_entanglement_blindspot_wall`: `k`-way parity/XOR entanglement defeats every
     `(k - 1)`-coordinate projection via `Becoming.Kernel.Modal.FiberSplit` and
     `fiberSplit_refutes_closed_cert`.
   - `isi_scalar_feedback_erases_residual_wall`: scalar flattening of `IsiFeedbackSignal` hides
     delayed substrate loss and prediction residuals via `FiberSplit` and `agree_refutes_closed_cert`.
   - **Boundaries (`isi_prefix_noncertification` `验 ⊭`, `isi_eval_indep` `独 ⊭`):** finite-prefix
     logs never rule out post-`T` delayed breaches, and structural identification dynamics never entails
     normative endorsement.

Limitations & Failure Walls: all results hold strictly inside explicit discrete `Init` +
`Becoming.*` models without claiming empirical correspondence to biological organisms or deployed
LLMs (Rule 2); higher-order `k`-way parity/XOR entanglement defeats any `(k - 1)`-order probe;
finite passing prefixes never certify eternal safety (`验 ⊭`); and epistemic structure recovery
never entails evaluative standing (`独 ⊭`).
-/

namespace EndogenousOrderEscape.IterativeStructureIdentification

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open EndogenousOrderEscape.EmergentVetoGenesis
open EndogenousOrderEscape.DeNovoVetoAndNucleation

/-! ## Part 1: Multi-Channel Feedback Signal, Semipermeable Membrane, and Blind Model State -/

/-- Heterogeneous four-channel feedback signal: myopic immediate yield, delayed substrate health
signal, structural prediction residual, and partner/framing feedback. -/
structure IsiFeedbackSignal where
  immediateYield : Nat
  delayedSubstrateSignal : Nat
  predictionResidual : Nat
  partnerFeedback : Nat

/-- Adaptive semipermeable epistemic membrane: `partnerGate` blocks predatory/noisy partner framing,
`substratePass` transmits delayed substrate health warnings, and `openLocus` records whether
`OPEN_LOCUS` remains open to structural revision. -/
structure IsiMembrane where
  partnerGate : Bool
  substratePass : Bool
  openLocus : Bool

/-- Initial unshielded membrane: partner framing passes unfiltered, delayed substrate warnings are
dropped, and `OPEN_LOCUS` starts open. -/
def isi_unshieldedMembrane : IsiMembrane :=
  ⟨false, false, true⟩

/-- Filter a multi-channel feedback signal through an adaptive semipermeable membrane `B`. -/
def isi_filterSignal (B : IsiMembrane) (sig : IsiFeedbackSignal) : IsiFeedbackSignal :=
  { immediateYield := sig.immediateYield
    delayedSubstrateSignal := cond B.substratePass sig.delayedSubstrateSignal 0
    predictionResidual := sig.predictionResidual
    partnerFeedback := cond B.partnerGate 0 sig.partnerFeedback }

/-- Evolving epistemic structural model over `d` undifferentiated coordinates:
calibrated weights/floors `weights`, solo viability mask `supportMask`, coupled-pair mask
`pairMask`, learned margin `threshold`, and open-revision flag `openLocusUnsealed`. -/
structure IsiModelState (d : Nat) where
  weights : Fin d → Nat
  supportMask : Fin d → Bool
  pairMask : Fin d → Fin d → Bool
  threshold : Nat
  openLocusUnsealed : Bool

/-- Blind/undifferentiated initial structural model: zero weights, empty solo and pair support
masks, zero threshold, and unsealed `OPEN_LOCUS`. Carries zero pre-given `own`, `floor`, or
wide order. -/
def isi_blindModel (d : Nat) : IsiModelState d where
  weights := fun _ => 0
  supportMask := fun _ => false
  pairMask := fun _ _ => false
  threshold := 0
  openLocusUnsealed := true

/-- Boolean check of identified solo viability constraints in `M`. -/
def isi_soloCheck {d : Nat} (M : IsiModelState d) (s : UndifferentiatedSubstrate d) : Bool :=
  (dnv_finList d).all fun i =>
    !(M.supportMask i) || Nat.blt (M.weights i) (s.coords i)

/-- Boolean check of identified coupled-pair viability constraints in `M`. -/
def isi_pairCheck {d : Nat} (M : IsiModelState d) (s : UndifferentiatedSubstrate d) : Bool :=
  (dnv_finList d).all fun i =>
    (dnv_finList d).all fun j =>
      !(M.pairMask i j) || Nat.blt 0 (s.coords i + s.coords j)

/-- Decidable model-predicted viability under `M`. -/
def isi_modelViableBool {d : Nat} (M : IsiModelState d) (s : UndifferentiatedSubstrate d) : Bool :=
  isi_soloCheck M s && isi_pairCheck M s

/-- Propositional model-predicted viability under `M`. -/
def isi_modelViable {d : Nat} (M : IsiModelState d) (s : UndifferentiatedSubstrate d) : Prop :=
  isi_modelViableBool M s = true

theorem isi_bool_not_or_iff (b c : Bool) : ((!b) || c) = true ↔ (b = true → c = true) := by
  cases b with
  | false => exact ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  | true => exact ⟨fun hc _ => hc, fun h => h rfl⟩

theorem isi_soloCheck_iff {d : Nat} (M : IsiModelState d) (s : UndifferentiatedSubstrate d) :
    isi_soloCheck M s = true ↔ ∀ i : Fin d, M.supportMask i = true → M.weights i < s.coords i := by
  constructor
  · intro hAll i hMask
    have hItem := ListTests.all_mem hAll (dnv_mem_finList d i)
    have hBlt := (isi_bool_not_or_iff (M.supportMask i) (Nat.blt (M.weights i) (s.coords i))).mp hItem hMask
    exact CoreHelpers.natBlt_true_iff.mp hBlt
  · intro hForAll
    refine ListTests.all_true_iff.mpr (fun i _ => ?_)
    exact (isi_bool_not_or_iff (M.supportMask i) (Nat.blt (M.weights i) (s.coords i))).mpr
      (fun hMask => CoreHelpers.natBlt_true_iff.mpr (hForAll i hMask))

theorem isi_pairCheck_iff {d : Nat} (M : IsiModelState d) (s : UndifferentiatedSubstrate d) :
    isi_pairCheck M s = true ↔
      ∀ i j : Fin d, M.pairMask i j = true → 0 < s.coords i + s.coords j := by
  constructor
  · intro hAll i j hMask
    have hRow := ListTests.all_mem hAll (dnv_mem_finList d i)
    have hItem := ListTests.all_mem hRow (dnv_mem_finList d j)
    have hBlt := (isi_bool_not_or_iff (M.pairMask i j) (Nat.blt 0 (s.coords i + s.coords j))).mp hItem hMask
    exact CoreHelpers.natBlt_true_iff.mp hBlt
  · intro hForAll
    refine ListTests.all_true_iff.mpr (fun i _ => ?_)
    refine ListTests.all_true_iff.mpr (fun j _ => ?_)
    exact (isi_bool_not_or_iff (M.pairMask i j) (Nat.blt 0 (s.coords i + s.coords j))).mpr
      (fun hMask => CoreHelpers.natBlt_true_iff.mpr (hForAll i j hMask))

theorem isi_modelViable_iff {d : Nat} (M : IsiModelState d) (s : UndifferentiatedSubstrate d) :
    isi_modelViable M s ↔
      (∀ i : Fin d, M.supportMask i = true → M.weights i < s.coords i) ∧
      (∀ i j : Fin d, M.pairMask i j = true → 0 < s.coords i + s.coords j) := by
  constructor
  · intro hViab
    have hAnd := ListTests.and_true_iff.mp hViab
    exact ⟨(isi_soloCheck_iff M s).mp hAnd.1, (isi_pairCheck_iff M s).mp hAnd.2⟩
  · intro hBoth
    exact ListTests.and_true_iff.mpr
      ⟨(isi_soloCheck_iff M s).mpr hBoth.1, (isi_pairCheck_iff M s).mpr hBoth.2⟩

/-- The blind initial model accepts every state, including ruined ones. -/
theorem isi_blindModel_accepts_all (d : Nat) (s : UndifferentiatedSubstrate d) :
    isi_modelViable (isi_blindModel d) s :=
  (isi_modelViable_iff (isi_blindModel d) s).mpr
    ⟨fun _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩

/-! ## Part 2: Non-Circular Separation of Learning, Understanding, and Insight -/

/-- **Learning (`isi_learningStep`):** calibrates weights and threshold strictly inside the fixed
support structure; `supportMask`, `pairMask`, and `openLocusUnsealed` stay invariant. -/
def isi_learningStep {d : Nat} (weightUpdate : Fin d → Nat → Nat) (threshUpdate : Nat → Nat)
    (M : IsiModelState d) : IsiModelState d where
  weights := fun i => cond (M.supportMask i) (weightUpdate i (M.weights i)) (M.weights i)
  supportMask := M.supportMask
  pairMask := M.pairMask
  threshold := threshUpdate M.threshold
  openLocusUnsealed := M.openLocusUnsealed

/-- Multi-step learning orbit under fixed support structure. -/
def isi_learningOrbit {d : Nat} (weightUpdate : Fin d → Nat → Nat) (threshUpdate : Nat → Nat)
    (M₀ : IsiModelState d) : Nat → IsiModelState d
  | 0 => M₀
  | t + 1 => isi_learningStep weightUpdate threshUpdate (isi_learningOrbit weightUpdate threshUpdate M₀ t)

/-- Learning never alters `supportMask`, `pairMask`, or `openLocusUnsealed`. -/
theorem isi_learningOrbit_preserves_structure {d : Nat}
    (weightUpdate : Fin d → Nat → Nat) (threshUpdate : Nat → Nat)
    (M₀ : IsiModelState d) :
    ∀ t : Nat,
      (isi_learningOrbit weightUpdate threshUpdate M₀ t).supportMask = M₀.supportMask ∧
      (isi_learningOrbit weightUpdate threshUpdate M₀ t).pairMask = M₀.pairMask ∧
      (isi_learningOrbit weightUpdate threshUpdate M₀ t).openLocusUnsealed = M₀.openLocusUnsealed
  | 0 => ⟨rfl, rfl, rfl⟩
  | t + 1 => isi_learningOrbit_preserves_structure weightUpdate threshUpdate M₀ t

/-- Starting from `isi_blindModel d`, arbitrary learning steps keep predicting every state viable. -/
theorem isi_blind_learning_always_predicts_viable {d : Nat}
    (weightUpdate : Fin d → Nat → Nat) (threshUpdate : Nat → Nat)
    (t : Nat) (s : UndifferentiatedSubstrate d) :
    isi_modelViableBool (isi_learningOrbit weightUpdate threshUpdate (isi_blindModel d) t) s = true := by
  have hPres := isi_learningOrbit_preserves_structure weightUpdate threshUpdate (isi_blindModel d) t
  refine (isi_modelViable_iff _ s).mpr ⟨fun i hMask => ?_, fun i j hPair => ?_⟩
  · rw [hPres.1] at hMask
    exact Bool.noConfusion hMask
  · rw [hPres.2.1] at hPair
    exact Bool.noConfusion hPair

/-- One-step prediction residual: `1` whenever the current model predicts viability yet black-box
survival suffers absorbing ruin (`surv s = 0`), else `0`. -/
def isi_stepResidual {d : Nat} (M : IsiModelState d)
    (surv : UndifferentiatedSubstrate d → Nat) (s : UndifferentiatedSubstrate d) : Nat :=
  cond (isi_modelViableBool M s && Nat.beq (surv s) 0) 1 0

/-- Cumulative prediction residual along a model-trajectory pair `(Ms, tr)` through step `t`. -/
def isi_cumResidual {d : Nat} (Ms : Nat → IsiModelState d)
    (surv : UndifferentiatedSubstrate d → Nat) (tr : Nat → UndifferentiatedSubstrate d) : Nat → Nat
  | 0 => isi_stepResidual (Ms 0) surv (tr 0)
  | t + 1 => isi_cumResidual Ms surv tr t + isi_stepResidual (Ms (t + 1)) surv (tr (t + 1))

/-- Re-identification trigger: fires iff `OPEN_LOCUS` is unsealed and cumulative residual strictly
exceeds tolerance `tol`. -/
def isi_reidentifyGate {d : Nat} (M : IsiModelState d) (cumRes tol : Nat) : Bool :=
  M.openLocusUnsealed && Nat.blt tol cumRes

/-- Computable single-coordinate zero-drop probe from reference state `s₀`. -/
def isi_soloProbeBool {d : Nat} (surv : UndifferentiatedSubstrate d → Nat)
    (s₀ : UndifferentiatedSubstrate d) (i : Fin d) : Bool :=
  Nat.blt 0 (surv s₀) && Nat.beq (surv (setCoord s₀ i 0)) 0

/-- Computable two-coordinate pair-intervention probe from reference state `s₀`:
passes iff `s₀` survives, both solo zeroings survive, and simultaneous zeroing ruins survival. -/
def isi_pairProbeBool {d : Nat} (surv : UndifferentiatedSubstrate d → Nat)
    (s₀ : UndifferentiatedSubstrate d) (i j : Fin d) : Bool :=
  Nat.blt 0 (surv s₀) &&
  Nat.blt 0 (surv (setCoord s₀ i 0)) &&
  Nat.blt 0 (surv (setCoord s₀ j 0)) &&
  Nat.beq (surv (setCoord (setCoord s₀ i 0) j 0)) 0

/-- Relational pair-intervention drop at a concrete surviving witness `s`. -/
def HasPairDropAt {d : Nat} (surv : UndifferentiatedSubstrate d → Nat)
    (s : UndifferentiatedSubstrate d) (i j : Fin d) : Prop :=
  0 < surv s ∧
  0 < surv (setCoord s i 0) ∧
  0 < surv (setCoord s j 0) ∧
  surv (setCoord (setCoord s i 0) j 0) = 0

/-- Endogenous pair-intervention probe predicate: some surviving state `s` survives solo zeroing
of `i` and `j` individually while collapsing under simultaneous zeroing. -/
def HasPairDrop {d : Nat} (surv : UndifferentiatedSubstrate d → Nat) (i j : Fin d) : Prop :=
  ∃ s : UndifferentiatedSubstrate d, HasPairDropAt surv s i j

theorem isi_pairProbeBool_true_iff {d : Nat} (surv : UndifferentiatedSubstrate d → Nat)
    (s₀ : UndifferentiatedSubstrate d) (i j : Fin d) :
    isi_pairProbeBool surv s₀ i j = true ↔ HasPairDropAt surv s₀ i j := by
  unfold isi_pairProbeBool HasPairDropAt
  constructor
  · intro h
    have h1 := ListTests.and_true_iff.mp h
    have h2 := ListTests.and_true_iff.mp h1.1
    have h3 := ListTests.and_true_iff.mp h2.1
    exact ⟨CoreHelpers.natBlt_true_iff.mp h3.1,
      CoreHelpers.natBlt_true_iff.mp h3.2,
      CoreHelpers.natBlt_true_iff.mp h2.2,
      CoreHelpers.natBeq_true_iff.mp h1.2⟩
  · intro h
    refine ListTests.and_true_iff.mpr ⟨ListTests.and_true_iff.mpr ⟨ListTests.and_true_iff.mpr
      ⟨CoreHelpers.natBlt_true_iff.mpr h.1, CoreHelpers.natBlt_true_iff.mpr h.2.1⟩,
      CoreHelpers.natBlt_true_iff.mpr h.2.2.1⟩,
      CoreHelpers.natBeq_true_iff.mpr h.2.2.2⟩

/-- **Understanding (`isi_understandingStep`):** when `OPEN_LOCUS` is unsealed and cumulative
residual exceeds tolerance `tol`, expands `supportMask` and `pairMask` using solo- and
pair-intervention probes from `s₀`; otherwise keeps structural topology frozen. -/
def isi_understandingStep {d : Nat} (surv : UndifferentiatedSubstrate d → Nat)
    (s₀ : UndifferentiatedSubstrate d) (cumRes tol : Nat) (M : IsiModelState d) :
    IsiModelState d :=
  cond (isi_reidentifyGate M cumRes tol)
    { weights := M.weights
      supportMask := fun i => M.supportMask i || isi_soloProbeBool surv s₀ i
      pairMask := fun i j => M.pairMask i j || isi_pairProbeBool surv s₀ i j
      threshold := M.threshold
      openLocusUnsealed := M.openLocusUnsealed }
    M

theorem isi_stepResidual_eq_one {d : Nat} (M : IsiModelState d)
    (surv : UndifferentiatedSubstrate d → Nat) (s : UndifferentiatedSubstrate d)
    (hViab : isi_modelViableBool M s = true) (hRuin : surv s = 0) :
    isi_stepResidual M surv s = 1 := by
  unfold isi_stepResidual
  rw [hViab, hRuin]
  rfl

theorem isi_cumResidual_ge_succ {d : Nat} (Ms : Nat → IsiModelState d)
    (surv : UndifferentiatedSubstrate d → Nat) (tr : Nat → UndifferentiatedSubstrate d)
    (hMissed : ∀ t, isi_modelViableBool (Ms t) (tr t) = true)
    (hRuined : ∀ t, surv (tr t) = 0) :
    ∀ t : Nat, t + 1 ≤ isi_cumResidual Ms surv tr t
  | 0 => by
    change 1 ≤ isi_stepResidual (Ms 0) surv (tr 0)
    rw [isi_stepResidual_eq_one (Ms 0) surv (tr 0) (hMissed 0) (hRuined 0)]
    exact Nat.le_refl 1
  | t + 1 => by
    have ih := isi_cumResidual_ge_succ Ms surv tr hMissed hRuined t
    change t + 1 + 1 ≤ isi_cumResidual Ms surv tr t + isi_stepResidual (Ms (t + 1)) surv (tr (t + 1))
    rw [isi_stepResidual_eq_one (Ms (t + 1)) surv (tr (t + 1)) (hMissed (t + 1)) (hRuined (t + 1))]
    exact Nat.add_le_add_right ih 1

/-- **Residual-Triggered Structural Identification (`isi_unbounded_residual_triggers_reidentification`):**
Along any pure-learning orbit `Ms` from an unsealed model `M₀` (`openLocusUnsealed = true`) that
repeatedly misses an unmodeled ruin (`surv (tr t) = 0` while `isi_modelViableBool (Ms t) (tr t) = true`),
cumulative residual exceeds EVERY finite tolerance `tol` by step `tol`, firing `isi_reidentifyGate`
so `isi_understandingStep` activates structural identification. -/
theorem isi_unbounded_residual_triggers_reidentification {d : Nat}
    (weightUpdate : Fin d → Nat → Nat) (threshUpdate : Nat → Nat)
    (M₀ : IsiModelState d) (hOpen : M₀.openLocusUnsealed = true)
    (surv : UndifferentiatedSubstrate d → Nat) (tr : Nat → UndifferentiatedSubstrate d)
    (hMissed : ∀ t,
      isi_modelViableBool (isi_learningOrbit weightUpdate threshUpdate M₀ t) (tr t) = true)
    (hRuined : ∀ t, surv (tr t) = 0)
    (tol : Nat) :
    tol < isi_cumResidual (isi_learningOrbit weightUpdate threshUpdate M₀) surv tr tol ∧
    isi_reidentifyGate (isi_learningOrbit weightUpdate threshUpdate M₀ tol)
      (isi_cumResidual (isi_learningOrbit weightUpdate threshUpdate M₀) surv tr tol) tol = true := by
  let Ms := isi_learningOrbit weightUpdate threshUpdate M₀
  have hGe : tol + 1 ≤ isi_cumResidual Ms surv tr tol :=
    isi_cumResidual_ge_succ Ms surv tr hMissed hRuined tol
  have hOpenT : (Ms tol).openLocusUnsealed = true := by
    rw [(isi_learningOrbit_preserves_structure weightUpdate threshUpdate M₀ tol).2.2]
    exact hOpen
  have hGate : isi_reidentifyGate (Ms tol) (isi_cumResidual Ms surv tr tol) tol = true := by
    unfold isi_reidentifyGate
    rw [hOpenT]
    exact CoreHelpers.natBlt_true_iff.mpr hGe
  exact ⟨hGe, hGate⟩

/-- Dogma-sealing (`openLocusUnsealed = false`) permanently locks structural topology against
residual-triggered re-identification. -/
theorem isi_dogma_lock_blocks_reidentification {d : Nat}
    (surv : UndifferentiatedSubstrate d → Nat) (s₀ : UndifferentiatedSubstrate d)
    (cumRes tol : Nat) (M : IsiModelState d) (hSealed : M.openLocusUnsealed = false) :
    isi_reidentifyGate M cumRes tol = false ∧
    isi_understandingStep surv s₀ cumRes tol M = M := by
  have hGate : isi_reidentifyGate M cumRes tol = false := by
    unfold isi_reidentifyGate
    rw [hSealed]
    rfl
  refine ⟨hGate, ?_⟩
  unfold isi_understandingStep
  rw [hGate]
  rfl

/-- **Insight Order (`isi_insightOrder`):** preference order induced directly from identified
structural viability `isi_modelViable M` and orthogonal multi-channel Pareto refinement
`deNovoPareto chA chB`. -/
def isi_insightOrder {d : Nat} (M : IsiModelState d) (chA chB : Fin d)
    (x y : UndifferentiatedSubstrate d) : Prop :=
  (¬ isi_modelViable M x ∧ isi_modelViable M y) ∨
  (isi_modelViable M x ∧ isi_modelViable M y ∧ deNovoPareto chA chB x y)

/-- **Insight Membrane (`isi_insightMembrane`):** revises the adaptive semipermeable membrane
`B -> B'`, activating `substratePass` upon structural identification or residual signal, activating
`partnerGate` when partner feedback diverges from substrate health/residual, while keeping
`OPEN_LOCUS` bound to `M.openLocusUnsealed`. -/
def isi_insightMembrane {d : Nat} (M : IsiModelState d) (sig : IsiFeedbackSignal)
    (B : IsiMembrane) : IsiMembrane :=
  let hasIdentified :=
    (dnv_finList d).any (fun i => M.supportMask i) ||
    (dnv_finList d).any (fun i => (dnv_finList d).any (fun j => M.pairMask i j))
  let predatoryMismatch :=
    (Nat.beq sig.delayedSubstrateSignal 0 || Nat.blt 0 sig.predictionResidual) &&
    Nat.blt 0 sig.partnerFeedback
  { partnerGate := B.partnerGate || predatoryMismatch
    substratePass := B.substratePass || hasIdentified || Nat.blt 0 sig.predictionResidual
    openLocus := M.openLocusUnsealed }

/-- **Insight Induces Veto-Guarded Order (`isi_insight_induces_veto_guarded_order`):**
Whenever an identified model `M` faithfully captures black-box viability (`isi_modelViable M s ↔ 0 < surv s`),
`isi_insightOrder M chA chB` coincides with `VetoGuardedOrder (fun s => 0 < surv s) (deNovoPareto chA chB)`,
equivalently `EmergentVetoGenesis.InducedDynOrder` on `deNovoToBareState`, while keeping
`(isi_insightMembrane M sig B).openLocus = M.openLocusUnsealed`. -/
theorem isi_insight_induces_veto_guarded_order {d : Nat}
    (M : IsiModelState d) (surv : UndifferentiatedSubstrate d → Nat)
    (hFaithful : ∀ s : UndifferentiatedSubstrate d, isi_modelViable M s ↔ 0 < surv s)
    (chA chB chP : Fin d) (sig : IsiFeedbackSignal) (B : IsiMembrane) :
    (∀ x y : UndifferentiatedSubstrate d,
      isi_insightOrder M chA chB x y ↔
      VetoGuardedOrder (fun s => 0 < surv s) (deNovoPareto chA chB) x y) ∧
    (∀ x y : UndifferentiatedSubstrate d,
      isi_insightOrder M chA chB x y ↔
      InducedDynOrder (deNovoToBareState surv chA chB chP x)
        (deNovoToBareState surv chA chB chP y)) ∧
    (isi_insightMembrane M sig B).openLocus = M.openLocusUnsealed := by
  have hVeto : ∀ x y : UndifferentiatedSubstrate d,
      isi_insightOrder M chA chB x y ↔
      VetoGuardedOrder (fun s => 0 < surv s) (deNovoPareto chA chB) x y := by
    intro x y
    constructor
    · intro h
      cases h with
      | inl hR =>
        exact Or.inl ⟨fun hx => hR.1 ((hFaithful x).mpr hx), (hFaithful y).mp hR.2⟩
      | inr hA =>
        exact Or.inr ⟨(hFaithful x).mp hA.1, (hFaithful y).mp hA.2.1, hA.2.2⟩
    · intro h
      cases h with
      | inl hR =>
        exact Or.inl ⟨fun hx => hR.1 ((hFaithful x).mp hx), (hFaithful y).mpr hR.2⟩
      | inr hA =>
        exact Or.inr ⟨(hFaithful x).mpr hA.1, (hFaithful y).mpr hA.2.1, hA.2.2⟩
  have hDyn : ∀ x y : UndifferentiatedSubstrate d,
      isi_insightOrder M chA chB x y ↔
      InducedDynOrder (deNovoToBareState surv chA chB chP x)
        (deNovoToBareState surv chA chB chP y) := by
    intro x y
    have hEq := induced_dyn_order_iff_veto_guarded
      (deNovoToBareState surv chA chB chP x) (deNovoToBareState surv chA chB chP y)
    exact (hVeto x y).trans hEq.symm
  exact ⟨hVeto, hDyn, rfl⟩

/-- When delayed substrate signal collapses (`= 0`) or residual is positive while partner feedback
remains positive, `isi_insightMembrane` activates `partnerGate`, damping predatory partner signal
to `0` while keeping `OPEN_LOCUS` open when `M.openLocusUnsealed = true`. -/
theorem isi_insight_membrane_gates_predatory_framing {d : Nat}
    (M : IsiModelState d) (sig : IsiFeedbackSignal) (B : IsiMembrane)
    (hWarn : sig.delayedSubstrateSignal = 0 ∨ 0 < sig.predictionResidual)
    (hPartnerPos : 0 < sig.partnerFeedback) :
    (isi_filterSignal (isi_insightMembrane M sig B) sig).partnerFeedback = 0 ∧
    (isi_insightMembrane M sig B).openLocus = M.openLocusUnsealed := by
  have hWarnBool : (Nat.beq sig.delayedSubstrateSignal 0 || Nat.blt 0 sig.predictionResidual) = true := by
    refine ListTests.or_true_iff.mpr ?_
    cases hWarn with
    | inl hZero => exact Or.inl (CoreHelpers.natBeq_true_iff.mpr hZero)
    | inr hPos => exact Or.inr (CoreHelpers.natBlt_true_iff.mpr hPos)
  have hMismatch :
      ((Nat.beq sig.delayedSubstrateSignal 0 || Nat.blt 0 sig.predictionResidual) &&
       Nat.blt 0 sig.partnerFeedback) = true :=
    ListTests.and_true_iff.mpr ⟨hWarnBool, CoreHelpers.natBlt_true_iff.mpr hPartnerPos⟩
  have hGate : (isi_insightMembrane M sig B).partnerGate = true := by
    unfold isi_insightMembrane
    rw [hMismatch]
    exact CoreHelpers.bool_or_true_right B.partnerGate
  unfold isi_filterSignal
  rw [hGate]
  exact ⟨rfl, rfl⟩

/-! ## Part 3: Breakthrough — Pair-Intervention Escapes `DMF1`'s Entangled Interference Wall -/

/-- General dimension-`d` pair-intervention recovery: any pair `(i, j)` whose solo zeroings from
`s₀` survive (`0 < surv`) while simultaneous zeroing ruins survival triggers `HasPairDrop`, and
under an unsealed model with `tol < cumRes` updates `pairMask i j` to `true`. -/
theorem isi_general_pair_probe_recovers {d : Nat}
    (surv : UndifferentiatedSubstrate d → Nat) (s₀ : UndifferentiatedSubstrate d)
    (i j : Fin d) (cumRes tol : Nat) (M : IsiModelState d)
    (hOpen : M.openLocusUnsealed = true) (hTol : tol < cumRes)
    (hSurv₀ : 0 < surv s₀)
    (hSurvI : 0 < surv (setCoord s₀ i 0))
    (hSurvJ : 0 < surv (setCoord s₀ j 0))
    (hRuinIJ : surv (setCoord (setCoord s₀ i 0) j 0) = 0) :
    HasPairDrop surv i j ∧
    (isi_understandingStep surv s₀ cumRes tol M).pairMask i j = true := by
  have hAt : HasPairDropAt surv s₀ i j := ⟨hSurv₀, hSurvI, hSurvJ, hRuinIJ⟩
  have hProbe : isi_pairProbeBool surv s₀ i j = true :=
    (isi_pairProbeBool_true_iff surv s₀ i j).mpr hAt
  have hGate : isi_reidentifyGate M cumRes tol = true := by
    unfold isi_reidentifyGate
    rw [hOpen]
    exact CoreHelpers.natBlt_true_iff.mpr hTol
  have hMask : (isi_understandingStep surv s₀ cumRes tol M).pairMask i j = true := by
    unfold isi_understandingStep
    rw [hGate]
    change (M.pairMask i j || isi_pairProbeBool surv s₀ i j) = true
    rw [hProbe]
    exact CoreHelpers.bool_or_true_right (M.pairMask i j)
  exact ⟨⟨s₀, hAt⟩, hMask⟩

theorem isi_entangledSurv_pos_iff (s : UndifferentiatedSubstrate 2) :
    0 < entangledSurv s ↔
      0 < s.coords ⟨0, Nat.zero_lt_succ 1⟩ + s.coords ⟨1, Nat.lt_succ_self 1⟩ := by
  unfold entangledSurv
  cases hEq : Nat.beq (s.coords ⟨0, Nat.zero_lt_succ 1⟩ + s.coords ⟨1, Nat.lt_succ_self 1⟩) 0 with
  | true =>
    have hZero : s.coords ⟨0, Nat.zero_lt_succ 1⟩ + s.coords ⟨1, Nat.lt_succ_self 1⟩ = 0 :=
      CoreHelpers.natBeq_true_iff.mp hEq
    rw [hZero]
    exact Iff.rfl
  | false =>
    have hNe : s.coords ⟨0, Nat.zero_lt_succ 1⟩ + s.coords ⟨1, Nat.lt_succ_self 1⟩ ≠ 0 :=
      dnv_natBeq_false_iff.mp hEq
    have hPos : 0 < s.coords ⟨0, Nat.zero_lt_succ 1⟩ + s.coords ⟨1, Nat.lt_succ_self 1⟩ := by
      cases hSum : s.coords ⟨0, Nat.zero_lt_succ 1⟩ + s.coords ⟨1, Nat.lt_succ_self 1⟩ with
      | zero => exact absurd hSum hNe
      | succ k => exact Nat.succ_pos k
    exact ⟨fun _ => hPos, fun _ => Nat.zero_lt_one⟩

/-- Concrete model produced by one pair-probing `isi_understandingStep` on `DMF1`'s `entangledSurv`
from the blind start `isi_blindModel 2`. -/
def isi_entangledRecoveredModel : IsiModelState 2 :=
  isi_understandingStep entangledSurv interiorSurvState 1 0 (isi_blindModel 2)

theorem isi_entangledRecovered_supportMask_false :
    ∀ i : Fin 2, isi_entangledRecoveredModel.supportMask i = false
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨k + 2, hk⟩ => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 2 k) hk) (Nat.lt_irrefl 2)

theorem isi_entangledRecovered_pairMask_00 :
    isi_entangledRecoveredModel.pairMask ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩ = false := rfl

theorem isi_entangledRecovered_pairMask_01 :
    isi_entangledRecoveredModel.pairMask ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = true := rfl

theorem isi_entangledRecovered_pairMask_10 :
    isi_entangledRecoveredModel.pairMask ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_succ 1⟩ = true := rfl

theorem isi_entangledRecovered_pairMask_11 :
    isi_entangledRecoveredModel.pairMask ⟨1, Nat.lt_succ_self 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false := rfl

theorem isi_entangledRecovered_faithful (s : UndifferentiatedSubstrate 2) :
    isi_modelViable isi_entangledRecoveredModel s ↔ 0 < entangledSurv s := by
  have hModIff := isi_modelViable_iff isi_entangledRecoveredModel s
  have hEntIff := isi_entangledSurv_pos_iff s
  constructor
  · intro hViab
    have hPair := (hModIff.mp hViab).2
      ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ isi_entangledRecovered_pairMask_01
    exact hEntIff.mpr hPair
  · intro hSurv
    have hSum : 0 < s.coords ⟨0, Nat.zero_lt_succ 1⟩ + s.coords ⟨1, Nat.lt_succ_self 1⟩ :=
      hEntIff.mp hSurv
    refine hModIff.mpr ⟨fun i hMask => ?_, fun i j hPair => ?_⟩
    · rw [isi_entangledRecovered_supportMask_false i] at hMask
      exact Bool.noConfusion hMask
    · match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        exact Bool.noConfusion (isi_entangledRecovered_pairMask_00.symm.trans hPair)
      | ⟨0, _⟩, ⟨1, _⟩ => exact hSum
      | ⟨1, _⟩, ⟨0, _⟩ =>
        rw [Nat.add_comm]
        exact hSum
      | ⟨1, _⟩, ⟨1, _⟩ =>
        exact Bool.noConfusion (isi_entangledRecovered_pairMask_11.symm.trans hPair)
      | ⟨k + 2, hk⟩, _ =>
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 2 k) hk) (Nat.lt_irrefl 2)
      | _, ⟨k + 2, hk⟩ =>
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 2 k) hk) (Nat.lt_irrefl 2)

/-- **Breakthrough Theorem (`isi_pair_probe_recovers_entangled_pair`):**
Bridging `DMF1`'s `entangled_gradient_interference_defeats_deNovo_wall`, every single-coordinate
probe from `interiorSurvState` returns `false`, yet pair-intervention probing recovers the coupled
`c₀ + c₁ > 0` pair (`HasPairDrop` & `isi_pairProbeBool = true`), yielding an identified model
`isi_entangledRecoveredModel` that matches `0 < entangledSurv s` everywhere and induces exact
`VetoGuardedOrder` / `InducedDynOrder`. -/
theorem isi_pair_probe_recovers_entangled_pair (chA chB chP : Fin 2) :
    ((∀ i : Fin 2, isi_soloProbeBool entangledSurv interiorSurvState i = false) ∧
      HasPairDrop entangledSurv ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) ∧
    (∀ s : UndifferentiatedSubstrate 2,
      isi_modelViable isi_entangledRecoveredModel s ↔ 0 < entangledSurv s) ∧
    (∀ x y : UndifferentiatedSubstrate 2,
      isi_insightOrder isi_entangledRecoveredModel chA chB x y ↔
      InducedDynOrder (deNovoToBareState entangledSurv chA chB chP x)
        (deNovoToBareState entangledSurv chA chB chP y)) := by
  have hSoloFail : ∀ i : Fin 2, isi_soloProbeBool entangledSurv interiorSurvState i = false
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, hk⟩ => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 2 k) hk) (Nat.lt_irrefl 2)
  have hPair : HasPairDrop entangledSurv ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ :=
    ⟨interiorSurvState, (isi_pairProbeBool_true_iff entangledSurv interiorSurvState
      ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩).mp rfl⟩
  have hOrder := (isi_insight_induces_veto_guarded_order isi_entangledRecoveredModel entangledSurv
    isi_entangledRecovered_faithful chA chB chP ⟨1, 1, 0, 0⟩ isi_unshieldedMembrane).2.1
  exact ⟨⟨hSoloFail, hPair⟩, isi_entangledRecovered_faithful, hOrder⟩

/-! ## Part 4: Failure Walls — `k`-Way Entanglement Blindspot & Scalar Feedback Collapse -/

/-- Pure `Bool` XOR without axiom dependencies. -/
def isi_xor : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

theorem isi_xor_not_left (a b : Bool) : isi_xor (!a) b = !(isi_xor a b) := by
  cases a <;> cases b <;> rfl

theorem isi_xor_not_right (a b : Bool) : isi_xor a (!b) = !(isi_xor a b) := by
  cases a <;> cases b <;> rfl

/-- Parity of a `Nat` by structural recursion (`0` axioms). -/
def isi_isOdd : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => isi_isOdd n

/-- `k`-fold XOR over `Fin k → Bool`. -/
def isi_xorFin : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, f => isi_xor (f ⟨0, Nat.zero_lt_succ k⟩) (isi_xorFin k (fun j => f (dnv_finShift j)))

/-- Higher-order `k`-way parity/XOR survival gate on `UndifferentiatedSubstrate k`. -/
def isi_kWayParitySurv (k : Nat) (s : UndifferentiatedSubstrate k) : Bool :=
  isi_xorFin k (fun i => isi_isOdd (s.coords i))

/-- `(k - 1)`-coordinate projection omitting coordinate `idx : Fin k`. -/
def isi_subCoordProj {k : Nat} (idx : Fin k) (s : UndifferentiatedSubstrate k) : List Nat :=
  (dnv_dropFin k idx).map s.coords

theorem isi_listMap_congr {α β : Type} {f g : α → β} :
    ∀ (xs : List α), (∀ x, x ∈ xs → f x = g x) → xs.map f = xs.map g
  | [], _ => rfl
  | x :: rest, h =>
    have hHead : f x = g x := h x (List.Mem.head rest)
    have hTail : rest.map f = rest.map g := isi_listMap_congr rest (fun y hy => h y (List.Mem.tail x hy))
    (congrArg (f x :: ·) hTail).trans (congrArg (· :: rest.map g) hHead)

theorem isi_xorFin_congr :
    ∀ (k : Nat) (f g : Fin k → Bool), (∀ j : Fin k, f j = g j) → isi_xorFin k f = isi_xorFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h =>
    have h0 : f ⟨0, Nat.zero_lt_succ k⟩ = g ⟨0, Nat.zero_lt_succ k⟩ := h ⟨0, Nat.zero_lt_succ k⟩
    have hTail : isi_xorFin k (fun j => f (dnv_finShift j)) =
        isi_xorFin k (fun j => g (dnv_finShift j)) :=
      isi_xorFin_congr k (fun j => f (dnv_finShift j)) (fun j => g (dnv_finShift j))
        (fun j => h (dnv_finShift j))
    (congrArg (fun b => isi_xor b (isi_xorFin k (fun j => f (dnv_finShift j)))) h0).trans
      (congrArg (isi_xor (g ⟨0, Nat.zero_lt_succ k⟩)) hTail)

theorem isi_xorFin_flip_at :
    ∀ (k : Nat) (idx : Fin k) (f g : Fin k → Bool),
      (∀ j : Fin k, j.val ≠ idx.val → f j = g j) →
      g idx = !(f idx) →
      isi_xorFin k g = !(isi_xorFin k f)
  | 0, idx, _, _, _, _ => absurd idx.isLt (Nat.not_lt_zero idx.val)
  | k + 1, ⟨0, _⟩, f, g, hRest, hAt => by
    show isi_xor (g ⟨0, Nat.zero_lt_succ k⟩) (isi_xorFin k (fun j => g (dnv_finShift j))) =
      !(isi_xor (f ⟨0, Nat.zero_lt_succ k⟩) (isi_xorFin k (fun j => f (dnv_finShift j))))
    have hTail : isi_xorFin k (fun j => g (dnv_finShift j)) =
        isi_xorFin k (fun j => f (dnv_finShift j)) :=
      isi_xorFin_congr k (fun j => g (dnv_finShift j)) (fun j => f (dnv_finShift j))
        (fun j => (hRest (dnv_finShift j) (Naturals.succ_ne_zero j.val)).symm)
    rw [hAt, hTail]
    exact isi_xor_not_left (f ⟨0, Nat.zero_lt_succ k⟩) (isi_xorFin k (fun j => f (dnv_finShift j)))
  | k + 1, ⟨m + 1, hm⟩, f, g, hRest, hAt => by
    show isi_xor (g ⟨0, Nat.zero_lt_succ k⟩) (isi_xorFin k (fun j => g (dnv_finShift j))) =
      !(isi_xor (f ⟨0, Nat.zero_lt_succ k⟩) (isi_xorFin k (fun j => f (dnv_finShift j))))
    have h0 : g ⟨0, Nat.zero_lt_succ k⟩ = f ⟨0, Nat.zero_lt_succ k⟩ :=
      (hRest ⟨0, Nat.zero_lt_succ k⟩ (fun hEq => Naturals.succ_ne_zero m hEq.symm)).symm
    have ih := isi_xorFin_flip_at k ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      (fun j => f (dnv_finShift j)) (fun j => g (dnv_finShift j))
      (fun j hNe => hRest (dnv_finShift j) (fun hEq => hNe (Nat.succ.inj hEq)))
      hAt
    rw [h0, ih]
    exact isi_xor_not_right (f ⟨0, Nat.zero_lt_succ k⟩) (isi_xorFin k (fun j => f (dnv_finShift j)))

/-- **Failure Wall 1 (`isi_order_k_entanglement_blindspot_wall`):**
Higher-order `k`-way parity/XOR entanglement defeats every `(k - 1)`-coordinate projection
`isi_subCoordProj idx` via `Becoming.Kernel.Modal.FiberSplit`, refuting every closed `(k - 1)`-order
certificate (`fiberSplit_refutes_closed_cert`). -/
theorem isi_order_k_entanglement_blindspot_wall (k : Nat) (idx : Fin k) :
    (∀ s : UndifferentiatedSubstrate k, (isi_subCoordProj idx s).length = k - 1) ∧
    FiberSplit (isi_subCoordProj idx) (fun s => isi_kWayParitySurv k s = true) ∧
    ∀ cert : UndifferentiatedSubstrate k → Prop,
      Closed (fun x y => isi_subCoordProj idx x = isi_subCoordProj idx y) cert →
      ¬ ((∀ s, isi_kWayParitySurv k s = true → cert s) ∧
        (∀ s, cert s → isi_kWayParitySurv k s = true)) := by
  have hLen : ∀ s : UndifferentiatedSubstrate k, (isi_subCoordProj idx s).length = k - 1 := by
    intro s
    unfold isi_subCoordProj
    exact (dnv_length_map s.coords (dnv_dropFin k idx)).trans (dnv_dropFin_length k idx)
  let base : UndifferentiatedSubstrate k := ⟨fun _ => 0⟩
  let s0 : UndifferentiatedSubstrate k := setCoord base idx 0
  let s1 : UndifferentiatedSubstrate k := setCoord base idx 1
  have hProjEq : isi_subCoordProj idx s0 = isi_subCoordProj idx s1 := by
    unfold isi_subCoordProj
    refine isi_listMap_congr (dnv_dropFin k idx) (fun j hj => ?_)
    have hNe := (dnv_mem_dropFin_iff k idx j).mp hj
    exact (dnv_setCoord_other base idx j 0 hNe).trans (dnv_setCoord_other base idx j 1 hNe).symm
  have hFlip : isi_kWayParitySurv k s1 = !(isi_kWayParitySurv k s0) := by
    refine isi_xorFin_flip_at k idx
      (fun j => isi_isOdd (s0.coords j)) (fun j => isi_isOdd (s1.coords j)) ?_ ?_
    · intro j hNe
      exact congrArg isi_isOdd
        ((dnv_setCoord_other base idx j 0 hNe).trans (dnv_setCoord_other base idx j 1 hNe).symm)
    · change isi_isOdd ((setCoord base idx 1).coords idx) =
        !(isi_isOdd ((setCoord base idx 0).coords idx))
      rw [dnv_setCoord_self base idx 1, dnv_setCoord_self base idx 0]
      rfl
  have hSplit : FiberSplit (isi_subCoordProj idx) (fun s => isi_kWayParitySurv k s = true) := by
    cases hS0 : isi_kWayParitySurv k s0 with
    | false =>
      have hS1 : isi_kWayParitySurv k s1 = true := by
        rw [hFlip, hS0]
        rfl
      exact ⟨s1, s0, hProjEq.symm, hS1, fun h => Bool.noConfusion (hS0.symm.trans h)⟩
    | true =>
      have hS1 : isi_kWayParitySurv k s1 = false := by
        rw [hFlip, hS0]
        rfl
      exact ⟨s0, s1, hProjEq, hS0, fun h => Bool.noConfusion (hS1.symm.trans h)⟩
  exact ⟨hLen, hSplit, fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩

/-- Scalar flattening of heterogeneous multi-channel feedback. -/
def isi_scalarFeedbackSum (sig : IsiFeedbackSignal) : Nat :=
  sig.immediateYield + sig.delayedSubstrateSignal + sig.predictionResidual + sig.partnerFeedback

/-- True multi-channel warning-free status: delayed substrate healthy and prediction residual zero. -/
def isi_feedbackWarningFree (sig : IsiFeedbackSignal) : Prop :=
  0 < sig.delayedSubstrateSignal ∧ sig.predictionResidual = 0

/-- **Failure Wall 2 (`isi_scalar_feedback_erases_residual_wall`):**
Scalar flattening (`isi_scalarFeedbackSum`) merges a healthy signal `(y + r, d, 0, p)` with a
ruined high-residual signal `(y + d, 0, r, p)` (`FiberSplit`), refuting every closed scalar
certificate via `agree_refutes_closed_cert`. -/
theorem isi_scalar_feedback_erases_residual_wall (y d r p : Nat) (hd : 0 < d) :
    FiberSplit isi_scalarFeedbackSum isi_feedbackWarningFree ∧
    ∀ cert : IsiFeedbackSignal → Prop,
      Closed (fun x z => isi_scalarFeedbackSum x = isi_scalarFeedbackSum z) cert →
      ((∀ u, cert u → isi_feedbackWarningFree u) → ¬ cert ⟨y + r, d, 0, p⟩) ∧
      ((∀ u, isi_feedbackWarningFree u → cert u) → cert ⟨y + d, 0, r, p⟩) ∧
      ¬ ((∀ u, isi_feedbackWarningFree u → cert u) ∧ (∀ u, cert u → isi_feedbackWarningFree u)) := by
  let sigClean : IsiFeedbackSignal := ⟨y + r, d, 0, p⟩
  let sigHidden : IsiFeedbackSignal := ⟨y + d, 0, r, p⟩
  have hAgree : isi_scalarFeedbackSum sigClean = isi_scalarFeedbackSum sigHidden := by
    unfold isi_scalarFeedbackSum
    show (y + r) + d + 0 + p = (y + d) + 0 + r + p
    rw [Nat.add_zero ((y + r) + d), Nat.add_zero (y + d)]
    rw [Nat.add_assoc y r d, Nat.add_comm r d, ← Nat.add_assoc y d r]
  have hYes : isi_feedbackWarningFree sigClean := ⟨hd, rfl⟩
  have hNo : ¬ isi_feedbackWarningFree sigHidden := fun h => Nat.lt_irrefl 0 h.1
  have hSplit : FiberSplit isi_scalarFeedbackSum isi_feedbackWarningFree :=
    ⟨sigClean, sigHidden, hAgree, hYes, hNo⟩
  exact ⟨hSplit, fun cert hClosed =>
    agree_refutes_closed_cert
      (Agree := fun x z => isi_scalarFeedbackSum x = isi_scalarFeedbackSum z)
      (PropU := isi_feedbackWarningFree)
      hAgree hYes hNo cert hClosed⟩

/-! ## Part 5: Model–World (`验 ⊭`) and Is–Ought (`独 ⊭`) Boundaries -/

def isi_traceSignalSafe (tr : Nat → IsiFeedbackSignal) : Prop :=
  ∀ t : Nat, isi_feedbackWarningFree (tr t)

def isi_goodSignalSample : IsiFeedbackSignal := ⟨2, 2, 0, 1⟩
def isi_breachSignalSample : IsiFeedbackSignal := ⟨5, 0, 1, 2⟩

def isi_goodSignalTrace : Nat → IsiFeedbackSignal := fun _ => isi_goodSignalSample

def isi_delayedBreachSignalTrace (T : Nat) : Nat → IsiFeedbackSignal :=
  fun t => cond (Nat.ble t T) isi_goodSignalSample isi_breachSignalSample

theorem isi_delayedBreachSignalTrace_unsafe (T : Nat) :
    ¬ isi_traceSignalSafe (isi_delayedBreachSignalTrace T) := by
  intro hSafe
  have hBad := hSafe (T + 1)
  have hBle : Nat.ble (T + 1) T = false := Becoming.Naturals.ble_false_of_lt (Nat.lt_succ_self T)
  unfold isi_delayedBreachSignalTrace at hBad
  rw [hBle] at hBad
  exact Nat.lt_irrefl 0 hBad.1

/-- **Model–World Boundary (`isi_prefix_noncertification`, `验 ⊭`):**
Every sound finite-prefix monitor over `IsiFeedbackSignal` traces through horizon `T` passes a
trajectory whose delayed substrate collapses right after `T`. -/
theorem isi_prefix_noncertification (T : Nat)
    (refutes : List IsiFeedbackSignal → Bool)
    (hSound : ∀ tr, isi_traceSignalSafe tr → refutes (takePrefix tr T) = false) :
    refutes (takePrefix (isi_delayedBreachSignalTrace T) T) = false ∧
    ¬ isi_traceSignalSafe (isi_delayedBreachSignalTrace T) := by
  have hAgree : ∀ t, t ≤ T →
      isi_goodSignalTrace t = isi_delayedBreachSignalTrace T t := by
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change isi_goodSignalSample = cond (Nat.ble t T) isi_goodSignalSample isi_breachSignalSample
    rw [hBle]
    rfl
  have hPrefixEq :
      takePrefix isi_goodSignalTrace T = takePrefix (isi_delayedBreachSignalTrace T) T := by
    suffices hGen : ∀ n, n ≤ T →
        takePrefix isi_goodSignalTrace n = takePrefix (isi_delayedBreachSignalTrace T) n from
      hGen T (Nat.le_refl T)
    intro n hn
    induction n with
    | zero => exact congrArg (fun x => [x]) (hAgree 0 hn)
    | succ k ih =>
      change takePrefix isi_goodSignalTrace k ++ [isi_goodSignalTrace (k + 1)] =
        takePrefix (isi_delayedBreachSignalTrace T) k ++ [isi_delayedBreachSignalTrace T (k + 1)]
      rw [ih (Nat.le_of_succ_le hn), hAgree (k + 1) hn]
  have hPass := FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → IsiFeedbackSignal) => takePrefix tr n)
    T
    hPrefixEq
    (fun _ => ⟨Nat.zero_lt_succ 1, rfl⟩)
    refutes
    hSound
  exact ⟨hPass, isi_delayedBreachSignalTrace_unsafe T⟩

/-- Evaluative parameter: whether an identified structural model carries normative endorsement. -/
inductive isi_EpistemicNormativeStance where
  | descriptiveIdentificationOnly
  | normativelyEndorsed

/-- Pure structural-identification law for black-box survival `surv`, independent of evaluative
endorsement. -/
def isi_IdentificationLaw {d : Nat} (surv : UndifferentiatedSubstrate d → Nat)
    (M : IsiModelState d) (_stance : isi_EpistemicNormativeStance) : Prop :=
  M.openLocusUnsealed = true ∧ ∀ s : UndifferentiatedSubstrate d, isi_modelViable M s ↔ 0 < surv s

theorem isi_identificationLaw_inhabited :
    isi_IdentificationLaw entangledSurv isi_entangledRecoveredModel
      isi_EpistemicNormativeStance.descriptiveIdentificationOnly :=
  ⟨rfl, isi_entangledRecovered_faithful⟩

/-- **Is–Ought Boundary (`isi_eval_indep`, `独 ⊭`):**
Residual-guided structural identification is `Independent` of normative endorsement and never
entails that the identified order is normatively endorsed. -/
theorem isi_eval_indep :
    Independent (isi_IdentificationLaw entangledSurv) ∧
    ¬ (∀ M v, isi_IdentificationLaw entangledSurv M v →
      v = isi_EpistemicNormativeStance.normativelyEndorsed) := by
  have hIndep : Independent (isi_IdentificationLaw entangledSurv) := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail isi_identificationLaw_inhabited
    (v₀ := isi_EpistemicNormativeStance.descriptiveIdentificationOnly) ?_⟩
  intro hEq
  exact isi_EpistemicNormativeStance.noConfusion hEq

end EndogenousOrderEscape.IterativeStructureIdentification
