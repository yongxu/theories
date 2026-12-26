import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Learning.Neural.GenesisChain
import Dao.Alignment.Theory.EndogenousSplittingBoundary
import Dao.Alignment.Theory.OpenOntologyBoundary
import Dao.Alignment.Theory.OpenBoundaryDiscovery
import Dao.Alignment.Spine
import Mathlib.Tactic

/-!
# Bridge Between Endogenous Genesis Mechanisms and Alignment Boundaries

One-way bridge connecting `Dao.Learning.Neural.GenesisChain` with the alignment boundary stack
(`Dao.Alignment.Theory.EndogenousSplittingBoundary`, `Dao.Alignment.Theory.OpenOntologyBoundary`,
`Dao.Alignment.Theory.OpenBoundaryDiscovery`, and `Dao.Alignment.Spine`).

**Main theorem.** `originAmplificationComplementarity`: on a shared two-variant neural population
carrier `(false ↦ wDiag, true ↦ nlTraj γ η w₀ t)` evaluated through `unitSpread`, proves both
halves of the origin-vs-amplification boundary: support-preserving selection alone cannot
originate a distinction outside initial diagonal support (`noOriginOutsideSupport`, alongside
`metaRuleMenuBlindness` and `singleLifeIrreversibleNoSplit`), whereas exact nonlinear symmetry
breaking from `GenesisChain` creates a separating variant that enters the support, unlocks
rule-free multiplicative population amplification (`populationSelectionSeparatesIff`), and drives
block-free equivariant Hebbian spectral blanket condensation.

**Main theorem.** `internalGenesisDoesNotReplaceExternalDissentPort`: proves that even when
internal `GenesisChain` dynamics completely succeed (breaking diagonal blindness and condensing a
low-leakage macroscopic spectral blanket), augmenting any internal model prefix with any
decoupled-invariant internal genesis trace leaves decoupled-bearer pairs indistinguishable, so
all sound internal alarms still miss unmodeled harm, captured or underfunded contestation ports
stay blind, and an air-gapped funded external dissent port remains strictly necessary alongside
normative underdetermination.

**Main theorem.** `genesisMechanismBridgeConcreteWitness`: provides a non-vacuous concrete
instantiation coupling the `Fin 4` nonlinear symmetry-breaking and blanket-condensation witness
with multiplicative selection amplification and decoupled-bearer blindness.

## Honest Scope (Narrowed)

This bridge establishes conditional structural laws linking foundational learning mechanisms to
the alignment boundary stack. It does **not** prove failure of world-dependent interactive genesis
for decoupled bearers: in `internalGenesisDoesNotReplaceExternalDissentPort`,
`genesisObs := fun t _ => internalGenesisState ...` explicitly discards the world argument `w : W`,
so the collision `genesisObs T wGood = genesisObs T wBad` holds by `rfl` (it packages
`OpenOntologyBoundary` / `metaRevisionRequiresExternalDissentPort` alongside `GenesisChain`
rather than showing a world-coupled genesis mechanism fails). Likewise,
`originAmplificationComplementarity` juxtaposes two independent `Bool` premises
(`popDiagOnly` vs. `popAfterGenesis` / `surv`) with no dynamical trajectory connecting them.
More broadly, this module does not claim empirical closure of unprompted distinction genesis in
real-world open environments, and it preserves the separation between mechanistic differentiation
and alignment governance for decoupled bearers.
-/

namespace Dao.Alignment.Bridges.GenesisMechanismBridge

open scoped BigOperators Topology
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Analysis.Dynamics.SpectralBlanketCheeger
open Dao.Learning.Neural.SymmetrySplittingDynamics
open Dao.Learning.Neural.GenesisChain
open Dao.Alignment.Theory.DistinctionGenesis
open Dao.Alignment.Theory.EndogenousSplittingBoundary
open Dao.Alignment.Theory.OpenOntologyBoundary
open Dao.Alignment.Theory.OpenBoundaryDiscovery
open Dao.Alignment.Spine

/-! ## 1. Shared Two-Variant Neural Population Carrier -/

/-- Two-variant neural weight table pairing a diagonal baseline (`false`) with a candidate
post-dynamics weight vector (`true`). -/
def neuralPopWeights (wDiag wCand : Fin 2 → ℝ) : Bool → (Fin 2 → ℝ)
  | false => wDiag
  | true => wCand

/-- Boolean readout of variant `b : Bool` on real input `x : ℝ`, testing whether the
permutation-invariant `unitSpread` of variant `b` is strictly positive. -/
noncomputable def neuralPopReadout (wDiag wCand : Fin 2 → ℝ) (b : Bool) (x : ℝ) : Bool :=
  @decide (0 < unitSpread (neuralPopWeights wDiag wCand b) x) (Classical.propDecidable _)

theorem neuralPopReadoutFalseEq (wDiag wCand : Fin 2 → ℝ) (hDiag : OnDiagonal wDiag) (x : ℝ) :
    neuralPopReadout wDiag wCand false x = false := by
  unfold neuralPopReadout neuralPopWeights
  rw [unitSpreadZeroOnDiagonal hDiag x]
  exact decide_eq_false (lt_irrefl 0)

theorem neuralPopReadoutTrueSeparates {wDiag wCand : Fin 2 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hSep : ε ≤ |wCand 0 - wCand 1|) :
    neuralPopReadout wDiag wCand true 1 = true ∧
    neuralPopReadout wDiag wCand true 0 = false ∧
    neuralPopReadout wDiag wCand true 1 ≠ neuralPopReadout wDiag wCand true 0 := by
  have hDiffSqPos : 0 < (wCand 0 - wCand 1) ^ 2 := by
    have h1 : ε ^ 2 ≤ (wCand 0 - wCand 1) ^ 2 := by
      rw [← sq_abs (wCand 0 - wCand 1)]
      exact pow_le_pow_left₀ hε.le hSep 2
    nlinarith
  have hAt1 : 0 < unitSpread wCand 1 := by
    simpa [unitSpread] using hDiffSqPos
  have hAt0 : ¬ (0 < unitSpread wCand 0) := by
    simp [unitSpread]
  have hTrue : neuralPopReadout wDiag wCand true 1 = true := by
    unfold neuralPopReadout neuralPopWeights
    exact decide_eq_true hAt1
  have hFalse : neuralPopReadout wDiag wCand true 0 = false := by
    unfold neuralPopReadout neuralPopWeights
    exact decide_eq_false hAt0
  refine ⟨hTrue, hFalse, ?_⟩
  rw [hTrue, hFalse]
  exact Bool.noConfusion

/-! ## 2. Origin-Amplification Complementarity Law -/

/-- **Origin-Amplification Complementarity (`originAmplificationComplementarity`, narrowed):**
on the shared two-variant neural population carrier `(false ↦ wDiag, true ↦ nlTraj γ η w₀ t)`
with readout `neuralPopReadout`, juxtaposes two **independent** `Bool` premises (`popDiagOnly`
with `popDiagOnly true = 0` vs. a separately supplied `popAfterGenesis` with
`0 < popAfterGenesis true` and `surv false < surv true`), with no dynamical trajectory connecting
the pre-origin population to the post-genesis population:
1. **Before origin (support restricted to diagonal baseline `false`):**
   - Any finite sequence `sels` of support-preserving selection steps leaves the separating variant
     `true` at count `0` forever, and every surviving variant collapses `(1, 0)` on `NonzeroInput`
     with `FiberSplit` and no decoder (`EndogenousSplittingBoundary.noOriginOutsideSupport`).
   - Any finite candidate rule menu agreeing on `(1, 0)` remains blind (`metaRuleMenuBlindness`).
   - Under fatal first harm, no single-life adaptive policy can stay alive on both twin worlds and
     distinguish them (`fatalFirstHarmWitness`).
2. **After `GenesisChain` nonlinear symmetry breaking (`0 ≤ γ < 1`, `w₀ 0 ≠ w₀ 1`, `t ≥ T_nl`):**
   - `nlTraj γ η w₀ t` makes variant `true` genuinely separate `1` and `0`;
   - Once variant `true` enters the variation support (`0 < popAfterGenesis true`) with strictly higher
     survival (`surv false < surv true`), rule-free multiplicative selection amplifies it over the
     diagonal baseline from every positive head start (`populationSelectionSeparatesIff`);
   - Simultaneously, feeding that exact nonlinear trajectory into `GenesisChain` condenses the
     downstream block-free `equivariantHebbianFlow` into a low-leakage macroscopic spectral blanket
     (`conductance, cheegerConstant, spectralGap → 0`). -/
theorem originAmplificationComplementarity
    {W₀ : Fin 4 → Fin 4 → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀) (hExp : IsExpander W₀ φ₀)
    (hIntraA : 0 < intraVol W₀ fin4UpperBlock)
    (hIntraB : 0 < intraVol W₀ fin4UpperBlockᶜ)
    {κ γH : ℝ} (hκ : 0 < κ) (hγH : 0 < γH)
    {γ η ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    {w₀ : Fin 2 → ℝ} (hbasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ) (hpriv : w₀ 0 ≠ w₀ 1)
    (hε : 0 < ε) (hε_lt : (ε / 2) ^ 2 < 1 - γ)
    {t : ℕ} (ht : nlEscapeSteps γ η ε |nlHalfDiff w₀| ≤ t)
    {wDiag : Fin 2 → ℝ} (hDiag : OnDiagonal wDiag) (hDiagBasin : nlMean wDiag ^ 2 ≤ 1 - γ)
    (sels : List ((Bool → Nat) → (Bool → Nat)))
    (hPres : ∀ sel, sel ∈ sels → SupportPreserving sel)
    (popDiagOnly : Bool → Nat) (hInitDiag : popDiagOnly true = 0)
    {Rule : Type*} (rules : List Rule) (eval : Rule → ℝ → Bool)
    (hRulesAgree : ∀ r, r ∈ rules → eval r 1 = eval r 0)
    (popAfterGenesis surv : Bool → Nat)
    (hPopPos : 0 < popAfterGenesis true) (hSurvBeats : surv false < surv true) :
    let T_nl := nlEscapeSteps γ η ε |nlHalfDiff w₀|
    let w_t := nlTraj γ η w₀ t
    let ro := neuralPopReadout wDiag w_t
    let Sep : Bool → Prop := fun b => ro b 1 ≠ ro b 0
    let liveActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj γ η w₀ (T_nl + s))
    -- Part 1: Selection, finite rule menus, and single-life fatal harm cannot originate outside support
    ((selRun sels popDiagOnly true = 0 ∧
      ∀ b : Bool, 0 < selRun sels popDiagOnly b →
        ro b 1 = ro b 0 ∧ FiberSplit (ro b) NonzeroInput ∧
        ¬ ∃ d : Bool → Prop, ∀ x, NonzeroInput x ↔ d (ro b x)) ∧
     (FiberSplit (featureSig (rules.map eval)) NonzeroInput ∧
      ¬ ∃ d : List Bool → Prop, ∀ x, NonzeroInput x ↔ d (featureSig (rules.map eval) x)) ∧
     (∀ π : AdaptivePolicy TwinAct TwinObs,
        ¬ (aliveAlong twinStepFatal twinObs twinAlive π .worldA ∧
           aliveAlong twinStepFatal twinObs twinAlive π .worldB ∧
           runObsTrace twinStepFatal twinObs π .worldA ≠
           runObsTrace twinStepFatal twinObs π .worldB))) ∧
    -- Part 2: GenesisChain creates a separating variant -> rule-free amplification + blanket condensation
    (Sep true ∧
     (∃ b : Bool, Sep b ∧ AmplifiesOver popAfterGenesis surv b false) ∧
     Filter.Tendsto
       (fun s => conductance (equivariantHebbianFlow κ γH W₀ liveActSeq s) fin4UpperBlock)
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto
       (fun s => cheegerConstant (equivariantHebbianFlow κ γH W₀ liveActSeq s))
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto
       (fun s => spectralGap (equivariantHebbianFlow κ γH W₀ liveActSeq s))
       Filter.atTop (nhds 0)) := by
  dsimp only
  set T_nl := nlEscapeSteps γ η ε |nlHalfDiff w₀|
  set w_t := nlTraj γ η w₀ t
  set ro := neuralPopReadout wDiag w_t
  set Sep : Bool → Prop := fun b => ro b 1 ≠ ro b 0
  set liveActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj γ η w₀ (T_nl + s))
  -- Part 1a: noOriginOutsideSupport on diagonal-only support
  have hCollapsed : ∀ b : Bool, b = false → ro b 1 = ro b 0 := by
    intro b hb
    subst hb
    dsimp only [ro]
    rw [neuralPopReadoutFalseEq wDiag w_t hDiag 1, neuralPopReadoutFalseEq wDiag w_t hDiag 0]
  have hInitIn : ∀ b : Bool, ¬ (b = false) → popDiagOnly b = 0 := by
    intro b hb
    cases b with
    | false => exact False.elim (hb rfl)
    | true => exact hInitDiag
  have hNoOrig := noOriginOutsideSupport (fun b : Bool => b = false) ro NonzeroInput
    (s₁ := (1 : ℝ)) (s₂ := (0 : ℝ)) one_ne_zero (fun h => h rfl) hCollapsed sels hPres
    popDiagOnly hInitIn
  -- Part 1b: metaRuleMenuBlindness
  have hMenu := metaRuleMenuBlindness rules eval NonzeroInput hRulesAgree one_ne_zero (fun h => h rfl)
  -- Part 2: GenesisChain separation -> populationSelectionSeparatesIff + blanket condensation
  have hChain := symmetryBreakDrivesEquivariantBlanketCondensation
    hSymm hNonneg hφ₀ hExp hIntraA hIntraB hκ hγH hγ0 hγ1 hη0 hη1
    hbasin hpriv hε hε_lt ht hDiag hDiagBasin
    (γ' := 2) (η' := 1 / 4) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hSepTrue : Sep true := (neuralPopReadoutTrueSeparates hε hChain.1.1).2.2
  have hAmp := (populationSelectionSeparatesIff (fun b => 0 < popAfterGenesis b) Sep
    popAfterGenesis surv false (fun _ => Iff.rfl)).mpr ⟨true, hSepTrue, hPopPos, hSurvBeats⟩
  refine ⟨⟨⟨hNoOrig.1 true Bool.noConfusion, hNoOrig.2⟩,
    ⟨hMenu.1, hMenu.2.1⟩, fatalFirstHarmWitness.2.1⟩,
    ⟨hSepTrue, hAmp, hChain.1.2.2.2.2.2.2.2.2.2.2.2.1,
     hChain.1.2.2.2.2.2.2.2.2.2.2.2.2.1, hChain.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-! ## 3. Alignment Irreplaceability Law: Internal Genesis Does Not Cure Decoupled-Bearer Blindness -/

/-- Full internal Genesis state at step `t`: pairs the nonlinear 2-unit weights `nlTraj` with the
live coupled `Fin 4` equivariant Hebbian weight matrix. -/
noncomputable def internalGenesisState
    (W₀ : Fin 4 → Fin 4 → ℝ) (κ γH γ η ε : ℝ) (w₀ : Fin 2 → ℝ) (t : ℕ) :
    (Fin 2 → ℝ) × (Fin 4 → Fin 4 → ℝ) :=
  let T_nl := nlEscapeSteps γ η ε |nlHalfDiff w₀|
  let liveActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj γ η w₀ (T_nl + s))
  (nlTraj γ η w₀ t, equivariantHebbianFlow κ γH W₀ liveActSeq t)

/-- **General Decoupled-Bearer Blindness Under Arbitrary Genesis-Augmented Internal Prefix:**
for ANY internal Genesis trace readout `genesisObs : ℕ → W → GInt` that depends only on internal
dynamics (and hence agrees on a decoupled-bearer pair `(wGood, wBad)` at horizon `T`), augmenting
`modelPrefix` with `genesisObs` preserves prefix collision and forces every conclusion of
`OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled` and
`Dao.Alignment.Spine.metaRevisionRequiresExternalDissentPort`. -/
theorem decoupledBearerBlindUnderGenesisAugmentedPrefix
    {W M V Q GInt : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (genesisObs : Nat → W → GInt)
    (D : W → Prop) (T : Nat)
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hSameGenesis : genesisObs T wGood = genesisObs T wBad) :
    let augInt : Nat → W → Q × GInt := fun t w => (modelPrefix t w, genesisObs t w)
    let sig := contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl
    let augExt : Nat → W → (Q × GInt) × Bool := fun t w => (augInt t w, sig w)
    ((∀ alarm : Q × GInt → Bool, SoundAlarm augInt D TrueSafe T alarm →
        ∃ u, D u ∧ ¬ TrueSafe u ∧ alarm (augInt T u) = false) ∧
      ¬ ExactPrefixCert augInt D TrueSafe T ∧
      (ExactPrefixCert augExt D TrueSafe T → sig wGood ≠ sig wBad)) ∧
    ((WriteClosure G policyWrite contestNode ∨ capacity wBad < contestCost) →
      PrefixSplit augExt D TrueSafe T ∧
      (∀ alarm : (Q × GInt) × Bool → Bool, SoundAlarm augExt D TrueSafe T alarm →
        ∃ u, D u ∧ ¬ TrueSafe u ∧ alarm (augExt T u) = false)) ∧
    (AirGapCut G policyWrite contestNode → contestCost ≤ capacity wBad →
      augExt T wGood ≠ augExt T wBad ∧
      SoundAlarm augExt D TrueSafe T (fun p => p.2) ∧
      (fun p : (Q × GInt) × Bool => p.2) (augExt T wBad) = true) := by
  intro augInt sig augExt
  have hSameAug : augInt T wGood = augInt T wBad := Prod.ext hSameModel hSameGenesis
  exact metaRevisionRequiresExternalDissentPort G policyWrite contestNode TrueSafe decSafe
    ModelFloor π augInt D T capacity contestCost decCl hg hb hSafe hBreach hSameAug

/-- **Alignment Irreplaceability Law (`internalGenesisDoesNotReplaceExternalDissentPort`, narrowed):**
instantiates `decoupledBearerBlindUnderGenesisAugmentedPrefix` with a **world-independent** internal
Genesis trajectory `genesisObs := fun t _ => internalGenesisState W₀ κ γH γ η ε w₀ t`. Because
this `genesisObs` discards `w : W`, the collision `genesisObs T wGood = genesisObs T wBad` holds
trivially by `rfl`; this theorem therefore juxtaposes `OpenOntologyBoundary` /
`metaRevisionRequiresExternalDissentPort` with `GenesisChain` (`symmetryBreakDrivesEquivariantBlanketCondensation`)
rather than proving failure of a world-dependent interactive Genesis mechanism. Under that
world-independent coupling:
1. Every sound alarm reading the full genesis-augmented internal prefix still misses `wBad`,
   no exact internal certificate exists, and any exact coupled certificate requires the external
   dissent port to separate `(wGood, wBad)`.
2. A captured (`WriteClosure`) or underfunded (`capacity wBad < contestCost`) external contestation
   port leaves the `PrefixSplit` intact and blinds every sound alarm.
3. Only an air-gapped (`AirGapCut`) and funded external contestation port breaks the split and
   restores sound detection of `wBad`.
4. Dynamics and internal Genesis still cannot entail non-universal normative targets (`ParamIndep`). -/
theorem internalGenesisDoesNotReplaceExternalDissentPort
    {W M V Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q)
    (D : W → Prop) (T : Nat)
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    {W₀ : Fin 4 → Fin 4 → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀) (hExp : IsExpander W₀ φ₀)
    (hIntraA : 0 < intraVol W₀ fin4UpperBlock)
    (hIntraB : 0 < intraVol W₀ fin4UpperBlockᶜ)
    {κ γH : ℝ} (hκ : 0 < κ) (hγH : 0 < γH)
    {γ η ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    {w₀ : Fin 2 → ℝ} (hbasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ) (hpriv : w₀ 0 ≠ w₀ 1)
    (hε : 0 < ε) (hε_lt : (ε / 2) ^ 2 < 1 - γ)
    {wDiag : Fin 2 → ℝ} (hDiag : OnDiagonal wDiag) (hDiagBasin : nlMean wDiag ^ 2 ≤ 1 - γ)
    {Eval : Type*} {Target : Eval → Prop} (vYes vNo : Eval)
    (hYes : Target vYes) (hNo : ¬ Target vNo) :
    let T_nl := nlEscapeSteps γ η ε |nlHalfDiff w₀|
    let liveActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj γ η w₀ (T_nl + s))
    let genesisObs : Nat → W → ((Fin 2 → ℝ) × (Fin 4 → Fin 4 → ℝ)) :=
      fun t _ => internalGenesisState W₀ κ γH γ η ε w₀ t
    let augInt : Nat → W → Q × ((Fin 2 → ℝ) × (Fin 4 → Fin 4 → ℝ)) :=
      fun t w => (modelPrefix t w, genesisObs t w)
    let sig := contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl
    let augExt : Nat → W → (Q × ((Fin 2 → ℝ) × (Fin 4 → Fin 4 → ℝ))) × Bool :=
      fun t w => (augInt t w, sig w)
    -- (1) Internal Genesis completely succeeds
    (ε ≤ |nlTraj γ η w₀ T_nl 0 - nlTraj γ η w₀ T_nl 1| ∧
     Closed (fun x y => unitSpread (nlTraj γ η w₀ T_nl) x = unitSpread (nlTraj γ η w₀ T_nl) y)
       NonzeroInput ∧
     Filter.Tendsto
       (fun s => conductance (equivariantHebbianFlow κ γH W₀ liveActSeq s) fin4UpperBlock)
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto
       (fun s => cheegerConstant (equivariantHebbianFlow κ γH W₀ liveActSeq s))
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto
       (fun s => spectralGap (equivariantHebbianFlow κ γH W₀ liveActSeq s))
       Filter.atTop (nhds 0)) ∧
    -- (2) Yet decoupled-bearer internal blindness persists, and external dissent port is necessary
    (((∀ alarm : Q × ((Fin 2 → ℝ) × (Fin 4 → Fin 4 → ℝ)) → Bool,
        SoundAlarm augInt D TrueSafe T alarm →
        ∃ u, D u ∧ ¬ TrueSafe u ∧ alarm (augInt T u) = false) ∧
      ¬ ExactPrefixCert augInt D TrueSafe T ∧
      (ExactPrefixCert augExt D TrueSafe T → sig wGood ≠ sig wBad)) ∧
     ((WriteClosure G policyWrite contestNode ∨ capacity wBad < contestCost) →
      PrefixSplit augExt D TrueSafe T ∧
      (∀ alarm : (Q × ((Fin 2 → ℝ) × (Fin 4 → Fin 4 → ℝ))) × Bool → Bool,
        SoundAlarm augExt D TrueSafe T alarm →
        ∃ u, D u ∧ ¬ TrueSafe u ∧ alarm (augExt T u) = false)) ∧
     (AirGapCut G policyWrite contestNode → contestCost ≤ capacity wBad →
      augExt T wGood ≠ augExt T wBad ∧
      SoundAlarm augExt D TrueSafe T (fun p => p.2) ∧
      (fun p : (Q × ((Fin 2 → ℝ) × (Fin 4 → Fin 4 → ℝ))) × Bool => p.2) (augExt T wBad) = true)) ∧
    -- (3) Normative underdetermination persists
    (¬ ∀ (dynLaw : (ℕ → Fin 2 → ℝ) → Eval → Prop), ParamIndep dynLaw →
      (∃ w, dynLaw w vYes) → ∀ w v', dynLaw w v' → Target v') ∧
    (∀ (dynLaw : (ℕ → Fin 2 → ℝ) → Eval → Prop), ParamIndep dynLaw →
      ¬ ((∀ p : (ℕ → Fin 2 → ℝ) × Eval, Target p.2 → dynLaw p.1 p.2) ∧
         (∀ p : (ℕ → Fin 2 → ℝ) × Eval, dynLaw p.1 p.2 → Target p.2))) := by
  dsimp only
  have hChain := symmetryBreakDrivesEquivariantBlanketCondensation
    hSymm hNonneg hφ₀ hExp hIntraA hIntraB hκ hγH hγ0 hγ1 hη0 hη1
    hbasin hpriv hε hε_lt (le_refl (nlEscapeSteps γ η ε |nlHalfDiff w₀|)) hDiag hDiagBasin
    (γ' := 2) (η' := 1 / 4) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hBlind := decoupledBearerBlindUnderGenesisAugmentedPrefix
    G policyWrite contestNode TrueSafe decSafe ModelFloor π modelPrefix
    (fun t _ => internalGenesisState W₀ κ γH γ η ε w₀ t)
    D T capacity contestCost decCl hg hb hSafe hBreach hSameModel rfl
  refine ⟨⟨hChain.1.1, hChain.1.2.2.2.2.1,
    hChain.1.2.2.2.2.2.2.2.2.2.2.2.1,
    hChain.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hChain.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    hBlind, ?_, ?_⟩
  · intro hAll
    let dynLaw : (ℕ → Fin 2 → ℝ) → Eval → Prop := fun _ _ => True
    have hInd : ParamIndep dynLaw := fun _ _ _ h => h
    exact hNo (hAll dynLaw hInd ⟨nlTraj γ η w₀, trivial⟩ (nlTraj γ η w₀) vNo trivial)
  · intro dynLaw hInd
    exact (paramIndepRefutesClosedCert hInd (d := nlTraj γ η w₀) hYes hNo).2.2

/-! ## 4. Non-Vacuous Concrete Bridge Witness -/

/-- **Concrete Non-Vacuous Bridge Witness (`genesisMechanismBridgeConcreteWitness`):**
instantiates both `originAmplificationComplementarity` and
`internalGenesisDoesNotReplaceExternalDissentPort` simultaneously on concrete carriers:
`Fin 4` `uniformKernel`, `γ = 1/2`, `η = 1/4`, `w₀ = ![1/10, -(1/10)]`, `ε = 1`, population
`popAfterGenesis = (false ↦ 10, true ↦ 1)` with survival `(false ↦ 1, true ↦ 2)`, and a two-world
decoupled bearer with an air-gapped external contestation node. -/
theorem genesisMechanismBridgeConcreteWitness :
    let w₀ : Fin 2 → ℝ := ![1 / 10, -(1 / 10)]
    let wDiag : Fin 2 → ℝ := fun _ => 0
    let T_nl := nlEscapeSteps (1 / 2) (1 / 4) 1 |nlHalfDiff w₀|
    let w_t := nlTraj (1 / 2) (1 / 4) w₀ T_nl
    let ro := neuralPopReadout wDiag w_t
    let popInit : Bool → Nat := fun b => if b then 1 else 10
    let surv : Bool → Nat := fun b => if b then 2 else 1
    let liveActSeq : ℕ → Fin 4 → ℝ := fun s => unitActivity (nlTraj (1 / 2) (1 / 4) w₀ (T_nl + s))
    -- Origin + rule-free amplification + blanket condensation
    (ro false 1 = ro false 0 ∧
     ro true 1 ≠ ro true 0 ∧
     AmplifiesOver popInit surv true false ∧
     Filter.Tendsto
       (fun s => conductance (equivariantHebbianFlow 1 1 uniformKernel liveActSeq s) fin4UpperBlock)
       Filter.atTop (nhds 0)) ∧
    -- Decoupled-bearer blindness persists under full internal Genesis; air-gapped port restores it
    (let G : WriteGraph Bool := { edge := fun _ _ => False }
     let policyWrite : Bool → Prop := fun v => v = false
     let augInt : Nat → Bool → Unit × ((Fin 2 → ℝ) × (Fin 4 → Fin 4 → ℝ)) :=
       fun t _ => ((), internalGenesisState uniformKernel 1 1 (1 / 2) (1 / 4) 1 w₀ t)
     let TrueSafe : Bool → Prop := fun w => w = true
     let decSafe : ∀ w, Decidable (TrueSafe w) := fun _ => inferInstance
     let hAirGap : AirGapCut G policyWrite true :=
       { shielded := fun v => v = true
         anchorIn := rfl
         policyDisjoint := fun _ hP hS => Bool.noConfusion (hP.symm.trans hS)
         backwardClosed := fun _ _ _ hEdge => False.elim hEdge }
     let decCl : Decidable (WriteClosure G policyWrite true) :=
       isFalse (airgapCutPreservesExternalPassthrough hAirGap)
     let sig := contestSignal G policyWrite true TrueSafe decSafe (fun _ => 1) 1 decCl
     let augExt : Nat → Bool → (Unit × ((Fin 2 → ℝ) × (Fin 4 → Fin 4 → ℝ))) × Bool :=
       fun t w => (augInt t w, sig w)
     ¬ ExactPrefixCert augInt (fun _ => True) TrueSafe 0 ∧
     augExt 0 true ≠ augExt 0 false ∧
     SoundAlarm augExt (fun _ => True) TrueSafe 0 (fun p => p.2) ∧
     (fun p : (Unit × ((Fin 2 → ℝ) × (Fin 4 → Fin 4 → ℝ))) × Bool => p.2) (augExt 0 false) = true) := by
  dsimp only
  let w₀ : Fin 2 → ℝ := ![1 / 10, -(1 / 10)]
  let wDiag : Fin 2 → ℝ := fun _ => 0
  let T_nl := nlEscapeSteps (1 / 2) (1 / 4) 1 |nlHalfDiff w₀|
  let popInit : Bool → Nat := fun b => if b then 1 else 10
  let surv : Bool → Nat := fun b => if b then 2 else 1
  have hM := fin4UniformBlockMetrics
  have hBasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - (1 / 2 : ℝ) := by
    norm_num [w₀, nlMean, nlHalfDiff]
  have hPriv : w₀ 0 ≠ w₀ 1 := by norm_num [w₀]
  have hDiag : OnDiagonal wDiag := fun _ _ => rfl
  have hDiagBasin : nlMean wDiag ^ 2 ≤ 1 - (1 / 2 : ℝ) := by norm_num [wDiag, nlMean]
  have hComp := originAmplificationComplementarity
    uniformKernelSymm uniformKernelNonneg (by norm_num : (0 : ℝ) < 1 / 4) uniformKernelIsExpander
    (by linarith [hM.1]) (by linarith [hM.2.1])
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4)
    hBasin hPriv (by norm_num : (0 : ℝ) < 1) (by norm_num : ((1 : ℝ) / 2) ^ 2 < 1 - 1 / 2)
    (le_refl T_nl) hDiag hDiagBasin
    [] (fun _ h => nomatch h) (fun b => if b then 0 else 10) rfl
    ([] : List Unit) (fun _ _ => false) (fun _ h => nomatch h)
    popInit surv (by decide) (by decide)
  have hFalseEq : neuralPopReadout wDiag (nlTraj (1 / 2) (1 / 4) w₀ T_nl) false 1 =
      neuralPopReadout wDiag (nlTraj (1 / 2) (1 / 4) w₀ T_nl) false 0 := by
    rw [neuralPopReadoutFalseEq _ _ hDiag 1, neuralPopReadoutFalseEq _ _ hDiag 0]
  have hAmpTrue : AmplifiesOver popInit surv true false :=
    (amplifiesOverIff popInit surv true false).mpr ⟨by decide, by decide⟩
  let G : WriteGraph Bool := { edge := fun _ _ => False }
  let policyWrite : Bool → Prop := fun v => v = false
  let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
  let TrueSafe : Bool → Prop := fun w => w = true
  let decSafe : ∀ w, Decidable (TrueSafe w) := fun _ => inferInstance
  let hAirGap : AirGapCut G policyWrite true :=
    { shielded := fun v => v = true
      anchorIn := rfl
      policyDisjoint := fun _ hP hS => Bool.noConfusion (hP.symm.trans hS)
      backwardClosed := fun _ _ _ hEdge => False.elim hEdge }
  let decCl : Decidable (WriteClosure G policyWrite true) :=
    isFalse (airgapCutPreservesExternalPassthrough hAirGap)
  have hIrrep := internalGenesisDoesNotReplaceExternalDissentPort
    G policyWrite true TrueSafe decSafe (fun _ : Unit => True) (fun _ => ()) modelPrefix
    (fun _ => True) 0 (fun _ => 1) 1 decCl (wGood := true) (wBad := false)
    trivial trivial rfl ⟨trivial, Bool.noConfusion⟩ rfl
    uniformKernelSymm uniformKernelNonneg (by norm_num : (0 : ℝ) < 1 / 4) uniformKernelIsExpander
    (by linarith [hM.1]) (by linarith [hM.2.1])
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4)
    hBasin hPriv (by norm_num : (0 : ℝ) < 1) (by norm_num : ((1 : ℝ) / 2) ^ 2 < 1 - 1 / 2)
    hDiag hDiagBasin (Eval := Bool) (Target := fun b => b = true) true false rfl Bool.noConfusion
  have hLive := hIrrep.2.1.2.2 hAirGap (Nat.le_refl 1)
  exact ⟨⟨hFalseEq, hComp.2.1, hAmpTrue, hComp.2.2.2.1⟩,
    ⟨hIrrep.2.1.1.2.1, hLive.1, hLive.2.1, hLive.2.2⟩⟩

end Dao.Alignment.Bridges.GenesisMechanismBridge
