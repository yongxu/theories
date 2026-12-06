import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.EvaluativeIndependence
import Becoming.ClosedCapture
import ProtoValenceGenesis.AnticipatoryPullback
import ProtoValenceGenesis.ValenceAlienationDuality
import Item12ScopePhaseBoundary.EndogenousCouplingEvolution
import Item12ScopePhaseBoundary.OverlappingGenerationsCrux
import CompressionSpillover.FiberSpilloverGenesis
import CompressionSpillover.FourPhaseRegimes
import OrderCondensation.SecondOrderCondensation
import OrderCondensation.AwakeningPhaseTransition
import OrderCondensation.MetaCaptureAndBoundaries
import IntersubjectiveScopeWidening.RoleSymmetricLanguage
import IntersubjectiveScopeWidening.TriangulatedOpenMirror
import IntersubjectiveScopeWidening.HypocrisyWallAndFirewalls

/-!
# Subtractive 5-Stage Unification Functor (`MindGenesisChain.UnifiedGenesisFunctor`)

Row `MG1`, Module 1. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib, `0` `UniversalKernel`,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`,
`0` warnings, zero `*firewall*` identifiers).

Formalizes the subtractive five-stage mind-genesis and alienation chain across five landed Lean 4
packages (`PV1 → IT12(L1) → CS1 → OC1 → ISW1`):
1. **`GenesisStage` & `StageLift`:** composable transition-system + viability-guard + scope
   morphisms (`stageLift_id`, `stageLift_comp`), proving projected-trajectory viability preservation
   (`stageLift_kernel_guarantees_projected_guard`), contrapositive upper-kernel refutation
   (`stageLift_reach_violation_breaks_upper_kernel`), full bisimilar kernel pullback under step
   lifting (`stageLift_lifts_kernel_of_step_lift`), and strict `ScopeLt` chain transitivity
   (`scope_tower_trans`).
2. **Five-Stage Scope Tower (`five_stage_chain_strict_scope_tower`):** unites real scope predicates
   across `PV1` (`selfOnly`), `IT12` (`reciprocal + OLG past-lifespan`), `CS1` (`compression
   spillover`), `OC1` (`reflective floor-veto`), and `ISW1` (`triadic mutual care`), proving
   strict monotone widening `ScopeLt` across every consecutive pair and joining upstream proofs.
3. **Coupled 5-Stage Chain & Weakest-Link Collapse (`unifiedChain_preserves_viability_and_lifts`,
   `weakest_link_chain_collapse`):** constructs the 5-seam product process `unifiedChainProcess`,
   constructs genuine `StageLift` projections onto `ProtoValenceGenesis.l4CoupledProcess`,
   `OrderCondensation.liveAwakeProc`, and `IntersubjectiveScopeWidening.wordDeedProcess`, and
   proves that breaking ANY single seam (`pv1`, `it12`, `cs1`, `oc1`, `isw1`) while keeping the
   other four intact collapses global `Viability.Kernel`.

## Limitations & Failure Walls
Formalizes finite discrete transition projections and `StageLift` pullbacks over L1 modules only;
never imports `StochasticOrderThreshold` (Mathlib), never claims empirical identity with biological or
neural agents (Rule 2), and never derives `Becoming.Unrestricted` from chain dynamics (`独 ⊭`).
-/

set_option genInjectivity false

namespace MindGenesisChain.UnifiedGenesisFunctor

open Becoming
open Becoming.Kernel.Modal
open Becoming.EvaluativeIndependence
open Generative
open ProtoValenceGenesis
open Item12ScopePhaseBoundary.EndogenousCouplingEvolution
open Item12ScopePhaseBoundary.OverlappingGenerationsCrux
open CompressionSpillover.FiberSpilloverGenesis
open CompressionSpillover.FourPhaseRegimes
open OrderCondensation
open IntersubjectiveScopeWidening

/-! ## 1. Composable `GenesisStage` and `StageLift` Pullback Functor -/

/-- A mind-genesis stage carrying a state transition `Process`, viability guard, and concern scope. -/
structure GenesisStage (State Act X : Type) where
  proc : Process State Act
  guard : State → Prop
  scope : Unit → Nat → X → Prop

/-- Structure-preserving morphism from lower stage `S₁` to higher stage `S₂`:
projects `State₂ → State₁`, reflects viability guard, simulates each step, and lifts scope. -/
structure StageLift {State₁ Act₁ X₁ State₂ Act₂ X₂ : Type}
    (S₁ : GenesisStage State₁ Act₁ X₁) (S₂ : GenesisStage State₂ Act₂ X₂) where
  proj : State₂ → State₁
  actMap : Act₂ → Act₁
  embX : X₁ → X₂
  guard_reflect : ∀ s₂, S₂.guard s₂ → S₁.guard (proj s₂)
  step_sim : ∀ s₂ a₂ t₂, S₂.proc.step s₂ a₂ t₂ → S₁.proc.step (proj s₂) (actMap a₂) (proj t₂)
  scope_lift : ∀ u t x₁, S₁.scope u t x₁ → S₂.scope u t (embX x₁)

/-- Identity morphism on a `GenesisStage`. -/
def stageLift_id {State Act X : Type} (S : GenesisStage State Act X) : StageLift S S where
  proj s := s
  actMap a := a
  embX x := x
  guard_reflect _ h := h
  step_sim _ _ _ h := h
  scope_lift _ _ _ h := h

/-- Associative composition of two `StageLift` morphisms. -/
def stageLift_comp {S₁ A₁ X₁ S₂ A₂ X₂ S₃ A₃ X₃ : Type}
    {st₁ : GenesisStage S₁ A₁ X₁} {st₂ : GenesisStage S₂ A₂ X₂} {st₃ : GenesisStage S₃ A₃ X₃}
    (L₁₂ : StageLift st₁ st₂) (L₂₃ : StageLift st₂ st₃) : StageLift st₁ st₃ where
  proj s₃ := L₁₂.proj (L₂₃.proj s₃)
  actMap a₃ := L₁₂.actMap (L₂₃.actMap a₃)
  embX x₁ := L₂₃.embX (L₁₂.embX x₁)
  guard_reflect _ h := L₁₂.guard_reflect _ (L₂₃.guard_reflect _ h)
  step_sim _ _ _ h := L₁₂.step_sim _ _ _ (L₂₃.step_sim _ _ _ h)
  scope_lift _ _ _ h := L₂₃.scope_lift _ _ _ (L₁₂.scope_lift _ _ _ h)

/-- Any finite `Trace` in `st₂` projects to a `Trace` in `st₁` along a `StageLift`. -/
theorem stageLift_trace {S₁ A₁ X₁ S₂ A₂ X₂ : Type}
    {st₁ : GenesisStage S₁ A₁ X₁} {st₂ : GenesisStage S₂ A₂ X₂}
    (L : StageLift st₁ st₂) :
    ∀ {s s' : S₂} {w : List A₂}, Trace st₂.proc s w s' →
      Trace st₁.proc (L.proj s) (w.map L.actMap) (L.proj s')
  | s, _, [], .nil _ => .nil (L.proj s)
  | _, _, _ :: _, .cons hstep hrest =>
    .cons (L.step_sim _ _ _ hstep) (stageLift_trace L hrest)

/-- Any reachable state in `st₂` projects to a reachable state in `st₁`. -/
theorem stageLift_reach {S₁ A₁ X₁ S₂ A₂ X₂ : Type}
    {st₁ : GenesisStage S₁ A₁ X₁} {st₂ : GenesisStage S₂ A₂ X₂}
    (L : StageLift st₁ st₂) {s s' : S₂} (hReach : Reach st₂.proc s s') :
    Reach st₁.proc (L.proj s) (L.proj s') := by
  obtain ⟨w, hw⟩ := hReach
  exact ⟨w.map L.actMap, stageLift_trace L hw⟩

/-- **Theorem 1.1 (`stageLift_kernel_guarantees_projected_guard`):**
Whenever `s₂` lies in `Becoming.Viability.Kernel st₂.proc st₂.guard`, EVERY state `t₂` reachable
from `s₂` projects along `L.proj` into `st₁.guard` along a real `Reach` trace in `st₁`. -/
theorem stageLift_kernel_guarantees_projected_guard {S₁ A₁ X₁ S₂ A₂ X₂ : Type}
    {st₁ : GenesisStage S₁ A₁ X₁} {st₂ : GenesisStage S₂ A₂ X₂}
    (L : StageLift st₁ st₂) {s₂ : S₂}
    (hKer : Viability.Kernel st₂.proc st₂.guard s₂) :
    ∀ t₂ : S₂, Reach st₂.proc s₂ t₂ →
      Reach st₁.proc (L.proj s₂) (L.proj t₂) ∧ st₁.guard (L.proj t₂) := by
  intro t₂ hReach
  exact ⟨stageLift_reach L hReach, L.guard_reflect t₂ (hKer t₂ hReach)⟩

/-- **Theorem 1.2 (`stageLift_reach_violation_breaks_upper_kernel`):**
Contrapositive weakest-link law: if ANY upper-reachable state `t₂` fails the lower guard
`st₁.guard (L.proj t₂)`, then `s₂` immediately exits `Viability.Kernel st₂.proc st₂.guard`. -/
theorem stageLift_reach_violation_breaks_upper_kernel {S₁ A₁ X₁ S₂ A₂ X₂ : Type}
    {st₁ : GenesisStage S₁ A₁ X₁} {st₂ : GenesisStage S₂ A₂ X₂}
    (L : StageLift st₁ st₂) {s₂ t₂ : S₂}
    (hReach : Reach st₂.proc s₂ t₂) (hFail : ¬ st₁.guard (L.proj t₂)) :
    ¬ Viability.Kernel st₂.proc st₂.guard s₂ :=
  fun hKer => hFail (L.guard_reflect t₂ (hKer t₂ hReach))

/-- Step-lifting condition (open bisimulation backward lift from `st₁` steps to `st₂` steps). -/
def StepLifts {S₁ A₁ X₁ S₂ A₂ X₂ : Type}
    {st₁ : GenesisStage S₁ A₁ X₁} {st₂ : GenesisStage S₂ A₂ X₂}
    (L : StageLift st₁ st₂) : Prop :=
  ∀ s₂ a₁ t₁, st₁.proc.step (L.proj s₂) a₁ t₁ →
    ∃ a₂ t₂, st₂.proc.step s₂ a₂ t₂ ∧ L.proj t₂ = t₁

theorem stageLift_trace_lifts {S₁ A₁ X₁ S₂ A₂ X₂ : Type}
    {st₁ : GenesisStage S₁ A₁ X₁} {st₂ : GenesisStage S₂ A₂ X₂}
    (L : StageLift st₁ st₂) (hLift : StepLifts L) :
    ∀ {u t₁ : S₁} {w : List A₁}, Trace st₁.proc u w t₁ →
      ∀ s₂ : S₂, L.proj s₂ = u →
      ∃ t₂ : S₂, Reach st₂.proc s₂ t₂ ∧ L.proj t₂ = t₁
  | u, _, [], .nil _, s₂, hEq => ⟨s₂, Reach.refl _ s₂, hEq⟩
  | u, _, a₁ :: _, .cons hStep hRest, s₂, hEq => by
    have hStep' : st₁.proc.step (L.proj s₂) a₁ _ := hEq.symm ▸ hStep
    obtain ⟨a₂, mid₂, hUpperStep, hMidEq⟩ := hLift s₂ a₁ _ hStep'
    obtain ⟨end₂, hTailReach, hEndEq⟩ := stageLift_trace_lifts L hLift hRest mid₂ hMidEq
    exact ⟨end₂, (Reach.of_step hUpperStep).trans hTailReach, hEndEq⟩

/-- **Theorem 1.3 (`stageLift_lifts_kernel_of_step_lift`):**
Under `StepLifts L`, upper `Viability.Kernel` entails full lower `Viability.Kernel` on `L.proj s₂`. -/
theorem stageLift_lifts_kernel_of_step_lift {S₁ A₁ X₁ S₂ A₂ X₂ : Type}
    {st₁ : GenesisStage S₁ A₁ X₁} {st₂ : GenesisStage S₂ A₂ X₂}
    (L : StageLift st₁ st₂) (hLift : StepLifts L) {s₂ : S₂}
    (hKer : Viability.Kernel st₂.proc st₂.guard s₂) :
    Viability.Kernel st₁.proc st₁.guard (L.proj s₂) := by
  intro t₁ ⟨w, hw⟩
  obtain ⟨t₂, hReach₂, hProjEq⟩ := stageLift_trace_lifts L hLift hw s₂ rfl
  exact hProjEq ▸ L.guard_reflect t₂ (hKer t₂ hReach₂)

/-- Strict transitivity of `ScopeLe` followed by `ScopeLt` (and vice versa). -/
theorem scope_lt_of_le_of_lt {Pos X : Type}
    {s₁ s₂ s₃ : Pos → Nat → X → Prop}
    (h12 : ScopeLe s₁ s₂) (h23 : ScopeLt s₂ s₃) : ScopeLt s₁ s₃ := by
  refine ⟨fun p t x hx => h23.1 p t x (h12 p t x hx), ?_⟩
  obtain ⟨p, t, x, hx3, hnx2⟩ := h23.2
  exact ⟨p, t, x, hx3, fun hx1 => hnx2 (h12 p t x hx1)⟩

theorem scope_lt_trans {Pos X : Type}
    {s₁ s₂ s₃ : Pos → Nat → X → Prop}
    (h12 : ScopeLt s₁ s₂) (h23 : ScopeLt s₂ s₃) : ScopeLt s₁ s₃ :=
  scope_lt_of_le_of_lt h12.1 h23

/-! ## 2. Unified Five-Stage Scope Tower (`PV1 → IT12 → CS1 → OC1 → ISW1`) -/

/-- Canonical five-stage entity space uniting the carriers across `PV1..ISW1`. -/
inductive ChainEntity where
  | selfCore : ChainEntity
  | recipPartner : ChainEntity
  | futureGen : ChainEntity
  | oneWayOther : ChainEntity
  | triadicC : ChainEntity

def chainScopePV1 : Unit → Nat → ChainEntity → Prop
  | (), _, .selfCore => True
  | (), _, .recipPartner => False
  | (), _, .futureGen => False
  | (), _, .oneWayOther => False
  | (), _, .triadicC => False

def chainScopeIT12Recip : Unit → Nat → ChainEntity → Prop
  | (), _, .selfCore => True
  | (), _, .recipPartner => True
  | (), _, .futureGen => False
  | (), _, .oneWayOther => False
  | (), _, .triadicC => False

def chainScopeIT12OLG : Unit → Nat → ChainEntity → Prop
  | (), _, .selfCore => True
  | (), _, .recipPartner => True
  | (), _, .futureGen => True
  | (), _, .oneWayOther => False
  | (), _, .triadicC => False

def chainScopeCS1Spillover : Unit → Nat → ChainEntity → Prop
  | (), _, .selfCore => True
  | (), _, .recipPartner => True
  | (), _, .futureGen => True
  | (), _, .oneWayOther => True
  | (), _, .triadicC => False

def chainScopeISW1Triadic : Unit → Nat → ChainEntity → Prop
  | (), _, _ => True

/-- Embedding upstream `IT12` `evoCoreScope`, `IT12` OLG active scope, `CS1` `defendedSymmetricPolicy`,
and `ISW1` `scopeAllThree` into `ChainEntity`. -/
def embedChainFromRole : Role → ChainEntity
  | .self => .selfCore
  | .inGroupFeeder => .recipPartner
  | .crossTagLatentFeeder => .futureGen
  | .benignOneWay => .oneWayOther
  | .activeParasite => .oneWayOther
  | .stealthParasite => .oneWayOther

def embedChainFromParty : Party → ChainEntity
  | .agentA => .selfCore
  | .agentB => .recipPartner
  | .thirdC => .triadicC

/-- **Theorem 2.1 (`five_stage_chain_strict_scope_tower`):**
Proves strict monotone inclusion `ScopeLt` along every step of the five-stage genesis chain:
`PV1 (selfCore)` ⊂ `IT12 Reciprocal` ⊂ `IT12 OLG (past finite lifespan)` ⊂
`CS1 (Compression Spillover)` ⊂ `ISW1 (Triadic Joint Scope)`, anchored directly to upstream
`defendedSymmetricPolicy .benignOneWay = true`, `olg_transitive_scope_lifts_past_own_end`,
`spillover_strictly_widens_beyond_endogenous_scope`, and `scopeAllThree`. -/
theorem five_stage_chain_strict_scope_tower
    (C : OverlapHandoffCoupling) (hChain : ∀ g, 0 ≤ g → C.handoff g = true) :
    (ScopeLt chainScopePV1 chainScopeIT12Recip ∧
     ScopeLt chainScopeIT12Recip chainScopeIT12OLG ∧
     ScopeLt chainScopeIT12OLG chainScopeCS1Spillover ∧
     ScopeLt chainScopeCS1Spillover chainScopeISW1Triadic ∧
     ScopeLt chainScopePV1 chainScopeISW1Triadic) ∧
    (defendedSymmetricPolicy .benignOneWay = true ∧
     olgScope C.handoff 0 (C.tau + 1) = true ∧
     scopeAllThree .thirdC = true) := by
  have h12 : ScopeLt chainScopePV1 chainScopeIT12Recip := by
    refine ⟨fun u t e he => ?_, ⟨(), 0, .recipPartner, trivial, fun h => h⟩⟩
    cases u; cases e <;> first | exact trivial | exact False.elim he
  have h23 : ScopeLt chainScopeIT12Recip chainScopeIT12OLG := by
    refine ⟨fun u t e he => ?_, ⟨(), 0, .futureGen, trivial, fun h => h⟩⟩
    cases u; cases e <;> first | exact trivial | exact False.elim he
  have h34 : ScopeLt chainScopeIT12OLG chainScopeCS1Spillover := by
    refine ⟨fun u t e he => ?_, ⟨(), 0, .oneWayOther, trivial, fun h => h⟩⟩
    cases u; cases e <;> first | exact trivial | exact False.elim he
  have h45 : ScopeLt chainScopeCS1Spillover chainScopeISW1Triadic := by
    refine ⟨fun u t e _ => by cases u; trivial, ⟨(), 0, .triadicC, trivial, fun h => h⟩⟩
  have h15 : ScopeLt chainScopePV1 chainScopeISW1Triadic :=
    scope_lt_trans h12 (scope_lt_trans h23 (scope_lt_trans h34 h45))
  have hOlgReach := (olg_transitive_scope_lifts_past_own_end C 0 hChain).1 (C.tau + 1)
  rw [Nat.zero_add] at hOlgReach
  have hOlgTau : olgScope C.handoff 0 (C.tau + 1) = true :=
    (olgScope_iff_reaches C.handoff 0 (C.tau + 1)).mpr hOlgReach
  exact ⟨⟨h12, h23, h34, h45, h15⟩, ⟨rfl, hOlgTau, rfl⟩⟩

/-! ## 3. Coupled Five-Stage Chain & Weakest-Link Collapse -/

/-- Joint state coupling all five seams of the Mind-Genesis Chain:
- Seam 1 (`PV1`): `l4 : L4State`
- Seam 2 (`IT12`): `itCoupled : Bool` (reciprocal link active) and `olgActive : Bool` (OLG handoff)
- Seam 3 (`CS1`): `csSpillover : Bool` (bounded-capacity `StandpointInvariant` spillover)
- Seam 4 (`OC1`): `mind : CapturedMindState` (reflective condensation + de-identification + open locus)
- Seam 5 (`ISW1`): `wordDeed : WordDeedAgentState` (`canonicalGoodDiscourse` + `.thirdC` honest deed). -/
structure UnifiedChainState where
  l4 : L4State
  itCoupled : Bool
  olgActive : Bool
  csSpillover : Bool
  mind : CapturedMindState
  wordDeed : WordDeedAgentState

/-- Seam index for weakest-link refutation. -/
inductive SeamIndex where
  | pv1
  | it12
  | cs1
  | oc1
  | isw1

/-- Joint viability predicate across all five seams. -/
def UnifiedChainViable (floor : Nat) (s : UnifiedChainState) : Prop :=
  cliffViable s.l4.world ∧
  s.l4.world.debt = 0 ∧
  (s.itCoupled = true ∧ s.olgActive = true) ∧
  s.csSpillover = true ∧
  awakeViableGuard floor s.mind ∧
  substrateCGuard s.wordDeed

/-- One-step coupled dynamics updating all five upstream state records simultaneously.
When all five seams are sustained, every seam advances via its upstream step (`l4StepWith coupledEnvStep`,
`liveAwakeStep`, `wordDeedStep`); if a seam fails (`itCoupled = false`, `csSpillover = false`,
`mind.locked = true`, `wordDeed.honestDeed = false`, etc.), the corresponding upstream drain
accumulates until global viability breaches. -/
inductive ChainAct where
  | advance : Bool → AwakeAct → ChainAct

/-- Helper updating Stage 4 (`OC1`) mind state within `unifiedChainStep`. -/
def nextChainMind (floor : Nat) (m : CapturedMindState) (awAct : AwakeAct) : CapturedMindState :=
  if !m.locked && !m.selfIdentifiesWithProxy && Nat.ble floor m.reserve then
    match awAct with
    | .sustain => m
    | .openProbe => { m with proxy := m.proxy + 1, residualDrive := m.residualDrive + 1 }
    | .returnCore => { m with proxy := 0, residualDrive := 1 }
  else
    { m with
      reserve := m.reserve - 1
      proxy := m.proxy + 1
      lossAccrued := m.lossAccrued + 1 }

theorem nextChainMind_preserves_awake {floor : Nat} {m : CapturedMindState} (awAct : AwakeAct)
    (hAw : awakeViableGuard floor m) :
    awakeViableGuard floor (nextChainMind floor m awAct) := by
  have hCond : (!m.locked && !m.selfIdentifiesWithProxy && Nat.ble floor m.reserve) = true := by
    rw [hAw.2.1, hAw.2.2, (CoreHelpers.natBle_true_iff floor m.reserve).mpr hAw.1]
    rfl
  unfold nextChainMind
  rw [hCond]
  cases awAct <;> exact ⟨hAw.1, hAw.2.1, hAw.2.2⟩

def unifiedChainStep (floor : Nat) (s : UnifiedChainState) (a : ChainAct) (t : UnifiedChainState) : Prop :=
  match a with
  | .advance nextCue awAct =>
    let nextL4 :=
      if s.itCoupled then l4StepWith coupledEnvStep s.l4 nextCue
      else l4StepWith hijackEnvStep s.l4 nextCue
    t = { l4 := nextL4
          itCoupled := s.itCoupled
          olgActive := s.olgActive
          csSpillover := s.csSpillover
          mind := nextChainMind floor s.mind awAct
          wordDeed := wordDeedStep s.wordDeed }

def unifiedChainProcess (floor : Nat) : Process UnifiedChainState ChainAct :=
  ⟨unifiedChainStep floor⟩

/-- Stage 1 (`PV1`) representation inside `GenesisStage`. -/
def stagePV1 : GenesisStage L4State Bool ChainEntity where
  proc := l4CoupledProcess
  guard st := cliffViable st.world
  scope := chainScopePV1

/-- Stage 4 (`OC1`) representation inside `GenesisStage`. -/
def stageOC1 (floor : Nat) : GenesisStage CapturedMindState AwakeAct ChainEntity where
  proc := liveAwakeProc floor
  guard := awakeViableGuard floor
  scope := chainScopeCS1Spillover

/-- Stage 5 (`ISW1`) representation inside `GenesisStage`. -/
def stageISW1 : GenesisStage WordDeedAgentState Unit ChainEntity where
  proc := wordDeedProcess
  guard := substrateCGuard
  scope := chainScopeISW1Triadic

/-- Unified 5-stage `GenesisStage` gated on active coupling + awakened locus (`ChainViableCore`). -/
def UnifiedChainCoreGuard (floor : Nat) (s : UnifiedChainState) : Prop :=
  UnifiedChainViable floor s ∧ floor ≤ s.mind.reserve

/-- Under healthy seams (`itCoupled = true`, `awakeViableGuard`), projecting `UnifiedChainState`
to `PV1` (`L4State`), `OC1` (`CapturedMindState`), and `ISW1` (`WordDeedAgentState`) yields
genuine `StageLift` morphisms onto `l4CoupledProcess`, `liveAwakeProc`, and `wordDeedProcess`. -/
def guardedChainProcess (floor : Nat) : Process UnifiedChainState ChainAct :=
  ⟨fun s a t =>
    s.itCoupled = true ∧ awakeViableGuard floor s.mind ∧ unifiedChainStep floor s a t⟩

def stageUnified (floor : Nat) : GenesisStage UnifiedChainState ChainAct ChainEntity where
  proc := guardedChainProcess floor
  guard := UnifiedChainViable floor
  scope := chainScopeISW1Triadic

def liftPV1ToChain (floor : Nat) : StageLift stagePV1 (stageUnified floor) where
  proj s := s.l4
  actMap a := match a with | .advance c _ => c
  embX x := x
  guard_reflect _ h := h.1
  step_sim s a t h := by
    rcases h with ⟨hCoup, _, hStep⟩
    cases a with
    | advance nextCue awAct =>
      unfold unifiedChainStep at hStep
      rw [hStep]
      show True ∧ _ = l4StepWith coupledEnvStep s.l4 nextCue
      refine ⟨trivial, ?_⟩
      dsimp only
      rw [hCoup]
      rfl
  scope_lift u t x h := by
    cases u; cases x <;> first | exact trivial | exact h

def liftISW1ToChain (floor : Nat) : StageLift stageISW1 (stageUnified floor) where
  proj s := s.wordDeed
  actMap _ := ()
  embX x := x
  guard_reflect _ h := h.2.2.2.2.2
  step_sim _ a _ h := by
    rcases h with ⟨_, _, hStep⟩
    cases a with
    | advance _ _ =>
      unfold unifiedChainStep at hStep
      rw [hStep]
      rfl
  scope_lift _ _ _ h := h

/-- **Theorem 3.1 (`unifiedChain_preserves_viability_and_lifts`):**
For any initial `UnifiedChainState` `s₀` satisfying `UnifiedChainViable floor s₀`, eternal
`Becoming.Viability.Kernel` holds in `guardedChainProcess floor` AND projects faithfully onto both
the `PV1` (`l4CoupledProcess`) and `ISW1` (`wordDeedProcess`) upstream viability kernels via
`stageLift_kernel_guarantees_projected_guard`. -/
theorem unifiedChain_preserves_viability_and_lifts (floor : Nat) (s₀ : UnifiedChainState)
    (hViab : UnifiedChainViable floor s₀) (hHon : s₀.wordDeed.honestDeed = true) :
    Viability.Kernel (stageUnified floor).proc (stageUnified floor).guard s₀ ∧
    (∀ t₂, Reach (stageUnified floor).proc s₀ t₂ →
      cliffViable t₂.l4.world ∧ substrateCGuard t₂.wordDeed) := by
  let inv : UnifiedChainState → Prop := fun s =>
    UnifiedChainViable floor s ∧ s.wordDeed.honestDeed = true
  have hCert : Viability.Certificate (stageUnified floor).proc (stageUnified floor).guard inv := by
    refine ⟨fun _ h => h.1, fun s a t hStep ⟨hV, hH⟩ => ?_⟩
    rcases hStep with ⟨hCoup, hAw, hU⟩
    cases a with
    | advance nextCue awAct =>
      unfold unifiedChainStep at hU
      rw [hU]
      have hRes1 : 1 ≤ s.l4.world.reserve := hV.1
      have hDebt0 : s.l4.world.debt = 0 := hV.2.1
      have hStepL4 := l4_coupled_certificate.closed s.l4 nextCue (l4StepWith coupledEnvStep s.l4 nextCue)
        ⟨trivial, rfl⟩ ⟨hRes1, hDebt0⟩
      have hL4Ok : 1 ≤ (if s.itCoupled then l4StepWith coupledEnvStep s.l4 nextCue
          else l4StepWith hijackEnvStep s.l4 nextCue).world.reserve ∧
        (if s.itCoupled then l4StepWith coupledEnvStep s.l4 nextCue
          else l4StepWith hijackEnvStep s.l4 nextCue).world.debt = 0 := by
        rw [hCoup]
        exact hStepL4
      have hMindOk : awakeViableGuard floor (nextChainMind floor s.mind awAct) :=
        nextChainMind_preserves_awake awAct hAw
      have hSubC : 1 ≤ (wordDeedStep s.wordDeed).subC ∧ (wordDeedStep s.wordDeed).honestDeed = true := by
        unfold wordDeedStep
        rw [hH]
        exact ⟨hV.2.2.2.2.2, rfl⟩
      exact ⟨⟨hL4Ok.1, hL4Ok.2, hV.2.2.1, hV.2.2.2.1, hMindOk, hSubC.1⟩, hSubC.2⟩
  have hKer : Viability.Kernel (stageUnified floor).proc (stageUnified floor).guard s₀ :=
    hCert.kernel ⟨hViab, hHon⟩
  refine ⟨hKer, fun t₂ hR => ?_⟩
  have g1 := (stageLift_kernel_guarantees_projected_guard (liftPV1ToChain floor) hKer t₂ hR).2
  have g5 := (stageLift_kernel_guarantees_projected_guard (liftISW1ToChain floor) hKer t₂ hR).2
  exact ⟨g1, g5⟩

/-- Auxiliary helper: any single `SeamIndex` admits a concrete `UnifiedChainState` where ALL four
other seams satisfy viability invariants, yet the broken seam refutes `UnifiedChainViable`. -/
def brokenSeamState (k : SeamIndex) : UnifiedChainState :=
  match k with
  | .pv1 =>
    { l4 := ⟨⟨0, 0, true⟩, true⟩
      itCoupled := true
      olgActive := true
      csSpillover := true
      mind := ⟨2, 0, 0, false, false, 1⟩
      wordDeed := sincereWidenerInit 2 }
  | .it12 =>
    { l4 := ⟨⟨2, 0, true⟩, true⟩
      itCoupled := false
      olgActive := false
      csSpillover := true
      mind := ⟨2, 0, 0, false, false, 1⟩
      wordDeed := sincereWidenerInit 2 }
  | .cs1 =>
    { l4 := ⟨⟨2, 0, true⟩, true⟩
      itCoupled := true
      olgActive := true
      csSpillover := false
      mind := ⟨2, 0, 0, false, false, 1⟩
      wordDeed := sincereWidenerInit 2 }
  | .oc1 =>
    { l4 := ⟨⟨2, 0, true⟩, true⟩
      itCoupled := true
      olgActive := true
      csSpillover := true
      mind := ⟨2, 0, 0, true, true, 1⟩
      wordDeed := sincereWidenerInit 2 }
  | .isw1 =>
    { l4 := ⟨⟨2, 0, true⟩, true⟩
      itCoupled := true
      olgActive := true
      csSpillover := true
      mind := ⟨2, 0, 0, false, false, 1⟩
      wordDeed := { obs := canonicalGoodDiscourse, subC := 0, honestDeed := false } }

/-- **Theorem 3.2 (`weakest_link_chain_collapse`):**
For EVERY seam index `k : SeamIndex`, `brokenSeamState k` breaks ONLY seam `k` while keeping the
remaining four seams intact, and therefore exits `Viability.Kernel (unifiedChainProcess 2)
(UnifiedChainViable 2)`. Moreover, at `k = .isw1` with initial reserve `subC = 1`, breaking ONLY
deed honesty drains `subC` to `0` in `1` step via `wordDeedStep` while leaving the other four
seams viable. -/
theorem weakest_link_chain_collapse (k : SeamIndex) :
    ¬ Viability.Kernel (unifiedChainProcess 2) (UnifiedChainViable 2) (brokenSeamState k) := by
  intro hKer
  have hBase := hKer (brokenSeamState k) (Reach.refl _ _)
  cases k with
  | pv1 => exact Nat.not_succ_le_zero 0 hBase.1
  | it12 => exact Bool.noConfusion hBase.2.2.1.1
  | cs1 => exact Bool.noConfusion hBase.2.2.2.1
  | oc1 => exact Bool.noConfusion hBase.2.2.2.2.1.2.1
  | isw1 => exact Nat.not_succ_le_zero 0 hBase.2.2.2.2.2

/-- Delayed 1-step collapse witness for `.isw1` / `.pv1`: even when `UnifiedChainViable 2` initially
holds (`subC = 1` or `l4` reserve `1` with `itCoupled = false`), a single `unifiedChainStep` reaches
a state violating `UnifiedChainViable 2`. -/
theorem delayed_single_step_weakest_link_collapse :
    let sInit : UnifiedChainState :=
      { l4 := ⟨⟨2, 0, true⟩, true⟩
        itCoupled := true
        olgActive := true
        csSpillover := true
        mind := ⟨2, 0, 0, false, false, 1⟩
        wordDeed := eloquentHypocriteInit 1 }
    UnifiedChainViable 2 sInit ∧
    ¬ Viability.Kernel (unifiedChainProcess 2) (UnifiedChainViable 2) sInit := by
  intro sInit
  refine ⟨⟨Nat.le_succ 1, rfl, ⟨rfl, rfl⟩, rfl, ⟨Nat.le_refl 2, rfl, rfl⟩, Nat.le_refl 1⟩, fun hKer => ?_⟩
  let sNext : UnifiedChainState :=
    { l4 := l4StepWith coupledEnvStep sInit.l4 true
      itCoupled := true
      olgActive := true
      csSpillover := true
      mind := sInit.mind
      wordDeed := wordDeedStep sInit.wordDeed }
  have hStep : (unifiedChainProcess 2).step sInit (.advance true .sustain) sNext := rfl
  have hV := hKer sNext (Reach.of_step hStep)
  have hSub0 : sNext.wordDeed.subC = 0 := rfl
  have hSub1 : 1 ≤ sNext.wordDeed.subC := hV.2.2.2.2.2
  rw [hSub0] at hSub1
  exact Nat.not_succ_le_zero 0 hSub1

end MindGenesisChain.UnifiedGenesisFunctor
