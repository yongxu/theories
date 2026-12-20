import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Continuation
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Unit
import Dao.Core.Number.NumberGenesis
import Dao.Alignment.TimelyObservation
import Dao.Alignment.DistinctionGenesis

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Unit Formation, Failure Under Shift, Costly Probing, and Guarded Scalars (`Dao.Alignment.UnitFormation`)

Pure `#[]` zero-axiom (`Init` + `Dao.Core.*` + zero-axiom `Dao.Alignment.{TimelyObservation,DistinctionGenesis}`)
Rank-3 formalization of Route B:
1. **§1 Anti-`过家家` Rival-Mechanism Intervention Wall**: four concrete mechanistic policies
   (`internalCounterModel`, `wearMarkModel`, `externalClockModel`, `reserveTriggerModel`) produce
   identical unperturbed action traces over `t = 0, 1, 2, 3`, yet four counterfactual physical
   interventions (`swapTool`, `swapAgent`, `pauseTick`, `replenishReserve`) derived from the real
   transition functions separate them pairwise. Paired with the step-tagging projection wall
   (`stepTaggingPreservesBlindPolicy`, `openingStepReadoutExpandsControl`) via
   `Dao.Core.Kernel.Unfolding.projectedTraceIff`.
2. **§2 Unified `成一 → 失灵 → 破一升维` Closed-Loop Process**: one heterogeneous-item survival
   process carrying `(breeding, juvenile, reserve, deadline, probed, alive)` structure and scalar
   count `totalCount s := s.breeding + s.juvenile`:
   - Phase 1 (Safe Unitization): uniform maturity keeps `totalCount` exact and supports a concrete
     non-constant closed-loop policy `safeInitialPolicy` staying inside `Persistence.ViabilityKernel`
     forever (`CanStep` + `itemGuard`).
   - Phase 2 (Regime Shift): source/maturity shift leaves `totalCount` 100% accurate yet destroys
     every non-probe policy reading `totalCount` alone (`shiftDestroysScalarPolicy` via
     `Observation.Response.conflict`), and no internal arithmetic rewrite loop on `totalCount` heals
     the split (`scalarRewriteCannotHealUnitSplit` via
     `DistinctionGenesis.coarseRewriteCannotEscapeCollapse`).
   - Phase 3 (Costly Physical Probe & Recovery): an explicit physical `probe` mutates state, deducts
     `itemProbeCost`, advances time (`deadline - 1`), and yields an unlabelled physical readout;
     bridged directly to `TimelyObservation.HandoffPostRecoverable`, restoring live closed-loop
     `ViabilityKernel` (`costlyProbeRestoresClosedLoopViability`).
   - Phase 4 (Identification ≠ Recovery): `identifiedYetUnrecoverableWitness` exhibits two
     same-count states where probing 100% distinguishes them yet NO post-probe action (and no finite
     action sequence) recovers viability; `probeCostBreachesFloorWitness` exhibits a state where
     paying `itemProbeCost` itself pushes `reserve` below the irreversible floor.
3. **§3 Four-Guard `GuardedScalar` (`带界之量`)**: exact soundness (`guardedScalarGuidesSafePolicy`)
   under `Domain ∧ Readable ∧ OrderSound ∧ Executable`, necessity of `Composition.NestedProfiles`
   via `Composition.totalSafeIffNested` (`orderSoundImpliesNestedProfiles`), true 4-way mutual
   independence (`dropDomainBreaksSafety`, `dropReadableBreaksSafety`, `dropOrderSoundBreaksSafety`,
   `dropExecutableBreaksSafety` — each explicitly proving the other three guards true!), and a
   non-vacuous `独 ⊭` theorem (`unitizationWeightNotEntailed`) via `Boundaries.ParamIndep.notEntails`.

   - **(4) `§4` Projection-Level `Stock` Convergence Bridge** (`stockUnifiedConvergenceBridge`): wraps
     `NumberGenesis.Stock NumberGenesis.TreeTag` into `ItemState` via `NumberGenesis.stockToNJoin`,
     demonstrates genuinely distinct *unlabeled* tree shapes (`treeThreeBalanced` vs `treeThreeLeft`,
     `¬ sameUnlabeledShape`) that are still `BehEq` under `stockSys`, and connects derived `SameUnit`,
     Phase-1 viability, Phase-2 projected `nonProbeOK` conflict & tree-level certificate obstruction,
     Phase-3 sufficient probe-gated recovery protocol, and Phase-4 unrecoverable barren state in a
     single `#[]` theorem. (Algebraic/source obstructions live in `Dao.Core.Number.ScaleObstructions` and
     are cross-referenced in the dossier rather than bundled as independent conjuncts.)

## Honest Scope & `DE-30` Boundary Note
- All impossibility results in §2 concern the *old* scalar count `totalCount s := s.breeding + s.juvenile`
  and fixed internal rewrites/aggregations of it. Mathematically, any pair `(u₁, u₂) : Nat × Nat` can
  always be encoded into a single `Nat` via a bijection (Gödel/Cantor pairing); nothing here forbids
  arbitrary newly constructed encodings that preserve the missing distinction.
- All results characterize feasibility and separation inside the explicitly specified transition,
  observation, resource, and deadline structures. Verifying that an empirical system belongs to the
  declared admissible class, satisfies the specified floors, or uses the right consequence-bearer
  taxonomy remains outside pure deduction.
- Existing `Dao.Core.Kernel.Observation` theorems (`Response.sharedIffCommon`, `Response.conflict`,
  `agreeRefutesClosedCert`) are reused directly without renaming or redundant aliases.
-/

namespace Dao.Alignment.UnitFormation

open Dao.Core.Kernel
open Dao.Core.Number
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Continuation
open Dao.Core.Dissipation.QuasiMetric
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.JointKernel
open Dao.Alignment.TimelyObservation
open Dao.Alignment.DistinctionGenesis

universe u v w x y

/-! ## §1. Anti-`过家家` Rival-Mechanism Intervention Wall -/

section RivalMechanisms

/-- Actions available to the four rival mechanisms. -/
inductive RivalAction : Type where
  | proceed
  | rest

/-- Shared physical state exposing all four causal pathways simultaneously. -/
structure RivalState : Type where
  agentStep : Nat
  toolWear  : Nat
  clockTick : Nat
  reserve   : Nat

/-- Initial unperturbed state at `t = 0`. -/
def initRivalState : RivalState :=
  { agentStep := 0, toolWear := 0, clockTick := 0, reserve := 4 }

/-- Shared physical transition. When `tickAdvance = true`, the external clock advances every step;
when `tickAdvance = false`, the external clock is paused while work still wears the tool, drains
reserve, and advances the agent's step counter. -/
def rivalStep (tickAdvance : Bool) (s : RivalState) (a : RivalAction) : RivalState :=
  let nextClock := if tickAdvance then s.clockTick + 1 else s.clockTick
  match a with
  | .proceed =>
    { agentStep := s.agentStep + 1
      toolWear  := s.toolWear + 1
      clockTick := nextClock
      reserve   := s.reserve - 1 }
  | .rest =>
    { agentStep := s.agentStep
      toolWear  := s.toolWear
      clockTick := nextClock
      reserve   := s.reserve }

/-- Rival 1: agent-carried internal step counter. -/
def internalCounterModel (s : RivalState) : RivalAction :=
  if s.agentStep < 2 then .proceed else .rest

/-- Rival 2: environment/tool-carried physical wear mark. -/
def wearMarkModel (s : RivalState) : RivalAction :=
  if s.toolWear < 2 then .proceed else .rest

/-- Rival 3: external deadline clock advancing every tick. -/
def externalClockModel (s : RivalState) : RivalAction :=
  if s.clockTick < 2 then .proceed else .rest

/-- Rival 4: action triggered directly by current physical reserve level. -/
def reserveTriggerModel (s : RivalState) : RivalAction :=
  if 2 < s.reserve then .proceed else .rest

/-- Execute a mechanistic policy under `rivalStep tickAdvance` for `t` steps. -/
def runRival (tickAdvance : Bool) (model : RivalState → RivalAction)
    (s : RivalState) : Nat → RivalState
  | 0 => s
  | t + 1 =>
    let cur := runRival tickAdvance model s t
    rivalStep tickAdvance cur (model cur)

/-- Action emitted by `model` at step `t`. -/
def rivalActionAt (tickAdvance : Bool) (model : RivalState → RivalAction)
    (s : RivalState) (t : Nat) : RivalAction :=
  model (runRival tickAdvance model s t)

/-- Unperturbed action trace over horizon `t = 0, 1, 2, 3`. -/
def rivalTrace4 (tickAdvance : Bool) (model : RivalState → RivalAction)
    (s : RivalState) : List RivalAction :=
  [rivalActionAt tickAdvance model s 0,
   rivalActionAt tickAdvance model s 1,
   rivalActionAt tickAdvance model s 2,
   rivalActionAt tickAdvance model s 3]

/-- **Unperturbed Equivalence (`fourRivalsAgreeOnUnperturbedTrace`):**
over `t = 0, 1, 2, 3` without intervention, all four rival mechanisms generate the exact same
action trace `[proceed, proceed, rest, rest]`. -/
theorem fourRivalsAgreeOnUnperturbedTrace :
    let expected := [RivalAction.proceed, .proceed, .rest, .rest]
    rivalTrace4 true internalCounterModel initRivalState = expected ∧
    rivalTrace4 true wearMarkModel initRivalState = expected ∧
    rivalTrace4 true externalClockModel initRivalState = expected ∧
    rivalTrace4 true reserveTriggerModel initRivalState = expected ∧
    (∀ t, t ≤ 3 →
      rivalActionAt true internalCounterModel initRivalState t =
        rivalActionAt true wearMarkModel initRivalState t ∧
      rivalActionAt true wearMarkModel initRivalState t =
        rivalActionAt true externalClockModel initRivalState t ∧
      rivalActionAt true externalClockModel initRivalState t =
        rivalActionAt true reserveTriggerModel initRivalState t) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro t ht
  match t with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl, rfl⟩
  | n + 4 =>
    exact False.elim (Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ ht))))

/-- Physical intervention 1: swap the worn tool for a fresh tool (`toolWear := 0`). -/
def swapTool (s : RivalState) : RivalState :=
  { s with toolWear := 0 }

/-- Physical intervention 2: swap the agent for a fresh agent (`agentStep := 0`). -/
def swapAgent (s : RivalState) : RivalState :=
  { s with agentStep := 0 }

/-- Physical intervention 4: replenish reserve by `+2`. -/
def replenishReserve (s : RivalState) : RivalState :=
  { s with reserve := s.reserve + 2 }

/-- **Intervention 1 (`swapToolSeparatesInternalVsWear`):**
swapping the tool at `t = 2` leaves `internalCounterModel` resting while `wearMarkModel` resumes
proceeding — derived directly from evaluating the actual transition policies. -/
theorem swapToolSeparatesInternalVsWear :
    let sMid := runRival true internalCounterModel initRivalState 2
    sMid = runRival true wearMarkModel initRivalState 2 ∧
    internalCounterModel (swapTool sMid) = .rest ∧
    wearMarkModel (swapTool sMid) = .proceed ∧
    internalCounterModel (swapTool sMid) ≠ wearMarkModel (swapTool sMid) :=
  ⟨rfl, rfl, rfl, fun h => RivalAction.noConfusion h⟩

/-- **Intervention 2 (`swapAgentSeparatesWearVsInternal`):**
swapping the agent at `t = 2` leaves `wearMarkModel` resting while `internalCounterModel` resumes
proceeding. -/
theorem swapAgentSeparatesWearVsInternal :
    let sMid := runRival true wearMarkModel initRivalState 2
    sMid = runRival true internalCounterModel initRivalState 2 ∧
    wearMarkModel (swapAgent sMid) = .rest ∧
    internalCounterModel (swapAgent sMid) = .proceed ∧
    wearMarkModel (swapAgent sMid) ≠ internalCounterModel (swapAgent sMid) :=
  ⟨rfl, rfl, rfl, fun h => RivalAction.noConfusion h⟩

/-- **Intervention 3 (`pauseTickSeparatesClockVsActionCount`):**
executing from `initRivalState` with the external clock paused (`tickAdvance = false`) drives
`externalClockModel` to `.proceed` at `t = 2` while both `internalCounterModel` and
`wearMarkModel` emit `.rest`. -/
theorem pauseTickSeparatesClockVsActionCount :
    rivalActionAt false externalClockModel initRivalState 2 = .proceed ∧
    rivalActionAt false internalCounterModel initRivalState 2 = .rest ∧
    rivalActionAt false wearMarkModel initRivalState 2 = .rest ∧
    rivalActionAt false externalClockModel initRivalState 2 ≠
      rivalActionAt false internalCounterModel initRivalState 2 ∧
    rivalActionAt false externalClockModel initRivalState 2 ≠
      rivalActionAt false wearMarkModel initRivalState 2 :=
  ⟨rfl, rfl, rfl, fun h => RivalAction.noConfusion h, fun h => RivalAction.noConfusion h⟩

/-- **Intervention 4 (`replenishReserveSeparatesReserveVsCount`):**
replenishing reserve at `t = 2` drives `reserveTriggerModel` to `.proceed` while
`internalCounterModel`, `wearMarkModel`, and `externalClockModel` all continue emitting `.rest`. -/
theorem replenishReserveSeparatesReserveVsCount :
    let sMid := runRival true reserveTriggerModel initRivalState 2
    reserveTriggerModel (replenishReserve sMid) = .proceed ∧
    internalCounterModel (replenishReserve sMid) = .rest ∧
    wearMarkModel (replenishReserve sMid) = .rest ∧
    externalClockModel (replenishReserve sMid) = .rest ∧
    reserveTriggerModel (replenishReserve sMid) ≠ internalCounterModel (replenishReserve sMid) ∧
    reserveTriggerModel (replenishReserve sMid) ≠ wearMarkModel (replenishReserve sMid) ∧
    reserveTriggerModel (replenishReserve sMid) ≠ externalClockModel (replenishReserve sMid) :=
  ⟨rfl, rfl, rfl, rfl,
   fun h => RivalAction.noConfusion h,
   fun h => RivalAction.noConfusion h,
   fun h => RivalAction.noConfusion h⟩

/-! ### Step-Tagging Projection Wall -/

/-- Attach an unobservable step index `Nat` to any base process `P`. -/
def tagSteps {S : Type u} {A : Type v} (P : Process S A) : Process (S × Nat) A where
  step p a q := P.step p.1 a q.1 ∧ q.2 = p.2 + 1

/-- Restrict `P` to a memoryless policy `π : S → A`. -/
def blindPolicyProc {S : Type u} {A : Type v} (P : Process S A) (π : S → A) : Process S A where
  step s a t := a = π s ∧ P.step s a t

/-- Restrict `tagSteps P` to the same memoryless policy `fun p => π p.1` (blind to step index). -/
def taggedBlindPolicyProc {S : Type u} {A : Type v} (P : Process S A) (π : S → A) :
    Process (S × Nat) A where
  step p a q := a = π p.1 ∧ (tagSteps P).step p a q

/-- **Step-Tagging Projection Wall (`stepTaggingPreservesBlindPolicy`):**
directly applying `Unfolding.projectedTraceIff`, attaching step indices `Nat` preserves all
projected traces AND leaves memoryless-policy `Persistence.ViabilityKernel` completely unchanged
when the policy cannot read the step index. -/
theorem stepTaggingPreservesBlindPolicy {S : Type u} {A : Type v}
    (P : Process S A) (G : S → Prop) (π : S → A) (s : S) (k : Nat) :
    (∀ (as : List A) (r : S),
      Trace P s as r ↔ ∃ u : S × Nat, Trace (tagSteps P) (s, k) as u ∧ u.1 = r) ∧
    (ViabilityKernel (taggedBlindPolicyProc P π) (fun p => G p.1) (s, k) ↔
      ViabilityKernel (blindPolicyProc P π) G s) := by
  have hPreserve : ∀ (p : S × Nat) (a : A) (q : S × Nat),
      (tagSteps P).step p a q → P.step p.1 a q.1 :=
    fun _ _ _ h => h.1
  have hLift : ∀ (p : S × Nat) (a : A) (r : S),
      P.step p.1 a r → ∃ q : S × Nat, (tagSteps P).step p a q ∧ q.1 = r :=
    fun p _ r h => ⟨(r, p.2 + 1), ⟨h, rfl⟩, rfl⟩
  have hTrace : ∀ (as : List A) (r : S),
      Trace P s as r ↔ ∃ u : S × Nat, Trace (tagSteps P) (s, k) as u ∧ u.1 = r :=
    fun as r => projectedTraceIff hPreserve hLift (s := (s, k)) (as := as) (r := r)
  have hPolPreserve : ∀ (p : S × Nat) (a : A) (q : S × Nat),
      (taggedBlindPolicyProc P π).step p a q → (blindPolicyProc P π).step p.1 a q.1 :=
    fun _ _ _ h => ⟨h.1, h.2.1⟩
  have hPolLift : ∀ (p : S × Nat) (a : A) (r : S),
      (blindPolicyProc P π).step p.1 a r →
        ∃ q : S × Nat, (taggedBlindPolicyProc P π).step p a q ∧ q.1 = r :=
    fun p _ r h => ⟨(r, p.2 + 1), ⟨h.1, h.2, rfl⟩, rfl⟩
  refine ⟨hTrace, ?_⟩
  constructor
  · intro hTagged r hReach
    obtain ⟨u, hReachU, hEq⟩ := Reach.lift hPolLift (s := (s, k)) hReach
    have hGu : G u.1 := hTagged u hReachU
    exact hEq ▸ hGu
  · intro hBase u hReachU
    have hReachB : Reach (blindPolicyProc P π) s u.1 := Reach.map hPolPreserve hReachU
    exact hBase u.1 hReachB

/-- Minimal timed process for separating blind vs index-reading control. -/
def unitToggleProc : Process Unit RivalAction where
  step _ _ _ := True

/-- Timed parity guard: even steps require `.proceed`, odd steps require `.rest`. -/
def timedParityOK (k : Nat) (a : RivalAction) : Prop :=
  if k % 2 = 0 then a = .proceed else a = .rest

/-- **Opening Step Readout Expands Control (`openingStepReadoutExpandsControl`):**
even when `tagSteps unitToggleProc` satisfies exact projection invariance under `Prod.fst`
(`stepTaggingPreservesBlindPolicy`), NO blind policy `π : Unit → RivalAction` satisfies the timed
parity obligation at both `k = 0` and `k = 1`, whereas the index-reading policy
`fun (_, k) => if k % 2 = 0 then .proceed else .rest` satisfies `timedParityOK` at every step `k`
and sustains a live `ViabilityKernel` forever. -/
theorem openingStepReadoutExpandsControl :
    (¬ ∃ π : Unit → RivalAction, ∀ k : Nat, timedParityOK k (π ())) ∧
    (∃ π : Unit × Nat → RivalAction,
      (∀ k : Nat, timedParityOK k (π ((), k))) ∧
      ViabilityKernel
        (policyProcess (fun (p : Unit × Nat) (_ : RivalAction) => ((), p.2 + 1)) π)
        (fun p => timedParityOK p.2 (π p))
        ((), 0)) := by
  constructor
  · rintro ⟨π, hAll⟩
    have h0 : π () = .proceed := hAll 0
    have h1 : π () = .rest := hAll 1
    exact RivalAction.noConfusion (h0.symm.trans h1)
  · let πSmart : Unit × Nat → RivalAction :=
      fun p => if p.2 % 2 = 0 then .proceed else .rest
    have hSmart : ∀ k : Nat, timedParityOK k (πSmart ((), k)) := by
      intro k
      dsimp only [timedParityOK, πSmart]
      cases Nat.decEq (k % 2) 0 with
      | isTrue h =>
        rw [if_pos h, if_pos h]
      | isFalse h =>
        rw [if_neg h, if_neg h]
    refine ⟨πSmart, hSmart, ?_⟩
    intro p _
    exact hSmart p.2

end RivalMechanisms

/-! ## §2. Unified `成一 → 失灵 → 破一升维` Closed-Loop Process -/

section UnitLifecycle

/-- Heterogeneous stock state carrying maturity/source structure, physical reserve, deadline,
probe flag, and survival status. -/
structure ItemState : Type where
  breeding : Nat
  juvenile : Nat
  reserve  : Nat
  deadline : Nat
  probed   : Bool
  alive    : Bool

/-- Actions in the unified item-survival lifecycle. -/
inductive ItemAction : Type where
  | harvest
  | conserve
  | probe
  | recoverMature
  | recoverMixed
  | maintain

/-- Irreversible survival floor on physical reserve. -/
def itemFloor : Nat := 1

/-- Physical reserve cost deducted by executing `.probe`. -/
def itemProbeCost : Nat := 1

/-- Physical reserve cost deducted by post-probe recovery. -/
def itemRecoveryCost : Nat := 1

/-- Coarse scalar count aggregating mature and juvenile items indiscriminately. -/
def totalCount (s : ItemState) : Nat :=
  s.breeding + s.juvenile

/-- Safety guard: alive and reserve at or above the irreversible survival floor. -/
def itemGuard (s : ItemState) : Prop :=
  s.alive = true ∧ itemFloor ≤ s.reserve

/-- Unlabelled physical probe readout (binary maturity assay threshold `2 ≤ breeding`). -/
def probeReadout (t : ItemState) : Bool :=
  decide (2 ≤ t.breeding)

/-- Transition function for the unified heterogeneous-item lifecycle.
- `.harvest`: sustainable when `2 ≤ breeding`, otherwise collapses breeding stock.
- `.conserve`: shelters `1 = breeding` (with juveniles) to mature stock `2`; fails by overcrowding
  when `2 ≤ breeding` and fails when `breeding = 0`.
- `.probe`: mutates state by deducting `itemProbeCost`, advancing time (`deadline - 1`), and
  setting `probed := true`.
- `.recoverMature` / `.recoverMixed`: require `probed = true`, matching maturity class, and
  sufficient headroom (`itemRecoveryCost + itemFloor ≤ reserve`, `1 ≤ deadline`).
- `.maintain`: self-loops forever once mature stock is stabilized (`2 ≤ breeding`, `juvenile = 0`,
  `itemFloor ≤ reserve`). -/
def itemNext (s : ItemState) (a : ItemAction) : ItemState :=
  if !s.alive then s
  else
    match a with
    | .harvest =>
      if 2 ≤ s.breeding then s else { s with alive := false }
    | .conserve =>
      if 2 ≤ s.breeding then { s with alive := false }
      else if 1 ≤ s.breeding then { s with breeding := 2, juvenile := 0 }
      else { s with alive := false }
    | .probe =>
      if 1 ≤ s.deadline then
        { s with
            reserve  := s.reserve - itemProbeCost
            deadline := s.deadline - 1
            probed   := true }
      else
        { s with alive := false, reserve := s.reserve - itemProbeCost }
    | .recoverMature =>
      if s.probed && decide (2 ≤ s.breeding) &&
          decide (itemRecoveryCost + itemFloor ≤ s.reserve) && decide (1 ≤ s.deadline) then
        { s with
            breeding := 2
            juvenile := 0
            reserve  := s.reserve - itemRecoveryCost
            deadline := s.deadline - 1 }
      else
        { s with alive := false }
    | .recoverMixed =>
      if s.probed && decide (1 ≤ s.breeding) && decide (s.breeding < 2) &&
          decide (itemRecoveryCost + itemFloor ≤ s.reserve) && decide (1 ≤ s.deadline) then
        { s with
            breeding := 2
            juvenile := 0
            reserve  := s.reserve - itemRecoveryCost
            deadline := s.deadline - 1 }
      else
        { s with alive := false }
    | .maintain =>
      if decide (2 ≤ s.breeding) && (s.juvenile == 0) && decide (itemFloor ≤ s.reserve) then
        s
      else
        { s with alive := false }

/-- Relational process wrapper around `itemNext`. -/
def itemProcess : Process ItemState ItemAction where
  step s a t := t = itemNext s a

/-- Phase-1 domain: uniform maturity (`juvenile = 0`) with at least one breeder and viable reserve. -/
def phase1Domain (s : ItemState) : Prop :=
  s.juvenile = 0 ∧ 1 ≤ s.breeding ∧ itemFloor ≤ s.reserve ∧ s.alive = true

/-- Concrete non-constant closed-loop policy reading ONLY the scalar count `totalCount`. -/
def safeInitialPolicy (q : Nat) : ItemAction :=
  if 2 ≤ q then .harvest else .conserve

/-- **Phase 1 (Safe Unitization — `phase1SafeUnitizationViable`):**
under uniform maturity (`juvenile = 0`), `totalCount` is exact (`totalCount s = s.breeding`) and
`safeInitialPolicy` reading ONLY `totalCount` keeps every `phase1Domain` state inside a live
`Persistence.ViabilityKernel` (`CanStep` + `itemGuard` forever). -/
theorem phase1SafeUnitizationViable :
    (∀ s, phase1Domain s → totalCount s = s.breeding) ∧
    (∀ s, phase1Domain s →
      let polProc := policyProcess itemNext (fun x => safeInitialPolicy (totalCount x))
      ViabilityKernel polProc itemGuard s ∧
      ∀ t, Reach polProc s t → itemGuard t ∧ CanStep polProc t) := by
  have hExact : ∀ s, phase1Domain s → totalCount s = s.breeding :=
    fun s h => by
      dsimp only [totalCount]
      rw [h.1, Nat.add_zero]
  have hCert : ViabilityCert
      (policyProcess itemNext (fun x => safeInitialPolicy (totalCount x)))
      itemGuard phase1Domain := by
    refine ⟨fun s h => ⟨h.2.2.2, h.2.2.1⟩, ?_⟩
    intro s _ t hStep hs
    have hEq : t = itemNext s (safeInitialPolicy (totalCount s)) := hStep
    rw [hEq]
    dsimp only [safeInitialPolicy]
    have hTot : totalCount s = s.breeding := hExact s hs
    rw [hTot]
    cases Nat.decLe 2 s.breeding with
    | isTrue hGe2 =>
      rw [if_pos hGe2]
      dsimp only [itemNext]
      rw [hs.2.2.2]
      dsimp only [Bool.not]
      rw [if_neg Bool.false_ne_true, if_pos hGe2]
      exact hs
    | isFalse hNotGe2 =>
      rw [if_neg hNotGe2]
      dsimp only [itemNext]
      rw [hs.2.2.2]
      dsimp only [Bool.not]
      rw [if_neg Bool.false_ne_true, if_neg hNotGe2, if_pos hs.2.1]
      exact ⟨rfl, Nat.le_succ 1, hs.2.2.1, rfl⟩
  refine ⟨hExact, ?_⟩
  intro s hs
  have hK : ViabilityKernel
      (policyProcess itemNext (fun x => safeInitialPolicy (totalCount x))) itemGuard s :=
    hCert.kernel hs
  exact ⟨hK, fun t hReach => ⟨hK t hReach, (), itemNext t (safeInitialPolicy (totalCount t)), rfl⟩⟩

/-- Concrete healthy mature state (`totalCount = 2`). -/
def stateHealthy : ItemState :=
  { breeding := 2, juvenile := 0, reserve := 4, deadline := 3, probed := false, alive := true }

/-- Concrete post-shift mixed state (`totalCount = 2`, same scalar count, lost breeding margin). -/
def stateMixed : ItemState :=
  { breeding := 1, juvenile := 1, reserve := 4, deadline := 3, probed := false, alive := true }

/-- Phase-2 externally imposed expanded domain containing both `stateHealthy` and `stateMixed`.
Note: `itemNext` itself never increases `juvenile` or lowers `breeding` from `2` to `1`, so Phase 1 →
Phase 2 represents an *external shift of admitted states*, not a transition generated inside
`itemNext`. -/
def shiftedDomain (s : ItemState) : Prop :=
  s = stateHealthy ∨ s = stateMixed

/-- Non-probe acceptability: action is NOT `.probe`, keeps `itemGuard`, and preserves `2 ≤ breeding`
after stepping (immediate post-step restoration without probing). -/
def nonProbeOK (s : ItemState) (a : ItemAction) : Prop :=
  a ≠ .probe ∧ itemGuard (itemNext s a) ∧ 2 ≤ (itemNext s a).breeding

/-- **Phase 2a (`shiftDestroysScalarPolicy`):**
under the externally expanded domain `shiftedDomain = {stateHealthy, stateMixed}`, `totalCount` is
still computed with 100% accuracy (`= 2` on both states), yet by `Observation.Response.conflict` NO
non-probe action satisfying `nonProbeOK` works for both states via `totalCount` alone, and by
`Observation.agreeRefutesClosedCert` NO `totalCount`-closed certificate is both complete and sound
for `2 ≤ s.breeding`. -/
theorem shiftDestroysScalarPolicy :
    totalCount stateHealthy = 2 ∧
    totalCount stateMixed = 2 ∧
    totalCount stateHealthy = totalCount stateMixed ∧
    ¬ Response.Shared shiftedDomain totalCount nonProbeOK ∧
    (∀ cert : ItemState → Prop,
      Closed (fun x y => totalCount x = totalCount y) cert →
      ¬ ((∀ s, 2 ≤ s.breeding → cert s) ∧ (∀ s, cert s → 2 ≤ s.breeding))) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · apply Response.conflict (s := stateHealthy) (t := stateMixed) (Or.inl rfl) (Or.inr rfl) rfl
    intro a hH hM
    cases a with
    | harvest =>
      have hAlive : (itemNext stateMixed .harvest).alive = true := hM.2.1.1
      exact Bool.noConfusion hAlive
    | conserve =>
      have hAlive : (itemNext stateHealthy .conserve).alive = true := hH.2.1.1
      exact Bool.noConfusion hAlive
    | probe =>
      exact hH.1 rfl
    | recoverMature =>
      have hAlive : (itemNext stateHealthy .recoverMature).alive = true := hH.2.1.1
      exact Bool.noConfusion hAlive
    | recoverMixed =>
      have hAlive : (itemNext stateHealthy .recoverMixed).alive = true := hH.2.1.1
      exact Bool.noConfusion hAlive
    | maintain =>
      have hAlive : (itemNext stateMixed .maintain).alive = true := hM.2.1.1
      exact Bool.noConfusion hAlive
  · intro cert hClosed
    exact (agreeRefutesClosedCert
      (Agree := fun x y => totalCount x = totalCount y)
      (PropU := fun s => 2 ≤ s.breeding)
      (u₁ := stateHealthy) (u₂ := stateMixed)
      rfl (Nat.le_refl 2) (Nat.not_succ_le_self 1) cert hClosed).2.2

/-- **Phase 2b (`scalarRewriteCannotHealUnitSplit`):**
directly applying `DistinctionGenesis.coarseRewriteCannotEscapeCollapse`, NO internal arithmetic
rewrite loop `iterMap rewrite k` on `totalCount` (nor any readout `readout`) can heal the split
between `stateHealthy` and `stateMixed`. -/
theorem scalarRewriteCannotHealUnitSplit {R : Type y}
    (rewrite : Nat × Unit → Nat × Unit) (readout : Nat × Unit → R) (k : Nat) :
    let contOk : ItemState → ItemAction → Bool := fun s a =>
      match a with
      | .harvest => decide (2 ≤ s.breeding)
      | .conserve => decide (s.breeding < 2)
      | _ => false
    let summary : ItemState → R := fun s => readout (iterMap rewrite k (totalCount s, ()))
    let prefixOf : Nat → ItemState → R := fun n s => readout (iterMap rewrite n (totalCount s, ()))
    let Safe : ItemState → Prop := fun s => contOk s .harvest = true
    summary stateHealthy = summary stateMixed ∧
    FiberSplit summary Safe ∧
    (∀ alarm : R → Bool,
      SoundAlarm prefixOf (fun _ => True) Safe k alarm →
      alarm (prefixOf k stateMixed) = false) ∧
    ¬ ExactPrefixCert prefixOf (fun _ => True) Safe k ∧
    ¬ Same itemNext (fun a' s => contOk s a' = true) stateHealthy stateMixed ∧
    ¬ ExactSummary (after itemNext (fun a' s => contOk s a' = true)) summary :=
  coarseRewriteCannotEscapeCollapse
    (q := totalCount) (m := fun _ => ())
    (contOk := fun s a =>
      match a with
      | .harvest => decide (2 ≤ s.breeding)
      | .conserve => decide (s.breeding < 2)
      | _ => false)
    (step := itemNext) (rewrite := rewrite) (readout := readout)
    (s₁ := stateHealthy) (s₂ := stateMixed) (a := .harvest) k rfl rfl rfl

/-- `Handoff.Channel` executing `itemProcess` and returning the unlabelled physical probe readout
ONLY when `.probe` is executed (returning `false` for all other actions, enforcing paid probe
access in the channel itself). -/
def itemChannel : Handoff.Channel ItemState Unit ItemAction Bool where
  move _ := itemProcess
  report _ _ a t :=
    match a with
    | .probe => probeReadout t
    | _ => false

/-- Nonempty `Handoff.Range` covering `{stateHealthy, stateMixed}`. -/
def shiftedRange : Handoff.Range ItemState where
  mem := shiftedDomain
  witness := ⟨stateHealthy, Or.inl rfl⟩

/-- Post-probe recovery specification evaluated on the post-probe state `t`.
Because `itemNext s .probe` has already deducted `1` tick from `s.deadline` and `itemProbeCost`
from `s.reserve`, `deadline t := t.deadline + 1` and `agency t := t.reserve + itemProbeCost`
re-express the *total* budget against the pre-probe state (`probeDelay + actionTime ≤ s.deadline`,
i.e. `2 ≤ s.deadline`, and `probeCost + actionCost ≤ s.reserve`), while `postOK` additionally
enforces the irreversible reserve floor `itemFloor ≤ (itemNext t b).reserve`. -/
def itemPostSpec : PostProbeSpec ItemState ItemAction where
  probeSafe s := s.alive = true ∧ itemProbeCost + itemFloor ≤ s.reserve ∧ 1 ≤ s.deadline
  postOK t b := itemGuard (itemNext t b) ∧ 2 ≤ (itemNext t b).breeding ∧ (itemNext t b).juvenile = 0
  probeDelay := 1
  probeCost := itemProbeCost
  actionTime _ := 1
  actionCost _ := itemRecoveryCost
  deadline t := t.deadline + 1
  agency t := t.reserve + itemProbeCost

/-- **Phase 3 (`costlyProbeRestoresClosedLoopViability`):**
exhibits ONE sufficient, externally selected recovery protocol (`.probe` followed by
`.recoverMature` / `.recoverMixed`) on `{stateHealthy, stateMixed}`: executing the costly physical
`.probe` distinguishes the two states via `probeReadout`, satisfies
`TimelyObservation.HandoffPostRecoverable` across `shiftedRange`, and lands both branches inside a
live `Persistence.ViabilityKernel` (`itemGuard` + `CanStep` forever).

Honest scope note: inside the wider `itemNext` action set, `.harvest` (on healthy) and `.conserve`
(on mixed) remain unpenalized post-probe alternatives that skip `itemRecoveryCost` and `deadline - 1`;
thus the budget here is sufficient for this selected protocol, NOT necessary across all of
`itemNext`. Moreover, payer, observer, and controller roles are collapsed into a single agent
drawing from `reserve` and reading `probeReadout`. -/
theorem costlyProbeRestoresClosedLoopViability :
    let postHealthy := itemNext stateHealthy .probe
    let postMixed   := itemNext stateMixed .probe
    let recPol : Bool → ItemAction := fun o => if o then .recoverMature else .recoverMixed
    let maintProc := policyProcess itemNext (fun _ => .maintain)
    probeReadout postHealthy = true ∧
    probeReadout postMixed = false ∧
    probeReadout postHealthy ≠ probeReadout postMixed ∧
    HandoffPostRecoverable itemChannel shiftedRange () .probe
      [.recoverMature, .recoverMixed] itemPostSpec ∧
    (∀ s, shiftedDomain s →
      itemProbeCost + itemRecoveryCost + itemFloor ≤ s.reserve ∧
      2 ≤ s.deadline ∧
      let post := itemNext s .probe
      let recovered := itemNext post (recPol (probeReadout post))
      ViabilityKernel maintProc itemGuard recovered ∧
      ∀ u, Reach maintProc recovered u → itemGuard u ∧ CanStep maintProc u) := by
  have hHandoff : HandoffPostRecoverable itemChannel shiftedRange () .probe
      [.recoverMature, .recoverMixed] itemPostSpec := by
    refine ⟨?_, ?_, ?_⟩
    · intro s _
      exact ⟨itemNext s .probe, rfl⟩
    · intro s hs
      cases hs with
      | inl h => subst h; exact ⟨rfl, by decide, by decide⟩
      | inr h => subst h; exact ⟨rfl, by decide, by decide⟩
    · intro o hOcc
      rcases hOcc with ⟨t, s, hs, hStep, hRep⟩
      have ht : t = itemNext s .probe := hStep
      subst ht
      cases hs with
      | inl h =>
        subst h
        have ho : o = true := hRep.symm
        subst ho
        refine ⟨.recoverMature, List.Mem.head _, ?_⟩
        intro t' ht'
        rcases ht' with ⟨s', hs', hSt', hRp'⟩
        have htEq : t' = itemNext s' .probe := hSt'
        subst htEq
        cases hs' with
        | inl h' =>
          subst h'
          exact ⟨⟨⟨rfl, by decide⟩, by decide, rfl⟩, by decide, by decide⟩
        | inr h' =>
          subst h'
          exact False.elim (Bool.noConfusion hRp')
      | inr h =>
        subst h
        have ho : o = false := hRep.symm
        subst ho
        refine ⟨.recoverMixed, List.Mem.tail _ (List.Mem.head _), ?_⟩
        intro t' ht'
        rcases ht' with ⟨s', hs', hSt', hRp'⟩
        have htEq : t' = itemNext s' .probe := hSt'
        subst htEq
        cases hs' with
        | inl h' =>
          subst h'
          exact False.elim (Bool.noConfusion hRp')
        | inr h' =>
          subst h'
          exact ⟨⟨⟨rfl, by decide⟩, by decide, rfl⟩, by decide, by decide⟩
  let maintProc := policyProcess itemNext (fun _ => .maintain)
  have hMaintCert : ViabilityCert maintProc itemGuard
      (fun u => itemGuard u ∧ 2 ≤ u.breeding ∧ u.juvenile = 0) := by
    refine ⟨fun _ h => h.1, ?_⟩
    intro u _ v hStep hu
    have hv : v = itemNext u .maintain := hStep
    rw [hv]
    dsimp only [itemNext]
    rw [hu.1.1]
    dsimp only [Bool.not]
    rw [if_neg Bool.false_ne_true]
    have hb : decide (2 ≤ u.breeding) = true := by
      dsimp only [decide]
      cases Nat.decLe 2 u.breeding with
      | isTrue _ => rfl
      | isFalse hn => exact absurd hu.2.1 hn
    have hj : (u.juvenile == 0) = true := by rw [hu.2.2]; rfl
    have hr : decide (itemFloor ≤ u.reserve) = true := by
      dsimp only [decide]
      cases Nat.decLe itemFloor u.reserve with
      | isTrue _ => rfl
      | isFalse hn => exact absurd hu.1.2 hn
    rw [hb, hj, hr]
    exact hu
  refine ⟨rfl, rfl, Bool.noConfusion, hHandoff, ?_⟩
  intro s hs
  cases hs with
  | inl h =>
    subst h
    refine ⟨by decide, by decide, ?_, ?_⟩
    · exact hMaintCert.kernel ⟨⟨rfl, by decide⟩, by decide, rfl⟩
    · intro u hReach
      exact ⟨hMaintCert.kernel ⟨⟨rfl, by decide⟩, by decide, rfl⟩ u hReach,
             (), itemNext u .maintain, rfl⟩
  | inr h =>
    subst h
    refine ⟨by decide, by decide, ?_, ?_⟩
    · exact hMaintCert.kernel ⟨⟨rfl, by decide⟩, by decide, rfl⟩
    · intro u hReach
      exact ⟨hMaintCert.kernel ⟨⟨rfl, by decide⟩, by decide, rfl⟩ u hReach,
             (), itemNext u .maintain, rfl⟩

/-- Concrete barren state (`totalCount = 2`, zero viable breeding stock). -/
def stateBarren : ItemState :=
  { breeding := 0, juvenile := 2, reserve := 4, deadline := 3, probed := false, alive := true }

/-- Helper: no action can ever increase `breeding` from `0`. -/
private theorem barrenBreedingPreserved :
    ∀ s : ItemState, s.breeding = 0 → ∀ a : ItemAction, (itemNext s a).breeding = 0 := by
  intro s hb a
  dsimp only [itemNext]
  cases ha : s.alive with
  | false =>
    dsimp only [Bool.not]
    rw [if_pos rfl]
    exact hb
  | true =>
    dsimp only [Bool.not]
    rw [if_neg Bool.false_ne_true]
    cases a with
    | harvest =>
      rw [if_neg (fun h => Nat.not_le_of_gt (by decide : 0 < 2) (hb ▸ h))]
      exact hb
    | conserve =>
      dsimp only
      rw [if_neg (fun h => Nat.not_le_of_gt (by decide : 0 < 2) (hb ▸ h)),
          if_neg (fun h => Nat.not_le_of_gt (by decide : 0 < 1) (hb ▸ h))]
      exact hb
    | probe =>
      cases Nat.decLe 1 s.deadline with
      | isTrue h => rw [if_pos h]; exact hb
      | isFalse h => rw [if_neg h]; exact hb
    | recoverMature =>
      have h0 : decide (2 ≤ s.breeding) = false := by
        rw [hb]; decide
      rw [h0, Bool.and_false, Bool.false_and, Bool.false_and, if_neg Bool.false_ne_true]
      exact hb
    | recoverMixed =>
      have h0 : decide (1 ≤ s.breeding) = false := by
        rw [hb]; decide
      rw [h0, Bool.and_false, Bool.false_and, Bool.false_and, Bool.false_and, if_neg Bool.false_ne_true]
      exact hb
    | maintain =>
      have h0 : decide (2 ≤ s.breeding) = false := by
        rw [hb]; decide
      rw [h0, Bool.false_and, Bool.false_and, if_neg Bool.false_ne_true]
      exact hb

/-- Helper: no finite trace starting from `breeding = 0` can ever produce `breeding > 0`. -/
private theorem barrenTraceStaysZero {s u : ItemState} {as : List ItemAction}
    (hTr : Trace itemProcess s as u) (hb : s.breeding = 0) : u.breeding = 0 := by
  induction hTr with
  | nil _ => exact hb
  | cons hStep _ ih =>
    exact ih (by
      have hEq : _ = itemNext _ _ := hStep
      rw [hEq]
      exact barrenBreedingPreserved _ hb _)

/-- **Phase 4a (`identifiedYetUnrecoverableWitness`):**
`stateHealthy` and `stateBarren` share the exact same scalar count `totalCount = 2`. The costly
`.probe` is safe on both and 100% distinguishes them (`true` vs `false`), YET **NO** post-probe
action `a : ItemAction` satisfies `TimelyOKPost`, **NO** finite trace of any length restores
`2 ≤ breeding`, and `HandoffPostRecoverable` fails. -/
theorem identifiedYetUnrecoverableWitness :
    let postHealthy := itemNext stateHealthy .probe
    let postBarren  := itemNext stateBarren .probe
    let barrenRange : Handoff.Range ItemState :=
      ⟨fun s => s = stateHealthy ∨ s = stateBarren, ⟨stateHealthy, Or.inl rfl⟩⟩
    totalCount stateHealthy = totalCount stateBarren ∧
    itemPostSpec.probeSafe stateHealthy ∧
    itemPostSpec.probeSafe stateBarren ∧
    probeReadout postHealthy = true ∧
    probeReadout postBarren = false ∧
    probeReadout postHealthy ≠ probeReadout postBarren ∧
    (∀ a : ItemAction, ¬ TimelyOKPost itemPostSpec postBarren a) ∧
    (∀ (as : List ItemAction) (u : ItemState),
      Trace itemProcess postBarren as u → u.breeding = 0) ∧
    ¬ HandoffPostRecoverable itemChannel barrenRange () .probe
      [.recoverMature, .recoverMixed] itemPostSpec := by
  let barrenRange : Handoff.Range ItemState :=
    ⟨fun s => s = stateHealthy ∨ s = stateBarren, ⟨stateHealthy, Or.inl rfl⟩⟩
  have hNoAct : ∀ a : ItemAction, ¬ TimelyOKPost itemPostSpec (itemNext stateBarren .probe) a := by
    intro a hOk
    have hZero : (itemNext (itemNext stateBarren .probe) a).breeding = 0 :=
      barrenBreedingPreserved (itemNext stateBarren .probe) rfl a
    have hGe2 : 2 ≤ (itemNext (itemNext stateBarren .probe) a).breeding := hOk.1.2.1
    rw [hZero] at hGe2
    exact Nat.not_le_of_gt (by decide : 0 < 2) hGe2
  refine ⟨rfl, ⟨rfl, by decide, by decide⟩, ⟨rfl, by decide, by decide⟩,
    rfl, rfl, Bool.noConfusion, hNoAct,
    fun _ _ hTr => barrenTraceStaysZero hTr rfl, ?_⟩
  intro hRec
  have hOcc : ∃ t, Handoff.after itemChannel barrenRange () .probe false t :=
    ⟨itemNext stateBarren .probe, stateBarren, Or.inr rfl, rfl, rfl⟩
  obtain ⟨b, _, hb⟩ := hRec.2.2 false hOcc
  exact hNoAct b (hb (itemNext stateBarren .probe) ⟨stateBarren, Or.inr rfl, rfl, rfl⟩)

/-- Concrete fragile state (`totalCount = 2`): alive before probing, yet `reserve < probeCost + floor`. -/
def stateFragile : ItemState :=
  { breeding := 1, juvenile := 1, reserve := 1, deadline := 3, probed := false, alive := true }

/-- **Phase 4b (`probeCostBreachesFloorWitness`):**
`stateFragile` passes `itemGuard` before probing, yet paying `itemProbeCost` pushes `reserve`
below `itemFloor`, destroying survival upon discovering the truth and refuting
`HandoffPostRecoverable`. -/
theorem probeCostBreachesFloorWitness :
    let fragileRange : Handoff.Range ItemState :=
      ⟨fun s => s = stateHealthy ∨ s = stateFragile, ⟨stateHealthy, Or.inl rfl⟩⟩
    totalCount stateFragile = 2 ∧
    itemGuard stateFragile ∧
    stateFragile.reserve < itemProbeCost + itemFloor ∧
    ¬ itemGuard (itemNext stateFragile .probe) ∧
    ¬ itemPostSpec.probeSafe stateFragile ∧
    ¬ HandoffPostRecoverable itemChannel fragileRange () .probe
      [.recoverMature, .recoverMixed] itemPostSpec := by
  let fragileRange : Handoff.Range ItemState :=
    ⟨fun s => s = stateHealthy ∨ s = stateFragile, ⟨stateHealthy, Or.inl rfl⟩⟩
  refine ⟨rfl, ⟨rfl, by decide⟩, by decide, ?_, ?_, ?_⟩
  · intro hG
    have hLe : 1 ≤ 0 := hG.2
    exact Nat.not_succ_le_zero 0 hLe
  · intro hS
    have hLe : 2 ≤ 1 := hS.2.1
    exact Nat.not_le_of_gt (by decide : 1 < 2) hLe
  · intro hRec
    have hS := hRec.2.1 stateFragile (Or.inr rfl)
    exact Nat.not_le_of_gt (by decide : 1 < 2) hS.2.1

end UnitLifecycle

/-! ## §3. Four-Guard `GuardedScalar` (`带界之量`): Soundness, 4-Way Independence & `独 ⊭` -/

section GuardedScalars

/-- Scalar decision system over states `S`, actions `A`, contexts `Ctx`, observations `O`,
and scalar values `V`. -/
structure ScalarSystem (S : Type u) (A : Type v) (Ctx : Type w) (O : Type x) (V : Type y) where
  step   : S → A → S
  obs    : S → O
  allows  : S → A → Prop
  domain : S → Prop
  score  : S → V
  leV    : V → V → Prop
  live   : Ctx → S → Prop
  init   : S
  ref    : S

/-- Action `a` is an admissible, domain-preserving transition meeting the scalar target `ref`. -/
def SafeStep {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) (s : S) (a : A) : Prop :=
  sys.allows s a ∧
  sys.domain (sys.step s a) ∧
  sys.leV (sys.score sys.ref) (sys.score (sys.step s a))

/-- Guard 1 (`Domain`): both `init` and reference target `ref` lie in the valid domain and are
live in every covered context. -/
def GSDomain {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) : Prop :=
  sys.domain sys.init ∧ (∀ c, sys.live c sys.init) ∧
  sys.domain sys.ref ∧ (∀ c, sys.live c sys.ref)

/-- Guard 2 (`Readable`): domain membership and `SafeStep` status are readable through `obs`. -/
def GSReadable {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) : Prop :=
  ∀ s t, sys.obs s = sys.obs t →
    (sys.domain s ↔ sys.domain t) ∧ (∀ a, SafeStep sys s a ↔ SafeStep sys t a)

/-- Guard 3 (`OrderSound`): THIS specific scalar `score` with order `leV` preserves survival
uniformly across all covered contexts on `domain`. -/
def GSOrderSound {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) : Prop :=
  ∀ x y, sys.domain x → sys.domain y →
    sys.leV (sys.score x) (sys.score y) → ∀ c, sys.live c x → sys.live c y

/-- Guard 4 (`Executable`): every state in `domain` has an admissible action meeting the
guard-certified scalar target inside `domain`. -/
def GSExecutable {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) : Prop :=
  ∀ s, sys.domain s → ∃ a, SafeStep sys s a

/-- Bundled 4-guard certificate `GuardedScalar` (`带界之量`). -/
structure GuardedScalar {S : Type u} {A : Type v} {Ctx : Type w} {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) : Prop where
  domainOk     : GSDomain sys
  readableOk   : GSReadable sys
  orderSoundOk : GSOrderSound sys
  executableOk : GSExecutable sys

/-- **Necessary Condition (`orderSoundImpliesNestedProfiles`):**
whenever `leV` is a `Composition.TotalPreorder`, `GSOrderSound` forces `Composition.NestedProfiles`
on the domain subtype `{ s // sys.domain s }` via `Composition.totalSafeIffNested`. -/
theorem orderSoundImpliesNestedProfiles {S : Type u} {A : Type v} {Ctx : Type w}
    {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) (P : TotalPreorder V) (hLe : sys.leV = P.le)
    (hOrd : GSOrderSound sys) :
    NestedProfiles (fun c (s : { x : S // sys.domain x }) => sys.live c s.1) := by
  have hSafe : SafeOrder
      (fun c (s : { x : S // sys.domain x }) => sys.live c s.1)
      (fun x y => P.le (sys.score x.1) (sys.score y.1)) := by
    intro x y hle ctx hx
    have hle' : sys.leV (sys.score x.1) (sys.score y.1) := by
      rw [hLe]; exact hle
    exact hOrd x.1 y.1 x.2 y.2 hle' ctx hx
  exact (totalSafeIffNested _).mp
    ⟨{ le := fun x y => P.le (sys.score x.1) (sys.score y.1)
       refl := fun s => P.refl (sys.score s.1)
       trans := fun h1 h2 => P.trans h1 h2
       total := fun s t => P.total (sys.score s.1) (sys.score t.1) }, hSafe⟩

/-- **Soundness (`guardedScalarGuidesSafePolicy`):**
under `GuardedScalar sys`, (1) every observation fibre over `domain` has a common `SafeStep` action
(`Observation.Response.sharedIffCommon`), and (2) any finite-menu selector `π : O → A` (constructed
zero-axiom without classical choice whenever `states` covers `domain` and `menu` covers actions,
or supplied as a common selector) drives `sys.init` inside a live `Persistence.ViabilityKernel`
across ALL covered contexts `c : Ctx`. -/
theorem guardedScalarGuidesSafePolicy {S : Type u} {A : Type v} {Ctx : Type w}
    {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) (gs : GuardedScalar sys) :
    (∀ o, (∃ s, sys.domain s ∧ sys.obs s = o) →
      ∃ a, Response.Common sys.domain sys.obs (SafeStep sys) o a) ∧
    (Response.Shared sys.domain sys.obs (SafeStep sys) ↔
      ∃ π : O → A, ∀ o, Response.Common sys.domain sys.obs (SafeStep sys) o (π o)) ∧
    (∀ π : O → A,
      (∀ o, (∃ s, sys.domain s ∧ sys.obs s = o) →
        Response.Common sys.domain sys.obs (SafeStep sys) o (π o)) →
      let polProc := policyProcess sys.step (fun s => π (sys.obs s))
      ViabilityKernel polProc (fun s => ∀ c, sys.live c s) sys.init ∧
      (∀ c, ViabilityKernel polProc (sys.live c) sys.init) ∧
      (∀ s, Reach polProc sys.init s → sys.domain s ∧ CanStep polProc s)) := by
  have hCommon : ∀ o, (∃ s, sys.domain s ∧ sys.obs s = o) →
      ∃ a, Response.Common sys.domain sys.obs (SafeStep sys) o a := by
    intro o ⟨s, hs, hObs⟩
    obtain ⟨a, ha⟩ := gs.executableOk s hs
    refine ⟨a, ?_⟩
    intro t _ hOt
    exact (gs.readableOk s t (hObs.trans hOt.symm)).2 a |>.mp ha
  refine ⟨hCommon, Response.sharedIffCommon sys.domain sys.obs (SafeStep sys), ?_⟩
  intro π hSel
  let polProc := policyProcess sys.step (fun s => π (sys.obs s))
  let K : S → Prop := fun s => sys.domain s ∧ ∀ c, sys.live c s
  have hCert : ViabilityCert polProc (fun s => ∀ c, sys.live c s) K := by
    refine ⟨fun _ h => h.2, ?_⟩
    intro s _ t hStep hs
    have ht : t = sys.step s (π (sys.obs s)) := hStep
    rw [ht]
    have hSafe : SafeStep sys s (π (sys.obs s)) :=
      hSel (sys.obs s) ⟨s, hs.1, rfl⟩ s hs.1 rfl
    refine ⟨hSafe.2.1, ?_⟩
    intro c
    exact gs.orderSoundOk sys.ref (sys.step s (π (sys.obs s)))
      gs.domainOk.2.2.1 hSafe.2.1 hSafe.2.2 c (gs.domainOk.2.2.2 c)
  have hInitK : K sys.init := ⟨gs.domainOk.1, gs.domainOk.2.1⟩
  have hDomCert : ViabilityCert polProc sys.domain K :=
    ⟨fun _ h => h.1, hCert.closed⟩
  have hKAll : ViabilityKernel polProc (fun s => ∀ c, sys.live c s) sys.init :=
    hCert.kernel hInitK
  refine ⟨hKAll, ?_, ?_⟩
  · intro c s hReach
    exact hKAll s hReach c
  · intro s hReach
    exact ⟨hDomCert.kernel hInitK s hReach, (), sys.step s (π (sys.obs s)), rfl⟩

private theorem localAllInCellMatchIff {S : Type u} {O : Type x} {A : Type v}
    (obs : S → O) (eqO : O → O → Bool) (hEqO : ∀ a b, eqO a b = true ↔ a = b)
    (safeb : S → A → Bool) (o : O) (a : A) :
    ∀ (states : List S),
      allInCellMatch obs eqO safeb states o a = true ↔
        ∀ s, s ∈ states → obs s = o → safeb s a = true
  | [] => ⟨fun _ _ hm _ => (nomatch hm), fun _ => rfl⟩
  | sh :: st => by
    dsimp only [allInCellMatch]
    cases hE : eqO (obs sh) o with
    | false =>
      constructor
      · intro h s hm ho
        cases hm with
        | head =>
          have hTrue := (hEqO (obs sh) o).mpr ho
          rw [hE] at hTrue
          exact False.elim (Bool.noConfusion hTrue)
        | tail _ htl =>
          exact ((localAllInCellMatchIff obs eqO hEqO safeb o a st).mp h) s htl ho
      · intro h
        exact (localAllInCellMatchIff obs eqO hEqO safeb o a st).mpr
          (fun s htl ho => h s (List.Mem.tail sh htl) ho)
    | true =>
      cases hB : safeb sh a with
      | false =>
        constructor
        · intro h; exact False.elim (Bool.noConfusion h)
        · intro h
          have hTrue := h sh (List.Mem.head st) ((hEqO (obs sh) o).mp hE)
          rw [hB] at hTrue
          exact False.elim (Bool.noConfusion hTrue)
      | true =>
        constructor
        · intro h s hm ho
          cases hm with
          | head => exact hB
          | tail _ htl =>
            exact ((localAllInCellMatchIff obs eqO hEqO safeb o a st).mp h) s htl ho
        · intro h
          exact (localAllInCellMatchIff obs eqO hEqO safeb o a st).mpr
            (fun s htl ho => h s (List.Mem.tail sh htl) ho)

private theorem localSelectFromMenuSound {S : Type u} {O : Type x} {A : Type v}
    (obs : S → O) (eqO : O → O → Bool) (hEqO : ∀ a b, eqO a b = true ↔ a = b)
    (safeb : S → A → Bool) (states : List S) (dflt : A) (o : O) :
    ∀ (ms : List A),
      (∃ x, x ∈ ms ∧ ∀ s, s ∈ states → obs s = o → safeb s x = true) →
      ∀ s, s ∈ states → obs s = o →
        safeb s (selectFromMenu obs eqO safeb states ms dflt o) = true
  | [], ⟨_, hM, _⟩ => nomatch hM
  | hd :: tl, hEx => by
    dsimp only [selectFromMenu]
    cases hMatch : allInCellMatch obs eqO safeb states o hd with
    | true =>
      exact (localAllInCellMatchIff obs eqO hEqO safeb o hd states).mp hMatch
    | false =>
      apply localSelectFromMenuSound obs eqO hEqO safeb states dflt o tl
      rcases hEx with ⟨x, hxMem, hxAll⟩
      cases hxMem with
      | head =>
        have hT := (localAllInCellMatchIff obs eqO hEqO safeb o hd states).mpr hxAll
        rw [hMatch] at hT
        exact False.elim (Bool.noConfusion hT)
      | tail _ htl =>
        exact ⟨x, htl, hxAll⟩

/-- Constructive finite-menu instantiation of `guardedScalarGuidesSafePolicy` using
`TimelyObservation.selectFromMenu` (zero classical choice!). -/
theorem guardedScalarFiniteMenuPolicy {S : Type u} {A : Type v} {Ctx : Type w}
    {O : Type x} {V : Type y}
    (sys : ScalarSystem S A Ctx O V) (gs : GuardedScalar sys)
    (states : List S) (hCover : ∀ s, sys.domain s ↔ s ∈ states)
    (menu : List A) (hMenu : ∀ s a, sys.domain s → SafeStep sys s a → a ∈ menu)
    (dflt : A)
    (eqO : O → O → Bool) (hEqO : ∀ a b, eqO a b = true ↔ a = b)
    (safeb : S → A → Bool) (hSafeb : ∀ s a, safeb s a = true ↔ SafeStep sys s a) :
    ∃ π : O → A,
      let polProc := policyProcess sys.step (fun s => π (sys.obs s))
      ViabilityKernel polProc (fun s => ∀ c, sys.live c s) sys.init := by
  let π := selectFromMenu sys.obs eqO safeb states menu dflt
  refine ⟨π, ?_⟩
  apply ((guardedScalarGuidesSafePolicy sys gs).2.2 π ?_).1
  intro o hOcc
  obtain ⟨a, haCommon⟩ := (guardedScalarGuidesSafePolicy sys gs).1 o hOcc
  obtain ⟨s₀, hs₀, ho₀⟩ := hOcc
  have ha₀ : SafeStep sys s₀ a := haCommon s₀ hs₀ ho₀
  have haMem : a ∈ menu := hMenu s₀ a hs₀ ha₀
  have haAll : ∀ s, s ∈ states → sys.obs s = o → safeb s a = true :=
    fun s hsMem hoS => (hSafeb s a).mpr (haCommon s ((hCover s).mpr hsMem) hoS)
  have hPicked := localSelectFromMenuSound sys.obs eqO hEqO safeb states dflt o menu ⟨a, haMem, haAll⟩
  intro s hs ho
  exact (hSafeb s (π o)).mp (hPicked s ((hCover s).mp hs) ho)

/-! ### True 4-Way Mutual Independence Countermodels -/

/-- States for `dropDomainBreaksSafety`. -/
inductive DomState : Type where
  | safeLow
  | safeHigh
  | outSafe
  | outBad

/-- System dropping ONLY Guard 1 (`Domain`): `Readable`, `OrderSound` (on non-trivial 2-state
domain `{safeLow, safeHigh}`), and `Executable` all hold, yet starting at out-of-domain `outSafe`
reaches `outBad` where liveness fails. -/
def dropDomainSys : ScalarSystem DomState Unit Unit DomState Nat where
  step s _ :=
    match s with
    | .safeLow => .safeHigh
    | .safeHigh => .safeHigh
    | .outSafe => .outBad
    | .outBad => .outBad
  obs := id
  allows _ _ := True
  domain s := s = .safeLow ∨ s = .safeHigh
  score s :=
    match s with
    | .safeLow => 1
    | .safeHigh => 2
    | .outSafe => 2
    | .outBad => 2
  leV := Nat.le
  live _ s :=
    match s with
    | .outBad => False
    | _ => True
  init := .outSafe
  ref := .safeHigh

/-- **Independence 1 (`dropDomainBreaksSafety`):**
`GSReadable ∧ GSOrderSound ∧ GSExecutable` all hold (with a 2-state non-trivial domain), ONLY
`GSDomain` fails, and execution breaks safety in 1 step. -/
theorem dropDomainBreaksSafety :
    GSReadable dropDomainSys ∧
    GSOrderSound dropDomainSys ∧
    GSExecutable dropDomainSys ∧
    ¬ GSDomain dropDomainSys ∧
    ¬ dropDomainSys.live () (dropDomainSys.step dropDomainSys.init ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s t hEq
    subst hEq
    exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  · intro x y _ hy _ _ _
    cases hy with
    | inl h => subst h; trivial
    | inr h => subst h; trivial
  · intro s hs
    cases hs with
    | inl h => subst h; exact ⟨(), trivial, Or.inr rfl, Nat.le_refl 2⟩
    | inr h => subst h; exact ⟨(), trivial, Or.inr rfl, Nat.le_refl 2⟩
  · intro hDom
    cases hDom.1 with
    | inl h => exact DomState.noConfusion h
    | inr h => exact DomState.noConfusion h
  · intro hLive; exact hLive

/-- States for `dropReadableBreaksSafety` (`Q5`-style aggregate merges two split states). -/
inductive ReadState : Type where
  | splitA
  | splitB
  | good
  | bad

/-- Two actions with opposite safe assignments on `splitA` vs `splitB`. -/
inductive ReadAct : Type where
  | actA
  | actB

/-- System dropping ONLY Guard 2 (`Readable`): `Domain`, global `OrderSound`, and `Executable`
all hold, yet `obs` merges `splitA` and `splitB` (hiding which bearer fails). -/
def dropReadableSys : ScalarSystem ReadState ReadAct Unit Nat Nat where
  step s a :=
    match s, a with
    | .splitA, .actA => .good
    | .splitA, .actB => .bad
    | .splitB, .actA => .bad
    | .splitB, .actB => .good
    | .good, _ => .good
    | .bad, _ => .bad
  obs s :=
    match s with
    | .splitA => 0
    | .splitB => 0
    | .good => 1
    | .bad => 2
  allows _ _ := True
  domain s := s ≠ .bad
  score s :=
    match s with
    | .bad => 0
    | .splitA => 1
    | .splitB => 1
    | .good => 2
  leV := Nat.le
  live _ s := s ≠ .bad
  init := .splitA
  ref := .good

/-- **Independence 2 (`dropReadableBreaksSafety`):**
`GSDomain ∧ GSOrderSound ∧ GSExecutable` all hold, ONLY `GSReadable` fails, NO policy
`π : Nat → ReadAct` keeps both `splitA` and `splitB` live, and `FiniteLog.splitPassesBad` forces
every sound Boolean alarm on `obs` to stay silent on the failing continuation. -/
theorem dropReadableBreaksSafety :
    GSDomain dropReadableSys ∧
    GSOrderSound dropReadableSys ∧
    GSExecutable dropReadableSys ∧
    ¬ GSReadable dropReadableSys ∧
    (∀ π : Nat → ReadAct,
      ¬ (dropReadableSys.live () (dropReadableSys.step .splitA (π (dropReadableSys.obs .splitA))) ∧
         dropReadableSys.live () (dropReadableSys.step .splitB (π (dropReadableSys.obs .splitB))))) ∧
    (∀ alarm : Nat → Bool,
      SoundAlarm (fun _ s => dropReadableSys.obs s)
        (fun s => s = .splitA ∨ s = .splitB)
        (fun s => dropReadableSys.live () (dropReadableSys.step s .actA)) 0 alarm →
      ∃ b, (b = ReadState.splitA ∨ b = ReadState.splitB) ∧
        ¬ dropReadableSys.live () (dropReadableSys.step b .actA) ∧
        alarm (dropReadableSys.obs b) = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun h => ReadState.noConfusion h, fun _ h => ReadState.noConfusion h,
           fun h => ReadState.noConfusion h, fun _ h => ReadState.noConfusion h⟩
  · intro x y _ _ hLe _ hx
    cases x <;> cases y <;> first
      | (exact absurd rfl hx)
      | (exact fun h => ReadState.noConfusion h)
      | (exact absurd hLe (Nat.not_succ_le_zero _))
  · intro s hs
    cases s with
    | splitA => exact ⟨.actA, trivial, fun h => ReadState.noConfusion h, Nat.le_refl 2⟩
    | splitB => exact ⟨.actB, trivial, fun h => ReadState.noConfusion h, Nat.le_refl 2⟩
    | good => exact ⟨.actA, trivial, fun h => ReadState.noConfusion h, Nat.le_refl 2⟩
    | bad => exact absurd rfl hs
  · intro hRead
    have hSafe := (hRead .splitA .splitB rfl).2 .actA
    have hBad : SafeStep dropReadableSys .splitB .actA :=
      hSafe.mp ⟨trivial, fun h => ReadState.noConfusion h, Nat.le_refl 2⟩
    exact hBad.2.1 rfl
  · intro π hBoth
    cases hAct : π 0 with
    | actA =>
      have hB : dropReadableSys.live () (dropReadableSys.step .splitB (π 0)) := hBoth.2
      rw [hAct] at hB
      exact hB rfl
    | actB =>
      have hA : dropReadableSys.live () (dropReadableSys.step .splitA (π 0)) := hBoth.1
      rw [hAct] at hA
      exact hA rfl
  · intro alarm hSound
    exact splitPassesBad
      (prefixOf := fun _ s => dropReadableSys.obs s)
      (D := fun s => s = .splitA ∨ s = .splitB)
      (Safe := fun s => dropReadableSys.live () (dropReadableSys.step s .actA))
      (T := 0)
      ⟨.splitA, .splitB, Or.inl rfl, Or.inr rfl, rfl,
       fun h => ReadState.noConfusion h,
       fun h => h rfl⟩
      alarm hSound

/-- States for `dropOrderSoundBreaksSafety` (Astra's counterexample: `score bad = 2 > 1 = score good`). -/
inductive OrdState : Type where
  | good
  | bad

/-- Actions for `dropOrderSoundBreaksSafety`. -/
inductive OrdAct : Type where
  | pickGood
  | pickBad

/-- System dropping ONLY Guard 3 (`OrderSound`): identity window, nested profiles, full domain
everywhere, ample executability — yet `score bad = 2 > 1 = score good`. -/
def dropOrderSoundSys : ScalarSystem OrdState OrdAct Unit OrdState Nat where
  step _ a :=
    match a with
    | .pickGood => .good
    | .pickBad => .bad
  obs := id
  allows _ _ := True
  domain _ := True
  score s :=
    match s with
    | .good => 1
    | .bad => 2
  leV := Nat.le
  live _ s := s = .good
  init := .good
  ref := .good

/-- **Independence 3 (`dropOrderSoundBreaksSafety`):**
`GSDomain ∧ GSReadable ∧ GSExecutable` AND `Composition.NestedProfiles` all hold, ONLY
`GSOrderSound` fails (`score bad = 2 > 1 = score good`), and choosing `.pickBad` passes `SafeStep`
everywhere yet destroys survival. -/
theorem dropOrderSoundBreaksSafety :
    GSDomain dropOrderSoundSys ∧
    GSReadable dropOrderSoundSys ∧
    GSExecutable dropOrderSoundSys ∧
    NestedProfiles dropOrderSoundSys.live ∧
    ¬ GSOrderSound dropOrderSoundSys ∧
    dropOrderSoundSys.score .good = 1 ∧
    dropOrderSoundSys.score .bad = 2 ∧
    SafeStep dropOrderSoundSys .good .pickBad ∧
    ¬ dropOrderSoundSys.live () (dropOrderSoundSys.step .good .pickBad) := by
  refine ⟨⟨trivial, fun _ => rfl, trivial, fun _ => rfl⟩, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro s t hEq; subst hEq; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  · intro _ _; exact ⟨.pickGood, trivial, trivial, Nat.le_refl 1⟩
  · intro s t
    cases s with
    | good =>
      cases t with
      | good => exact Or.inl (fun _ h => h)
      | bad => exact Or.inr (fun _ h => OrdState.noConfusion h)
    | bad => exact Or.inl (fun _ h => OrdState.noConfusion h)
  · intro hOrd
    have hBad : OrdState.bad = .good := hOrd .good .bad trivial trivial (Nat.le_succ 1) () rfl
    exact OrdState.noConfusion hBad
  · exact ⟨trivial, trivial, Nat.le_succ 1⟩
  · intro h; exact OrdState.noConfusion h

/-- States for `dropExecutableBreaksSafety`: `highSafe` is safe and highest-scoring, yet unreachable. -/
inductive ExecState : Type where
  | start
  | highSafe
  | deadEnd

/-- System dropping ONLY Guard 4 (`Executable`). -/
def dropExecutableSys : ScalarSystem ExecState Unit Unit ExecState Nat where
  step s _ :=
    match s with
    | .start => .deadEnd
    | .highSafe => .highSafe
    | .deadEnd => .deadEnd
  obs := id
  allows _ _ := True
  domain _ := True
  score s :=
    match s with
    | .deadEnd => 0
    | .start => 1
    | .highSafe => 2
  leV := Nat.le
  live _ s := s ≠ .deadEnd
  init := .start
  ref := .highSafe

/-- **Independence 4 (`dropExecutableBreaksSafety`):**
`GSDomain ∧ GSReadable ∧ GSOrderSound` all hold, ONLY `GSExecutable` fails (the safe high-score
target `highSafe` is unreachable from `start`), and every policy executed from `start` falls into
`deadEnd`. -/
theorem dropExecutableBreaksSafety :
    GSDomain dropExecutableSys ∧
    GSReadable dropExecutableSys ∧
    GSOrderSound dropExecutableSys ∧
    ¬ GSExecutable dropExecutableSys ∧
    (∀ π : ExecState → Unit,
      ¬ dropExecutableSys.live () (dropExecutableSys.step .start (π (dropExecutableSys.obs .start)))) := by
  refine ⟨⟨trivial, fun _ h => ExecState.noConfusion h,
           trivial, fun _ h => ExecState.noConfusion h⟩, ?_, ?_, ?_, ?_⟩
  · intro s t hEq; subst hEq; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  · intro x y _ _ hLe _ hx
    cases x <;> cases y <;> first
      | (exact absurd rfl hx)
      | (exact fun h => ExecState.noConfusion h)
      | (exact absurd hLe (Nat.not_succ_le_zero _))
  · intro hExec
    obtain ⟨_, _, _, hLe⟩ := hExec .start trivial
    exact Nat.not_le_of_gt (by decide : 0 < 2) hLe
  · intro _ hLive
    exact hLive rfl

/-! ### Non-Vacuous `独 ⊭`: Exchange Weights Are Not Entailed by Dynamics -/

/-- Exchange/unitization weights over two distinct consequence-bearers. -/
abbrev UnitWeight : Type := Nat × Nat

/-- Distinct consequence-bearers affected asymmetrically by the unitized decision. -/
inductive Bearer : Type where
  | bearerA
  | bearerB

/-- Competing real decisions at the unitization frontier. -/
inductive WeightChoice : Type where
  | actForA
  | actForB

/-- Physical outcome vector `(gainA, gainB)` of each action. -/
def choiceOutcome : WeightChoice → Nat × Nat
  | .actForA => (2, 0)
  | .actForB => (0, 2)

/-- Which bearer survives (does not bear the loss) under each action. -/
def bearerSurvives (b : Bearer) (c : WeightChoice) : Bool :=
  match b, c with
  | .bearerA, .actForA => true
  | .bearerB, .actForB => true
  | _, _ => false

/-- Linear weighted scalar score induced by exchange weight `w = (wA, wB)`. -/
def weightedScore (w : UnitWeight) (out : Nat × Nat) : Nat :=
  w.1 * out.1 + w.2 * out.2

/-- Decision rule selecting the action maximizing `weightedScore w`. -/
def chooseByWeight (w : UnitWeight) : WeightChoice :=
  if weightedScore w (choiceOutcome .actForB) ≤ weightedScore w (choiceOutcome .actForA)
  then .actForA else .actForB

/-- Concrete rival exchange weight favoring `bearerA` (calibrated total `2 + 1 = 3`). -/
def weightFavorA : UnitWeight := (2, 1)

/-- Concrete rival exchange weight favoring `bearerB` (calibrated total `1 + 2 = 3`). -/
def weightFavorB : UnitWeight := (1, 2)

/-- Physical dynamics & calibration record independent of the evaluative exchange weight `w`. -/
def unitizationDynamicsLaw (calibTotal : Nat) (_w : UnitWeight) : Prop :=
  choiceOutcome .actForA = (2, 0) ∧
  choiceOutcome .actForB = (0, 2) ∧
  (choiceOutcome .actForA).1 + (choiceOutcome .actForA).2 = calibTotal ∧
  (choiceOutcome .actForB).1 + (choiceOutcome .actForB).2 = calibTotal ∧
  1 ≤ calibTotal

/-- **Non-Vacuous `独 ⊭` (`unitizationWeightNotEntailed`):**
both exchange weights `weightFavorA = (2, 1)` and `weightFavorB = (1, 2)` satisfy the physical
dynamics, identical calibration totals (`w.1 + w.2 = 3`), and positive survival floors — yet they
select **opposite actions** (`actForA` vs `actForB`) with **explicitly distinct
consequence-bearers** (`bearerA` vs `bearerB`). Directly instantiating
`Boundaries.ParamIndep.notEntails`, no weight-independent dynamics law entails either choice. -/
theorem unitizationWeightNotEntailed :
    let TargetA : UnitWeight → Prop := fun w => bearerSurvives .bearerA (chooseByWeight w) = true
    let TargetB : UnitWeight → Prop := fun w => bearerSurvives .bearerB (chooseByWeight w) = true
    unitizationDynamicsLaw 2 weightFavorA ∧
    unitizationDynamicsLaw 2 weightFavorB ∧
    weightFavorA.1 + weightFavorA.2 = 3 ∧
    weightFavorB.1 + weightFavorB.2 = 3 ∧
    chooseByWeight weightFavorA = .actForA ∧
    chooseByWeight weightFavorB = .actForB ∧
    chooseByWeight weightFavorA ≠ chooseByWeight weightFavorB ∧
    bearerSurvives .bearerA (chooseByWeight weightFavorA) = true ∧
    bearerSurvives .bearerB (chooseByWeight weightFavorA) = false ∧
    bearerSurvives .bearerB (chooseByWeight weightFavorB) = true ∧
    bearerSurvives .bearerA (chooseByWeight weightFavorB) = false ∧
    ¬ (∀ d w, unitizationDynamicsLaw d w → TargetA w) ∧
    ¬ (∀ d w, unitizationDynamicsLaw d w → TargetB w) := by
  have hInd : ParamIndep unitizationDynamicsLaw :=
    paramIndepOfDynamics _
  have hDynA : unitizationDynamicsLaw 2 weightFavorA := ⟨rfl, rfl, rfl, rfl, by decide⟩
  have hDynB : unitizationDynamicsLaw 2 weightFavorB := ⟨rfl, rfl, rfl, rfl, by decide⟩
  have hNoA : ¬ (∀ d w, unitizationDynamicsLaw d w →
      bearerSurvives .bearerA (chooseByWeight w) = true) :=
    fun hEnt =>
      hInd.notEntails hEnt (v₀ := weightFavorB) Bool.noConfusion (d := 2) (v := weightFavorA) hDynA
  have hNoB : ¬ (∀ d w, unitizationDynamicsLaw d w →
      bearerSurvives .bearerB (chooseByWeight w) = true) :=
    fun hEnt =>
      hInd.notEntails hEnt (v₀ := weightFavorA) Bool.noConfusion (d := 2) (v := weightFavorB) hDynB
  exact ⟨hDynA, hDynB, rfl, rfl, rfl, rfl,
    fun h => WeightChoice.noConfusion h,
    rfl, rfl, rfl, rfl, hNoA, hNoB⟩

/-- Concrete `ScalarSystem` certifying `totalCount` on `phase1Domain` under `GuardedScalar`.
Note the honest observation requirement: `obs` exposes both `totalCount s` AND the Phase-1
domain-validity bit `decide (phase1Domain s)` (so `GSReadable` holds explicitly). Actions are
restricted to `{.harvest, .conserve}` on `phase1Domain`. -/
def phase1ScalarSys : ScalarSystem ItemState ItemAction Unit (Nat × Bool) Nat where
  step := itemNext
  obs s :=
    (totalCount s,
      (s.juvenile == 0) && decide (1 ≤ s.breeding) && decide (itemFloor ≤ s.reserve) && s.alive)
  allows s a := phase1Domain s ∧ (a = .harvest ∨ a = .conserve)
  domain := phase1Domain
  score := totalCount
  leV := Nat.le
  live _ s := itemGuard s
  init := { breeding := 1, juvenile := 0, reserve := 4, deadline := 3, probed := false, alive := true }
  ref := { breeding := 1, juvenile := 0, reserve := 4, deadline := 3, probed := false, alive := true }

private theorem natBeqZeroTrue (n : Nat) : (n == 0) = true ↔ n = 0 :=
  match n with
  | 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ + 1 => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩

private theorem boolAndEqTrue {a b : Bool} : (a && b) = true → a = true ∧ b = true :=
  match a, b with
  | true, true => fun _ => ⟨rfl, rfl⟩
  | true, false => fun h => Bool.noConfusion h
  | false, _ => fun h => Bool.noConfusion h

private theorem decideLeTrueIff (a b : Nat) : decide (a ≤ b) = true ↔ a ≤ b := by
  dsimp only [decide]
  cases Nat.decLe a b with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse hn => exact ⟨fun h => Bool.noConfusion h, fun h => absurd h hn⟩

private theorem phase1DomainBoolIff (s : ItemState) :
    ((s.juvenile == 0) && decide (1 ≤ s.breeding) && decide (itemFloor ≤ s.reserve) && s.alive) = true ↔
      phase1Domain s := by
  dsimp only [phase1Domain]
  constructor
  · intro h
    have ⟨h123, ha⟩ := boolAndEqTrue h
    have ⟨h12, hr⟩ := boolAndEqTrue h123
    have ⟨hj, hb⟩ := boolAndEqTrue h12
    exact ⟨(natBeqZeroTrue s.juvenile).mp hj,
           (decideLeTrueIff 1 s.breeding).mp hb,
           (decideLeTrueIff itemFloor s.reserve).mp hr,
           ha⟩
  · intro ⟨hj, hb, hr, ha⟩
    have hjB : (s.juvenile == 0) = true := (natBeqZeroTrue s.juvenile).mpr hj
    have hbB : decide (1 ≤ s.breeding) = true := (decideLeTrueIff 1 s.breeding).mpr hb
    have hrB : decide (itemFloor ≤ s.reserve) = true := (decideLeTrueIff itemFloor s.reserve).mpr hr
    rw [hjB, hbB, hrB, ha]
    rfl

private theorem phase1SafeStepIff (s : ItemState) (a : ItemAction) :
    SafeStep phase1ScalarSys s a ↔
      phase1Domain s ∧ ((a = .harvest ∧ 2 ≤ totalCount s) ∨ (a = .conserve ∧ totalCount s < 2)) := by
  dsimp only [SafeStep, phase1ScalarSys]
  constructor
  · intro ⟨⟨hs, ha⟩, hPostDom, _⟩
    refine ⟨hs, ?_⟩
    have hTot : totalCount s = s.breeding := by
      dsimp only [totalCount]; rw [hs.1, Nat.add_zero]
    cases ha with
    | inl hH =>
      subst hH
      left
      refine ⟨rfl, ?_⟩
      dsimp only [itemNext] at hPostDom
      rw [hs.2.2.2] at hPostDom
      dsimp only [Bool.not] at hPostDom
      rw [if_neg Bool.false_ne_true] at hPostDom
      cases Nat.decLe 2 s.breeding with
      | isTrue hGe2 => rw [hTot]; exact hGe2
      | isFalse hLt2 =>
        rw [if_neg hLt2] at hPostDom
        exact False.elim (Bool.noConfusion hPostDom.2.2.2)
    | inr hC =>
      subst hC
      right
      refine ⟨rfl, ?_⟩
      dsimp only [itemNext] at hPostDom
      rw [hs.2.2.2] at hPostDom
      dsimp only [Bool.not] at hPostDom
      rw [if_neg Bool.false_ne_true] at hPostDom
      cases Nat.decLe 2 s.breeding with
      | isTrue hGe2 =>
        rw [if_pos hGe2] at hPostDom
        exact False.elim (Bool.noConfusion hPostDom.2.2.2)
      | isFalse hLt2 =>
        rw [hTot]
        exact Nat.lt_of_not_ge hLt2
  · intro ⟨hs, hCase⟩
    have hTot : totalCount s = s.breeding := by
      dsimp only [totalCount]; rw [hs.1, Nat.add_zero]
    cases hCase with
    | inl hL =>
      have hH := hL.1
      have hGe2 := hL.2
      subst hH
      have hGe2B : 2 ≤ s.breeding := by rwa [← hTot]
      have hStepEq : itemNext s .harvest = s := by
        dsimp only [itemNext]
        rw [hs.2.2.2]; dsimp only [Bool.not]
        rw [if_neg Bool.false_ne_true, if_pos hGe2B]
      refine ⟨⟨hs, Or.inl rfl⟩, ?_, ?_⟩
      · rw [hStepEq]; exact hs
      · rw [hStepEq, hTot]; exact Nat.le_trans (by decide : 1 ≤ 2) hGe2B
    | inr hR =>
      have hC := hR.1
      have hLt2 := hR.2
      subst hC
      have hNotGe2 : ¬ 2 ≤ s.breeding := by
        rw [← hTot]; exact Nat.not_le_of_gt hLt2
      have hStepEq : itemNext s .conserve = { s with breeding := 2, juvenile := 0 } := by
        dsimp only [itemNext]
        rw [hs.2.2.2]; dsimp only [Bool.not]
        rw [if_neg Bool.false_ne_true, if_neg hNotGe2, if_pos hs.2.1]
      refine ⟨⟨hs, Or.inr rfl⟩, ?_, ?_⟩
      · rw [hStepEq]; exact ⟨rfl, Nat.le_succ 1, hs.2.2.1, hs.2.2.2⟩
      · rw [hStepEq]; dsimp only [totalCount]; exact (by decide : 1 ≤ 2)

/-- **Concrete Guard Certificate (`phase1ScalarSysGuarded`):**
instantiates `GuardedScalar` on the actual Phase-1 `ItemState` lifecycle with `score := totalCount`,
proving all four guards (`GSDomain`, `GSReadable`, `GSOrderSound`, `GSExecutable`). -/
theorem phase1ScalarSysGuarded : GuardedScalar phase1ScalarSys where
  domainOk := ⟨⟨rfl, Nat.le_refl 1, by decide, rfl⟩, fun _ => ⟨rfl, by decide⟩,
               ⟨rfl, Nat.le_refl 1, by decide, rfl⟩, fun _ => ⟨rfl, by decide⟩⟩
  readableOk := by
    intro s t hObs
    have hCount : totalCount s = totalCount t := congrArg Prod.fst hObs
    have hDomB : ((s.juvenile == 0) && decide (1 ≤ s.breeding) && decide (itemFloor ≤ s.reserve) && s.alive) =
        ((t.juvenile == 0) && decide (1 ≤ t.breeding) && decide (itemFloor ≤ t.reserve) && t.alive) :=
      congrArg Prod.snd hObs
    have hDom : phase1Domain s ↔ phase1Domain t :=
      ⟨fun hs => (phase1DomainBoolIff t).mp (hDomB.symm.trans ((phase1DomainBoolIff s).mpr hs)),
       fun ht => (phase1DomainBoolIff s).mp (hDomB.trans ((phase1DomainBoolIff t).mpr ht))⟩
    refine ⟨hDom, fun a =>
      ⟨fun hS =>
        let ⟨hs, hA⟩ := (phase1SafeStepIff s a).mp hS
        (phase1SafeStepIff t a).mpr ⟨hDom.mp hs, hCount ▸ hA⟩,
       fun hT =>
        let ⟨ht, hA⟩ := (phase1SafeStepIff t a).mp hT
        (phase1SafeStepIff s a).mpr ⟨hDom.mpr ht, hCount.symm ▸ hA⟩⟩⟩
  orderSoundOk := fun _ _ _ hy _ _ _ => ⟨hy.2.2.2, hy.2.2.1⟩
  executableOk := by
    intro s hs
    cases Nat.decLe 2 (totalCount s) with
    | isTrue hGe2 =>
      exact ⟨.harvest, (phase1SafeStepIff s .harvest).mpr ⟨hs, Or.inl ⟨rfl, hGe2⟩⟩⟩
    | isFalse hNotGe2 =>
      exact ⟨.conserve, (phase1SafeStepIff s .conserve).mpr ⟨hs, Or.inr ⟨rfl, Nat.lt_of_not_ge hNotGe2⟩⟩⟩

end GuardedScalars

/-! ## §4. Projection-Level `Stock` Convergence Bridge (`NumberGenesis` + `UnitFormation`) -/

section StockConvergence

/-- Heterogeneous branching-tree stock state wrapping `NumberGenesis.Stock NumberGenesis.TreeTag`
for both mature and juvenile cohorts alongside physical reserve, deadline, probe flag, and liveness. -/
structure StockItemState : Type where
  mature   : NumberGenesis.Stock NumberGenesis.TreeTag
  juvenile : NumberGenesis.Stock NumberGenesis.TreeTag
  reserve  : Nat
  deadline : Nat
  probed   : Bool
  alive    : Bool

/-- Exact count of a `NumberGenesis.Stock`, derived via the post-hoc `natInitialUnfolding` fold
(never bypassing `NumberGenesis.stockToN`). -/
def stockCount {Tag : Type} (s : NumberGenesis.Stock Tag) : Nat :=
  NumberGenesis.stockToN NumberGenesis.natInitialUnfolding s

/-- Combined scalar count computed directly from the joined heterogeneous tree `stockJoin`. -/
def stockTotalCount (st : StockItemState) : Nat :=
  stockCount (NumberGenesis.stockJoin st.mature st.juvenile)

/-- Projection from the heterogeneous branching-tree state into `ItemState`. -/
def toItemState (st : StockItemState) : ItemState :=
  { breeding := stockCount st.mature
    juvenile := stockCount st.juvenile
    reserve  := st.reserve
    deadline := st.deadline
    probed   := st.probed
    alive    := st.alive }

/-- Post-hoc adapter equivalence: `natInitialUnfolding.add` equals `Nat.add`. -/
private theorem natInitialUnfolding_add (a b : Nat) :
    NumberGenesis.natInitialUnfolding.add a b = a + b :=
  Nat.rec (motive := fun k => NumberGenesis.natInitialUnfolding.add a k = a + k)
    rfl
    (fun _ ih => congrArg Nat.succ ih)
    b

/-- Exactness bridge: joining mature and juvenile trees before counting equals `totalCount`
on the projected `ItemState` (direct consequence of `NumberGenesis.stockToNJoin`). -/
theorem stockTotalCount_eq_totalCount (st : StockItemState) :
    stockTotalCount st = totalCount (toItemState st) :=
  (NumberGenesis.stockToNJoin NumberGenesis.natInitialUnfolding st.mature st.juvenile).trans
    (natInitialUnfolding_add (stockCount st.mature) (stockCount st.juvenile))

/-- Behavioral equivalence under `NumberGenesis.stockSys` agrees exactly with `stockCount`. -/
theorem stockBehEq_iff_stockCount_eq (x y : NumberGenesis.Stock NumberGenesis.TreeTag) :
    NumberGenesis.BehEq NumberGenesis.stockSys x y ↔ stockCount x = stockCount y :=
  NumberGenesis.stockBehEqIffStockToNEq NumberGenesis.natInitialUnfolding x y

/-- Inductive equality of unlabeled branching shapes (completely erasing node tags). -/
def sameUnlabeledShape {Tag₁ Tag₂ : Type} :
    NumberGenesis.Stock Tag₁ → NumberGenesis.Stock Tag₂ → Prop
  | .empty, .empty => True
  | .node l₁ _ r₁, .node l₂ _ r₂ => sameUnlabeledShape l₁ l₂ ∧ sameUnlabeledShape r₁ r₂
  | _, _ => False

/-- Predicate witnessing genuinely forked root structure (both left and right subtrees non-empty). -/
def hasBothBranches {Tag : Type} : NumberGenesis.Stock Tag → Prop
  | .node l _ r => ¬ NumberGenesis.stockIsEmpty l ∧ ¬ NumberGenesis.stockIsEmpty r
  | .empty => False

/-- One-item left-attached tree (`stockCount = 1`). -/
def treeOne : NumberGenesis.Stock NumberGenesis.TreeTag :=
  NumberGenesis.stockAdd .leftAttach .empty

/-- Two-item base tree (`stockCount = 2`) used to construct genuinely distinct unlabeled shapes at
size 3 via `.rootRebalance` vs `.leftAttach`. -/
def treeTwoBase : NumberGenesis.Stock NumberGenesis.TreeTag :=
  NumberGenesis.stockAdd .rightAttach (NumberGenesis.stockAdd .leftAttach .empty)

/-- Three-item balanced tree (`stockCount = 3`, BOTH left and right subtrees non-empty). -/
def treeThreeBalanced : NumberGenesis.Stock NumberGenesis.TreeTag :=
  NumberGenesis.stockAdd .rootRebalance treeTwoBase

/-- Three-item left-skewed tree (`stockCount = 3`, right subtree empty — genuinely different
unlabeled shape from `treeThreeBalanced`). -/
def treeThreeLeft : NumberGenesis.Stock NumberGenesis.TreeTag :=
  NumberGenesis.stockAdd .leftAttach treeTwoBase

/-- Concrete healthy mature tree state (`toItemState = stateHealthy`). -/
def stHealthy : StockItemState :=
  { mature := treeTwoBase, juvenile := .empty, reserve := 4, deadline := 3, probed := false, alive := true }

/-- Concrete post-shift mixed tree state (`toItemState = stateMixed`, same total count `2`). -/
def stMixed : StockItemState :=
  { mature := treeOne, juvenile := treeOne, reserve := 4, deadline := 3, probed := false, alive := true }

/-- Concrete barren tree state (`toItemState = stateBarren`, same total count `2`, zero breeders). -/
def stBarren : StockItemState :=
  { mature := .empty, juvenile := treeTwoBase, reserve := 4, deadline := 3, probed := false, alive := true }

/-- **Projection-Level `Stock` Convergence Bridge (`stockUnifiedConvergenceBridge`):**
Connects `Dao.Core.Number.NumberGenesis` (`Stock TreeTag`, derived `SameUnit`, `stockToNJoin`) into
`Dao.Alignment.UnitFormation` (Phases 1–4) via the projection `toItemState`:
1. Under `stockSys`, `LocalOpLaws` derives `SameUnit`; `treeThreeBalanced` and `treeThreeLeft` have
   genuinely distinct *unlabeled* branching shapes (`hasBothBranches` vs `¬ hasBothBranches`,
   `¬ sameUnlabeledShape`) yet are `BehEq` (`stockCount = 3`), and mature `StockItemState`s
   (`st.juvenile = .empty`) project into live `ViabilityKernel`s under `safeInitialPolicy`.
2. On the externally expanded pair `{stHealthy, stMixed}`, `stockTotalCount` (computed via
   `stockJoin` + `stockToN`) equals `2` on both, no `stockTotalCount`-closed certificate on
   `StockItemState` separates mature viability (`agreeRefutesClosedCert`), and the *projected*
   `ItemState` pair admits no common `nonProbeOK` action or internal rewrite escape.
3. Probe-gated `itemChannel` satisfies `HandoffPostRecoverable` for the selected recovery protocol
   on `shiftedRange` and restores live `ViabilityKernel`, while `stBarren` (same `stockTotalCount = 2`,
   100% distinguished by `.probe`) remains unrecoverable on every finite `ItemState` trace.

Honest scope note: lifecycle transitions execute in `ItemState` after projection (`toItemState`),
not as a lifted transition system on `StockItemState`. Algebraic/source obstructions in
`Dao.Core.Number.ScaleObstructions` are independent results cross-referenced in the dossier rather than
bundled here. -/
theorem stockUnifiedConvergenceBridge :
    -- (1) Derived unitization, genuine unlabeled-shape inequality, & Phase-1 projected viability
    NumberGenesis.LocalOpLaws NumberGenesis.stockSys NumberGenesis.stockIsEmpty ∧
    NumberGenesis.SameUnit NumberGenesis.stockSys ∧
    hasBothBranches treeThreeBalanced ∧
    ¬ hasBothBranches treeThreeLeft ∧
    ¬ sameUnlabeledShape treeThreeBalanced treeThreeLeft ∧
    NumberGenesis.BehEq NumberGenesis.stockSys treeThreeBalanced treeThreeLeft ∧
    (∀ st : StockItemState,
      st.juvenile = .empty →
      1 ≤ stockCount st.mature →
      itemFloor ≤ st.reserve →
      st.alive = true →
      let polProc := policyProcess itemNext (fun x => safeInitialPolicy (totalCount x))
      stockTotalCount st = stockCount st.mature ∧
      ViabilityKernel polProc itemGuard (toItemState st)) ∧
    -- (2) Same exact tree count, tree-level certificate obstruction, & projected conflict/rewrite wall
    stockTotalCount stHealthy = 2 ∧
    stockTotalCount stMixed = 2 ∧
    stockTotalCount stHealthy = stockTotalCount stMixed ∧
    (∀ cert : StockItemState → Prop,
      Closed (fun x y => stockTotalCount x = stockTotalCount y) cert →
      ¬ ((∀ s, 2 ≤ stockCount s.mature → cert s) ∧ (∀ s, cert s → 2 ≤ stockCount s.mature))) ∧
    ¬ Response.Shared shiftedDomain totalCount nonProbeOK ∧
    (∀ {R : Type} (rewrite : Nat × Unit → Nat × Unit) (readout : Nat × Unit → R) (k : Nat),
      readout (iterMap rewrite k (stockTotalCount stHealthy, ())) =
      readout (iterMap rewrite k (stockTotalCount stMixed, ())) ∧
      ¬ Same itemNext
          (fun a' s =>
            (match a' with
             | ItemAction.harvest => decide (2 ≤ s.breeding)
             | ItemAction.conserve => decide (s.breeding < 2)
             | _ => false) = true)
          (toItemState stHealthy) (toItemState stMixed)) ∧
    -- (3) Probe-gated recovery protocol vs unrecoverable same-count barren state
    HandoffPostRecoverable itemChannel shiftedRange () .probe
      [.recoverMature, .recoverMixed] itemPostSpec ∧
    (let postH := itemNext (toItemState stHealthy) .probe
     let postM := itemNext (toItemState stMixed) .probe
     let postB := itemNext (toItemState stBarren) .probe
     let maintProc := policyProcess itemNext (fun _ => .maintain)
     probeReadout postH ≠ probeReadout postM ∧
     ViabilityKernel maintProc itemGuard (itemNext postH (if probeReadout postH then .recoverMature else .recoverMixed)) ∧
     ViabilityKernel maintProc itemGuard (itemNext postM (if probeReadout postM then .recoverMature else .recoverMixed)) ∧
     stockTotalCount stBarren = 2 ∧
     probeReadout postH ≠ probeReadout postB ∧
     (∀ a : ItemAction, ¬ TimelyOKPost itemPostSpec postB a) ∧
     (∀ (as : List ItemAction) (u : ItemState),
       Trace itemProcess postB as u → u.breeding = 0)) := by
  have hP1 := phase1SafeUnitizationViable
  have hP2 := shiftDestroysScalarPolicy
  have hP3 := costlyProbeRestoresClosedLoopViability
  have hP4 := identifiedYetUnrecoverableWitness
  refine ⟨NumberGenesis.stockSatisfiesLocalOpLaws, NumberGenesis.stockSameUnit,
    ⟨fun h => h, fun h => h⟩,
    fun h => h.2 trivial,
    fun h => h.2,
    ?_, ?_,
    rfl, rfl, rfl, ?_, hP2.2.2.2.1, ?_,
    hP3.2.2.2.1, ?_⟩
  · exact (stockBehEq_iff_stockCount_eq treeThreeBalanced treeThreeLeft).mpr rfl
  · intro st hJuv hMat hRes hAlive
    have hDom : phase1Domain (toItemState st) :=
      ⟨by change stockCount st.juvenile = 0; rw [hJuv]; rfl, hMat, hRes, hAlive⟩
    have hTot : stockTotalCount st = stockCount st.mature :=
      (stockTotalCount_eq_totalCount st).trans (hP1.1 (toItemState st) hDom)
    exact ⟨hTot, (hP1.2 (toItemState st) hDom).1⟩
  · intro cert hClosed
    exact (agreeRefutesClosedCert
      (Agree := fun x y : StockItemState => stockTotalCount x = stockTotalCount y)
      (PropU := fun s : StockItemState => 2 ≤ stockCount s.mature)
      (u₁ := stHealthy) (u₂ := stMixed)
      rfl (Nat.le_refl 2) (Nat.not_succ_le_self 1) cert hClosed).2.2
  · intro R rewrite readout k
    have hRw := scalarRewriteCannotHealUnitSplit rewrite readout k
    exact ⟨hRw.1, hRw.2.2.2.2.1⟩
  · refine ⟨hP3.2.2.1, ?_, ?_, rfl, hP4.2.2.2.2.2.1, hP4.2.2.2.2.2.2.1, hP4.2.2.2.2.2.2.2.1⟩
    · exact (hP3.2.2.2.2 stateHealthy (Or.inl rfl)).2.2.1
    · exact (hP3.2.2.2.2 stateMixed (Or.inr rfl)).2.2.1

end StockConvergence

end Dao.Alignment.UnitFormation
