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
import Dao.Alignment.Theory.TimelyObservation
import Dao.Alignment.Theory.DistinctionGenesis


set_option autoImplicit false
set_option genInjectivity false

/-!
# Rival mechanisms with one trace, and when a count is not enough

**Main theorem.** `scalarRewriteCannotHealUnitSplit`: No rewrite and readout acting on the scalar count alone can repair the split once the hidden distinction matters.

(`Dao.Alignment.Theory.UnitFormation`)

**Proved inside this model:**
§1 anti-`过家家` rival-mechanism intervention wall and step-tagging projection wall;
§2 worked cases on one item process: a count that is enough, an added state where it is not, a
probe followed by a chosen recovery protocol, and cases where recovery fails. The added state is
imposed from outside; no step of the process reaches it. **Zero `NumberGenesis` import.**

**External assumptions & scope:**
Discrete finite-state process model; does not derive physical costs or empirical transition laws.

**Contract:** `Init`-only.
-/

namespace Dao.Alignment.Theory.UnitFormation

open Dao.Core.Kernel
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
open Dao.Alignment.Theory.TimelyObservation
open Dao.Alignment.Theory.DistinctionGenesis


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
projected traces AND leaves memoryless-policy `Fixpoint.ViabilityKernel` completely unchanged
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

/-! ## §2. One item process: a count that is enough, then not enough, and a given repair -/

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
`Fixpoint.ViabilityKernel` (`CanStep` + `itemGuard` forever). -/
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
      | .probe => false
      | .recoverMature => false
      | .recoverMixed => false
      | .maintain => false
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
      | .probe => false
      | .recoverMature => false
      | .recoverMixed => false
      | .maintain => false)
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
    | .harvest => false
    | .conserve => false
    | .recoverMature => false
    | .recoverMixed => false
    | .maintain => false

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
live `Fixpoint.ViabilityKernel` (`itemGuard` + `CanStep` forever).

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


end Dao.Alignment.Theory.UnitFormation
