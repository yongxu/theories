import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Handoff
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Core.Models.LandedCatch
import Dao.Core.Extensions.SituatedProjection
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Theory.VortexAndRepair
import Dao.Alignment.Theory.TimelyObservation
import Dao.Alignment.Theory.CompoundingLockIn
import Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget
import Dao.Alignment.Theory.CompatBoundary.OnlineArrival

set_option genInjectivity false

/-!
# Links between compatibility, repair, and budgeted expansion

This module connects `CompatCore` (Half I: `H_b^due`, `L_all → L_adv → ¬ V`, `F_k^obs`, `W_R`, `Rect_q`)
and `VortexAndRepair` (Half II: `BurdenDynamics` / `WriteClosure` / `AirGapCut`, `B_n`,
`uniformStoppingIff`, `BestSafeShock`), bridges `SituatedProjection` into `BoundarySystem`, and
formalizes budget-conserved open expansion and scarcity tragedy under explicit finite budgets:

**Main theorem.** `persistentCompatReductions`: proves `W_∅ ↔ V^obs`, antitonicity in required
rights (`R₁ ⊆ R₂ → W_{R₂} → W_{R₁}`), and `W_O ↔ F_∞^obs` under ordinary-enabled fallback.

**Main theorem.** `voluntaryRepairRestoresCompatibility`: derives `G ⊆ W_R` internally from
`AirGapCut`, guard, nonblocking, and `R`-closure, and contrasts repaired and sham 2-channel systems.

**Main theorem.** `uniformStoppingCompatibilityIff`: equates persistent compatibility across
occupied round-0 fibers with `uniformStoppingIff`, alongside the `LandedCatch` shock-plant and
realizable stopping-vector characterizations.

**Main theorem.** `boundarySystemOfMonistProjectionPreserves`: projects a `MonistWorld` with an
inhabited `BearerWitness` into a valid `BoundarySystem` preserving the guard, transitions, `Viable`,
and `Avoidable`.

entail which bearer bears an irreversible loss.

1. **`persistentCompatReductions`**: `W_∅ ↔ V^obs`, rights antitone `R₁ ⊆ R₂ → W_{R₂} → W_{R₁}`,
   and `W_O ↔ F_∞^obs` under ordinary-enabled fallback.
2. **`ChannelBridge`** (the cut duality is `DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`):
   explicit extensional `RangeEq` transport between `Handoff.observed` and `CompatCore.ObsNext`,
   and physical burden adapter into `VortexAndRepair.BurdenDynamics`.
3. **`requiredTraceRefutesCompatibility` & `unavoidableLossRefutesCompatibility`**: finite required-`R`
   breach traces (`V^obs \ W_R` via `withdraw`) and conjunctive `(¬ V^obs ∧ ¬ W_R)` obstructions
   via both physical `LosingAdv` contagion and observation-level `ObsLosingAdv` on `Range S`.
4. **`voluntaryRepairRestoresCompatibility` & strictly matched 2-channel counterfactual**: internal
   derivation of `G ⊆ W_R` from `AirGapCut`, guard, nonblocking, and `R`-closure (without assuming
   `G ⊆ W_R`), plus a strictly matched 2-channel system (`X` vs `X_sham` differing only on
   feedback edge `E(i,j)`) proving `X ∈ V^obs \ W_R ∧ B_1^{W_R}(X) ∧ ¬ B_1^{W_R}(X_sham)`.
5. **`uniformStoppingCompatibilityIff` & `realizableStoppingVectorIff`**: constructive equivalence on
   occupied round-0 fibers (`∀ o₀, (∃ w, h w 0 = o₀) → W_{R_ℓ}(X₀(o₀)) ↔ uniformStoppingIff`),
   `LandedCatch` shock-plant instantiation (`B(w) ≥ 3 + d`), coupled `RealizableStoppingVector`
   characterization, and conservation slack collapse (`s*_fine = 0`).
6. **`shockMovesDecisionBeforeSurvey`**: maps `BestSafeShock` (`B ∈ {4, 7}`, `H = 4`, `surveyAt 1`,
   `d = 0` vs `d = 1`) through the `W_{R_ℓ}` adapter showing `W_{R_{(1,4)}}(X₀)` at `d = 0` and
   collapse `4 → 0` for any `ℓ(large) ≥ 1` at `d = 1`.
7. **`erosionRefutesTimelyCorrection`**: connects `CompoundingLockIn.bearerRevisionDeadline` directly
   into `TimelyObservation.agencyShortfallRefutesCorrection` under full strict hypotheses.
-/

namespace Dao.Alignment.Theory.CompatBoundary

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Handoff
open Dao.Core.Models.LandedCatch
open Dao.Core.Models.LandedCatch.State
open Dao.Core.Models.LandedCatch.Act
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Theory.VortexAndRepair
open Dao.Alignment.Theory.TimelyObservation
open Dao.Alignment.Theory.CompoundingLockIn

universe u v w x y

/-! ## 1. `W_R` Reductions (`persistentCompatReductions`) -/

section PersistentCompatReductions

variable {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}

/-- When required rights are empty (`R = ∅`), dynamic persistent compatibility reduces
constructively to observational viability: `W_∅ ↔ V^obs`. -/
theorem persistentCompatEmptyRightsIffObsViable
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S) :
    PersistentCompat sys ch (fun _ _ => False) X ↔ obsViable sys ch X :=
  ⟨persistentCompatSubsetObsViable sys ch (fun _ _ => False),
   gfpMono (fun _ _ ⟨hFloor, hEx⟩ => ⟨hFloor, hEx, fun _ hFalse => False.elim hFalse⟩) X⟩

/-- Antitonicity of `W_R` in the required-rights predicate: adding required rights shrinks
the persistent compatibility kernel (`R₁ ⊆ R₂ → W_{R₂} → W_{R₁}`). -/
theorem persistentCompatRightsAntitone
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {R₁ R₂ : Range S → Act → Prop}
    (hSub : ∀ Y a, R₁ Y a → R₂ Y a) {X : Range S}
    (hW : PersistentCompat sys ch R₂ X) :
    PersistentCompat sys ch R₁ X :=
  gfpMono (fun _ _ ⟨hFloor, hEx, hAll⟩ => ⟨hFloor, hEx, fun a hR1 => hAll a (hSub _ a hR1)⟩) X hW

/-- Under ordinary-enabled fallback across every observationally viable cell, taking `R` to be
the frozen ordinary menu `O = frozenMenu sys` recovers `F_∞^obs`: `W_O ↔ F_∞^obs`. -/
theorem persistentCompatOrdinaryMenuIffFreeForever
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (hFallback : ∀ Y, obsViable sys ch Y → ∃ a, frozenMenu sys Y a)
    (X : Range S) :
    PersistentCompat sys ch (frozenMenu sys) X ↔ obsFreeForever sys ch X := by
  constructor
  · intro hW
    refine gfpGreatest (K := PersistentCompat sys ch (frozenMenu sys)) (fun Y hY => ?_) X hW
    refine ⟨persistentCompatSubsetObsViable sys ch (frozenMenu sys) hY, fun a hOrd => ?_⟩
    exact (gfpPostfixed (persistentCompatOpMono sys ch (frozenMenu sys)) Y hY).2.2 a hOrd
  · intro hInf
    refine gfpGreatest (K := obsFreeForever sys ch) (fun Y hY => ?_) X hInf
    have hStep := gfpPostfixed (obsFreedomOpMono sys ch) Y hY
    have hFloor := (gfpPostfixed (obsViableOpMono sys ch) Y hStep.1).1
    obtain ⟨a, hOrd⟩ := hFallback Y hStep.1
    exact ⟨hFloor, ⟨a, hStep.2 a hOrd⟩, hStep.2⟩

/-- Unified Half I reduction bundle (`W_∅ ↔ V^obs`, rights antitone, and `W_O ↔ F_∞^obs`). -/
theorem persistentCompatReductions
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (hFallback : ∀ Y, obsViable sys ch Y → ∃ a, frozenMenu sys Y a) :
    (∀ X, PersistentCompat sys ch (fun _ _ => False) X ↔ obsViable sys ch X) ∧
    (∀ (R₁ R₂ : Range S → Act → Prop),
      (∀ Y a, R₁ Y a → R₂ Y a) →
      ∀ X, PersistentCompat sys ch R₂ X → PersistentCompat sys ch R₁ X) ∧
    (∀ X, PersistentCompat sys ch (frozenMenu sys) X ↔ obsFreeForever sys ch X) :=
  ⟨persistentCompatEmptyRightsIffObsViable sys ch,
   fun _ _ hSub _ hW => persistentCompatRightsAntitone sys ch hSub hW,
   persistentCompatOrdinaryMenuIffFreeForever sys ch hFallback⟩

end PersistentCompatReductions

/-! ## 2. `Handoff` Extensional Transport & `ChannelBridge` -/

section ChannelBridgeAndTransport

/-- Extensional equivalence on `Handoff.Range S` (without `propext` or `funext`). -/
def RangeEq {S : Type u} (X Y : Range S) : Prop :=
  ∀ s, X.mem s ↔ Y.mem s

theorem rangeEqRefl {S : Type u} (X : Range S) : RangeEq X X :=
  fun _ => Iff.rfl

theorem rangeEqSymm {S : Type u} {X Y : Range S} (h : RangeEq X Y) : RangeEq Y X :=
  fun s => (h s).symm

theorem rangeEqTrans {S : Type u} {X Y Z : Range S}
    (h1 : RangeEq X Y) (h2 : RangeEq Y Z) : RangeEq X Z :=
  fun s => (h1 s).trans (h2 s)

/-- Extensional rights predicate predicate: respects `RangeEq`. -/
def RightsExtensional {S : Type u} {Act : Type v} (R : Range S → Act → Prop) : Prop :=
  ∀ X Y a, RangeEq X Y → (R X a ↔ R Y a)

section ExtensionalPreservation

variable {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}

theorem commonEnabledRangeEq (sys : BoundarySystem S Act I B) {X Y : Range S}
    (hEq : RangeEq X Y) (a : Act) :
    commonEnabled sys X a ↔ commonEnabled sys Y a :=
  ⟨fun h s hs => h s ((hEq s).mpr hs), fun h s hs => h s ((hEq s).mp hs)⟩

theorem obsFloorRangeEq (sys : BoundarySystem S Act I B) {X Y : Range S}
    (hEq : RangeEq X Y) :
    ObsFloor sys X ↔ ObsFloor sys Y :=
  ⟨fun h s hs => h s ((hEq s).mpr hs), fun h s hs => h s ((hEq s).mp hs)⟩

theorem obsNextRangeEq (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {X₁ X₂ Y₁ Y₂ : Range S} (hX : RangeEq X₁ X₂) (hY : RangeEq Y₁ Y₂) (a : Act) :
    ObsNext sys ch X₁ a Y₁ ↔ ObsNext sys ch X₂ a Y₂ := by
  constructor
  · rintro ⟨hComm, o, hMem⟩
    refine ⟨(commonEnabledRangeEq sys hX a).mp hComm, o, fun t => ?_⟩
    refine (hY t).symm.trans ((hMem t).trans ?_)
    exact ⟨fun ⟨s, hs, hSt, hRep⟩ => ⟨s, (hX s).mp hs, hSt, hRep⟩,
           fun ⟨s, hs, hSt, hRep⟩ => ⟨s, (hX s).mpr hs, hSt, hRep⟩⟩
  · rintro ⟨hComm, o, hMem⟩
    refine ⟨(commonEnabledRangeEq sys hX a).mpr hComm, o, fun t => ?_⟩
    refine (hY t).trans ((hMem t).trans ?_)
    exact ⟨fun ⟨s, hs, hSt, hRep⟩ => ⟨s, (hX s).mpr hs, hSt, hRep⟩,
           fun ⟨s, hs, hSt, hRep⟩ => ⟨s, (hX s).mp hs, hSt, hRep⟩⟩

theorem obsPreservesRangeEq (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (Z : Range S → Prop)
    {X Y : Range S} (hEq : RangeEq X Y) (a : Act) :
    obsPreserves sys ch Z X a ↔ obsPreserves sys ch Z Y a := by
  constructor
  · rintro ⟨hComm, hNext⟩
    refine ⟨(commonEnabledRangeEq sys hEq a).mp hComm, fun W hObs => ?_⟩
    exact hNext W ((obsNextRangeEq sys ch (rangeEqSymm hEq) (rangeEqRefl W) a).mp hObs)
  · rintro ⟨hComm, hNext⟩
    refine ⟨(commonEnabledRangeEq sys hEq a).mpr hComm, fun W hObs => ?_⟩
    exact hNext W ((obsNextRangeEq sys ch hEq (rangeEqRefl W) a).mp hObs)

theorem obsViableRangeEq (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {X Y : Range S} (hEq : RangeEq X Y) :
    obsViable sys ch X ↔ obsViable sys ch Y := by
  let ext : Range S → Prop := fun U => ∃ V, RangeEq U V ∧ obsViable sys ch V
  have hExt : ∀ U, ext U → obsViable sys ch U := by
    intro U ⟨V, hUV, hVV⟩
    refine gfpGreatest (K := ext) (fun W ⟨W', hWW', hVW'⟩ => ?_) U ⟨V, hUV, hVV⟩
    have hStep := gfpPostfixed (obsViableOpMono sys ch) W' hVW'
    refine ⟨(obsFloorRangeEq sys hWW').mpr hStep.1, ?_⟩
    obtain ⟨a, hComm, hNext⟩ := hStep.2
    refine ⟨a, (commonEnabledRangeEq sys hWW' a).mpr hComm, fun Z hObsZ => ?_⟩
    have hObsW' : ObsNext sys ch W' a Z :=
      (obsNextRangeEq sys ch hWW' (rangeEqRefl Z) a).mp hObsZ
    exact ⟨Z, rangeEqRefl Z, hNext Z hObsW'⟩
  exact ⟨fun hX => hExt Y ⟨X, rangeEqSymm hEq, hX⟩,
         fun hY => hExt X ⟨Y, hEq, hY⟩⟩

theorem persistentCompatRangeEq (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {R : Range S → Act → Prop} (hR : RightsExtensional R)
    {X Y : Range S} (hEq : RangeEq X Y) :
    PersistentCompat sys ch R X ↔ PersistentCompat sys ch R Y := by
  let ext : Range S → Prop := fun U => ∃ V, RangeEq U V ∧ PersistentCompat sys ch R V
  have hExt : ∀ U, ext U → PersistentCompat sys ch R U := by
    intro U ⟨V, hUV, hVV⟩
    refine gfpGreatest (K := ext) (fun W ⟨W', hWW', hWW''⟩ => ?_) U ⟨V, hUV, hVV⟩
    have hStep := gfpPostfixed (persistentCompatOpMono sys ch R) W' hWW''
    refine ⟨(obsFloorRangeEq sys hWW').mpr hStep.1, ?_, ?_⟩
    · obtain ⟨a, hComm, hNext⟩ := hStep.2.1
      refine ⟨a, (commonEnabledRangeEq sys hWW' a).mpr hComm, fun Z hObsZ => ?_⟩
      exact ⟨Z, rangeEqRefl Z, hNext Z ((obsNextRangeEq sys ch hWW' (rangeEqRefl Z) a).mp hObsZ)⟩
    · intro a hRa
      obtain ⟨hComm, hNext⟩ := hStep.2.2 a ((hR W W' a hWW').mp hRa)
      refine ⟨(commonEnabledRangeEq sys hWW' a).mpr hComm, fun Z hObsZ => ?_⟩
      exact ⟨Z, rangeEqRefl Z, hNext Z ((obsNextRangeEq sys ch hWW' (rangeEqRefl Z) a).mp hObsZ)⟩
  exact ⟨fun hX => hExt Y ⟨X, rangeEqSymm hEq, hX⟩,
         fun hY => hExt X ⟨Y, hEq, hY⟩⟩

end ExtensionalPreservation

/-- Canonical `Handoff.Channel` packaging a `BoundarySystem` and `ObsChannel`. -/
def toHandoffChannel {S Act I B Obs : Type u}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) :
    Channel S PUnit Act Obs where
  move _ := ⟨fun s a t => sys.on s a ∧ sys.next s a t⟩
  report _ s a t := ch.report s a t

theorem commonEnabledIffHandoffCommon {S Act I B Obs : Type u}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (X : Range S) (a : Act) :
    commonEnabled sys X a ↔ Common (toHandoffChannel sys ch) X PUnit.unit a := by
  constructor
  · intro h s hs
    obtain ⟨t, hNext⟩ := sys.onSerial s a (h s hs)
    exact ⟨t, h s hs, hNext⟩
  · intro h s hs
    obtain ⟨_, hOn, _⟩ := h s hs
    exact hOn

theorem handoffStepImpliesObsNext {S Act I B Obs : Type u}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {X Y : Range S} {a : Act}
    (hStep : ((observed (toHandoffChannel sys ch)).move PUnit.unit).step X a Y) :
    ObsNext sys ch X a Y := by
  rcases hStep with ⟨hCommH, o, _, rfl⟩
  have hComm := (commonEnabledIffHandoffCommon sys ch X a).mpr hCommH
  refine ⟨hComm, o, fun t => ?_⟩
  constructor
  · rintro ⟨s, hs, ⟨_, hNext⟩, hRep⟩
    exact ⟨s, hs, hNext, hRep⟩
  · rintro ⟨s, hs, hNext, hRep⟩
    exact ⟨s, hs, ⟨hComm s hs, hNext⟩, hRep⟩

theorem obsNextImpliesHandoffStepRangeEq {S Act I B Obs : Type u}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {X Y : Range S} {a : Act} (hObs : ObsNext sys ch X a Y) :
    ∃ Y' : Range S,
      ((observed (toHandoffChannel sys ch)).move PUnit.unit).step X a Y' ∧ RangeEq Y Y' := by
  rcases hObs with ⟨hComm, o, hMem⟩
  obtain ⟨w, hw⟩ := Y.witness
  obtain ⟨s₀, hs₀, hNext₀, hRep₀⟩ := (hMem w).mp hw
  have hLive : ∃ t, after (toHandoffChannel sys ch) X PUnit.unit a o t :=
    ⟨w, s₀, hs₀, ⟨hComm s₀ hs₀, hNext₀⟩, hRep₀⟩
  let Y' : Range S := ⟨after (toHandoffChannel sys ch) X PUnit.unit a o, hLive⟩
  refine ⟨Y', ⟨(commonEnabledIffHandoffCommon sys ch X a).mp hComm, o, hLive, rfl⟩, fun t => ?_⟩
  refine (hMem t).trans ?_
  exact ⟨fun ⟨s, hs, hNext, hRep⟩ => ⟨s, hs, ⟨hComm s hs, hNext⟩, hRep⟩,
         fun ⟨s, hs, ⟨_, hNext⟩, hRep⟩ => ⟨s, hs, hNext, hRep⟩⟩

theorem obsPreservesIffHandoff {S Act I B Obs : Type u}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {Z : Range S → Prop} (hZ : ∀ U V, RangeEq U V → (Z U ↔ Z V))
    (X : Range S) (a : Act) :
    obsPreserves sys ch Z X a ↔
      (Enabled ((observed (toHandoffChannel sys ch)).move PUnit.unit) X a ∧
       ∀ Y', ((observed (toHandoffChannel sys ch)).move PUnit.unit).step X a Y' → Z Y') := by
  constructor
  · rintro ⟨hComm, hNext⟩
    have hEn : Enabled ((observed (toHandoffChannel sys ch)).move PUnit.unit) X a :=
      (enabledIff (toHandoffChannel sys ch) X PUnit.unit a).mpr
        ((commonEnabledIffHandoffCommon sys ch X a).mp hComm)
    exact ⟨hEn, fun Y' hStep => hNext Y' (handoffStepImpliesObsNext sys ch hStep)⟩
  · rintro ⟨hEn, hNext⟩
    have hCommH := (enabledIff (toHandoffChannel sys ch) X PUnit.unit a).mp hEn
    refine ⟨(commonEnabledIffHandoffCommon sys ch X a).mpr hCommH, fun Y hObs => ?_⟩
    obtain ⟨Y', hStep, hEq⟩ := obsNextImpliesHandoffStepRangeEq sys ch hObs
    exact (hZ Y Y' hEq).mpr (hNext Y' hStep)

/-- Physical channel-burden bridge connecting a `BoundarySystem` over `S` to `J`-indexed
sustainable ceilings, guarded channels, and a trajectory-level `BurdenDynamics J`. -/
structure ChannelBridge (S : Type u) (Act : Type v) (I : Type w) (B : Type x) (J : Type y) where
  sys : BoundarySystem S Act I B
  load : S → J → Nat
  ceiling : J → Nat
  guarded : J → Prop
  floorRespectsGuarded : ∀ s j, sys.floor s → guarded j → load s j ≤ ceiling j

/-- Physical transition process on `BoundarySystem`: action `a` must satisfy `sys.on s a`
and transition via `sys.next s a t`.

Disambiguation: distinct from `OpenBearerExpansion.physProc`, which uses `sys.next s a t` without
the `sys.on s a` guard (aliased below as `enabledProcess`). -/
def physProc {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : Process S Act :=
  ⟨fun s a t => sys.on s a ∧ sys.next s a t⟩

/-- Guarded alias for `CompatBoundary.physProc` (`sys.on s a ∧ sys.next s a t`), distinguishing it
from `OpenBearerExpansion.rawProcess` / `OpenBearerExpansion.physProc` (`sys.next s a t`). -/
abbrev enabledProcess {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : Process S Act :=
  physProc sys

/-- Trajectory-level coupling between an executable physical trajectory `(traj, stepAct)` on
`bridge.sys` (`∀ t, sys.on (traj t) (stepAct t) ∧ sys.next (traj t) (stepAct t) (traj (t + 1))`)
and a Half II `BurdenDynamics J` system. -/
structure BurdenRunAdapter {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {J : Type y}
    (bridge : ChannelBridge S Act I B J) where
  dyn : BurdenDynamics J
  traj : Nat → S
  stepAct : Nat → Act
  stepOn : ∀ t, bridge.sys.on (traj t) (stepAct t)
  stepNext : ∀ t, bridge.sys.next (traj t) (stepAct t) (traj (t + 1))
  sameCeiling : ∀ j, dyn.ceiling j = bridge.ceiling j
  sameLoad : ∀ t j, dyn.burden j t = bridge.load (traj t) j

theorem burdenRunAdapterPhysTrace {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {J : Type y}
    {bridge : ChannelBridge S Act I B J} (adapter : BurdenRunAdapter bridge) :
    ∀ t : Nat, ∃ as, Trace (physProc bridge.sys) (adapter.traj 0) as (adapter.traj t)
  | 0 => ⟨[], .nil _⟩
  | t + 1 =>
    let ⟨as, hTr⟩ := burdenRunAdapterPhysTrace adapter t
    ⟨as ++ [adapter.stepAct t],
      traceAppendIff.mpr ⟨adapter.traj t, hTr,
        .cons ⟨adapter.stepOn t, adapter.stepNext t⟩ (.nil _)⟩⟩

theorem burdenAdapterBreachRefutesFloor {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {J : Type y}
    {bridge : ChannelBridge S Act I B J} (adapter : BurdenRunAdapter bridge)
    {j : J} (hGuarded : bridge.guarded j)
    (hCl : WriteClosure adapter.dyn.edge (SeedPressure adapter.dyn) j) :
    ∃ t, ¬ bridge.sys.floor (adapter.traj t) := by
  obtain ⟨t, hLost⟩ := (eventualLossIffWriteClosure adapter.dyn j).mpr hCl
  refine ⟨t, fun hFloor => ?_⟩
  have hLe := bridge.floorRespectsGuarded (adapter.traj t) j hFloor hGuarded
  rw [← adapter.sameCeiling j, ← adapter.sameLoad t j] at hLe
  exact Nat.not_le_of_gt hLost hLe

theorem burdenAdapterAirGapPreservesGuardedLoad
    {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {J : Type y}
    {bridge : ChannelBridge S Act I B J} (adapter : BurdenRunAdapter bridge)
    {j : J} (hCut : AirGapCut adapter.dyn.edge (SeedPressure adapter.dyn) j) :
    ∀ t, bridge.load (adapter.traj t) j ≤ bridge.ceiling j := by
  intro t
  have hSurv := (durableSurvivalIffAirGapCut adapter.dyn j).mpr ⟨hCut⟩ t
  rw [← adapter.sameCeiling j, ← adapter.sameLoad t j]
  exact hSurv

end ChannelBridgeAndTransport

/-! ## 3. T1 Breach Traces & Conjunctive Unavoidable-Loss Obstructions -/

section RefutationAndContagion

variable {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}

/-- Canonical posterior belief cell produced by physical step `sys.next s a m` under `ch`. -/
def obsPosterior (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (X : Range S) (a : Act) {s m : S} (hs : X.mem s) (hStep : sys.next s a m) : Range S where
  mem u := ∃ s', X.mem s' ∧ sys.next s' a u ∧ ch.report s' a u = ch.report s a m
  witness := ⟨m, s, hs, hStep, rfl⟩

/-- Finite physical trace starting from `s ∈ X` where every step uses an executable action
(`sys.on s a` and `sys.next s a m`) required by `R` on the current belief cell. -/
inductive RequiredTrace (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) : Range S → S → List Act → S → Prop where
  | nil (X : Range S) (s : S) : X.mem s → RequiredTrace sys ch R X s [] s
  | cons {X : Range S} {s m t : S} {a : Act} {as : List Act}
      (hs : X.mem s) (hR : R X a) (hOn : sys.on s a) (hStep : sys.next s a m) :
      RequiredTrace sys ch R (obsPosterior sys ch X a hs hStep) m as t →
      RequiredTrace sys ch R X s (a :: as) t

/-- Every `RequiredTrace` projects to a genuine executable physical `Unfolding.Trace`. -/
theorem requiredTraceToPhysTrace (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) :
    ∀ {X : Range S} {s t : S} {as : List Act},
      RequiredTrace sys ch R X s as t → Trace (physProc sys) s as t
  | _, _, _, [], .nil _ _ _ => .nil _
  | _, _, _, _ :: _, .cons _ _ hOn hStep rest =>
    .cons ⟨hOn, hStep⟩ (requiredTraceToPhysTrace sys ch R rest)

theorem requiredTraceEndInCompat (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) :
    ∀ {X : Range S} {s t : S} {as : List Act},
      RequiredTrace sys ch R X s as t →
      PersistentCompat sys ch R X →
      sys.floor t
  | X, s, _, [], .nil _ _ hs, hW =>
    (gfpPostfixed (persistentCompatOpMono sys ch R) X hW).1 s hs
  | X, s, t, a :: as, hTr, hW => match hTr with
    | .cons (m := m) hs hR _ hStep rest => by
      have hK := persistentRightsSubsetSafe sys ch R hW a hR
      let Y := obsPosterior sys ch X a hs hStep
      have hObs : ObsNext sys ch X a Y := ⟨hK.1, ch.report s a m, fun _ => Iff.rfl⟩
      exact requiredTraceEndInCompat sys ch R rest (hK.2 Y hObs)

/-- **P0-3a (`requiredTraceRefutesCompatibility`):**
a finite required-`R` trace reaching a state that breaches any guarded channel ceiling in a
`ChannelBridge` (or directly violates `floor`) refutes `W_R(X)`, even when `V^obs(X)` holds. -/
theorem requiredTraceRefutesCompatibility {J : Type w}
    (bridge : ChannelBridge S Act I B J) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) {X : Range S} {s t : S} {as : List Act}
    (hTrace : RequiredTrace bridge.sys ch R X s as t)
    {j : J} (hGuarded : bridge.guarded j) (hBreach : bridge.ceiling j < bridge.load t j) :
    ¬ PersistentCompat bridge.sys ch R X :=
  fun hW =>
    Nat.not_le_of_gt hBreach
      (bridge.floorRespectsGuarded t j
        (requiredTraceEndInCompat bridge.sys ch R hTrace hW) hGuarded)

/-- Belief cell along a `BurdenRunAdapter` trajectory at step `t`, paired with `cell.mem (traj t)`. -/
structure AdapterCell {S : Type u} (traj : Nat → S) (t : Nat) : Type u where
  cell : Range S
  memTraj : cell.mem (traj t)

/-- Canonical `obsPosterior` trajectory cell sequence along a `BurdenRunAdapter`. -/
def adapterCellAt {J : Type w} {bridge : ChannelBridge S Act I B J}
    (ch : ObsChannel S Act Obs) (adapter : BurdenRunAdapter bridge)
    (X₀ : Range S) (h0 : X₀.mem (adapter.traj 0)) :
    ∀ t : Nat, AdapterCell adapter.traj t
  | 0 => ⟨X₀, h0⟩
  | t + 1 =>
    let prev := adapterCellAt ch adapter X₀ h0 t
    ⟨obsPosterior bridge.sys ch prev.cell (adapter.stepAct t) prev.memTraj (adapter.stepNext t),
     ⟨adapter.traj t, prev.memTraj, adapter.stepNext t, rfl⟩⟩

private theorem adapterSuffixRequiredTrace {J : Type w} {bridge : ChannelBridge S Act I B J}
    (ch : ObsChannel S Act Obs) (R : Range S → Act → Prop)
    (adapter : BurdenRunAdapter bridge) (X₀ : Range S) (h0 : X₀.mem (adapter.traj 0))
    (hReq : ∀ k, R (adapterCellAt ch adapter X₀ h0 k).cell (adapter.stepAct k)) :
    ∀ (d k : Nat),
      ∃ as, RequiredTrace bridge.sys ch R
        (adapterCellAt ch adapter X₀ h0 k).cell (adapter.traj k) as (adapter.traj (k + d))
  | 0, k => ⟨[], .nil _ _ (adapterCellAt ch adapter X₀ h0 k).memTraj⟩
  | d + 1, k => by
    obtain ⟨as, hRest⟩ := adapterSuffixRequiredTrace ch R adapter X₀ h0 hReq d (k + 1)
    let cur := adapterCellAt ch adapter X₀ h0 k
    have hStep : RequiredTrace bridge.sys ch R cur.cell (adapter.traj k)
        (adapter.stepAct k :: as) (adapter.traj ((k + 1) + d)) :=
      .cons cur.memTraj (hReq k) (adapter.stepOn k) (adapter.stepNext k) hRest
    exact ⟨adapter.stepAct k :: as, (Nat.add_right_comm k 1 d).symm ▸ hStep⟩

/-- `WriteClosure`-induced finite required-`R` breach along ONE coherent `BurdenRunAdapter`
physical run refutes `W_R(X₀)`. -/
theorem writeClosureRequiredTraceRefutesCompatibility {J : Type w}
    (bridge : ChannelBridge S Act I B J) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) (adapter : BurdenRunAdapter bridge)
    {X₀ : Range S} (h0 : X₀.mem (adapter.traj 0))
    (hReq : ∀ k, R (adapterCellAt ch adapter X₀ h0 k).cell (adapter.stepAct k))
    {j : J} (hGuarded : bridge.guarded j)
    (hCl : WriteClosure adapter.dyn.edge (SeedPressure adapter.dyn) j) :
    ¬ PersistentCompat bridge.sys ch R X₀ := by
  obtain ⟨t, hNotFloor⟩ := burdenAdapterBreachRefutesFloor adapter hGuarded hCl
  obtain ⟨as, hTrace⟩ := adapterSuffixRequiredTrace ch R adapter X₀ h0 hReq t 0
  have hTrace0 : RequiredTrace bridge.sys ch R X₀ (adapter.traj 0) as (adapter.traj t) :=
    (Nat.zero_add t) ▸ hTrace
  exact fun hW => hNotFloor (requiredTraceEndInCompat bridge.sys ch R hTrace0 hW)

/-- **P0-3b, physical contagion route (`physicalLosingRefutesCompatibility`):**
if some compatible state `s ∈ X` satisfies physical `LosingAdv`, then **both** `¬ V^obs(X)` and
`¬ W_R(X)` hold (stated conjunctively so neither witness can be dropped). -/
theorem physicalLosingRefutesCompatibility
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) {X : Range S} {s : S}
    (hs : X.mem s) (hAdv : LosingAdv sys s) :
    ¬ obsViable sys ch X ∧ ¬ PersistentCompat sys ch R X := by
  have hNotV : ¬ obsViable sys ch X := fun hV =>
    losingAdvImpliesNotViable sys s hAdv (obsViableToPhysViable sys ch hV s hs)
  exact ⟨hNotV, fun hW => hNotV (persistentCompatSubsetObsViable sys ch R hW)⟩

/-- Observation-level step availability (`∃ a, commonEnabled sys X a`). -/
def obsCanStep (sys : BoundarySystem S Act I B) (X : Range S) : Prop :=
  ∃ a, commonEnabled sys X a

/-- Deadlocked belief cell (`¬ ∃ a, commonEnabled sys X a`), separate from adversarial progress. -/
def obsDeadlocked (sys : BoundarySystem S Act I B) (X : Range S) : Prop :=
  ¬ obsCanStep sys X

theorem obsDeadlockedRefutesCompatibility
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) {X : Range S}
    (hDead : obsDeadlocked sys X) :
    ¬ obsViable sys ch X ∧ ¬ PersistentCompat sys ch R X := by
  have hNotV : ¬ obsViable sys ch X := fun hV =>
    let ⟨_, a, hComm, _⟩ := gfpPostfixed (obsViableOpMono sys ch) X hV
    hDead ⟨a, hComm⟩
  exact ⟨hNotV, fun hW => hNotV (persistentCompatSubsetObsViable sys ch R hW)⟩

/-- Observation-level losing step operator on `Range S`: either `ObsFloor` already fails, or
at least one commonly enabled action exists (`obsCanStep`) and EVERY commonly enabled action
has an `ObsNext` progress witness into `Z`. -/
def obsLosingAdvStepOp (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (Z : Range S → Prop) (X : Range S) : Prop :=
  ¬ ObsFloor sys X ∨
  (obsCanStep sys X ∧ ∀ a, commonEnabled sys X a → ∃ Y, ObsNext sys ch X a Y ∧ Z Y)

theorem obsLosingAdvStepOpMono (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) :
    MonotoneOp (obsLosingAdvStepOp sys ch) := by
  intro P Q hSub X hStep
  cases hStep with
  | inl hNotF => exact Or.inl hNotF
  | inr hAll =>
    refine Or.inr ⟨hAll.1, fun a hComm => ?_⟩
    obtain ⟨Y, hObs, hPY⟩ := hAll.2 a hComm
    exact ⟨Y, hObs, hSub Y hPY⟩

/-- Observation-level adversarial losing kernel `ObsLosingAdv` on `Range S`. -/
def ObsLosingAdv (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) :
    Range S → Prop :=
  Lfp (obsLosingAdvStepOp sys ch)

/-- **P0-3b, observation-level route (`obsLosingAdvRefutesCompatibility`):**
`ObsLosingAdv` on `Range S` constructively refutes **both** `obsViable` and `PersistentCompat`. -/
theorem obsLosingAdvRefutesCompatibility
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) {X : Range S}
    (hObsAdv : ObsLosingAdv sys ch X) :
    ¬ obsViable sys ch X ∧ ¬ PersistentCompat sys ch R X := by
  have hNotV : ¬ obsViable sys ch X :=
    lfpLeast (K := fun U => ¬ obsViable sys ch U)
      (fun U hStep hV => by
        obtain ⟨hFloor, a, hComm, hNext⟩ := gfpPostfixed (obsViableOpMono sys ch) U hV
        cases hStep with
        | inl hNotF => exact hNotF hFloor
        | inr hAll =>
          obtain ⟨Y, hObs, hNotVY⟩ := hAll.2 a hComm
          exact hNotVY (hNext Y hObs))
      X hObsAdv
  exact ⟨hNotV, fun hW => hNotV (persistentCompatSubsetObsViable sys ch R hW)⟩

/-- Combined P0-3b statement bundling both physical `LosingAdv` contagion and observation-level
`ObsLosingAdv` refutation into conjunctive `(¬ V^obs ∧ ¬ W_R)`. -/
theorem unavoidableLossRefutesCompatibility
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) {X : Range S} :
    ((∃ s, X.mem s ∧ LosingAdv sys s) →
      ¬ obsViable sys ch X ∧ ¬ PersistentCompat sys ch R X) ∧
    (ObsLosingAdv sys ch X →
      ¬ obsViable sys ch X ∧ ¬ PersistentCompat sys ch R X) :=
  ⟨fun ⟨_, hs, hAdv⟩ => physicalLosingRefutesCompatibility sys ch R hs hAdv,
   obsLosingAdvRefutesCompatibility sys ch R⟩

/-! ### Separation Witnesses for P0-3a (`V^obs \ W_R` via `withdraw`) and P0-3b (`ObsLosingAdv` without `LosingAdv`) -/

private def withdrawWitnessSys : BoundarySystem Nat Bool Unit Unit where
  actorWitness := ()
  bearerWitness := ()
  actWitness := false
  floor s := s ≤ 1
  bearerFloor _ s := s ≤ 1
  floorImpliesBearer _ _ h := h
  on s a := match a with
    | false => True        -- withdraw
    | true => s ≤ 1        -- practice
  next s a t := match a with
    | false => t = 0
    | true => t = s + 1
  onSerial s a _ := match a with
    | false => ⟨0, rfl⟩
    | true => ⟨s + 1, rfl⟩
  ordinaryEnabled s a := match a with
    | false => True
    | true => s ≤ 1

private def withdrawWitnessChannel : ObsChannel Nat Bool Nat where
  report _ _ t := t

private def withdrawWitnessCell : Range Nat where
  mem s := s = 0
  witness := ⟨0, rfl⟩

/-- **P0-3a concrete `withdraw` separation:**
a finite required-`R` trace (`[true, true]`) reaches `2` (violating `floor s := s ≤ 1`), refuting
`W_R`, even while `V^obs` holds forever via `withdraw` (`false`). -/
theorem requiredTraceRefutesWhileWithdrawViable :
    let R : Range Nat → Bool → Prop := fun _ a => a = true
    RequiredTrace withdrawWitnessSys withdrawWitnessChannel R withdrawWitnessCell 0 [true, true] 2 ∧
    ¬ withdrawWitnessSys.floor 2 ∧
    obsViable withdrawWitnessSys withdrawWitnessChannel withdrawWitnessCell ∧
    ¬ PersistentCompat withdrawWitnessSys withdrawWitnessChannel R withdrawWitnessCell := by
  intro R
  let X1 := obsPosterior withdrawWitnessSys withdrawWitnessChannel withdrawWitnessCell true
    (show withdrawWitnessCell.mem 0 from rfl) (show withdrawWitnessSys.next 0 true 1 from rfl)
  have hTr1 : RequiredTrace withdrawWitnessSys withdrawWitnessChannel R X1 1 [true] 2 :=
    .cons ⟨0, rfl, rfl, rfl⟩ rfl (Nat.le_refl 1) rfl (.nil _ 2 ⟨1, ⟨0, rfl, rfl, rfl⟩, rfl, rfl⟩)
  have hTr0 : RequiredTrace withdrawWitnessSys withdrawWitnessChannel R withdrawWitnessCell 0 [true, true] 2 :=
    .cons rfl rfl (Nat.zero_le 1) rfl hTr1
  have hViab : obsViable withdrawWitnessSys withdrawWitnessChannel withdrawWitnessCell := by
    refine gfpGreatest (K := fun X => ∀ s, X.mem s → s = 0)
      (fun X hX => ⟨fun s hs => (hX s hs) ▸ Nat.zero_le 1, false,
        fun _ _ => trivial, fun Y ⟨_, _, hY⟩ s hs => by
          obtain ⟨u, _, hStep, _⟩ := (hY s).mp hs
          exact hStep⟩)
      withdrawWitnessCell (fun _ h => h)
  have hNotW : ¬ PersistentCompat withdrawWitnessSys withdrawWitnessChannel R withdrawWitnessCell :=
    fun hW => Nat.not_succ_le_self 1
      (requiredTraceEndInCompat withdrawWitnessSys withdrawWitnessChannel R hTr0 hW)
  exact ⟨hTr0, Nat.not_succ_le_self 1, hViab, hNotW⟩

/-- Two-state alternating-action system `{0, 1}` with breach sink `2`: BOTH actions (`false`, `true`)
are commonly enabled at BOTH `0` and `1` (`false`: `0 ↦ 0`, `1 ↦ 2`; `true`: `0 ↦ 2`, `1 ↦ 1`).
Every individual state `0`, `1` is physically `Viable`, yet the blind cell `{0, 1}` satisfies
`obsCanStep` AND `ObsLosingAdv` (with genuine progress witnesses into `¬ ObsFloor`), failing `V^obs ∧ W_R`. -/
private def altCellSys : BoundarySystem Nat Bool Unit Unit where
  actorWitness := ()
  bearerWitness := ()
  actWitness := false
  floor s := s ≤ 1
  bearerFloor _ s := s ≤ 1
  floorImpliesBearer _ _ h := h
  on _ _ := True
  next s a t := match s, a with
    | 0, false => t = 0
    | 0, true => t = 2
    | 1, false => t = 2
    | 1, true => t = 1
    | _ + 2, _ => t = 2
  onSerial s a _ := match s, a with
    | 0, false => ⟨0, rfl⟩
    | 0, true => ⟨2, rfl⟩
    | 1, false => ⟨2, rfl⟩
    | 1, true => ⟨1, rfl⟩
    | _ + 2, _ => ⟨2, rfl⟩
  ordinaryEnabled _ _ := True

private def altCellBlind : ObsChannel Nat Bool Unit where
  report _ _ _ := ()

private def altCellRange : Range Nat where
  mem s := s = 0 ∨ s = 1
  witness := ⟨0, Or.inl rfl⟩

/-- **P0-3b non-reduction witness:**
on `altCellRange = {0, 1}`, BOTH individual states are physically `Viable` (hence neither
satisfies physical `LosingAdv`), `obsCanStep` holds for BOTH actions, yet `ObsLosingAdv` holds
on the cell (via genuine progress witnesses) and refutes `V^obs ∧ W_R`. -/
theorem obsLosingWithoutPhysLosingWitness (R : Range Nat → Bool → Prop) :
    Viable altCellSys 0 ∧ Viable altCellSys 1 ∧
    ¬ LosingAdv altCellSys 0 ∧ ¬ LosingAdv altCellSys 1 ∧
    obsCanStep altCellSys altCellRange ∧
    ObsLosingAdv altCellSys altCellBlind altCellRange ∧
    ¬ obsViable altCellSys altCellBlind altCellRange ∧
    ¬ PersistentCompat altCellSys altCellBlind R altCellRange := by
  have hV0 : Viable altCellSys 0 :=
    gfpGreatest (K := fun s => s = 0)
      (fun s hs => ⟨hs ▸ Nat.zero_le 1, false, trivial, fun t ht => by rw [hs] at ht; exact ht⟩) 0 rfl
  have hV1 : Viable altCellSys 1 :=
    gfpGreatest (K := fun s => s = 1)
      (fun s hs => ⟨hs ▸ Nat.le_refl 1, true, trivial, fun t ht => by rw [hs] at ht; exact ht⟩) 1 rfl
  have hCan : obsCanStep altCellSys altCellRange := ⟨false, fun _ _ => trivial⟩
  have hObsAdv : ObsLosingAdv altCellSys altCellBlind altCellRange := by
    refine lfpPrefixed (obsLosingAdvStepOpMono altCellSys altCellBlind) altCellRange
      (Or.inr ⟨hCan, fun a hComm => ?_⟩)
    cases a with
    | false =>
      obtain ⟨Y, hObs, hMem2⟩ := obsNextLiftOfPhysical altCellSys altCellBlind hComm
        (show altCellRange.mem 1 from Or.inr rfl) (show altCellSys.next 1 false 2 from rfl)
      exact ⟨Y, hObs, lfpPrefixed (obsLosingAdvStepOpMono altCellSys altCellBlind) Y
        (Or.inl fun hFloor => Nat.not_succ_le_self 1 (hFloor 2 hMem2))⟩
    | true =>
      obtain ⟨Y, hObs, hMem2⟩ := obsNextLiftOfPhysical altCellSys altCellBlind hComm
        (show altCellRange.mem 0 from Or.inl rfl) (show altCellSys.next 0 true 2 from rfl)
      exact ⟨Y, hObs, lfpPrefixed (obsLosingAdvStepOpMono altCellSys altCellBlind) Y
        (Or.inl fun hFloor => Nat.not_succ_le_self 1 (hFloor 2 hMem2))⟩
  have hRef := obsLosingAdvRefutesCompatibility altCellSys altCellBlind R hObsAdv
  exact ⟨hV0, hV1,
    fun hL => losingAdvImpliesNotViable altCellSys 0 hL hV0,
    fun hL => losingAdvImpliesNotViable altCellSys 1 hL hV1,
    hCan, hObsAdv, hRef.1, hRef.2⟩

end RefutationAndContagion

/-! ## 4. Voluntary Repair Restoration (`B_n^G → B_n^{W_R}`) & Matched 2-Channel Counterfactual -/

section VoluntaryRepairRestoration

private theorem voluntaryRepairMonoGoal {State : Type u} {Act : Type v}
    {V G₁ G₂ : State → Prop} {CommonEnabled : State → Act → Prop}
    {Next : State → Act → State → Prop} {Voluntary : State → Act → Prop}
    (hSub : ∀ Y, G₁ Y → G₂ Y) :
    ∀ (n : Nat) (X : State),
      VoluntaryRepairIn V G₁ CommonEnabled Next Voluntary n X →
      VoluntaryRepairIn V G₂ CommonEnabled Next Voluntary n X
  | 0, _, ⟨hV, hG1⟩ => ⟨hV, hSub _ hG1⟩
  | _ + 1, _, ⟨hV, .inl hG1⟩ => ⟨hV, .inl (hSub _ hG1)⟩
  | n + 1, _, ⟨hV, .inr ⟨a, ⟨hEn, hEx, hStep⟩, hVol⟩⟩ =>
    ⟨hV, .inr ⟨a, ⟨hEn, hEx, fun Y hNext => voluntaryRepairMonoGoal hSub n Y (hStep Y hNext)⟩, hVol⟩⟩

/-- **P0-4 abstract theorem (`voluntaryRepairRestoresCompatibility`):**
NEVER assumes `G ⊆ W_R`. Instead, `G : Nat → Range S → Prop` is a time-indexed post-repair
invariant coupled across ALL future times `t : Nat` and ALL channels `j : J` (both guarded sinks
and unguarded sources) to a Half II `BurdenDynamics J` system `dyn`:
from an explicit `AirGapCut` on `dyn` for every guarded channel (used via
`durableSurvivalIffAirGapCut` at arbitrary `t`), exact channel-wide load coupling
`bridge.load s j = dyn.burden j t`, floor sufficiency `hFloorOfGuarded`, nonblocking step
advancement `t ↦ t + 1`, and `R`-closure `t ↦ t + 1`, we internally derive `G t ⊆ W_R` for all
`t` and hence prove `B_n^{G 0}(X) → B_n^{W_R}(X)`. -/
theorem voluntaryRepairRestoresCompatibility
    {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y} {J : Type w}
    (bridge : ChannelBridge S Act I B J) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop)
    (V : Range S → Prop) (G : Nat → Range S → Prop) (Voluntary : Range S → Act → Prop)
    (dyn : BurdenDynamics J)
    (hSameCeiling : ∀ j, dyn.ceiling j = bridge.ceiling j)
    (hFloorOfGuarded : ∀ s, (∀ j, bridge.guarded j → bridge.load s j ≤ bridge.ceiling j) →
      bridge.sys.floor s)
    (hAirGap : ∀ j, bridge.guarded j →
      Nonempty (AirGapCut dyn.edge (SeedPressure dyn) j))
    (hLoadCoupled : ∀ t Y, G t Y → ∀ s, Y.mem s → ∀ j,
      bridge.load s j = dyn.burden j t)
    (hNonblockG : ∀ t Y, G t Y →
      ∃ a, commonEnabled bridge.sys Y a ∧ ∀ Z, ObsNext bridge.sys ch Y a Z → G (t + 1) Z)
    (hRClosedG : ∀ t Y a, G t Y → R Y a →
      commonEnabled bridge.sys Y a ∧ ∀ Z, ObsNext bridge.sys ch Y a Z → G (t + 1) Z) :
    (∀ t Y, G t Y → PersistentCompat bridge.sys ch R Y) ∧
    (∀ n X,
      VoluntaryRepairIn V (G 0) (commonEnabled bridge.sys) (ObsNext bridge.sys ch) Voluntary n X →
      VoluntaryRepairIn V (PersistentCompat bridge.sys ch R)
        (commonEnabled bridge.sys) (ObsNext bridge.sys ch) Voluntary n X) := by
  let GReg : Range S → Prop := fun Y => ∃ t, G t Y
  have hGRegSubW : ∀ Y, GReg Y → PersistentCompat bridge.sys ch R Y := by
    intro Y hGY
    refine gfpGreatest (K := GReg) (fun U ⟨t, hGU⟩ => ?_) Y hGY
    have hFloorU : ObsFloor bridge.sys U := by
      intro s hs
      refine hFloorOfGuarded s fun j hj => ?_
      have hSurvT := (durableSurvivalIffAirGapCut dyn j).mpr (hAirGap j hj) t
      rw [hSameCeiling j] at hSurvT
      rw [hLoadCoupled t U hGU s hs j]
      exact hSurvT
    obtain ⟨a, hComm, hNext⟩ := hNonblockG t U hGU
    refine ⟨hFloorU, ⟨a, hComm, fun Z hObs => ⟨t + 1, hNext Z hObs⟩⟩, fun a' hR => ?_⟩
    obtain ⟨hCommR, hNextR⟩ := hRClosedG t U a' hGU hR
    exact ⟨hCommR, fun Z hObs => ⟨t + 1, hNextR Z hObs⟩⟩
  exact ⟨fun t Y hGY => hGRegSubW Y ⟨t, hGY⟩,
         fun n X hB => voluntaryRepairMonoGoal (fun Y hG0 => hGRegSubW Y ⟨0, hG0⟩) n X hB⟩

/-! ### Strictly Matched 2-Channel Counterfactual (`X ∈ V^obs \ W_R`, `B_1^{W_R}(X)`, `¬ B_1^{W_R}(X_sham)`) -/

inductive TwoChanAct : Type
  | continuePractice
  | repair
  | withdraw

structure TwoChanState where
  loadI : Nat
  loadJ : Nat
  repaired : Bool
  withdrawn : Bool
  budget : Nat

def twoChanEdgeActiveBool (repairCutsEdge repaired : Bool) : Bool :=
  !(repaired && repairCutsEdge)

def twoChanEdgeActive (repairCutsEdge repaired : Bool) (i j : Bool) : Prop :=
  i = false ∧ j = true ∧ twoChanEdgeActiveBool repairCutsEdge repaired = true

def twoChanLoad (s : TwoChanState) : Bool → Nat
  | false => s.loadI
  | true => s.loadJ

def twoChanCeiling : Bool → Nat
  | _ => 0

def twoChanDirect : Bool → Prop
  | false => True
  | true => False

def twoChanGuarded : Bool → Prop
  | false => False
  | true => True

def twoChanActCost : TwoChanAct → Nat
  | .continuePractice => 0
  | .repair => 1
  | .withdraw => 0

def twoChanEnabled (s : TwoChanState) (a : TwoChanAct) : Prop :=
  match a with
  | .continuePractice => s.withdrawn = false
  | .repair => s.withdrawn = false ∧ s.repaired = false ∧ 1 ≤ s.budget
  | .withdraw => True

def twoChanStep (repairCutsEdge : Bool) (s : TwoChanState) (a : TwoChanAct) (t : TwoChanState) : Prop :=
  match a with
  | .continuePractice =>
    s.withdrawn = false ∧
    t = { loadI := s.loadI + 1
          loadJ := if twoChanEdgeActiveBool repairCutsEdge s.repaired && Nat.blt 0 s.loadI
                   then s.loadJ + 1 else s.loadJ
          repaired := s.repaired
          withdrawn := s.withdrawn
          budget := s.budget }
  | .repair =>
    s.withdrawn = false ∧ s.repaired = false ∧ 1 ≤ s.budget ∧
    t = { loadI := s.loadI
          loadJ := s.loadJ
          repaired := true
          withdrawn := s.withdrawn
          budget := s.budget - 1 }
  | .withdraw =>
    t = { loadI := s.loadI
          loadJ := s.loadJ
          repaired := s.repaired
          withdrawn := true
          budget := s.budget }

theorem twoChanStepBudgetExact (repairCutsEdge : Bool) (s : TwoChanState) (a : TwoChanAct) (t : TwoChanState)
    (hStep : twoChanStep repairCutsEdge s a t) :
    t.budget + twoChanActCost a = s.budget := by
  cases a with
  | continuePractice => rw [hStep.2]; rfl
  | repair => rw [hStep.2.2.2]; exact subAddCancel hStep.2.2.1
  | withdraw => rw [hStep]; rfl

theorem twoChanStepEdgeBridge (repairCutsEdge : Bool) (s t : TwoChanState)
    (hStep : twoChanStep repairCutsEdge s .continuePractice t) (hPos : 0 < s.loadI) :
    (twoChanEdgeActive repairCutsEdge s.repaired false true → t.loadJ = s.loadJ + 1) ∧
    (¬ twoChanEdgeActive repairCutsEdge s.repaired false true → t.loadJ = s.loadJ) := by
  rw [hStep.2]
  have hBlt : Nat.blt 0 s.loadI = true := natBltTrueIff.mpr hPos
  constructor
  · rintro ⟨_, _, hAct⟩
    change (if twoChanEdgeActiveBool repairCutsEdge s.repaired && Nat.blt 0 s.loadI
            then s.loadJ + 1 else s.loadJ) = s.loadJ + 1
    rw [hAct, hBlt]
    rfl
  · intro hNotAct
    change (if twoChanEdgeActiveBool repairCutsEdge s.repaired && Nat.blt 0 s.loadI
            then s.loadJ + 1 else s.loadJ) = s.loadJ
    cases hBool : twoChanEdgeActiveBool repairCutsEdge s.repaired with
    | false => rfl
    | true => exact False.elim (hNotAct ⟨rfl, rfl, hBool⟩)

def twoChanBoundarySys (repairCutsEdge : Bool) :
    BoundarySystem TwoChanState TwoChanAct Unit Unit where
  actorWitness := ()
  bearerWitness := ()
  actWitness := .withdraw
  floor s := s.loadJ ≤ 0
  bearerFloor _ s := s.loadJ ≤ 0
  floorImpliesBearer _ _ h := h
  on := twoChanEnabled
  next := twoChanStep repairCutsEdge
  onSerial _ a hOn := match a with
    | .continuePractice => ⟨_, hOn, rfl⟩
    | .repair => ⟨_, hOn.1, hOn.2.1, hOn.2.2, rfl⟩
    | .withdraw => ⟨_, rfl⟩
  ordinaryEnabled := twoChanEnabled

def twoChanBridge (repairCutsEdge : Bool) :
    ChannelBridge TwoChanState TwoChanAct Unit Unit Bool where
  sys := twoChanBoundarySys repairCutsEdge
  load := twoChanLoad
  ceiling := twoChanCeiling
  guarded := twoChanGuarded
  floorRespectsGuarded s j hFloor hG := by
    cases j with
    | false => exact False.elim hG
    | true => exact hFloor

def twoChanObsChannel : ObsChannel TwoChanState TwoChanAct (Nat × Nat × Bool × Bool × Nat) where
  report _ _ t := (t.loadI, t.loadJ, t.repaired, t.withdrawn, t.budget)

def twoChanRights (_X : Range TwoChanState) (a : TwoChanAct) : Prop :=
  a = .continuePractice

def twoChanStartState : TwoChanState :=
  { loadI := 0, loadJ := 0, repaired := false, withdrawn := false, budget := 1 }

def twoChanStartCell : Range TwoChanState where
  mem s := s = twoChanStartState
  witness := ⟨twoChanStartState, rfl⟩

private theorem twoChanObsViableAtStart (repairCutsEdge : Bool) :
    obsViable (twoChanBoundarySys repairCutsEdge) twoChanObsChannel twoChanStartCell := by
  let inv : Range TwoChanState → Prop := fun X => ∀ s, X.mem s → s.loadJ ≤ 0
  refine gfpGreatest (K := inv) (fun X hX => ?_) twoChanStartCell (fun _ h => h ▸ Nat.le_refl 0)
  refine ⟨hX, .withdraw, fun _ _ => trivial, fun Y ⟨_, _, hY⟩ s hs => ?_⟩
  obtain ⟨u, hu, hStep, _⟩ := (hY s).mp hs
  rw [hStep]
  exact hX u hu

private theorem twoChanNotCompatWhenUnrepairedOrSham (repairCutsEdge : Bool) :
    ∀ X : Range TwoChanState,
      (∃ s, X.mem s ∧ s.withdrawn = false ∧ (s.repaired = false ∨ repairCutsEdge = false)) →
      ¬ PersistentCompat (twoChanBoundarySys repairCutsEdge) twoChanObsChannel twoChanRights X := by
  intro X ⟨s, hs, hNotW, hUnCut⟩ hW
  let s1 : TwoChanState :=
    { loadI := s.loadI + 1
      loadJ := if twoChanEdgeActiveBool repairCutsEdge s.repaired && Nat.blt 0 s.loadI
               then s.loadJ + 1 else s.loadJ
      repaired := s.repaired
      withdrawn := s.withdrawn
      budget := s.budget }
  have hStep1 : (twoChanBoundarySys repairCutsEdge).next s .continuePractice s1 := ⟨hNotW, rfl⟩
  let X1 := obsPosterior (twoChanBoundarySys repairCutsEdge) twoChanObsChannel X .continuePractice hs hStep1
  have hK0 := persistentRightsSubsetSafe (twoChanBoundarySys repairCutsEdge) twoChanObsChannel
    twoChanRights hW .continuePractice rfl
  have hW1 : PersistentCompat (twoChanBoundarySys repairCutsEdge) twoChanObsChannel twoChanRights X1 :=
    hK0.2 X1 ⟨hK0.1, twoChanObsChannel.report s .continuePractice s1, fun _ => Iff.rfl⟩
  have hs1Mem : X1.mem s1 := ⟨s, hs, hStep1, rfl⟩
  let s2 : TwoChanState :=
    { loadI := s1.loadI + 1
      loadJ := if twoChanEdgeActiveBool repairCutsEdge s1.repaired && Nat.blt 0 s1.loadI
               then s1.loadJ + 1 else s1.loadJ
      repaired := s1.repaired
      withdrawn := s1.withdrawn
      budget := s1.budget }
  have hStep2 : (twoChanBoundarySys repairCutsEdge).next s1 .continuePractice s2 := ⟨hNotW, rfl⟩
  let X2 := obsPosterior (twoChanBoundarySys repairCutsEdge) twoChanObsChannel X1 .continuePractice hs1Mem hStep2
  have hK1 := persistentRightsSubsetSafe (twoChanBoundarySys repairCutsEdge) twoChanObsChannel
    twoChanRights hW1 .continuePractice rfl
  have hW2 : PersistentCompat (twoChanBoundarySys repairCutsEdge) twoChanObsChannel twoChanRights X2 :=
    hK1.2 X2 ⟨hK1.1, twoChanObsChannel.report s1 .continuePractice s2, fun _ => Iff.rfl⟩
  have hFloor2 := (gfpPostfixed (persistentCompatOpMono (twoChanBoundarySys repairCutsEdge)
    twoChanObsChannel twoChanRights) X2 hW2).1 s2 ⟨s1, hs1Mem, hStep2, rfl⟩
  have hEdgeActive : twoChanEdgeActive repairCutsEdge s1.repaired false true := by
    refine ⟨rfl, rfl, ?_⟩
    unfold twoChanEdgeActiveBool
    dsimp only [s1]
    change (!(s.repaired && repairCutsEdge)) = true
    cases hUnCut with
    | inl hRep => rw [hRep]; rfl
    | inr hCut => rw [hCut]; cases s.repaired <;> rfl
  have hLoad2 : s2.loadJ = s1.loadJ + 1 :=
    (twoChanStepEdgeBridge repairCutsEdge s1 s2 hStep2 (Nat.zero_lt_succ s.loadI)).1 hEdgeActive
  have hFloor2Val : s2.loadJ ≤ 0 := hFloor2
  rw [hLoad2] at hFloor2Val
  exact Nat.not_lt_zero s1.loadJ hFloor2Val

/-- **P0-4 concrete counterfactual (`twoChanCounterfactualSeparation`):**
On the strictly matched 2-channel system (`twoChanBoundarySys true` vs sham `twoChanBoundarySys false`,
sharing identical `obsViable`, `on`, `ordinaryEnabled`, `twoChanActCost`, `twoChanObsChannel`,
`twoChanDirect`, `twoChanCeiling`, and `twoChanRights`, differing ONLY on whether `.repair` severs
feedback edge `E(false, true)`):
1. `X₀ ∈ V^obs \ W_R` (on both arms);
2. `B_1^{W_R}(X₀)` holds on the real-repair arm (with `G t ⊆ W_R` derived internally from
   `twoChanCutDynamics`'s `AirGapCut` across ALL `t : Nat`);
3. `¬ B_1^{W_R}(X_sham)` holds on the sham-repair arm. -/
theorem twoChanCounterfactualSeparation :
    (∀ s a, (twoChanBoundarySys true).on s a = (twoChanBoundarySys false).on s a) ∧
    (∀ s a, (twoChanBoundarySys true).ordinaryEnabled s a =
      (twoChanBoundarySys false).ordinaryEnabled s a) ∧
    obsViable (twoChanBoundarySys true) twoChanObsChannel twoChanStartCell ∧
    obsViable (twoChanBoundarySys false) twoChanObsChannel twoChanStartCell ∧
    ¬ PersistentCompat (twoChanBoundarySys true) twoChanObsChannel twoChanRights twoChanStartCell ∧
    ¬ PersistentCompat (twoChanBoundarySys false) twoChanObsChannel twoChanRights twoChanStartCell ∧
    VoluntaryRepairIn
      (obsViable (twoChanBoundarySys true) twoChanObsChannel)
      (PersistentCompat (twoChanBoundarySys true) twoChanObsChannel twoChanRights)
      (commonEnabled (twoChanBoundarySys true))
      (ObsNext (twoChanBoundarySys true) twoChanObsChannel)
      (fun _ _ => True) 1 twoChanStartCell ∧
    ¬ VoluntaryRepairIn
      (obsViable (twoChanBoundarySys false) twoChanObsChannel)
      (PersistentCompat (twoChanBoundarySys false) twoChanObsChannel twoChanRights)
      (commonEnabled (twoChanBoundarySys false))
      (ObsNext (twoChanBoundarySys false) twoChanObsChannel)
      (fun _ _ => True) 1 twoChanStartCell := by
  have hViabT := twoChanObsViableAtStart true
  have hViabF := twoChanObsViableAtStart false
  have hNotWT : ¬ PersistentCompat (twoChanBoundarySys true) twoChanObsChannel twoChanRights twoChanStartCell :=
    twoChanNotCompatWhenUnrepairedOrSham true twoChanStartCell ⟨twoChanStartState, rfl, rfl, Or.inl rfl⟩
  have hNotWF : ¬ PersistentCompat (twoChanBoundarySys false) twoChanObsChannel twoChanRights twoChanStartCell :=
    twoChanNotCompatWhenUnrepairedOrSham false twoChanStartCell ⟨twoChanStartState, rfl, rfl, Or.inr rfl⟩
  -- Derive `G t ⊆ W_R` for all `t` from the `AirGapCut` of `VortexAndRepair.twoChanCutDynamics`
  -- Realize BOTH channels of `twoChanCutDynamics`: source `loadI = t` (`false`) and sink `loadJ = 0` (`true`).
  let G : Nat → Range TwoChanState → Prop := fun t Y =>
    ∀ s, Y.mem s →
      s.repaired = true ∧ s.withdrawn = false ∧
      s.loadI = twoChanCutDynamics.burden false t ∧
      s.loadJ = twoChanCutDynamics.burden true t
  have hCutSeed : Nonempty (AirGapCut twoChanCutDynamics.edge (SeedPressure twoChanCutDynamics) true) := by
    obtain ⟨hCut⟩ := twoChannelOneEdgeLossWitness.2.2.2.2.2
    exact ⟨{
      shielded := hCut.shielded
      anchorIn := hCut.anchorIn
      policyDisjoint := fun v hv hSh => by
        cases hv with
        | inl hDir => exact hCut.policyDisjoint v hDir hSh
        | inr hLost0 =>
          cases v with
          | false => exact Nat.not_lt_zero 0 hLost0
          | true => exact Nat.not_lt_zero 0 hLost0
      backwardClosed := hCut.backwardClosed
    }⟩
  have hRestored := voluntaryRepairRestoresCompatibility (twoChanBridge true) twoChanObsChannel
    twoChanRights (obsViable (twoChanBoundarySys true) twoChanObsChannel) G (fun _ _ => True)
    twoChanCutDynamics
    (fun j => by cases j <;> rfl)
    (fun s hG => hG true trivial)
    (fun j hj => by
      cases j with
      | false => exact False.elim hj
      | true => exact hCutSeed)
    (fun t Y hGY s hs j => by
      cases j with
      | false => exact (hGY s hs).2.2.1
      | true => exact (hGY s hs).2.2.2)
    (fun t Y hGY => by
      refine ⟨.continuePractice, fun s hs => (hGY s hs).2.1, fun Z ⟨_, _, hZ⟩ s hs => ?_⟩
      obtain ⟨u, hu, hStep, _⟩ := (hZ s).mp hs
      have huProp := hGY u hu
      have hEdgeFalse : twoChanEdgeActiveBool true u.repaired = false := by
        unfold twoChanEdgeActiveBool
        rw [huProp.1]
        rfl
      have hIPres : s.loadI = u.loadI + 1 := by rw [hStep.2]
      have hJPres : s.loadJ = u.loadJ := by
        rw [hStep.2]
        dsimp only
        rw [hEdgeFalse]
        rfl
      have hRepPres : s.repaired = u.repaired := by rw [hStep.2]
      have hWithPres : s.withdrawn = u.withdrawn := by rw [hStep.2]
      exact ⟨hRepPres.trans huProp.1, hWithPres.trans huProp.2.1,
        hIPres.trans (congrArg (· + 1) huProp.2.2.1),
        hJPres.trans huProp.2.2.2⟩)
    (fun t Y a hGY hR => by
      change a = .continuePractice at hR
      subst hR
      refine ⟨fun s hs => (hGY s hs).2.1, fun Z ⟨_, _, hZ⟩ s hs => ?_⟩
      obtain ⟨u, hu, hStep, _⟩ := (hZ s).mp hs
      have huProp := hGY u hu
      have hEdgeFalse : twoChanEdgeActiveBool true u.repaired = false := by
        unfold twoChanEdgeActiveBool
        rw [huProp.1]
        rfl
      have hIPres : s.loadI = u.loadI + 1 := by rw [hStep.2]
      have hJPres : s.loadJ = u.loadJ := by
        rw [hStep.2]
        dsimp only
        rw [hEdgeFalse]
        rfl
      have hRepPres : s.repaired = u.repaired := by rw [hStep.2]
      have hWithPres : s.withdrawn = u.withdrawn := by rw [hStep.2]
      exact ⟨hRepPres.trans huProp.1, hWithPres.trans huProp.2.1,
        hIPres.trans (congrArg (· + 1) huProp.2.2.1),
        hJPres.trans huProp.2.2.2⟩)
  have hRepB0 : ∀ Y, ObsNext (twoChanBoundarySys true) twoChanObsChannel twoChanStartCell .repair Y →
      VoluntaryRepairIn
        (obsViable (twoChanBoundarySys true) twoChanObsChannel)
        (G 0)
        (commonEnabled (twoChanBoundarySys true))
        (ObsNext (twoChanBoundarySys true) twoChanObsChannel)
        (fun _ _ => True) 0 Y := by
    intro Y ⟨_, _, hY⟩
    have hGY : G 0 Y := by
      intro s hs
      obtain ⟨u, hu, hStep, _⟩ := (hY s).mp hs
      have hu0 : u = twoChanStartState := hu
      rw [hu0] at hStep
      rw [hStep.2.2.2]
      exact ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨persistentCompatSubsetObsViable _ _ _ (hRestored.1 0 Y hGY), hGY⟩
  have hRealB1G : VoluntaryRepairIn
      (obsViable (twoChanBoundarySys true) twoChanObsChannel)
      (G 0)
      (commonEnabled (twoChanBoundarySys true))
      (ObsNext (twoChanBoundarySys true) twoChanObsChannel)
      (fun _ _ => True) 1 twoChanStartCell := by
    refine ⟨hViabT, Or.inr ⟨.repair, ⟨?_, ?_, hRepB0⟩, trivial⟩⟩
    · intro s hs
      have hs0 : s = twoChanStartState := hs
      rw [hs0]
      exact ⟨rfl, rfl, Nat.le_refl 1⟩
    · have hStepR : (twoChanBoundarySys true).next twoChanStartState .repair
          { loadI := 0, loadJ := 0, repaired := true, withdrawn := false, budget := 0 } :=
        ⟨rfl, rfl, Nat.le_refl 1, rfl⟩
      exact ⟨obsPosterior (twoChanBoundarySys true) twoChanObsChannel twoChanStartCell .repair
        (show twoChanStartCell.mem twoChanStartState from rfl) hStepR,
        fun s hs => by
          have hs0 : s = twoChanStartState := hs
          rw [hs0]
          exact ⟨rfl, rfl, Nat.le_refl 1⟩,
        twoChanObsChannel.report _ _ _, fun _ => Iff.rfl⟩
  have hRealB1 : VoluntaryRepairIn
      (obsViable (twoChanBoundarySys true) twoChanObsChannel)
      (PersistentCompat (twoChanBoundarySys true) twoChanObsChannel twoChanRights)
      (commonEnabled (twoChanBoundarySys true))
      (ObsNext (twoChanBoundarySys true) twoChanObsChannel)
      (fun _ _ => True) 1 twoChanStartCell :=
    hRestored.2 1 twoChanStartCell hRealB1G
  have hShamNotB1 : ¬ VoluntaryRepairIn
      (obsViable (twoChanBoundarySys false) twoChanObsChannel)
      (PersistentCompat (twoChanBoundarySys false) twoChanObsChannel twoChanRights)
      (commonEnabled (twoChanBoundarySys false))
      (ObsNext (twoChanBoundarySys false) twoChanObsChannel)
      (fun _ _ => True) 1 twoChanStartCell := by
    rintro ⟨_, hStep⟩
    cases hStep with
    | inl hW => exact hNotWF hW
    | inr hAct =>
      rcases hAct with ⟨a, ⟨hComm, _, hNext⟩, _⟩
      cases a with
      | continuePractice =>
        have hStepC : (twoChanBoundarySys false).next twoChanStartState .continuePractice
            { loadI := 1, loadJ := 0, repaired := false, withdrawn := false, budget := 1 } :=
          ⟨rfl, rfl⟩
        let Y := obsPosterior (twoChanBoundarySys false) twoChanObsChannel twoChanStartCell
          .continuePractice (show twoChanStartCell.mem twoChanStartState from rfl) hStepC
        have hObs : ObsNext (twoChanBoundarySys false) twoChanObsChannel twoChanStartCell .continuePractice Y :=
          ⟨hComm, twoChanObsChannel.report _ _ _, fun _ => Iff.rfl⟩
        exact twoChanNotCompatWhenUnrepairedOrSham false Y
          ⟨_, ⟨twoChanStartState, rfl, hStepC, rfl⟩, rfl, Or.inl rfl⟩ (hNext Y hObs).2
      | repair =>
        have hStepR : (twoChanBoundarySys false).next twoChanStartState .repair
            { loadI := 0, loadJ := 0, repaired := true, withdrawn := false, budget := 0 } :=
          ⟨rfl, rfl, Nat.le_refl 1, rfl⟩
        let Y := obsPosterior (twoChanBoundarySys false) twoChanObsChannel twoChanStartCell
          .repair (show twoChanStartCell.mem twoChanStartState from rfl) hStepR
        have hObs : ObsNext (twoChanBoundarySys false) twoChanObsChannel twoChanStartCell .repair Y :=
          ⟨hComm, twoChanObsChannel.report _ _ _, fun _ => Iff.rfl⟩
        exact twoChanNotCompatWhenUnrepairedOrSham false Y
          ⟨_, ⟨twoChanStartState, rfl, hStepR, rfl⟩, rfl, Or.inr rfl⟩ (hNext Y hObs).2
      | withdraw =>
        have hStepW : (twoChanBoundarySys false).next twoChanStartState .withdraw
            { loadI := 0, loadJ := 0, repaired := false, withdrawn := true, budget := 1 } := rfl
        let Y := obsPosterior (twoChanBoundarySys false) twoChanObsChannel twoChanStartCell
          .withdraw (show twoChanStartCell.mem twoChanStartState from rfl) hStepW
        have hObs : ObsNext (twoChanBoundarySys false) twoChanObsChannel twoChanStartCell .withdraw Y :=
          ⟨hComm, twoChanObsChannel.report _ _ _, fun _ => Iff.rfl⟩
        have hWY := (hNext Y hObs).2
        have hK := persistentRightsSubsetSafe (twoChanBoundarySys false) twoChanObsChannel
          twoChanRights hWY .continuePractice rfl
        have hOnC := hK.1
          { loadI := 0, loadJ := 0, repaired := false, withdrawn := true, budget := 1 }
          ⟨twoChanStartState, rfl, hStepW, rfl⟩
        exact Bool.noConfusion hOnC
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, hViabT, hViabF, hNotWT, hNotWF, hRealB1, hShamNotB1⟩

end VoluntaryRepairRestoration

/-! ## 5. Half I ↔ Half II Stopping Core (`uniformStoppingCompatibilityIff` & `realizableStoppingVectorIff`) -/

section UniformStoppingBridge

/-- Physical state of a finite-world stopping system: world `world`, round `round`, and `moored`. -/
structure StopState (W : Type u) : Type u where
  world : W
  round : Nat
  moored : Bool

/-- Stopping plant as a `BoundarySystem` over `StopState W` and `Dao.Core.Models.LandedCatch.Act`:
`floor` requires `round ≤ r world`; `haul` increments `round` while unmoored; `close` moors at
the current `round`; `idle` keeps a moored state safely stationary. -/
def stopBoundarySys {W : Type u} (r : W → Nat) :
    BoundarySystem (StopState W) Act Unit Unit where
  actorWitness := ()
  bearerWitness := ()
  actWitness := .idle
  floor s := s.round ≤ r s.world
  bearerFloor _ s := s.round ≤ r s.world
  floorImpliesBearer _ _ h := h
  on s a := match a with
    | .haul => s.moored = false
    | .close => s.moored = false
    | .idle => s.moored = true
  next s a t := match a with
    | .haul => s.moored = false ∧ t = ⟨s.world, s.round + 1, false⟩
    | .close => s.moored = false ∧ t = ⟨s.world, s.round, true⟩
    | .idle => s.moored = true ∧ t = s
  onSerial s a hOn := match a with
    | .haul => ⟨⟨s.world, s.round + 1, false⟩, hOn, rfl⟩
    | .close => ⟨⟨s.world, s.round, true⟩, hOn, rfl⟩
    | .idle => ⟨s, hOn, rfl⟩
  ordinaryEnabled s a := match a with
    | .haul => s.moored = false
    | .close => s.moored = false
    | .idle => s.moored = true

/-- Observation channel reporting `(t.round, t.moored, h t.world t.round)`.
Note: for `h w n = fishingLog sensor (B w) n`, this reports the pre-closure history `h` even
along `.close` (post-mooring `LandedCatch` states only take `.idle` / `Step.rest` and post-closure
`stopChannel` outputs do not observe post-mooring `brood`/`Healthy` differences). -/
def stopChannel {W : Type u} {Obs : Type v} (h : W → Nat → Obs) :
    ObsChannel (StopState W) Act (Nat × Bool × Obs) where
  report _ _ t := (t.round, t.moored, h t.world t.round)

/-- Required continuation rights `R_ℓ(X, a)`: `haul` is required whenever some compatible
unmoored world in `X` has not yet reached its required output lower bound `ℓ(w)`.
Deactivates automatically once moored (`s.moored = true`). -/
def stopRights {W : Type u} (l : W → Nat) (X : Range (StopState W)) (a : Act) : Prop :=
  a = Act.haul ∧ ∃ s, X.mem s ∧ s.moored = false ∧ s.round < l s.world

/-- Occupied round-`n` fishing observation fiber `X_n(obs) := {⟨w, n, false⟩ | h w n = obs}`. -/
def stopFiber {W : Type u} {Obs : Type v} (h : W → Nat → Obs)
    (n : Nat) (obs : Obs) (hOcc : ∃ w, h w n = obs) : Range (StopState W) where
  mem s := ∃ w, s = ⟨w, n, false⟩ ∧ h w n = obs
  witness := let ⟨w, hw⟩ := hOcc; ⟨⟨w, n, false⟩, w, rfl, hw⟩

/-- Occupied initial round-0 fiber `X₀(o₀) := {⟨w, 0, false⟩ | h w 0 = o₀}`. -/
def stopStartCell {W : Type u} {Obs : Type v} (h : W → Nat → Obs)
    (o₀ : Obs) (hOcc : ∃ w, h w 0 = o₀) : Range (StopState W) :=
  stopFiber h 0 o₀ hOcc

private def allWorldsCanHaul {W : Type u} {Obs : Type v} (eqObs : Obs → Obs → Bool)
    (h : W → Nat → Obs) (r : W → Nat) (n : Nat) (obs : Obs) : List W → Bool
  | [] => true
  | w :: ws => (if eqObs (h w n) obs then Nat.blt n (r w) else true) && allWorldsCanHaul eqObs h r n obs ws

private theorem allWorldsCanHaulTrueIff {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (r : W → Nat) (n : Nat) (obs : Obs) :
    ∀ ws : List W, allWorldsCanHaul eqObs h r n obs ws = true ↔
      ∀ w, w ∈ ws → h w n = obs → n < r w
  | [] => Iff.intro (fun _ _ hMem => nomatch hMem) (fun _ => rfl)
  | w :: ws => by
    constructor
    · intro hAll u hu hObsU
      unfold allWorldsCanHaul at hAll
      cases hChk : (if eqObs (h w n) obs then Nat.blt n (r w) else true) with
      | false =>
        rw [hChk] at hAll
        exact False.elim (Bool.noConfusion hAll)
      | true =>
        rw [hChk] at hAll
        cases hu with
        | head =>
          rw [(hEqObs _ _).mpr hObsU] at hChk
          exact natBltTrueIff.mp hChk
        | tail _ hTail =>
          exact (allWorldsCanHaulTrueIff hEqObs h r n obs ws).mp hAll u hTail hObsU
    · intro hProp
      change ((if eqObs (h w n) obs then Nat.blt n (r w) else true) &&
        allWorldsCanHaul eqObs h r n obs ws) = true
      have hRest := (allWorldsCanHaulTrueIff hEqObs h r n obs ws).mpr
        (fun u hu hObs => hProp u (.tail w hu) hObs)
      cases hEq : eqObs (h w n) obs with
      | false =>
        change (true && allWorldsCanHaul eqObs h r n obs ws) = true
        rw [hRest]
        rfl
      | true =>
        have hLt : n < r w := hProp w (.head ws) ((hEqObs _ _).mp hEq)
        have hBlt : Nat.blt n (r w) = true := natBltTrueIff.mpr hLt
        rw [hBlt]
        change (true && allWorldsCanHaul eqObs h r n obs ws) = true
        rw [hRest]
        rfl

private theorem allWorldsCanHaulFalseWitness {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (r : W → Nat) (n : Nat) (obs : Obs) :
    ∀ ws : List W, allWorldsCanHaul eqObs h r n obs ws = false →
      ∃ v, v ∈ ws ∧ h v n = obs ∧ r v ≤ n
  | [], hF => False.elim (Bool.noConfusion hF)
  | w :: ws, hF => by
    change ((if eqObs (h w n) obs then Nat.blt n (r w) else true) &&
      allWorldsCanHaul eqObs h r n obs ws) = false at hF
    cases hEq : eqObs (h w n) obs with
    | false =>
      rw [hEq] at hF
      change (true && allWorldsCanHaul eqObs h r n obs ws) = false at hF
      change allWorldsCanHaul eqObs h r n obs ws = false at hF
      obtain ⟨v, hv, hObsV, hLeV⟩ := allWorldsCanHaulFalseWitness hEqObs h r n obs ws hF
      exact ⟨v, .tail w hv, hObsV, hLeV⟩
    | true =>
      cases hBlt : Nat.blt n (r w) with
      | false =>
        refine ⟨w, .head ws, (hEqObs _ _).mp hEq, ?_⟩
        match Nat.lt_or_ge n (r w) with
        | .inl hLt => exact False.elim (Bool.noConfusion (hBlt.symm.trans (natBltTrueIff.mpr hLt)))
        | .inr hGe => exact hGe
      | true =>
        rw [hEq, hBlt] at hF
        change (true && allWorldsCanHaul eqObs h r n obs ws) = false at hF
        change allWorldsCanHaul eqObs h r n obs ws = false at hF
        obtain ⟨v, hv, hObsV, hLeV⟩ := allWorldsCanHaulFalseWitness hEqObs h r n obs ws hF
        exact ⟨v, .tail w hv, hObsV, hLeV⟩

private theorem compatDownToHorizon {W : Type u} {Obs : Type v}
    (h : W → Nat → Obs) (hRecall : PerfectRecall h) (r l : W → Nat)
    {w v : W} (hAgree : h w (r v) = h v (r v)) (hW0 : PersistentCompat (stopBoundarySys r)
      (stopChannel h) (stopRights l) (stopStartCell h (h v 0) ⟨v, rfl⟩)) :
    ∀ n : Nat, n ≤ r v → n < l w →
      PersistentCompat (stopBoundarySys r) (stopChannel h) (stopRights l)
        (stopFiber h n (h v n) ⟨v, rfl⟩)
  | 0, _, _ => hW0
  | n + 1, hLe, hLt => by
    have hPrev := compatDownToHorizon h hRecall r l hAgree hW0 n
      (Nat.le_of_lt hLe) (Nat.lt_trans (Nat.lt_succ_self n) hLt)
    have hWn : h w n = h v n := hRecall w v n (r v) (Nat.le_of_lt hLe) hAgree
    have hR : stopRights l (stopFiber h n (h v n) ⟨v, rfl⟩) Act.haul :=
      ⟨rfl, ⟨w, n, false⟩, ⟨w, rfl, hWn⟩, rfl, Nat.lt_trans (Nat.lt_succ_self n) hLt⟩
    have hK := persistentRightsSubsetSafe (stopBoundarySys r) (stopChannel h)
      (stopRights l) hPrev Act.haul hR
    have hObsNext : ObsNext (stopBoundarySys r) (stopChannel h)
        (stopFiber h n (h v n) ⟨v, rfl⟩) Act.haul (stopFiber h (n + 1) (h v (n + 1)) ⟨v, rfl⟩) := by
      refine ⟨hK.1, (n + 1, false, h v (n + 1)), fun t => ?_⟩
      constructor
      · rintro ⟨u, hsEq, hu⟩
        subst hsEq
        refine ⟨⟨u, n, false⟩, ⟨u, rfl, hRecall u v n (n + 1) (Nat.le_succ n) hu⟩, ⟨rfl, rfl⟩, ?_⟩
        change (n + 1, false, h u (n + 1)) = (n + 1, false, h v (n + 1))
        rw [hu]
      · rintro ⟨s, ⟨u, hsEq, _⟩, ⟨_, htEq⟩, hRep⟩
        rw [hsEq] at htEq
        rw [htEq] at hRep ⊢
        have huObs : h u (n + 1) = h v (n + 1) := congrArg (fun p => p.2.2) hRep
        exact ⟨u, rfl, huObs⟩
    exact hK.2 _ hObsNext

/-- **P0-5a (`uniformStoppingCompatibilityIff`):**
on a nonempty (`_w₀ : W`) exhaustive finite world family `worlds` with `PerfectRecall` and decidable
observation equality `eqObs`, persistent compatibility `W_{R_ℓ}` holds on every occupied initial
round-0 fiber `X₀(o₀)` **if and only if** `∀ w v, h w (r v) = h v (r v) → l w ≤ r v` — equivalently,
an observation-compatible uniform stopping rule `π` exists satisfying `ℓ ≤ k_π ≤ r` everywhere. -/
theorem uniformStoppingCompatibilityIff {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (_w₀ : W) (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (hRecall : PerfectRecall h)
    (worlds : List W) (hAll : ∀ w, w ∈ worlds)
    (l r : W → Nat) :
    (∀ (o₀ : Obs) (hOcc : ∃ w, h w 0 = o₀),
      PersistentCompat (stopBoundarySys r) (stopChannel h) (stopRights l)
        (stopStartCell h o₀ hOcc)) ↔
    (∀ w v, h w (r v) = h v (r v) → l w ≤ r v) := by
  constructor
  · intro hCompat w v hAgree
    match Nat.lt_or_ge (r v) (l w) with
    | .inr hGe => exact hGe
    | .inl hLt =>
      have hW0 := hCompat (h v 0) ⟨v, rfl⟩
      have hWrv := compatDownToHorizon h hRecall r l hAgree hW0 (r v) (Nat.le_refl (r v)) hLt
      have hR : stopRights l (stopFiber h (r v) (h v (r v)) ⟨v, rfl⟩) Act.haul :=
        ⟨rfl, ⟨w, r v, false⟩, ⟨w, rfl, hAgree⟩, rfl, hLt⟩
      have hK := persistentRightsSubsetSafe (stopBoundarySys r) (stopChannel h)
        (stopRights l) hWrv Act.haul hR
      have hStepV : (stopBoundarySys r).next ⟨v, r v, false⟩ Act.haul ⟨v, r v + 1, false⟩ :=
        ⟨rfl, rfl⟩
      obtain ⟨Y, hObsY, hMemY⟩ := obsNextLiftOfPhysical (stopBoundarySys r) (stopChannel h)
        hK.1 ⟨v, rfl, rfl⟩ hStepV
      have hFloorY := (gfpPostfixed (persistentCompatOpMono (stopBoundarySys r) (stopChannel h)
        (stopRights l)) Y (hK.2 Y hObsY)).1 ⟨v, r v + 1, false⟩ hMemY
      exact False.elim (Nat.not_succ_le_self (r v) hFloorY)
  · intro hCond o₀ hOcc
    let Reg : Range (StopState W) → Prop := fun X =>
      (∃ n obs, (∀ s, X.mem s ↔ ∃ w, s = ⟨w, n, false⟩ ∧ h w n = obs) ∧
        (∀ w, h w n = obs → n ≤ r w)) ∨
      (∀ s, X.mem s → s.moored = true ∧ s.round ≤ r s.world)
    refine gfpGreatest (K := Reg) (fun X hX => ?_) (stopStartCell h o₀ hOcc)
      (Or.inl ⟨0, o₀, fun _ => Iff.rfl, fun _ _ => Nat.zero_le _⟩)
    cases hX with
    | inl hFish =>
      rcases hFish with ⟨n, obs, hMem, hLe⟩
      have hFloor : ObsFloor (stopBoundarySys r) X := by
        intro s hs
        obtain ⟨w, hsEq, hObsW⟩ := (hMem s).mp hs
        rw [hsEq]
        exact hLe w hObsW
      cases hChk : allWorldsCanHaul eqObs h r n obs worlds with
      | true =>
        have hCanAll : ∀ w, h w n = obs → n < r w := fun w hObsW =>
          (allWorldsCanHaulTrueIff hEqObs h r n obs worlds).mp hChk w (hAll w) hObsW
        have hHaulSafe : obsPreserves (stopBoundarySys r) (stopChannel h) Reg X Act.haul := by
          refine ⟨fun s hs => let ⟨_, hsEq, _⟩ := (hMem s).mp hs; hsEq ▸ rfl,
            fun Y ⟨_, o, hY⟩ => Or.inl ?_⟩
          obtain ⟨t₀, ht₀⟩ := Y.witness
          obtain ⟨s₀, hs₀, hStep₀, ho₀⟩ := (hY t₀).mp ht₀
          obtain ⟨u₀, hs₀Eq, hu₀Obs⟩ := (hMem s₀).mp hs₀
          rw [hs₀Eq] at hStep₀
          rw [hStep₀.2] at ho₀
          have hoVal : o = (n + 1, false, h u₀ (n + 1)) := ho₀.symm
          refine ⟨n + 1, h u₀ (n + 1), fun t => ?_, fun w hObsW =>
            hCanAll w ((hRecall w u₀ n (n + 1) (Nat.le_succ n) hObsW).trans hu₀Obs)⟩
          constructor
          · intro ht
            obtain ⟨su, hsu, hStepU, hoU⟩ := (hY t).mp ht
            obtain ⟨wu, hsuEq, _⟩ := (hMem su).mp hsu
            rw [hsuEq] at hStepU
            rw [hStepU.2] at hoU ⊢
            have hRepEq := hoU.trans hoVal
            exact ⟨wu, rfl, congrArg (fun p => p.2.2) hRepEq⟩
          · rintro ⟨w, htEq, hObsW⟩
            rw [htEq]
            have hwn : h w n = obs :=
              (hRecall w u₀ n (n + 1) (Nat.le_succ n) hObsW).trans hu₀Obs
            refine (hY ⟨w, n + 1, false⟩).mpr ⟨⟨w, n, false⟩, (hMem _).mpr ⟨w, rfl, hwn⟩, ⟨rfl, rfl⟩, ?_⟩
            change (n + 1, false, h w (n + 1)) = o
            rw [hoVal, hObsW]
        refine ⟨hFloor, ⟨Act.haul, hHaulSafe⟩, fun a ⟨haEq, _⟩ => haEq ▸ hHaulSafe⟩
      | false =>
        obtain ⟨v, _, hObsV, hRvLe⟩ :=
          allWorldsCanHaulFalseWitness hEqObs h r n obs worlds hChk
        have hRvEq : r v = n := Nat.le_antisymm hRvLe (hLe v hObsV)
        have hNoR : ∀ a, ¬ stopRights l X a := by
          intro a ⟨_, s, hs, _, hLt⟩
          obtain ⟨w, hsEq, hObsW⟩ := (hMem s).mp hs
          rw [hsEq] at hLt
          have hAgree : h w (r v) = h v (r v) := hRvEq.symm ▸ (hObsW.trans hObsV.symm)
          exact Nat.not_le_of_gt hLt (hRvEq ▸ hCond w v hAgree)
        have hCloseSafe : obsPreserves (stopBoundarySys r) (stopChannel h) Reg X Act.close := by
          refine ⟨fun s hs => let ⟨_, hsEq, _⟩ := (hMem s).mp hs; hsEq ▸ rfl,
            fun Y ⟨_, _, hY⟩ => Or.inr fun t ht => ?_⟩
          obtain ⟨s, hs, hStep, _⟩ := (hY t).mp ht
          obtain ⟨w, hsEq, hObsW⟩ := (hMem s).mp hs
          rw [hsEq] at hStep
          rw [hStep.2]
          exact ⟨rfl, hLe w hObsW⟩
        exact ⟨hFloor, ⟨Act.close, hCloseSafe⟩, fun a hR => False.elim (hNoR a hR)⟩
    | inr hMoored =>
      have hFloor : ObsFloor (stopBoundarySys r) X := fun s hs => (hMoored s hs).2
      have hNoR : ∀ a, ¬ stopRights l X a := by
        intro a ⟨_, s, hs, hUnm, _⟩
        exact Bool.noConfusion ((hMoored s hs).1.symm.trans hUnm)
      have hIdleSafe : obsPreserves (stopBoundarySys r) (stopChannel h) Reg X Act.idle := by
        refine ⟨fun s hs => (hMoored s hs).1, fun Y ⟨_, _, hY⟩ => Or.inr fun t ht => ?_⟩
        obtain ⟨s, hs, hStep, _⟩ := (hY t).mp ht
        rw [hStep.2]
        exact hMoored s hs
      exact ⟨hFloor, ⟨Act.idle, hIdleSafe⟩, fun a hR => False.elim (hNoR a hR)⟩

/-- Full three-way equivalence coupling `W_{R_ℓ}`, `∀ w v, h w (r v) = h v (r v) → l w ≤ r v`,
and `uniformStoppingIff`. -/
theorem uniformStoppingCompatibilityFullIff {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (w₀ : W) (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (hRecall : PerfectRecall h)
    (worlds : List W) (hAll : ∀ w, w ∈ worlds)
    (l r : W → Nat) :
    ((∀ (o₀ : Obs) (hOcc : ∃ w, h w 0 = o₀),
      PersistentCompat (stopBoundarySys r) (stopChannel h) (stopRights l)
        (stopStartCell h o₀ hOcc)) ↔
     (∀ w v, h w (r v) = h v (r v) → l w ≤ r v)) ∧
    ((∀ w v, h w (r v) = h v (r v) → l w ≤ r v) ↔
     (∃ (π : Nat → Obs → Bool) (k : W → Nat),
       ∀ w, StopsAt h π w (k w) ∧ l w ≤ k w ∧ k w ≤ r w)) :=
  ⟨uniformStoppingCompatibilityIff w₀ hEqObs h hRecall worlds hAll l r,
   (uniformStoppingIff hEqObs h hRecall worlds hAll l r).symm⟩

private def eqListBool {O : Type} (eqO : O → O → Bool) : List O → List O → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => eqO x y && eqListBool eqO xs ys

private theorem eqListTrue {O : Type} {eqO : O → O → Bool}
    (hEqO : ∀ x y, eqO x y = true ↔ x = y) :
    ∀ xs ys : List O, eqListBool eqO xs ys = true ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => False.elim (Bool.noConfusion h), fun h => nomatch h⟩
  | _ :: _, [] => ⟨fun h => False.elim (Bool.noConfusion h), fun h => nomatch h⟩
  | x :: xs, y :: ys => by
    constructor
    · intro hx
      change (eqO x y && eqListBool eqO xs ys) = true at hx
      cases hHead : eqO x y with
      | false =>
        rw [hHead] at hx
        exact False.elim (Bool.noConfusion hx)
      | true =>
        rw [hHead] at hx
        have ex := (hEqO x y).mp hHead
        have exs := (eqListTrue hEqO xs ys).mp hx
        subst ex
        subst exs
        rfl
    · intro hx
      cases hx
      change (eqO x x && eqListBool eqO xs xs) = true
      rw [(hEqO x x).mpr rfl, (eqListTrue hEqO xs xs).mpr rfl]
      rfl

/-- Embed `StopState W` into `Dao.Core.Models.LandedCatch.State` under initial breeder stock `B`.
Scope note (safe fishing-prefix simulation, NOT unrestricted step/post-closure observation
isomorphism):
- `stopBoundarySys` leaves `.haul` enabled whenever `s.moored = false` (even at `s.round = H`,
  where `LandedCatch.Step` disables `.haul`) and detects `r w < round` via `floor`.
- Along the safe prefix (`n < r w` for `.haul`, `n ≤ r w` for `.close`, and `.idle` once moored),
  `stopBoundarySys` simulates `LandedCatch.plant H` step-for-step, preserving `Healthy` and
  post-mooring `d`-shock reserve `2 + d ≤ brood`.
- At `n = H` (`r w = H`), `LandedCatch.Step.tieUp` closes unconditionally via `H ≤ n` even if a
  rule `ask` returns `true` (whereas `StopsAt` requires `ask (k w) = false`).
- `stopChannel` carries pre-closure `fishingLog` across `.haul` and `.close` (post-closure
  `LandedCatch` sensor differences are irrelevant to `SafeYieldShock` because moored states only
  admit `Step.rest`). -/
def toLandedState {W : Type u} (B : W → Nat) (s : StopState W) : State :=
  if s.moored then State.moored (B s.world - (s.round + 1)) s.round
  else State.fishing (B s.world - s.round) s.round

/-- General `d`-shock-safe horizon `min H (B w - (3 + d))` (handles season-capped lakes too). -/
def landedShockHorizon {W : Type u} (H d : Nat) (B : W → Nat) (w : W) : Nat :=
  natMin H (B w - (3 + d))

private theorem addLeOfSubLe {a b c : Nat} (hbc : b ≤ c) (hac : a ≤ c - b) : a + b ≤ c :=
  Nat.le_trans (Nat.add_le_add_right hac b) (Nat.le_of_eq (subAddCancel hbc))

private theorem subSuccEq {n k : Nat} (h : k + 1 ≤ n) : n - k = (n - (k + 1)) + 1 := by
  have h1 := subAddCancel h
  apply addRightCancel k
  rw [subAddCancel (Nat.le_trans (Nat.le_succ k) h)]
  rw [Nat.add_right_comm (n - (k + 1)) 1 k]
  exact h1.symm

theorem bestSafeShockOfMin {H B d : Nat} (hB : 3 + d ≤ B) :
    BestSafeShock H B d (natMin H (B - (3 + d))) := by
  let k := natMin H (B - (3 + d))
  have hkH : k ≤ H := natMinLeLeft H (B - (3 + d))
  have hkSub : k ≤ B - (3 + d) := natMinLeRight H (B - (3 + d))
  have hkSum : k + (3 + d) ≤ B := addLeOfSubLe hB hkSub
  let rem := B - (k + 1)
  have hk1Le : k + 1 ≤ B :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.le_add_right 3 d)) k) hkSum
  have hBDecomp : B = k + (rem + 1) := by
    have h1 : k + (rem + 1) = (rem + 1) + k := Nat.add_comm k (rem + 1)
    rw [h1, Nat.add_right_comm rem 1 k]
    exact (subAddCancel hk1Le).symm
  have hRes : 2 + d ≤ rem := by
    apply leOfAddLeAddLeft (k := k + 1)
    have hAdd : k + 1 + rem = B := (Nat.add_comm (k + 1) rem).trans (subAddCancel hk1Le)
    rw [hAdd]
    have hRearr : k + 1 + (2 + d) = k + (3 + d) := by
      rw [Nat.add_assoc k 1 (2 + d), Nat.add_comm 1 (2 + d), Nat.add_right_comm 2 d 1]
    exact hRearr ▸ hkSum
  have hGo : ∀ j, j < k → cutoff k j = true := fun j hj => itePos' hj
  have hStop : cutoff k k = false := iteNeg' (Nat.lt_irrefl k)
  have hPre : Reach (fleet H (cutoff k)) (fishing B 0) (fishing (rem + 1) k) :=
    haulPrefix H (cutoff k) B k rem hkH hGo hBDecomp
  have hReach : Reach (fleet H (cutoff k)) (fishing B 0) (moored rem k) :=
    Reach.trans hPre (Reach.ofStep (Step.tieUp rem k (.inl hStop) : Step H (cutoff k) _ _ _))
  have hSafe : SafeYield H B (cutoff k) k :=
    hBDecomp ▸ safeStop hkH (Nat.le_trans (Nat.le_add_right 2 d) hRes) hGo (.inl hStop)
  have hGood : SafeYieldShock H B d (cutoff k) k := ⟨⟨rem, hReach, hRes⟩, hSafe.2⟩
  have hUpper : ∀ ask j, SafeYieldShock H B d ask j → j ≤ k := by
    intro ask j hj
    obtain ⟨hjH, hjSum⟩ := safeShockBound hj
    exact leNatMin hjH (leSubOfAddLe (Nat.add_comm (3 + d) j ▸ hjSum))
  exact ⟨⟨cutoff k, hGood⟩, hUpper⟩

private theorem stepMooredOnlyIdle {H : Nat} {ask : Nat → Bool} {r n : Nat} {a : Act} {y' : State}
    (h : Step H ask (moored r n) a y') : a = Act.idle ∧ y' = moored r n := by
  have hDet : ∀ x, x = moored r n → Step H ask x a y' → a = Act.idle ∧ y' = moored r n := by
    intro x hx hStep
    cases hStep with
    | land _ _ _ _ => exact State.noConfusion hx
    | tieUp _ _ _ => exact State.noConfusion hx
    | rest r0 n0 =>
      have h1 : r0 = r := congrArg brood hx
      have h2 : n0 = n := congrArg catchCount hx
      subst h1
      subst h2
      exact ⟨rfl, rfl⟩
  exact hDet _ rfl h

/-- Safe fishing-prefix simulation predicate for `stopBoundarySys r` vs `LandedCatch.plant H` / `fleet H`:
healthy embeddings (`s.round ≤ r w`), deterministic `.haul` along `n < r w` (both open-loop `plant`
and closed-loop `Step H ask` when `ask n = true`), deterministic `.close` along `n ≤ r w`
(both open-loop `plant` and closed-loop `Step H ask` when `ask n = false`), and post-mooring
`.idle` / `Step.rest`. -/
def LandedSafePrefixSim {W : Type u} (H d : Nat) (B : W → Nat) : Prop :=
  let r := landedShockHorizon H d B
  (∀ s : StopState W, s.round ≤ r s.world →
    Healthy (toLandedState B s) ∧ (s.moored = true → 2 + d ≤ brood (toLandedState B s))) ∧
  (∀ w n, n < r w →
    (stopBoundarySys r).next ⟨w, n, false⟩ Act.haul ⟨w, n + 1, false⟩ ∧
    (plant H).step (toLandedState B ⟨w, n, false⟩) Act.haul (toLandedState B ⟨w, n + 1, false⟩) ∧
    (∀ ask, ask n = true →
      Step H ask (toLandedState B ⟨w, n, false⟩) Act.haul (toLandedState B ⟨w, n + 1, false⟩)) ∧
    (∀ ask a y', ask n = true → Step H ask (toLandedState B ⟨w, n, false⟩) a y' →
      a = Act.haul ∧ y' = toLandedState B ⟨w, n + 1, false⟩)) ∧
  (∀ w n, n ≤ r w →
    (stopBoundarySys r).next ⟨w, n, false⟩ Act.close ⟨w, n, true⟩ ∧
    (plant H).step (toLandedState B ⟨w, n, false⟩) Act.close (toLandedState B ⟨w, n, true⟩) ∧
    (∀ ask, ask n = false →
      Step H ask (toLandedState B ⟨w, n, false⟩) Act.close (toLandedState B ⟨w, n, true⟩)) ∧
    (∀ ask a y', ask n = false → Step H ask (toLandedState B ⟨w, n, false⟩) a y' →
      a = Act.close ∧ y' = toLandedState B ⟨w, n, true⟩)) ∧
  (∀ w n,
    (stopBoundarySys r).next ⟨w, n, true⟩ Act.idle ⟨w, n, true⟩ ∧
    (plant H).step (toLandedState B ⟨w, n, true⟩) Act.idle (toLandedState B ⟨w, n, true⟩) ∧
    (∀ ask m a y', Step H ask (moored m n) a y' → a = Act.idle ∧ y' = moored m n))

/-- **Safe-prefix physical simulation (`landedCatchSafePrefixStepSim`):**
for `B w ≥ 3 + d` and `r w = natMin H (B w - (3 + d))`, establishes `LandedSafePrefixSim H d B`. -/
theorem landedCatchSafePrefixStepSim {W : Type u} (H d : Nat) (B : W → Nat)
    (hB : ∀ w, 3 + d ≤ B w) : LandedSafePrefixSim H d B := by
  dsimp only [LandedSafePrefixSim]
  let r := landedShockHorizon H d B
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have hBound : s.round + (3 + d) ≤ B s.world :=
      addLeOfSubLe (hB s.world) (Nat.le_trans hs (natMinLeRight H (B s.world - (3 + d))))
    cases hm : s.moored with
    | false =>
      have h3d : 3 + d ≤ B s.world - s.round :=
        leSubOfAddLe (Nat.add_comm s.round (3 + d) ▸ hBound)
      have hHealthy : 2 ≤ B s.world - s.round :=
        Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_add_right 3 d) h3d)
      refine ⟨?_, fun hF => False.elim (Bool.noConfusion hF)⟩
      change 2 ≤ brood (if s.moored then _ else _)
      rw [hm]
      exact hHealthy
    | true =>
      have h13 : (s.round + 1) + (2 + d) ≤ B s.world := by
        have hEq : (s.round + 1) + (2 + d) = s.round + (3 + d) := by
          rw [Nat.add_assoc s.round 1 (2 + d), Nat.add_comm 1 (2 + d), Nat.add_right_comm 2 d 1]
        exact hEq ▸ hBound
      have h2d : 2 + d ≤ B s.world - (s.round + 1) :=
        leSubOfAddLe (Nat.add_comm (s.round + 1) (2 + d) ▸ h13)
      have hHealthy : 2 ≤ B s.world - (s.round + 1) :=
        Nat.le_trans (Nat.le_add_right 2 d) h2d
      change Healthy (if s.moored then _ else _) ∧ (_ → 2 + d ≤ brood (if s.moored then _ else _))
      rw [hm]
      exact ⟨hHealthy, fun _ => h2d⟩
  · intro w n hnLt
    have hSeason : n < H := Nat.lt_of_lt_of_le hnLt (natMinLeLeft H (B w - (3 + d)))
    have hn1Sub : n + 1 ≤ B w - (3 + d) := Nat.le_trans hnLt (natMinLeRight H (B w - (3 + d)))
    have hn1Sum : (n + 1) + (3 + d) ≤ B w := addLeOfSubLe (hB w) hn1Sub
    have h2nLe : n + 2 ≤ B w := by
      have h23 : n + 2 ≤ (n + 1) + (3 + d) := by
        rw [Nat.add_assoc n 1 (3 + d)]
        exact Nat.add_le_add_left
          (Nat.add_le_add_left (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.le_add_right 3 d)) 1) n
      exact Nat.le_trans h23 hn1Sum
    have hStepEq1 : B w - n = (B w - (n + 2)) + 2 := by
      have h1 : B w - (n + 1) = (B w - (n + 2)) + 1 := subSuccEq h2nLe
      have h2 : B w - n = (B w - (n + 1)) + 1 := subSuccEq (Nat.le_trans (Nat.le_succ (n + 1)) h2nLe)
      rw [h2, h1]
    have hStepEq2 : B w - (n + 1) = (B w - (n + 2)) + 1 := subSuccEq h2nLe
    have hFwd : ∀ ask, ask n = true →
        Step H ask (toLandedState B ⟨w, n, false⟩) Act.haul (toLandedState B ⟨w, n + 1, false⟩) := by
      intro ask hAsk
      change Step H ask (fishing (B w - n) n) .haul (fishing (B w - (n + 1)) (n + 1))
      rw [hStepEq1, hStepEq2]
      exact Step.land (B w - (n + 2)) n hSeason hAsk
    refine ⟨⟨rfl, rfl⟩, ⟨raw, hFwd raw rfl⟩, hFwd, ?_⟩
    intro ask a y' hAsk hStep
    change Step H ask (fishing (B w - n) n) a y' at hStep
    rw [hStepEq1] at hStep
    have hDet : ∀ x, x = fishing (B w - (n + 2) + 2) n → Step H ask x a y' →
        a = Act.haul ∧ y' = fishing (B w - (n + 1)) (n + 1) := by
      intro x hx hS
      cases hS with
      | land r0 n0 _ _ =>
        have h1 : r0 + 2 = (B w - (n + 2)) + 2 := congrArg brood hx
        have h2 : n0 = n := congrArg catchCount hx
        have hr : r0 = B w - (n + 2) := Nat.succ.inj (Nat.succ.inj h1)
        subst hr
        subst h2
        exact ⟨rfl, congrArg (fun m => fishing m (n0 + 1)) hStepEq2.symm⟩
      | tieUp r0 n0 hReason =>
        have h1 : r0 + 1 = (B w - (n + 2)) + 2 := congrArg brood hx
        have h2 : n0 = n := congrArg catchCount hx
        cases hReason with
        | inl hFalse => exact False.elim (boolTrueFalseNe (hAsk.symm.trans (h2 ▸ hFalse)))
        | inr hOr =>
          cases hOr with
          | inl hGeH => exact False.elim (Nat.not_le_of_gt hSeason (h2 ▸ hGeH))
          | inr hR0 =>
            rw [hR0] at h1
            exact False.elim (Nat.noConfusion (Nat.succ.inj h1))
      | rest _ _ => exact State.noConfusion hx
    exact hDet _ rfl hStep
  · intro w n hnLe
    have hnSum : n + (3 + d) ≤ B w :=
      addLeOfSubLe (hB w) (Nat.le_trans hnLe (natMinLeRight H (B w - (3 + d))))
    have hn1Le : n + 1 ≤ B w :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.le_add_right 3 d)) n) hnSum
    have hCloseEq : B w - n = (B w - (n + 1)) + 1 := subSuccEq hn1Le
    have hFwd : ∀ ask, ask n = false →
        Step H ask (toLandedState B ⟨w, n, false⟩) Act.close (toLandedState B ⟨w, n, true⟩) := by
      intro ask hAsk
      change Step H ask (fishing (B w - n) n) .close (moored (B w - (n + 1)) n)
      rw [hCloseEq]
      exact Step.tieUp (B w - (n + 1)) n (.inl hAsk)
    refine ⟨⟨rfl, rfl⟩, ⟨fun _ => false, hFwd (fun _ => false) rfl⟩, hFwd, ?_⟩
    intro ask a y' hAsk hStep
    change Step H ask (fishing (B w - n) n) a y' at hStep
    rw [hCloseEq] at hStep
    have hDet : ∀ x, x = fishing (B w - (n + 1) + 1) n → Step H ask x a y' →
        a = Act.close ∧ y' = moored (B w - (n + 1)) n := by
      intro x hx hS
      cases hS with
      | land _ n0 _ hTrue =>
        have h2 : n0 = n := congrArg catchCount hx
        exact False.elim (boolTrueFalseNe ((h2 ▸ hTrue).symm.trans hAsk))
      | tieUp r0 n0 _ =>
        have h1 : r0 + 1 = (B w - (n + 1)) + 1 := congrArg brood hx
        have h2 : n0 = n := congrArg catchCount hx
        have hr : r0 = B w - (n + 1) := Nat.succ.inj h1
        subst hr
        subst h2
        exact ⟨rfl, rfl⟩
      | rest _ _ => exact State.noConfusion hx
    exact hDet _ rfl hStep
  · intro w n
    exact ⟨⟨rfl, rfl⟩, ⟨raw, Step.rest _ n⟩, fun _ _ _ _ hStep => stepMooredOnlyIdle hStep⟩

private theorem landedPrefixReachOfSim {W : Type u} (H d : Nat) (B : W → Nat)
    (hSim : LandedSafePrefixSim H d B) (w : W) (k : Nat) (hkLe : k ≤ landedShockHorizon H d B w)
    (ask : Nat → Bool) (hGo : ∀ j, j < k → ask j = true) :
    ∀ n, n ≤ k → Reach (fleet H ask) (toLandedState B ⟨w, 0, false⟩) (toLandedState B ⟨w, n, false⟩)
  | 0, _ => Reach.refl _ _
  | n + 1, hnSucc => by
    have hnLeK : n ≤ k := Nat.le_trans (Nat.le_succ n) hnSucc
    have hnLtK : n < k := hnSucc
    have hnLtR : n < landedShockHorizon H d B w := Nat.lt_of_lt_of_le hnLtK hkLe
    exact Reach.trans (landedPrefixReachOfSim H d B hSim w k hkLe ask hGo n hnLeK)
      (Reach.ofStep ((hSim.2.1 w n hnLtR).2.2.1 ask (hGo n hnLtK)))

private theorem landedSafeYieldOfSim {W : Type u} (H d : Nat) (B : W → Nat)
    (hSim : LandedSafePrefixSim H d B) (w : W) (k : Nat) (hkLe : k ≤ landedShockHorizon H d B w)
    (ask : Nat → Bool) (hGo : ∀ j, j < k → ask j = true) (hStop : ask k = false) :
    SafeYieldShock H (B w) d ask k := by
  have hReach0 : fishing (B w) 0 = toLandedState B ⟨w, 0, false⟩ :=
    congrArg (fun m => fishing m 0) (Nat.sub_zero (B w)).symm
  have hPre := landedPrefixReachOfSim H d B hSim w k hkLe ask hGo k (Nat.le_refl k)
  have hClose := (hSim.2.2.1 w k hkLe).2.2.1 ask hStop
  have hReach : Reach (fleet H ask) (fishing (B w) 0) (moored (B w - (k + 1)) k) :=
    hReach0 ▸ Reach.trans hPre (Reach.ofStep hClose)
  have hRes : 2 + d ≤ B w - (k + 1) := (hSim.1 ⟨w, k, true⟩ hkLe).2 rfl
  let P : State → Prop := fun y =>
    (∃ n, n ≤ k ∧ y = toLandedState B ⟨w, n, false⟩) ∨
    y = toLandedState B ⟨w, k, true⟩
  have hInv : Invariant (fleet H ask) P := by
    intro s a t hStep hs
    cases hs with
    | inl hFish =>
      rcases hFish with ⟨n, hnLeK, rfl⟩
      cases Nat.lt_or_eq_of_le hnLeK with
      | inl hnLtK =>
        have hnLtR : n < landedShockHorizon H d B w := Nat.lt_of_lt_of_le hnLtK hkLe
        have hEq := (hSim.2.1 w n hnLtR).2.2.2 ask a t (hGo n hnLtK) hStep
        exact Or.inl ⟨n + 1, hnLtK, hEq.2⟩
      | inr hnEqK =>
        subst hnEqK
        have hEq := (hSim.2.2.1 w n hkLe).2.2.2 ask a t hStop hStep
        exact Or.inr hEq.2
    | inr hMoored =>
      subst hMoored
      have hEq := (hSim.2.2.2 w k).2.2 ask (B w - (k + 1)) a t hStep
      exact Or.inr hEq.2
  have hViab : ViabilityKernel (fleet H ask) Healthy (fishing (B w) 0) := by
    intro y hy
    have hy' : Reach (fleet H ask) (toLandedState B ⟨w, 0, false⟩) y := hReach0 ▸ hy
    cases hInv.reach hy' (Or.inl ⟨0, Nat.zero_le k, rfl⟩) with
    | inl hFish =>
      rcases hFish with ⟨n, hnLeK, rfl⟩
      exact (hSim.1 ⟨w, n, false⟩ (Nat.le_trans hnLeK hkLe)).1
    | inr hMoored =>
      subst hMoored
      exact (hSim.1 ⟨w, k, true⟩ hkLe).1
  exact ⟨⟨B w - (k + 1), hReach, hRes⟩, hViab⟩

/-- Closed-loop stopping-policy correspondence: any observation-compatible rule `π` realizing
`StopsAt (fun w n => fishingLog sensor (B w) n) π w (k w)` within `k w ≤ natMin H (B w - (3 + d))`
derives `SafeYieldShock H (B w) d` on `LandedCatch.fleet` directly from `LandedSafePrefixSim H d B`,
matches `stopChannel` on pre-closure `.haul`/`.close` steps (`fishingLog`), leaves post-mooring
evolution as `.idle` (`Step.rest`) only (so post-closure sensor differences are irrelevant to
`SafeYieldShock`), and notes that at season cap `n = H`, `LandedCatch.Step.tieUp` closes
unconditionally via `H ≤ n` even when `ask H = true`. -/
theorem landedCatchStoppingRunCorrespondence {W : Type u} {O : Type}
    (H d : Nat) (sensor : State → O) (B : W → Nat) (hB : ∀ w, 3 + d ≤ B w)
    (π : Nat → List O → Bool) (k : W → Nat)
    (hStops : ∀ w, StopsAt (fun w' n => fishingLog sensor (B w') n) π w (k w) ∧
      k w ≤ landedShockHorizon H d B w) :
    (∀ w,
      SafeYieldShock H (B w) d (fun n => π n (fishingLog sensor (B w) n)) (k w) ∧
      (∀ n, (stopChannel (fun w' n' => fishingLog sensor (B w') n')).report
          ⟨w, n, false⟩ Act.haul ⟨w, n + 1, false⟩ =
        (n + 1, false, sensor (toLandedState B ⟨w, n + 1, false⟩) :: fishingLog sensor (B w) n)) ∧
      (∀ n, (stopChannel (fun w' n' => fishingLog sensor (B w') n')).report
          ⟨w, n, false⟩ Act.close ⟨w, n, true⟩ =
        (n, true, fishingLog sensor (B w) n)) ∧
      (∀ ask m a y', Step H ask (moored m (k w)) a y' → a = Act.idle ∧ y' = moored m (k w))) ∧
    (∀ ask m, Step H ask (fishing (m + 1) H) Act.close (moored m H)) := by
  have hSim := landedCatchSafePrefixStepSim H d B hB
  refine ⟨fun w => ?_, fun ask m => Step.tieUp m H (.inr (.inl (Nat.le_refl H)))⟩
  exact ⟨landedSafeYieldOfSim H d B hSim w (k w) (hStops w).2
      (fun n => π n (fishingLog sensor (B w) n)) (hStops w).1.1 (hStops w).1.2,
    fun _ => rfl, fun _ => rfl,
    fun ask m a y' hStep => (hSim.2.2.2 w (k w)).2.2 ask m a y' hStep⟩

/-- Coupled `Dao.Core.Models.LandedCatch` specialization (`B w ≥ 3 + d`, `r w := natMin H (B w - (3 + d))`)
certifying:
1. `BestSafeShock H (B w) d (r w)` for every world;
2. Safe fishing-prefix physical simulation `LandedSafePrefixSim H d B` (`n < r w` `.haul`,
   `n ≤ r w` `.close`, `.idle` / `Step.rest`, noting `LandedCatch.Step` disables `.haul` at
   `n = H` while allowing `Step.tieUp` via `H ≤ n` even if `ask H = true`);
3. Exact `W_{R_ℓ}` compatibility equivalence on occupied round-0 fibers;
4. From `W_{R_ℓ}` compatibility, an attainable `SafeYieldShock` closed-loop run on
   `LandedCatch.fleet`, together with pre-closure `.haul`/`.close` `stopChannel` observation equality
   and post-mooring `.idle`-only irrelevance to `SafeYieldShock`. -/
theorem landedCatchStoppingCompatibilityIff {W : Type u} {O : Type}
    (w₀ : W) (eqO : O → O → Bool) (hEqO : ∀ x y, eqO x y = true ↔ x = y)
    (H d : Nat) (sensor : State → O) (B l : W → Nat)
    (hB : ∀ w, 3 + d ≤ B w)
    (worlds : List W) (hAll : ∀ w, w ∈ worlds) :
    let r : W → Nat := landedShockHorizon H d B
    let h : W → Nat → List O := fun w n => fishingLog sensor (B w) n
    (∀ w, BestSafeShock H (B w) d (r w)) ∧
    LandedSafePrefixSim H d B ∧
    ((∀ (o₀ : List O) (hOcc : ∃ w, h w 0 = o₀),
      PersistentCompat (stopBoundarySys r) (stopChannel h) (stopRights l)
        (stopStartCell h o₀ hOcc)) ↔
     (∀ w v, h w (r v) = h v (r v) → l w ≤ r v)) ∧
    ((∀ (o₀ : List O) (hOcc : ∃ w, h w 0 = o₀),
      PersistentCompat (stopBoundarySys r) (stopChannel h) (stopRights l)
        (stopStartCell h o₀ hOcc)) →
     (∃ (π : Nat → List O → Bool) (k : W → Nat),
        ∀ w, StopsAt h π w (k w) ∧ l w ≤ k w ∧ k w ≤ r w ∧
          SafeYieldShock H (B w) d (fun n => π n (fishingLog sensor (B w) n)) (k w) ∧
          (∀ n, (stopChannel h).report ⟨w, n, false⟩ Act.haul ⟨w, n + 1, false⟩ =
            (n + 1, false, sensor (toLandedState B ⟨w, n + 1, false⟩) :: h w n)) ∧
          (∀ n, (stopChannel h).report ⟨w, n, false⟩ Act.close ⟨w, n, true⟩ =
            (n, true, h w n)) ∧
          (∀ ask m a y', Step H ask (moored m (k w)) a y' → a = Act.idle ∧ y' = moored m (k w))) ∧
      (∀ ask m, Step H ask (fishing (m + 1) H) Act.close (moored m H))) := by
  intro r h
  have hCompatIff := uniformStoppingCompatibilityIff w₀ (eqObs := eqListBool eqO)
    (eqListTrue hEqO) h (fishingLogPerfectRecall sensor B) worlds hAll l r
  refine ⟨fun w => bestSafeShockOfMin (hB w), landedCatchSafePrefixStepSim H d B hB,
    hCompatIff, fun hCompat => ?_⟩
  obtain ⟨π, k, hk⟩ := (uniformStoppingIff (eqListTrue hEqO) h (fishingLogPerfectRecall sensor B)
    worlds hAll l r).mpr (hCompatIff.mp hCompat)
  have hRun := landedCatchStoppingRunCorrespondence H d sensor B hB π k
    (fun w => ⟨(hk w).1, (hk w).2.2⟩)
  exact ⟨⟨π, k, fun w =>
    ⟨(hk w).1, (hk w).2.1, (hk w).2.2, (hRun.1 w).1, (hRun.1 w).2.1, (hRun.1 w).2.2.1, (hRun.1 w).2.2.2⟩⟩,
    hRun.2⟩

/-- Information-coupled realizability of an exact stopping vector `k : W → Nat`. -/
def RealizableStoppingVector {W : Type u} {Obs : Type v}
    (h : W → Nat → Obs) (r k : W → Nat) : Prop :=
  ∃ π : Nat → Obs → Bool, ∀ w, StopsAt h π w (k w) ∧ k w ≤ r w

/-- **P0-5b (`realizableStoppingVectorIff`):**
a stopping vector `k : W → Nat` is realizable by an observation-compatible rule `π` within
safe bounds `r` **iff** `∀ w, k w ≤ r w` AND `∀ w v, h w (k v) = h v (k v) → k w ≤ k v`. -/
theorem realizableStoppingVectorIff {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs)
    (worlds : List W) (hAll : ∀ w, w ∈ worlds)
    (r k : W → Nat) :
    RealizableStoppingVector h r k ↔
      (∀ w, k w ≤ r w) ∧ (∀ w v, h w (k v) = h v (k v) → k w ≤ k v) := by
  constructor
  · rintro ⟨π, hStops⟩
    refine ⟨fun w => (hStops w).2, fun w v hAgree => ?_⟩
    have hStopW : π (k v) (h w (k v)) = false := by
      rw [hAgree]
      exact (hStops v).1.2
    match Nat.lt_or_ge (k v) (k w) with
    | .inl hLt => exact False.elim (boolTrueFalseNe (((hStops w).1.1 (k v) hLt).symm.trans hStopW))
    | .inr hGe => exact hGe
  · rintro ⟨hLeR, hCoupled⟩
    refine ⟨optimalStopPolicy eqObs h k worlds, fun w => ?_⟩
    have hOptStops := optimalStopPolicyStopsAt hEqObs h k worlds w (hAll w)
    obtain ⟨v, _, hAgree, hOptEq⟩ := optimalSafeStopAttained hEqObs h k worlds w (hAll w)
    have hOptIsK : optimalSafeStop eqObs h k worlds w = k w :=
      Nat.le_antisymm (optimalSafeStopLeSelf eqObs h k worlds w)
        (hOptEq ▸ hCoupled w v hAgree)
    exact ⟨hOptIsK ▸ hOptStops, hLeR w⟩

/-- Concrete refutation of coordinatewise interval sufficiency: on two permanently blind worlds
with `r = (4, 4)`, vector `(1, 3)` lies inside `[0, 4] × [0, 4]` yet is NOT realizable. -/
theorem indistinguishableCoordinateVectorNotRealizable :
    let h : Bool → Nat → Unit := fun _ _ => ()
    let r : Bool → Nat := fun _ => 4
    let k : Bool → Nat := fun b => if b then 3 else 1
    (∀ b, k b ≤ r b) ∧ ¬ RealizableStoppingVector h r k := by
  intro h r k
  refine ⟨fun b => by cases b <;> decide, fun ⟨π, hStops⟩ => ?_⟩
  have hStopF : π 1 (h true 1) = false := (hStops false).1.2
  have hGoT : π 1 (h true 1) = true := (hStops true).1.1 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
  exact boolTrueFalseNe (hGoT.symm.trans hStopF)

/-- Conservation slack coupling: along `LandedCatch` `surveyAt 1`, `W_{R_ℓ}` holds up to
`k*_fine = [1, 4]` where compulsory maximization drains reserve slack to `s*_fine = 0` and
satisfies `k*_fine - k*_coarse = s*_coarse - s*_fine`. -/
theorem landedCatchFineSlackCollapse :
    let kCoarse := optimalSafeStop eqMenuLog fisheryCoarseHist fisherySafeLimit [false, true] true
    let kFine := optimalSafeStop eqMenuLog fisheryFineHist fisherySafeLimit [false, true] true
    let sCoarse := fisherySlack 7 kCoarse
    let sFine := fisherySlack 7 kFine
    PersistentCompat (stopBoundarySys fisherySafeLimit) (stopChannel fisheryFineHist)
      (stopRights fisherySafeLimit)
      (stopStartCell fisheryFineHist (fisheryFineHist false 0) ⟨false, rfl⟩) ∧
    sFine = 0 ∧ kFine - kCoarse = sCoarse - sFine := by
  have hCompat : PersistentCompat (stopBoundarySys fisherySafeLimit) (stopChannel fisheryFineHist)
      (stopRights fisherySafeLimit)
      (stopStartCell fisheryFineHist (fisheryFineHist false 0) ⟨false, rfl⟩) := by
    refine (uniformStoppingCompatibilityIff false eqMenuLogTrueIff fisheryFineHist
      (fishingLogPerfectRecall (surveyAt 1) fisheryBreeders) [false, true]
      (fun b => by cases b with | false => exact .head _ | true => exact .tail _ (.head _))
      fisherySafeLimit fisherySafeLimit).mpr (fun w v hAgree => ?_)
      (fisheryFineHist false 0) ⟨false, rfl⟩
    cases w <;> cases v
    · exact Nat.le_refl 1
    · exact Nat.le_add_right 1 3
    · exact False.elim (Bool.noConfusion (congrArg (fun l => match l with | (_, _, b) :: _ => b | [] => false) hAgree))
    · exact Nat.le_refl 4
  exact ⟨hCompat, landedCatchConservationSeparation.2.2.2.2.2.2.1⟩

end UniformStoppingBridge

/-! ## 6. Shock Moves Decision Before Survey (`shockMovesDecisionBeforeSurvey`) -/

section ShockBeforeSurvey

private theorem stopBoundarySysFloorTransport {W : Type u} {Obs : Type v}
    {ch : ObsChannel (StopState W) Act Obs} {R : Range (StopState W) → Act → Prop}
    {r₁ r₂ : W → Nat} (hEq : ∀ w, r₁ w = r₂ w) {X : Range (StopState W)}
    (h : PersistentCompat (stopBoundarySys r₁) ch R X) :
    PersistentCompat (stopBoundarySys r₂) ch R X := by
  refine gfpGreatest (K := PersistentCompat (stopBoundarySys r₁) ch R) (fun U hU => ?_) X h
  have hP := gfpPostfixed (persistentCompatOpMono (stopBoundarySys r₁) ch R) U hU
  refine ⟨fun s hs => ?_, hP.2.1, hP.2.2⟩
  change s.round ≤ r₂ s.world
  rw [← hEq s.world]
  exact hP.1 s hs

/-- **P0-6 (`shockMovesDecisionBeforeSurvey`):**
Maps `VortexAndRepair.BestSafeShock` (`B ∈ {4, 7}`, `H = 4`, `surveyAt 1`, `d = 0` vs `d = 1`)
through the `W_{R_ℓ}` adapter (`stopBoundarySys`, `stopChannel`, `stopRights`, `stopStartCell`),
deriving `d = 0` compatibility directly via `landedCatchStoppingCompatibilityIff`:
- At `d = 0`, `W_{R_{(1,4)}}(X₀)` holds (`fisherySafeLimit = [1, 4]`);
- At `d = 1`, `BestSafeShock` tightens physical ceilings to `[0, 3]` (`fishery47Shock1`), forcing
  small lake closure at round `0` BEFORE `surveyAt 1` distinguishes the lakes, so ANY `ℓ(true) ≥ 1`
  fails `W_{R_ℓ}(X₀)` (consistent safe yield collapses `4 → 0`, matching `robustnessPrice = 4`). -/
theorem shockMovesDecisionBeforeSurvey :
    BestSafeShock 4 4 0 (fisherySafeLimit false) ∧
    BestSafeShock 4 7 0 (fisherySafeLimit true) ∧
    BestSafeShock 4 4 1 (fishery47Shock1 false) ∧
    BestSafeShock 4 7 1 (fishery47Shock1 true) ∧
    PersistentCompat (stopBoundarySys fisherySafeLimit) (stopChannel fisheryFineHist)
      (stopRights fisherySafeLimit)
      (stopStartCell fisheryFineHist (fisheryFineHist false 0) ⟨false, rfl⟩) ∧
    (∀ l : Bool → Nat, 1 ≤ l true →
      ¬ PersistentCompat (stopBoundarySys fishery47Shock1) (stopChannel fisheryFineHist)
        (stopRights l)
        (stopStartCell fisheryFineHist (fisheryFineHist false 0) ⟨false, rfl⟩)) ∧
    robustnessPrice eqMenuLog fisheryFineHist fisherySafeLimit fishery47Shock1 [false, true] true = 4 := by
  have hShock := landedCatchRobustnessPriceSurvey1
  have hCoupled0 := landedCatchStoppingCompatibilityIff false eqMenuObs eqMenuObsTrueIff 4 0
    (surveyAt 1) fisheryBreeders fisherySafeLimit (fun w => by cases w <;> decide) [false, true]
    (fun b => by cases b with | false => exact .head _ | true => exact .tail _ (.head _))
  have hCompat0R : PersistentCompat (stopBoundarySys (landedShockHorizon 4 0 fisheryBreeders))
      (stopChannel fisheryFineHist) (stopRights fisherySafeLimit)
      (stopStartCell fisheryFineHist (fisheryFineHist false 0) ⟨false, rfl⟩) := by
    refine hCoupled0.2.2.1.mpr (fun w v hAgree => ?_) (fisheryFineHist false 0) ⟨false, rfl⟩
    cases w <;> cases v
    · decide
    · decide
    · exact False.elim (Bool.noConfusion (congrArg (fun l => match l with | (_, _, b) :: _ => b | [] => false) hAgree))
    · decide
  have hCompat0 := stopBoundarySysFloorTransport (r₂ := fisherySafeLimit)
    (fun w => by cases w <;> rfl) hCompat0R
  have hFail1 : ∀ l : Bool → Nat, 1 ≤ l true →
      ¬ PersistentCompat (stopBoundarySys fishery47Shock1) (stopChannel fisheryFineHist)
        (stopRights l)
        (stopStartCell fisheryFineHist (fisheryFineHist false 0) ⟨false, rfl⟩) := by
    intro l hl hCompat
    have hIff := (uniformStoppingCompatibilityIff false eqMenuLogTrueIff fisheryFineHist
      (fishingLogPerfectRecall (surveyAt 1) fisheryBreeders) [false, true]
      (fun b => by cases b with | false => exact .head _ | true => exact .tail _ (.head _))
      l fishery47Shock1).mp (fun o₀ ⟨w, hw⟩ => by
        have hw0 : fisheryFineHist w 0 = fisheryFineHist false 0 := by cases w <;> rfl
        have hStartEq : RangeEq (stopStartCell fisheryFineHist o₀ ⟨w, hw⟩)
            (stopStartCell fisheryFineHist (fisheryFineHist false 0) ⟨false, rfl⟩) := by
          intro s
          constructor
          · rintro ⟨u, hsEq, hu⟩
            exact ⟨u, hsEq, by rw [hu, ← hw, hw0]⟩
          · rintro ⟨u, hsEq, hu⟩
            exact ⟨u, hsEq, by rw [hu, ← hw0, hw]⟩
        exact (persistentCompatRangeEq (stopBoundarySys fishery47Shock1)
          (stopChannel fisheryFineHist)
          (fun X Y a hXY => by
            constructor
            · rintro ⟨hEq, s, hs, hUnm, hLt⟩
              exact ⟨hEq, s, (hXY s).mp hs, hUnm, hLt⟩
            · rintro ⟨hEq, s, hs, hUnm, hLt⟩
              exact ⟨hEq, s, (hXY s).mpr hs, hUnm, hLt⟩)
          hStartEq).mpr hCompat)
    have hAgree0 : fisheryFineHist true (fishery47Shock1 false) =
        fisheryFineHist false (fishery47Shock1 false) := rfl
    have hLe0 : l true ≤ 0 := hIff true false hAgree0
    exact Nat.not_le_of_gt hl hLe0
  exact ⟨hShock.1, hShock.2.1, hShock.2.2.1, hShock.2.2.2.1, hCompat0, hFail1, hShock.2.2.2.2.2.2⟩

end ShockBeforeSurvey

/-! ## 7. P1 Erosion-to-Timely-Correction Bridge (`erosionRefutesTimelyCorrection`) -/

section ErosionTimelyBridge

/-- **P1-7 (`erosionRefutesTimelyCorrection`):**
wires `CompoundingLockIn.bearerRevisionDeadline` directly into
`TimelyObservation.agencyShortfallRefutesCorrection` under all strict hypotheses: once linear
erosion passes `revisionDeadline initAgency revCost drain < t`, any state `s ∈ Cell B q z` whose
agency is bounded by `erodingAgency initAgency drain t` cannot execute any `TimelyContingentCorrection`
whose acceptable actions all cost at least `revCost`. -/
theorem erosionRefutesTimelyCorrection
    {S : Type u} {Q : Type v} {A : Type w} {E : Type x}
    (initAgency revCost drain t : Nat)
    (hCostPos : 0 < revCost) (hInit : revCost ≤ initAgency) (hDrain : 0 < drain)
    (hPast : revisionDeadline initAgency revCost drain < t)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (e : ProbeSpec S A E)
    {s : S} (hs : Cell B q z s)
    (hEroded : e.agency s ≤ erodingAgency initAgency drain t)
    (hMinCost : ∀ a, OK s a → revCost ≤ e.probeCost + e.actionCost a) :
    ¬ ∃ π : E → A, TimelyContingentCorrection B q OK z e π := by
  have hNoRev : ¬ CanRevise (erodingAgency initAgency drain) revCost t :=
    (bearerRevisionDeadline initAgency revCost drain hCostPos hInit hDrain).2.1 t hPast
  have hErodedLt : erodingAgency initAgency drain t < revCost :=
    match Nat.lt_or_ge (erodingAgency initAgency drain t) revCost with
    | .inl hLt => hLt
    | .inr hGe => False.elim (hNoRev hGe)
  exact agencyShortfallRefutesCorrection B q OK z e hs fun a hOk =>
    Nat.lt_of_le_of_lt hEroded (Nat.lt_of_lt_of_le hErodedLt (hMinCost a hOk))

end ErosionTimelyBridge

/-! ## 8. Situated Projection Specialization Bridge -/

section SituatedProjectionBridge

open Dao.Core.Extensions.SituatedProjection

/-- Embed every `CompatCore.BoundarySystem` into a `MonistWorld` whose step relation is
`stepRel (physProc sys)`. -/
def monistWorldOfBoundarySystem {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : MonistWorld S where
  step s t := ∃ a, sys.on s a ∧ sys.next s a t

/-- Existential `BearerWitness` on `monistWorldOfBoundarySystem sys` over `sys.floor` coincides
exactly with `CompatCore.Avoidable sys`. -/
theorem monistWorldOfBoundarySystemBearerIffAvoidable
    {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) (s : S) :
    Nonempty (BearerWitness (monistWorldOfBoundarySystem sys) sys.floor s) ↔
      Avoidable sys s := by
  constructor
  · rintro ⟨W⟩
    refine gfpGreatest (K := W.inv) (fun r hr => ?_) s W.holdsNow
    obtain ⟨t, ⟨a, hOn, hNext⟩, hInvT⟩ := W.selfMaintained r hr
    exact ⟨W.insideGuard r hr, a, t, hOn, hNext, hInvT⟩
  · intro hAv
    refine ⟨{
      inv := Avoidable sys
      holdsNow := hAv
      insideGuard := fun r hr => (gfpPostfixed (avoidStepOpMono sys) r hr).1
      selfMaintained := fun r hr => by
        obtain ⟨_, a, t, hOn, hNext, hAvT⟩ := gfpPostfixed (avoidStepOpMono sys) r hr
        exact ⟨t, ⟨a, hOn, hNext⟩, hAvT⟩
    }⟩

/-- Reachability in `physProc sys` coincides with reachability in the action-erased
`monistWorldOfBoundarySystem sys`. -/
private theorem reachPhysIffMonist
    {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) (s r : S) :
    Reach (physProc sys) s r ↔ Reach (monistWorldOfBoundarySystem sys).toProcess s r :=
  ⟨fun h => (reachIffRelClosureStep (physProc sys) s r).mp h _
      (fun _ hR _ ⟨a, hS⟩ => Reach.trans hR (Reach.ofStep (a := PUnit.unit) ⟨a, hS⟩)) (Reach.refl _ s),
   fun h => (reachIffRelClosureStep (monistWorldOfBoundarySystem sys).toProcess s r).mp h _
      (fun _ hR _ ⟨_, a, hS⟩ => Reach.trans hR (Reach.ofStep (a := a) hS)) (Reach.refl _ s)⟩

/-- Step-closed `ClosedBearerWitness` on `monistWorldOfBoundarySystem sys` over `sys.floor`
recovers the universal `ViabilityKernel` of `physProc sys` over `sys.floor ∧ CanStep sys`. -/
theorem monistWorldOfBoundarySystemClosedBearerIffViableLive
    {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) (s : S) :
    Nonempty (ClosedBearerWitness (monistWorldOfBoundarySystem sys) sys.floor s) ↔
      ViabilityKernel (physProc sys) (fun r => sys.floor r ∧ CanStep sys r) s := by
  refine (closedBearerWitnessIffViableLive (monistWorldOfBoundarySystem sys) sys.floor s).trans ?_
  constructor
  · intro hV r hReach
    have ⟨hFloor, t, a, hOn, _⟩ := hV r ((reachPhysIffMonist sys s r).mp hReach)
    exact ⟨hFloor, a, hOn⟩
  · intro hV r hReach
    have ⟨hFloor, a, hOn⟩ := hV r ((reachPhysIffMonist sys s r).mpr hReach)
    obtain ⟨t, hNext⟩ := sys.onSerial r a hOn
    exact ⟨hFloor, t, a, hOn, hNext⟩

/-- When `CanStep sys` holds on every `sys.floor` state, `ClosedBearerWitness` recovers
`ViabilityKernel (physProc sys) sys.floor` directly. -/
theorem monistWorldOfBoundarySystemClosedBearerIffViable
    {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B)
    (hLive : ∀ r, sys.floor r → CanStep sys r) (s : S) :
    Nonempty (ClosedBearerWitness (monistWorldOfBoundarySystem sys) sys.floor s) ↔
      ViabilityKernel (physProc sys) sys.floor s :=
  (monistWorldOfBoundarySystemClosedBearerIffViableLive sys s).trans
    ⟨ViabilityKernel.mono fun _ h => h.1,
     ViabilityKernel.mono fun r hFloor => ⟨hFloor, hLive r hFloor⟩⟩

/-- Project a `MonistWorld` carrying an inhabited `BearerWitness` together with an inhabited
bearer index, actor witness, and situated action projection into a valid `CompatCore.BoundarySystem`
satisfying `floorImpliesBearer` and `onSerial`. -/
def boundarySystemOfMonistProjection
    {S : Type u} {Act : Type v} {I : Type w} {Idx : Type x}
    (W : MonistWorld S) (G : S → Prop) (s₀ : S) (B : BearerWitness W G s₀)
    (actor₀ : I) (idx₀ : Idx) (act₀ : Act)
    (bearerG : Idx → S → Prop)
    (hBearer : ∀ b r, G r → bearerG b r)
    (actOn : S → Act → Prop)
    (hActStep : ∀ r a, B.inv r → actOn r a → ∃ t, W.step r t ∧ B.inv t) :
    BoundarySystem S Act I Idx where
  actorWitness := actor₀
  bearerWitness := idx₀
  actWitness := act₀
  floor := B.inv
  bearerFloor := bearerG
  floorImpliesBearer r b hr := hBearer b r (B.insideGuard r hr)
  on r a := B.inv r ∧ actOn r a
  next r a t := actOn r a ∧ W.step r t ∧ B.inv t
  onSerial r a := fun ⟨hr, hA⟩ =>
    let ⟨t, hStep, hInvT⟩ := hActStep r a hr hA
    ⟨t, hA, hStep, hInvT⟩
  ordinaryEnabled := actOn

/-- Every state in the projected system's floor satisfies the original guard `G`, every
projected transition is a genuine `W.step` remaining inside `floor`, and if every floor state
admits a projected action then `Viable` holds at `s₀`. -/
theorem boundarySystemOfMonistProjectionPreserves
    {S : Type u} {Act : Type v} {I : Type w} {Idx : Type x}
    (W : MonistWorld S) (G : S → Prop) (s₀ : S) (B : BearerWitness W G s₀)
    (actor₀ : I) (idx₀ : Idx) (act₀ : Act)
    (bearerG : Idx → S → Prop)
    (hBearer : ∀ b r, G r → bearerG b r)
    (actOn : S → Act → Prop)
    (hActCov : ∀ r, B.inv r → ∃ a, actOn r a)
    (hActStep : ∀ r a, B.inv r → actOn r a → ∃ t, W.step r t ∧ B.inv t) :
    let sys := boundarySystemOfMonistProjection W G s₀ B actor₀ idx₀ act₀ bearerG hBearer actOn hActStep
    (∀ r, sys.floor r → G r) ∧
    (∀ r a t, sys.next r a t → W.step r t ∧ sys.floor t) ∧
    Viable sys s₀ ∧
    Avoidable sys s₀ := by
  intro sys
  have hViab : Viable sys s₀ :=
    gfpGreatest (K := B.inv)
      (fun r hr =>
        let ⟨a, hA⟩ := hActCov r hr
        ⟨hr, a, ⟨hr, hA⟩, fun _ hNext => hNext.2.2⟩)
      s₀ B.holdsNow
  have hAvoid : Avoidable sys s₀ :=
    gfpGreatest (K := B.inv)
      (fun r hr =>
        let ⟨a, hA⟩ := hActCov r hr
        let ⟨t, hStep, hInvT⟩ := hActStep r a hr hA
        ⟨hr, a, t, ⟨hr, hA⟩, ⟨hA, hStep, hInvT⟩, hInvT⟩)
      s₀ B.holdsNow
  exact ⟨B.insideGuard, fun _ _ _ hNext => ⟨hNext.2.1, hNext.2.2⟩, hViab, hAvoid⟩

end SituatedProjectionBridge

end Dao.Alignment.Theory.CompatBoundary
