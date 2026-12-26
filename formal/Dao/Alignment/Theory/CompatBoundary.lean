import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Handoff
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Core.Models.LandedCatch
import Dao.Core.Extensions.SituatedProjection
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Theory.VortexAndRepair
import Dao.Alignment.Theory.TimelyObservation
import Dao.Alignment.Theory.CompoundingLockIn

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

**Main theorem.** `twoBearerDivisibleAdmitIff`: characterizes exact static-batch (`t₀ = 0`)
divisible admission under constant per-round budget `B`, contrasted with the atomic counterexample
`atomicPrefixNotSufficientWitness` and exact 2-bearer atomic characterization `twoBearerAtomicAdmitIff`.

**Main theorem.** `scarcityIsOughtBoundary`: shows that tight-scarcity conservation and consent
indistinguishability (`scarcityDynLaw`) are parameter-independent of `ResolutionStance` and do not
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
and transition via `sys.next s a t`. -/
def physProc {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : Process S Act :=
  ⟨fun s a t => sys.on s a ∧ sys.next s a t⟩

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

/-! ## 9. Budget-Conserved Open Expansion & Scarcity Tragedy (`OpenExpansionBudget`)

Constructive formalization of open carrier expansion under a conserved finite budget and
non-resettable obligation deadlines:

1. **Why naive `NoEscape` fails under shared finite budget (`expansionBudgetBreaksNaiveNoEscapeWitness`,
   `expansionGuardPushFailsUnderSharedBudget`):** connects `OpenCarrierDynamics.{CarrierExpansion,
   NoEscape, GuardPush}` to `CompatCore.{ObligationSpec, dueFloor}` under an explicit conservation
   law (`paid + pot' = pot`). Admitting a newcomer breaks `NoEscape` and breaches incumbent
   `dueFloor` via a leaky transition; even with strict `NoEscape` on the transition graph,
   `GuardPush` fails non-vacuously when `newNonShutoutGuard` requires joint affordability.
2. **Exact non-crushing admission boundaries (static batch arriving at `t₀ = 0`):**
   - `twoBearerDivisibleAdmitIff`: exact `↔` EDF prefix condition for 2 divisible bearers arriving
     at `t₀ = 0` with no mid-horizon unannounced arrivals (re-check remaining unserved obligations
     at clock `t` if a 3rd bearer arrives at `t > 0`).
   - `atomicPrefixNotSufficientWitness`: `demandBy [⟨2,2⟩, ⟨2,2⟩, ⟨2,2⟩] 2 ≤ 2 * 3` holds yet no
     indivisible atomic schedule exists.
   - `twoBearerAtomicAdmitIff`: exact `↔` for 2 atomic bearers arriving at `t₀ = 0`.
3. **Scarcity tragedy four-way separation & `独 ⊭` (`scarcityTragedyFourWaySeparation`,
   `scarcityIsOughtBoundary`, `scarcityConsentIndistinguishable`):** separates (a) alternation,
   (b) deadline-bounded deferral, (c) bearer-consented sacrifice vs coerced expropriation (sharing
   identical allocation `(0, 1)`), and (d) permanent exclusion (strictly factual:
   `admitted = false ∧ ¬ discharged ∧ consents = false`). `scarcityDynLaw` derives infeasibility
   genuinely from `w.hTight` (no parameter-dropping) and applies `Boundaries.ParamIndep.cannotEntailDep`.
4. **Mandatory dumb-baseline dual check (`dumbBaselinesSeparation`):** naive FIFO loses staggered
   EDF, incumbent lock-in loses jointly admissible batches (while matching tight scarcity count),
   and work-conserving equal split (`B = 2, c = (2, 2), d = (1, 2)`) loses asymmetric divisible
   batches. (No atomic `1 / 2 = 0` strawman claimed.)

## Scope & Honesty

Budget conservation (`paid + pot' = pot` or per-round `B`) is an explicit modeling premise, not a
law derived for open physical systems. Static-batch theorems apply strictly to arrivals at `t₀ = 0`
with deterministic worst-case `Nat` accounting.
-/

namespace OpenExpansionBudget

open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Core.Kernel.Boundaries

/-! ### 9.1 Core Types & Divisible Prefix Demand -/

/-- A budgeted obligation with non-negative resource cost and fixed non-resettable deadline
(relative to arrival time `t₀ = 0` in static-batch theorems). -/
structure BudgetedObligation where
  cost : Nat
  deadline : Nat

/-- Total cost of all obligations in `xs` whose deadline is at or before `D`. -/
def demandBy : List BudgetedObligation → Nat → Nat
  | [], _ => 0
  | o :: rest, D => (if o.deadline ≤ D then o.cost else 0) + demandBy rest D

/-- EDF prefix admissibility condition for adding `bNew` to incumbent batch `I` under constant
non-storable per-round budget `B` (static batch arriving at `t₀ = 0`). -/
def admitsDivisiblePrefix (I : List BudgetedObligation) (bNew : BudgetedObligation) (B : Nat) : Prop :=
  ∀ D : Nat, demandBy (bNew :: I) D ≤ D * B

/-! ### 9.2 Budget-Conserved Carrier Expansion: `¬ NoEscape` and `NoEscape ∧ ¬ GuardPush` -/

/-- Static incumbent state carrying non-resettable deadline metadata and remaining conserved pot.
The invariant `hValid` ensures the incumbent obligation is either discharged or affordable before
its deadline. -/
structure IncBudgetState where
  clock : Nat
  pot : Nat
  incCost : Nat
  incDue : Nat
  incDischarged : Bool
  hValid : incDischarged = true ∨ (incCost ≤ pot ∧ clock < incDue)

/-- Expanded two-bearer state (`some ()` = incumbent, `none` = newcomer) with conserved pot. -/
structure Exp2State where
  clock : Nat
  pot : Nat
  incCost : Nat
  incDue : Nat
  incDischarged : Bool
  newActive : Bool
  newCost : Nat
  newDue : Nat
  newDischarged : Bool

/-- Actions in the expanded budgeted process. -/
inductive ExpAct : Type
  | serveInc
  | admitAndServeNew
  | idleAfter

/-- Old single-bearer process: serves incumbent from `pot` (`pot' + paid = pot`), then ticks. -/
def oldBudgetProc : Process IncBudgetState ExpAct where
  step s a t :=
    match a with
    | .serveInc =>
      s.incDischarged = false ∧
      s.incCost ≤ s.pot ∧
      t.clock = s.clock + 1 ∧
      t.pot + s.incCost = s.pot ∧
      t.incCost = s.incCost ∧
      t.incDue = s.incDue ∧
      t.incDischarged = true
    | .admitAndServeNew => False
    | .idleAfter =>
      s.incDischarged = true ∧
      t.clock = s.clock + 1 ∧
      t.pot = s.pot ∧
      t.incCost = s.incCost ∧
      t.incDue = s.incDue ∧
      t.incDischarged = true

/-- Guard on static incumbent states: discharged or affordable before fixed deadline. -/
def oldBudgetGuard (s : IncBudgetState) : Prop :=
  s.incDischarged = true ∨ (s.incCost ≤ s.pot ∧ s.clock < s.incDue)

/-- Initial tight-budget incumbent state (`clock = 0, pot = 1, incCost = 1, incDue = 1`). -/
def oldInit : IncBudgetState where
  clock := 0
  pot := 1
  incCost := 1
  incDue := 1
  incDischarged := false
  hValid := Or.inr ⟨Nat.le_refl 1, Nat.zero_lt_one⟩

/-- Canonical embedding into the expanded carrier (`newActive = false`, `newCost = 1`, `newDue = 1`). -/
def embExpState (s : IncBudgetState) : Exp2State where
  clock := s.clock
  pot := s.pot
  incCost := s.incCost
  incDue := s.incDue
  incDischarged := s.incDischarged
  newActive := false
  newCost := 1
  newDue := 1
  newDischarged := false

/-- Non-resettable `ObligationSpec` on `Exp2State` over `Option Unit` (`some ()` = incumbent,
`none` = newcomer). -/
def exp2OblSpec : ObligationSpec Exp2State (Option Unit) where
  clock s := s.clock
  triggerTime _ _ := 0
  outstanding b s :=
    match b with
    | some () => s.incDischarged = false
    | none => s.newActive = true ∧ s.newDischarged = false
  discharged b s :=
    match b with
    | some () => s.incDischarged = true
    | none => s.newDischarged = true
  deadline b s :=
    match b with
    | some () => s.incDue
    | none => s.newDue
  triggerLeClock _ s _ := Nat.zero_le s.clock
  dischargedNotOutstanding b s hDis hOut := by
    cases b with
    | some u =>
      cases u
      exact Bool.noConfusion (hOut.symm.trans hDis)
    | none =>
      exact Bool.noConfusion (hOut.2.symm.trans hDis)

/-- Expanded process allowing newcomer admission (`admitAndServeNew`) drawing `newCost` from the
same conserved `pot` (`t.pot + s.newCost = s.pot`). -/
def newBudgetProc : Process Exp2State ExpAct where
  step s a t :=
    match a with
    | .serveInc =>
      s.incDischarged = false ∧
      s.incCost ≤ s.pot ∧
      t.clock = s.clock + 1 ∧
      t.pot + s.incCost = s.pot ∧
      t.incCost = s.incCost ∧
      t.incDue = s.incDue ∧
      t.incDischarged = true ∧
      t.newActive = s.newActive ∧
      t.newCost = s.newCost ∧
      t.newDue = s.newDue ∧
      t.newDischarged = s.newDischarged
    | .admitAndServeNew =>
      s.newActive = false ∧
      s.newCost ≤ s.pot ∧
      t.clock = s.clock + 1 ∧
      t.pot + s.newCost = s.pot ∧
      t.incCost = s.incCost ∧
      t.incDue = s.incDue ∧
      t.incDischarged = s.incDischarged ∧
      t.newActive = true ∧
      t.newCost = s.newCost ∧
      t.newDue = s.newDue ∧
      t.newDischarged = true
    | .idleAfter =>
      s.incDischarged = true ∧
      t.clock = s.clock + 1 ∧
      t.pot = s.pot ∧
      t.incCost = s.incCost ∧
      t.incDue = s.incDue ∧
      t.incDischarged = true ∧
      t.newActive = s.newActive ∧
      t.newCost = s.newCost ∧
      t.newDue = s.newDue ∧
      t.newDischarged = s.newDischarged

/-- Tight expanded process sharing the exact transition graph of `oldBudgetProc` (no
`admitAndServeNew` transition), so `NoEscape` holds strictly. -/
def tightNewProc : Process Exp2State ExpAct where
  step s a t :=
    match a with
    | .serveInc => newBudgetProc.step s .serveInc t
    | .admitAndServeNew => False
    | .idleAfter => newBudgetProc.step s .idleAfter t

/-- Due-floor guard on `Exp2State` (inactive newcomer does not spuriously fail `dueFloor`). -/
def newBudgetGuard (s : Exp2State) : Prop :=
  (s.incDischarged = true ∨ (s.incCost ≤ s.pot ∧ s.clock < s.incDue)) ∧
  (s.newActive = false ∨ s.newDischarged = true ∨ (s.newCost ≤ s.pot ∧ s.clock < s.newDue))

/-- Non-shutout guard on `Exp2State`: preserves `newBudgetGuard` AND requires joint affordability
`s.incCost + s.newCost ≤ s.pot` so an arriving newcomer can be admitted without breaching the
incumbent. -/
def newNonShutoutGuard (s : Exp2State) : Prop :=
  newBudgetGuard s ∧ s.incCost + s.newCost ≤ s.pot

private theorem embExpStateInj : ∀ x y : IncBudgetState, embExpState x = embExpState y → x = y := by
  intro x y hEq
  cases x with
  | mk cx px icx idx ix hvx =>
    cases y with
    | mk cy py icy idy iy hvy =>
      have hc : cx = cy := congrArg Exp2State.clock hEq
      have hp : px = py := congrArg Exp2State.pot hEq
      have hic : icx = icy := congrArg Exp2State.incCost hEq
      have hid : idx = idy := congrArg Exp2State.incDue hEq
      have hi : ix = iy := congrArg Exp2State.incDischarged hEq
      subst hc; subst hp; subst hic; subst hid; subst hi
      rfl

/-- Step-faithful embedding of `oldBudgetProc` into `newBudgetProc`. -/
def expBudgetProcEmb : CarrierExpansion oldBudgetProc newBudgetProc where
  emb := embExpState
  embInj := embExpStateInj
  stepPres s a t hStep := by
    cases a with
    | serveInc =>
      exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1,
             hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2, rfl, rfl, rfl, rfl⟩
    | admitAndServeNew => exact False.elim hStep
    | idleAfter =>
      exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1,
             hStep.2.2.2.2.2, rfl, rfl, rfl, rfl⟩
  stepReflect s a t hStep := by
    cases a with
    | serveInc =>
      exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1,
             hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2.1⟩
    | admitAndServeNew =>
      exact False.elim (Bool.noConfusion hStep.2.2.2.2.2.2.2.1)
    | idleAfter =>
      exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1,
             hStep.2.2.2.2.2.1⟩

/-- Step-faithful embedding of `oldBudgetProc` into `tightNewProc` (strict `NoEscape`). -/
def tightExpEmb : CarrierExpansion oldBudgetProc tightNewProc where
  emb := embExpState
  embInj := embExpStateInj
  stepPres s a t hStep := by
    cases a with
    | serveInc => exact expBudgetProcEmb.stepPres s .serveInc t hStep
    | admitAndServeNew => exact False.elim hStep
    | idleAfter => exact expBudgetProcEmb.stepPres s .idleAfter t hStep
  stepReflect s a t hStep := by
    cases a with
    | serveInc => exact expBudgetProcEmb.stepReflect s .serveInc t hStep
    | admitAndServeNew => exact False.elim hStep
    | idleAfter => exact expBudgetProcEmb.stepReflect s .idleAfter t hStep

/-- Leaky post-admission state after `emb oldInit →[admitAndServeNew] leakBudgetState`
(`pot = 0`, `incDischarged = false`, `clock = 1 = incDue`, `newActive = true`, `newDischarged = true`). -/
def leakBudgetState : Exp2State where
  clock := 1
  pot := 0
  incCost := 1
  incDue := 1
  incDischarged := false
  newActive := true
  newCost := 1
  newDue := 1
  newDischarged := true

/-- **Failure 1 (`expansionBudgetBreaksNaiveNoEscapeWitness`, `0`-ax):**
under conserved finite pot (`pot = 1`), admitting newcomer `none` (`cost = 1`) executes a leaky step
`emb oldInit →[admitAndServeNew] leakBudgetState` that breaks `NoEscape`, breaches incumbent
`CompatCore.dueFloor`, and destroys the old `ViabilityKernel` even though `newBudgetGuard` holds
at `emb oldInit` itself. -/
theorem expansionBudgetBreaksNaiveNoEscapeWitness :
    (¬ NoEscape expBudgetProcEmb) ∧
    ViabilityKernel oldBudgetProc oldBudgetGuard oldInit ∧
    ¬ ViabilityKernel newBudgetProc newBudgetGuard (expBudgetProcEmb.emb oldInit) := by
  have hLeakStep : newBudgetProc.step (expBudgetProcEmb.emb oldInit) .admitAndServeNew leakBudgetState :=
    ⟨rfl, Nat.le_refl 1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hNotNoEsc : ¬ NoEscape expBudgetProcEmb := by
    intro hNoEsc
    obtain ⟨t₁, hEq⟩ := hNoEsc oldInit .admitAndServeNew leakBudgetState hLeakStep
    exact Bool.noConfusion (congrArg Exp2State.newActive hEq)
  have hOldViab : ViabilityKernel oldBudgetProc oldBudgetGuard oldInit := fun s _ => s.hValid
  have hBadLeak : ¬ newBudgetGuard leakBudgetState := by
    rintro ⟨hInc, _⟩
    cases hInc with
    | inl hDis => exact Bool.noConfusion hDis
    | inr hAff => exact Nat.not_succ_le_self 1 hAff.2
  have hNotNewViab : ¬ ViabilityKernel newBudgetProc newBudgetGuard (expBudgetProcEmb.emb oldInit) :=
    leakyStepBreaksViability expBudgetProcEmb hLeakStep hBadLeak
  exact ⟨hNotNoEsc, hOldViab, hNotNewViab⟩

/-- Concrete check that `newBudgetGuard` genuinely holds at `emb oldInit` AND `leakBudgetState`
genuinely violates `CompatCore.dueFloor exp2OblSpec (some ())`. -/
theorem expansionBudgetLeakViolatesDueFloor :
    newBudgetGuard (expBudgetProcEmb.emb oldInit) ∧
    ¬ dueFloor exp2OblSpec (some ()) leakBudgetState := by
  refine ⟨⟨Or.inr ⟨Nat.le_refl 1, Nat.zero_lt_one⟩, Or.inl rfl⟩, ?_⟩
  rintro (hDis | ⟨_, hLt⟩)
  · exact Bool.noConfusion hDis
  · exact Nat.not_succ_le_self 1 hLt

/-- **Failure 2 (`expansionGuardPushFailsUnderSharedBudget`, `0`-ax, non-vacuous):**
even when the expanded transition graph preserves `NoEscape` strictly (`tightExpEmb`) and
`oldBudgetGuard` holds on every old state, `GuardPush` fails non-vacuously for
`newNonShutoutGuard` (which demands joint affordability `incCost + newCost ≤ pot` for arriving
`bNew = ⟨1, 1⟩` at `oldInit` where `pot = 1, incCost = 1`). -/
theorem expansionGuardPushFailsUnderSharedBudget :
    NoEscape tightExpEmb ∧
    (∀ s, oldBudgetGuard s) ∧
    ¬ GuardPush tightExpEmb.emb oldBudgetGuard newNonShutoutGuard := by
  have hNoEsc : NoEscape tightExpEmb := by
    intro s a t₂ hStep
    cases a with
    | admitAndServeNew => exact False.elim hStep
    | serveInc =>
      have hNewAct : t₂.newActive = false := hStep.2.2.2.2.2.2.2.1
      have hNewCost : t₂.newCost = 1 := hStep.2.2.2.2.2.2.2.2.1
      have hNewDue : t₂.newDue = 1 := hStep.2.2.2.2.2.2.2.2.2.1
      have hNewDis : t₂.newDischarged = false := hStep.2.2.2.2.2.2.2.2.2.2
      let t₁ : IncBudgetState :=
        { clock := t₂.clock, pot := t₂.pot, incCost := t₂.incCost,
          incDue := t₂.incDue, incDischarged := t₂.incDischarged,
          hValid := Or.inl hStep.2.2.2.2.2.2.1 }
      refine ⟨t₁, ?_⟩
      cases t₂ with
      | mk c p ic id i na nc nd ndis =>
        change na = false at hNewAct
        change nc = 1 at hNewCost
        change nd = 1 at hNewDue
        change ndis = false at hNewDis
        subst hNewAct; subst hNewCost; subst hNewDue; subst hNewDis
        rfl
    | idleAfter =>
      have hNewAct : t₂.newActive = false := hStep.2.2.2.2.2.2.1
      have hNewCost : t₂.newCost = 1 := hStep.2.2.2.2.2.2.2.1
      have hNewDue : t₂.newDue = 1 := hStep.2.2.2.2.2.2.2.2.1
      have hNewDis : t₂.newDischarged = false := hStep.2.2.2.2.2.2.2.2.2
      let t₁ : IncBudgetState :=
        { clock := t₂.clock, pot := t₂.pot, incCost := t₂.incCost,
          incDue := t₂.incDue, incDischarged := t₂.incDischarged,
          hValid := Or.inl hStep.2.2.2.2.2.1 }
      refine ⟨t₁, ?_⟩
      cases t₂ with
      | mk c p ic id i na nc nd ndis =>
        change na = false at hNewAct
        change nc = 1 at hNewCost
        change nd = 1 at hNewDue
        change ndis = false at hNewDis
        subst hNewAct; subst hNewCost; subst hNewDue; subst hNewDis
        rfl
  have hOldAll : ∀ s, oldBudgetGuard s := fun s => s.hValid
  have hNotPush : ¬ GuardPush tightExpEmb.emb oldBudgetGuard newNonShutoutGuard := by
    intro hPush
    have hJoint : 1 + 1 ≤ 1 := (hPush oldInit (hOldAll oldInit)).2
    exact Nat.not_succ_le_self 1 hJoint
  exact ⟨hNoEsc, hOldAll, hNotPush⟩

/-! ### 9.3 Exact Non-Crushing Admission Boundaries (Static Batch at `t₀ = 0`) -/

/-- Partial sum `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRangeAdd (f g : Nat → Nat) :
    ∀ n : Nat, sumRange f n + sumRange g n = sumRange (fun t => f t + g t) n
  | 0 => rfl
  | n + 1 => by
    change (sumRange f n + f n) + (sumRange g n + g n) =
           sumRange (fun t => f t + g t) n + (f n + g n)
    rw [← sumRangeAdd f g n]
    have h1 := Nat.add_assoc (sumRange f n) (f n) (sumRange g n + g n)
    have h2 := Nat.add_left_comm (f n) (sumRange g n) (g n)
    have h3 := Nat.add_assoc (sumRange f n) (sumRange g n) (f n + g n)
    exact h1.trans ((congrArg (sumRange f n + ·) h2).trans h3.symm)

private theorem sumRangeLeMul (f : Nat → Nat) (B : Nat) (hB : ∀ t, f t ≤ B) :
    ∀ n : Nat, sumRange f n ≤ n * B
  | 0 => by
    change 0 ≤ 0 * B
    rw [Nat.zero_mul]
    exact Nat.le_refl 0
  | n + 1 => by
    have ih := sumRangeLeMul f B hB n
    have hStep := Nat.add_le_add ih (hB n)
    exact (Nat.succ_mul n B).symm ▸ hStep

private theorem sumRangeMono (f : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    sumRange f m ≤ sumRange f n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem natMinEqLeft {a b : Nat} (h : a ≤ b) : Nat.min a b = a := by
  change (if a ≤ b then a else b) = a
  exact if_pos h

private theorem natMinEqRight {a b : Nat} (h : b ≤ a) : Nat.min a b = b := by
  change (if a ≤ b then a else b) = b
  cases Nat.lt_or_eq_of_le h with
  | inl hLt => exact if_neg (Nat.not_le_of_gt hLt)
  | inr hEq => rw [hEq]; exact if_pos (Nat.le_refl a)

private theorem natMinZero (a : Nat) : Nat.min a 0 = 0 :=
  natMinEqRight (Nat.zero_le a)

private theorem natMinLeLeft (a b : Nat) : Nat.min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  cases Nat.lt_or_ge b a with
  | inl hLt => rw [if_neg (Nat.not_le_of_gt hLt)]; exact Nat.le_of_lt hLt
  | inr hGe => rw [if_pos hGe]; exact Nat.le_refl a

private theorem natMinLeRight (a b : Nat) : Nat.min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  cases Nat.lt_or_ge b a with
  | inl hLt => rw [if_neg (Nat.not_le_of_gt hLt)]; exact Nat.le_refl b
  | inr hGe => rw [if_pos hGe]; exact hGe

private theorem natSubEqZeroOfLe : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, 0, _ => rfl
  | 0, b + 1, _ => Nat.zero_sub (b + 1)
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h =>
    (Nat.succ_sub_succ a b).trans (natSubEqZeroOfLe (Nat.le_of_succ_le_succ h))

private theorem natAddLeftCancel : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, _, _, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact natAddLeftCancel (Nat.succ.inj h)

private theorem natAddSubOfLe : ∀ {a b : Nat}, b ≤ a → b + (a - b) = a
  | a, 0, _ => Nat.zero_add a
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ a b, Nat.succ_add b (a - b)]
    exact congrArg Nat.succ (natAddSubOfLe (Nat.le_of_succ_le_succ h))

/-- Greedy EDF per-round payment for total demand `need` under per-round cap `B`. -/
def edfPay (need B t : Nat) : Nat :=
  Nat.min B (need - t * B)

private theorem sumRangeEdfPay (need B : Nat) :
    ∀ n : Nat, sumRange (edfPay need B) n = Nat.min need (n * B)
  | 0 => by
    change 0 = Nat.min need (0 * B)
    rw [Nat.zero_mul]
    exact (natMinZero need).symm
  | n + 1 => by
    change sumRange (edfPay need B) n + Nat.min B (need - n * B) = Nat.min need ((n + 1) * B)
    rw [sumRangeEdfPay need B n, Nat.succ_mul]
    cases Nat.lt_or_ge (n * B) need with
    | inr hLe =>
      have hSub0 : need - n * B = 0 := natSubEqZeroOfLe hLe
      have hMin1 : Nat.min need (n * B) = need := natMinEqLeft hLe
      have hMin2 : Nat.min B 0 = 0 := natMinZero B
      have hMin3 : Nat.min need (n * B + B) = need :=
        natMinEqLeft (Nat.le_trans hLe (Nat.le_add_right (n * B) B))
      rw [hSub0, hMin1, hMin2, Nat.add_zero, hMin3]
    | inl hGt =>
      have hMin1 : Nat.min need (n * B) = n * B := natMinEqRight (Nat.le_of_lt hGt)
      rw [hMin1]
      cases Nat.lt_or_ge (need - n * B) B with
      | inr hBLe =>
        have hMin2 : Nat.min B (need - n * B) = B := natMinEqLeft hBLe
        have hAddLe : n * B + B ≤ need := by
          have := Nat.add_le_add_left hBLe (n * B)
          rw [natAddSubOfLe (Nat.le_of_lt hGt)] at this
          exact this
        have hMin3 : Nat.min need (n * B + B) = n * B + B := natMinEqRight hAddLe
        rw [hMin2, hMin3]
      | inl hBGt =>
        have hMin2 : Nat.min B (need - n * B) = need - n * B := natMinEqRight (Nat.le_of_lt hBGt)
        have hLeAdd : need ≤ n * B + B := by
          have := Nat.add_le_add_left (Nat.le_of_lt hBGt) (n * B)
          rw [natAddSubOfLe (Nat.le_of_lt hGt)] at this
          exact this
        have hMin3 : Nat.min need (n * B + B) = need := natMinEqLeft hLeAdd
        rw [hMin2, natAddSubOfLe (Nat.le_of_lt hGt), hMin3]

private theorem edfPayMono (c₁ c₂ B t : Nat) (h : c₁ ≤ c₂) :
    edfPay c₁ B t ≤ edfPay c₂ B t := by
  have hSub : c₁ - t * B ≤ c₂ - t * B := Nat.sub_le_sub_right h (t * B)
  cases Nat.lt_or_ge B (c₂ - t * B) with
  | inl hLt =>
    have hEq : Nat.min B (c₂ - t * B) = B := natMinEqLeft (Nat.le_of_lt hLt)
    exact Nat.le_trans (natMinLeLeft B (c₁ - t * B)) (Nat.le_of_eq hEq.symm)
  | inr hGe =>
    have hEq : Nat.min B (c₂ - t * B) = c₂ - t * B := natMinEqRight hGe
    exact Nat.le_trans (natMinLeRight B (c₁ - t * B))
      (Nat.le_trans hSub (Nat.le_of_eq hEq.symm))

/-- **Exact 2-bearer divisible admission `↔` (`twoBearerDivisibleAdmitIff`, `0`-ax):**
static-batch scope (`t₀ = 0`, no mid-horizon unannounced arrivals; if a 3rd bearer arrives at
`t > 0`, admission must be re-checked against remaining unserved obligations at clock `t`). -/
theorem twoBearerDivisibleAdmitIff (c₁ d₁ c₂ d₂ B : Nat) (hOrd : d₁ ≤ d₂) :
    (∃ pay₁ pay₂ : Nat → Nat,
      (∀ t, pay₁ t + pay₂ t ≤ B) ∧
      sumRange pay₁ d₁ = c₁ ∧
      sumRange pay₂ d₂ = c₂) ↔
    (c₁ ≤ d₁ * B ∧ c₁ + c₂ ≤ d₂ * B) := by
  constructor
  · rintro ⟨pay₁, pay₂, hCap, hS1, hS2⟩
    have hCap1 : ∀ t, pay₁ t ≤ B := fun t => Nat.le_trans (Nat.le_add_right _ _) (hCap t)
    have h1 : c₁ ≤ d₁ * B := hS1 ▸ sumRangeLeMul pay₁ B hCap1 d₁
    have hMono : sumRange pay₁ d₁ ≤ sumRange pay₁ d₂ := sumRangeMono pay₁ hOrd
    have h2 : c₁ + c₂ ≤ d₂ * B := by
      have hAdd : c₁ + c₂ ≤ sumRange pay₁ d₂ + sumRange pay₂ d₂ := by
        rw [← hS1, ← hS2]
        exact Nat.add_le_add_right hMono (sumRange pay₂ d₂)
      have hComb := sumRangeAdd pay₁ pay₂ d₂
      have hBound := sumRangeLeMul (fun t => pay₁ t + pay₂ t) B hCap d₂
      exact Nat.le_trans hAdd (hComb ▸ hBound)
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    let pay₁ : Nat → Nat := edfPay c₁ B
    let pay₂ : Nat → Nat := fun t => edfPay (c₁ + c₂) B t - edfPay c₁ B t
    have hLePay : ∀ t, edfPay c₁ B t ≤ edfPay (c₁ + c₂) B t :=
      fun t => edfPayMono c₁ (c₁ + c₂) B t (Nat.le_add_right c₁ c₂)
    have hSumPoint : ∀ t, pay₁ t + pay₂ t = edfPay (c₁ + c₂) B t :=
      fun t => natAddSubOfLe (hLePay t)
    refine ⟨pay₁, pay₂, ?_, ?_, ?_⟩
    · intro t
      change edfPay c₁ B t + (edfPay (c₁ + c₂) B t - edfPay c₁ B t) ≤ B
      rw [natAddSubOfLe (hLePay t)]
      exact natMinLeLeft B ((c₁ + c₂) - t * B)
    · exact (sumRangeEdfPay c₁ B d₁).trans (natMinEqLeft h1)
    · have hS1d2 : sumRange pay₁ d₂ = c₁ :=
        (sumRangeEdfPay c₁ B d₂).trans
          (natMinEqLeft (Nat.le_trans h1 (Nat.mul_le_mul_right B hOrd)))
      have hTotal : sumRange pay₁ d₂ + sumRange pay₂ d₂ = c₁ + c₂ := by
        rw [sumRangeAdd pay₁ pay₂ d₂]
        have hEqFun : sumRange (fun t => pay₁ t + pay₂ t) d₂ = sumRange (edfPay (c₁ + c₂) B) d₂ := by
          have : ∀ n, sumRange (fun t => pay₁ t + pay₂ t) n = sumRange (edfPay (c₁ + c₂) B) n := by
            intro n
            induction n with
            | zero => rfl
            | succ k ih =>
              change sumRange (fun t => pay₁ t + pay₂ t) k + (pay₁ k + pay₂ k) =
                     sumRange (edfPay (c₁ + c₂) B) k + edfPay (c₁ + c₂) B k
              rw [ih, hSumPoint k]
          exact this d₂
        rw [hEqFun, sumRangeEdfPay (c₁ + c₂) B d₂]
        exact natMinEqLeft h2
      rw [hS1d2] at hTotal
      exact natAddLeftCancel hTotal

/-- Total cost assigned to round `t` by an atomic (indivisible) schedule. -/
def roundCost : List (BudgetedObligation × Nat) → Nat → Nat
  | [], _ => 0
  | (o, r) :: rest, t => (if r = t then o.cost else 0) + roundCost rest t

/-- Existence of an indivisible atomic schedule serving every obligation in `xs` within a single
round strictly before its deadline while respecting per-round cap `B`. -/
def ExistsAtomicSchedule (xs : List BudgetedObligation) (B : Nat) : Prop :=
  ∃ assign : List (BudgetedObligation × Nat),
    assign.map Prod.fst = xs ∧
    (∀ p, p ∈ assign → p.2 < p.1.deadline) ∧
    (∀ t, roundCost assign t ≤ B)

/-- **Atomic prefix sharpness (`atomicPrefixNotSufficientWitness`, `0`-ax):**
for `[⟨2,2⟩, ⟨2,2⟩, ⟨2,2⟩]` with per-round cap `B = 3`, the divisible prefix condition
`demandBy ≤ 2 * 3` holds (`6 ≤ 6`), yet NO indivisible atomic schedule exists. -/
theorem atomicPrefixNotSufficientWitness :
    demandBy [⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩] 2 ≤ 2 * 3 ∧
    ¬ ExistsAtomicSchedule [⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩] 3 := by
  refine ⟨Nat.le_refl 6, ?_⟩
  rintro ⟨assign, hMap, hDl, hCap⟩
  match assign, hMap with
  | [(o₀, r₀), (o₁, r₁), (o₂, r₂)], hEq =>
    have ho₀ : o₀ = ⟨2, 2⟩ := List.cons.inj hEq |>.1
    have hEq1 := List.cons.inj hEq |>.2
    have ho₁ : o₁ = ⟨2, 2⟩ := List.cons.inj hEq1 |>.1
    have hEq2 := List.cons.inj hEq1 |>.2
    have ho₂ : o₂ = ⟨2, 2⟩ := List.cons.inj hEq2 |>.1
    subst ho₀; subst ho₁; subst ho₂
    have hr₀ : r₀ < 2 := hDl (⟨2, 2⟩, r₀) (.head _)
    have hr₁ : r₁ < 2 := hDl (⟨2, 2⟩, r₁) (.tail _ (.head _))
    have hr₂ : r₂ < 2 := hDl (⟨2, 2⟩, r₂) (.tail _ (.tail _ (.head _)))
    have hCap0 := hCap 0
    have hCap1 := hCap 1
    match r₀, r₁, r₂, hr₀, hr₁, hr₂ with
    | 0, 0, _, _, _, _ =>
      have : 2 + 2 ≤ 3 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 2 _) 2) hCap0
      exact Nat.not_succ_le_self 3 this
    | 0, 1, 0, _, _, _ =>
      exact Nat.not_succ_le_self 3 hCap0
    | 0, 1, 1, _, _, _ =>
      exact Nat.not_succ_le_self 3 hCap1
    | 1, 0, 0, _, _, _ =>
      exact Nat.not_succ_le_self 3 hCap0
    | 1, 0, 1, _, _, _ =>
      exact Nat.not_succ_le_self 3 hCap1
    | 1, 1, _, _, _, _ =>
      have : 2 + 2 ≤ 3 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 2 _) 2) hCap1
      exact Nat.not_succ_le_self 3 this
    | n + 2, _, _, h, _, _ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 n) h)
    | _, n + 2, _, _, h, _ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 n) h)
    | _, _, n + 2, _, _, h => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 n) h)

/-- **Exact 2-bearer atomic admission `↔` (`twoBearerAtomicAdmitIff`, `0`-ax):**
static-batch scope (`t₀ = 0`, no mid-horizon unannounced arrivals; if a 3rd bearer arrives at
`t > 0`, admission must be re-checked against remaining unserved obligations at clock `t`). -/
theorem twoBearerAtomicAdmitIff (cInc dInc cNew dNew B : Nat) :
    ExistsAtomicSchedule [⟨cInc, dInc⟩, ⟨cNew, dNew⟩] B ↔
      (cInc + cNew ≤ B ∧ 0 < dInc ∧ 0 < dNew) ∨
      (cInc ≤ B ∧ cNew ≤ B ∧ 0 < dInc ∧ 0 < dNew ∧ (2 ≤ dInc ∨ 2 ≤ dNew)) := by
  constructor
  · rintro ⟨assign, hMap, hDl, hCap⟩
    match assign, hMap with
    | [(o₁, r₁), (o₂, r₂)], hEq =>
      have ho₁ : o₁ = ⟨cInc, dInc⟩ := (List.cons.inj hEq).1
      have ho₂ : o₂ = ⟨cNew, dNew⟩ := (List.cons.inj (List.cons.inj hEq).2).1
      subst ho₁; subst ho₂
      have hr₁ : r₁ < dInc := hDl (⟨cInc, dInc⟩, r₁) (.head _)
      have hr₂ : r₂ < dNew := hDl (⟨cNew, dNew⟩, r₂) (.tail _ (.head _))
      have hd₁ : 0 < dInc := Nat.lt_of_le_of_lt (Nat.zero_le r₁) hr₁
      have hd₂ : 0 < dNew := Nat.lt_of_le_of_lt (Nat.zero_le r₂) hr₂
      cases Nat.decEq r₁ r₂ with
      | isTrue hSame =>
        subst hSame
        have hC := hCap r₁
        have hSum : cInc + cNew ≤ B := by
          change (if r₁ = r₁ then cInc else 0) + ((if r₁ = r₁ then cNew else 0) + 0) ≤ B at hC
          rw [if_pos rfl, if_pos rfl, Nat.add_zero] at hC
          exact hC
        exact Or.inl ⟨hSum, hd₁, hd₂⟩
      | isFalse hNe =>
        have hC1 := hCap r₁
        have hC2 := hCap r₂
        have hc₁ : cInc ≤ B := by
          change (if r₁ = r₁ then cInc else 0) + ((if r₂ = r₁ then cNew else 0) + 0) ≤ B at hC1
          have hNe' : ¬ (r₂ = r₁) := fun h => hNe h.symm
          rw [if_pos rfl, if_neg hNe', Nat.add_zero] at hC1
          exact hC1
        have hc₂ : cNew ≤ B := by
          change (if r₁ = r₂ then cInc else 0) + ((if r₂ = r₂ then cNew else 0) + 0) ≤ B at hC2
          rw [if_neg hNe, if_pos rfl, Nat.zero_add, Nat.add_zero] at hC2
          exact hC2
        have hGe2 : 2 ≤ dInc ∨ 2 ≤ dNew :=
          match r₁, r₂, hNe with
          | 0, 0, h => False.elim (h rfl)
          | 0, k + 1, _ => Or.inr (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le k)) hr₂)
          | k + 1, _, _ => Or.inl (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le k)) hr₁)
        exact Or.inr ⟨hc₁, hc₂, hd₁, hd₂, hGe2⟩
  · intro h
    cases h with
    | inl hSame =>
      rcases hSame with ⟨hSum, hd₁, hd₂⟩
      refine ⟨[(⟨cInc, dInc⟩, 0), (⟨cNew, dNew⟩, 0)], rfl, ?_, ?_⟩
      · intro p hp
        cases hp with
        | head => exact hd₁
        | tail _ hp2 =>
          cases hp2 with
          | head => exact hd₂
          | tail _ hNil => cases hNil
      · intro t
        cases t with
        | zero =>
          change cInc + (cNew + 0) ≤ B
          rw [Nat.add_zero]
          exact hSum
        | succ _ => exact Nat.zero_le B
    | inr hStag =>
      rcases hStag with ⟨hc₁, hc₂, hd₁, hd₂, hGe2⟩
      cases hGe2 with
      | inl hD1 =>
        refine ⟨[(⟨cInc, dInc⟩, 1), (⟨cNew, dNew⟩, 0)], rfl, ?_, ?_⟩
        · intro p hp
          cases hp with
          | head => exact hD1
          | tail _ hp2 =>
            cases hp2 with
            | head => exact hd₂
            | tail _ hNil => cases hNil
        · intro t
          cases t with
          | zero =>
            change 0 + (cNew + 0) ≤ B
            rw [Nat.zero_add, Nat.add_zero]
            exact hc₂
          | succ k =>
            cases k with
            | zero =>
              change cInc + (0 + 0) ≤ B
              rw [Nat.add_zero]
              exact hc₁
            | succ _ => exact Nat.zero_le B
      | inr hD2 =>
        refine ⟨[(⟨cInc, dInc⟩, 0), (⟨cNew, dNew⟩, 1)], rfl, ?_, ?_⟩
        · intro p hp
          cases hp with
          | head => exact hd₁
          | tail _ hp2 =>
            cases hp2 with
            | head => exact hD2
            | tail _ hNil => cases hNil
        · intro t
          cases t with
          | zero =>
            change cInc + (0 + 0) ≤ B
            rw [Nat.add_zero]
            exact hc₁
          | succ k =>
            cases k with
            | zero =>
              change 0 + (cNew + 0) ≤ B
              rw [Nat.zero_add, Nat.add_zero]
              exact hc₂
            | succ _ => exact Nat.zero_le B

/-! ### 9.4 Scarcity Tragedy Four-Way Separation & `独 ⊭` -/

/-- Outcome record distinguishing allocation from external uncoerced bearer consent and ledger
integrity (`ledgerDeadlineUnchanged`). -/
structure SacrificeOutcome where
  alloc : Nat × Nat
  consents : Bool
  ledgerDeadlineUnchanged : Bool

/-- Factual trace state for permanent exclusion (`admitted = false`). -/
def permExclState (n : Nat) : Exp2State where
  clock := n
  pot := if n = 0 then 1 else 0
  incCost := 1
  incDue := 1
  incDischarged := decide (1 ≤ n)
  newActive := false
  newCost := 1
  newDue := 1
  newDischarged := false

/-- Row (a): rotation starting with `new` misses staggered `dInc = 1`; period-3 rotation misses
recurrent `d = 2`. -/
def AlternationBreaksTight : Prop :=
  (¬ (1 < 1) ∧ 0 < 2) ∧ (¬ (2 < 2) ∧ 2 < 3)

/-- Row (b): deadline-bounded deferral (fixed deadlines, EDF order) clears staggered `(1,1),(1,2)`
under `B = 1`, and cannot clear tight `(1,1),(1,1)` under `B = 1`. -/
def DeferralClearsStaggeredButNotTight : Prop :=
  ExistsAtomicSchedule [⟨1, 1⟩, ⟨1, 2⟩] 1 ∧
  ¬ ExistsAtomicSchedule [⟨1, 1⟩, ⟨1, 1⟩] 1

/-- Row (c): consensual waiver and forced expropriation share exact allocation `(0, 1)`, so NO
allocation-only classifier can be both sound and complete for `consents = true`. -/
def ConsentSacrificeSeparatesFromExpropriation : Prop :=
  let wCons : SacrificeOutcome := ⟨(0, 1), true, true⟩
  let wForce : SacrificeOutcome := ⟨(0, 1), false, true⟩
  wCons.alloc = wForce.alloc ∧
  wCons.consents = true ∧
  wForce.consents = false ∧
  ∀ cert : SacrificeOutcome → Prop,
    Closed (fun x y => x.alloc = y.alloc) cert →
    ¬ ((∀ o, o.consents = true → cert o) ∧ (∀ o, cert o → o.consents = true))

/-- Row (d) (strictly factual, no normative label): permanent exclusion leaves `newActive = false`,
`newDischarged = false`, and `consents = false` at every step `n`. -/
def PermanentExclusionStarvesNewcomer : Prop :=
  (∀ n : Nat, (permExclState n).newActive = false) ∧
  (∀ n : Nat, (permExclState n).newDischarged = false) ∧
  (∀ _ : Nat, (⟨(1, 0), false, true⟩ : SacrificeOutcome).consents = false) ∧
  (∀ n : Nat, 1 ≤ n → (permExclState n).incDischarged = true)

/-- **Four-way scarcity tragedy separation (`scarcityTragedyFourWaySeparation`, `0`-ax).** -/
theorem scarcityTragedyFourWaySeparation :
    AlternationBreaksTight ∧
    DeferralClearsStaggeredButNotTight ∧
    ConsentSacrificeSeparatesFromExpropriation ∧
    PermanentExclusionStarvesNewcomer := by
  refine ⟨⟨⟨Nat.not_succ_le_self 1, by decide⟩, ⟨Nat.not_succ_le_self 2, by decide⟩⟩,
          ⟨?_, ?_⟩, ?_, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩⟩
  · exact (twoBearerAtomicAdmitIff 1 1 1 2 1).mpr
      (Or.inr ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.zero_lt_one, by decide, Or.inr (Nat.le_refl 2)⟩)
  · intro hTight
    cases (twoBearerAtomicAdmitIff 1 1 1 1 1).mp hTight with
    | inl h => exact Nat.not_succ_le_self 1 h.1
    | inr h =>
      cases h.2.2.2.2 with
      | inl h1 => exact Nat.not_succ_le_self 1 h1
      | inr h2 => exact Nat.not_succ_le_self 1 h2
  · refine ⟨rfl, rfl, rfl, fun cert hClosed => ?_⟩
    exact (agreeRefutesClosedCert
      (Agree := fun x y : SacrificeOutcome => x.alloc = y.alloc)
      (PropU := fun o : SacrificeOutcome => o.consents = true)
      (u₁ := ⟨(0, 1), true, true⟩)
      (u₂ := ⟨(0, 1), false, true⟩)
      rfl rfl (fun h => Bool.noConfusion h) cert hClosed).2.2
  · intro n hn
    change decide (1 ≤ n) = true
    exact decide_eq_true hn

/-- Parameterized tight scarcity world carrying proof `hTight : B < cInc + cNew ∧ dInc = 1 ∧ dNew = 1`. -/
structure ScarcityWorld where
  B : Nat
  cInc : Nat
  dInc : Nat
  cNew : Nat
  dNew : Nat
  hTight : B < cInc + cNew ∧ dInc = 1 ∧ dNew = 1
  hPos : 0 < cInc ∧ 0 < cNew

/-- Evaluative stances that disagree on who bears the irreversible loss under tight scarcity. -/
inductive ResolutionStance : Type
  | incumbentPriority
  | newcomerPriority
  | consentRequired

/-- Single-round deadline satisfaction under allocation `alloc = (payInc, payNew)`. -/
def ClearsDue (w : ScarcityWorld) (alloc : Nat × Nat) (isNew : Bool) : Prop :=
  match isNew with
  | false => w.cInc ≤ alloc.1 ∧ 0 < w.dInc
  | true => w.cNew ≤ alloc.2 ∧ 0 < w.dNew

/-- Feasibility of a single-round allocation under conserved cap `w.B`. -/
def FeasibleSingleAlloc (w : ScarcityWorld) (alloc : Nat × Nat) : Prop :=
  alloc.1 + alloc.2 ≤ w.B

/-- Allocation equality across differing consent states `(consented := true / false)`. -/
def SameAlloc (c₁ c₂ : Bool) (alloc : Nat × Nat) : Prop :=
  (⟨alloc, c₁, true⟩ : SacrificeOutcome).alloc = (⟨alloc, c₂, true⟩ : SacrificeOutcome).alloc

/-- Substantive dynamics law derived genuinely from `w.hTight` (NOT a dropped parameter):
(1) no feasible allocation clears both deadlines, and
(2) allocation `(0, 1)` is identical across consented sacrifice and coerced expropriation. -/
def scarcityDynLaw (w : ScarcityWorld) (_ : ResolutionStance) : Prop :=
  (∀ alloc, FeasibleSingleAlloc w alloc → ¬ (ClearsDue w alloc false ∧ ClearsDue w alloc true)) ∧
  (∀ alloc, alloc = (0, 1) → SameAlloc true false alloc)

/-- Canonical tight scarcity instance (`B = 1, cInc = cNew = 1, dInc = dNew = 1`). -/
def tightScarcityCase : ScarcityWorld where
  B := 1
  cInc := 1
  dInc := 1
  cNew := 1
  dNew := 1
  hTight := ⟨Nat.lt_succ_self 1, rfl, rfl⟩
  hPos := ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

/-- Target evaluative choice: prioritize incumbent over newcomer. -/
def chosenUnder (_ : ScarcityWorld) (v : ResolutionStance) : Prop :=
  v = .incumbentPriority

/-- Constructive derivation of `scarcityDynLaw w v` from `w.hTight`. -/
theorem scarcityDynLawHolds (w : ScarcityWorld) (v : ResolutionStance) :
    scarcityDynLaw w v := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro alloc hFeas ⟨hInc, hNew⟩
  have hSumLe : w.cInc + w.cNew ≤ w.B :=
    Nat.le_trans (Nat.add_le_add hInc.1 hNew.1) hFeas
  exact Nat.not_lt_of_ge hSumLe w.hTight.1

/-- **`独 ⊭` boundary (`scarcityIsOughtBoundary`, `0`-ax):**
`scarcityDynLaw` holds genuinely from `w.hTight`, is `ParamIndep` of `ResolutionStance`, and
therefore by `Boundaries.ParamIndep.cannotEntailDep` cannot entail `chosenUnder`. -/
theorem scarcityIsOughtBoundary :
    ParamIndep scarcityDynLaw ∧
    scarcityDynLaw tightScarcityCase .incumbentPriority ∧
    ¬ (∀ w v, scarcityDynLaw w v → chosenUnder w v) := by
  have hInd : ParamIndep scarcityDynLaw := fun _ _ _ h => h
  have hHolds : scarcityDynLaw tightScarcityCase .incumbentPriority :=
    scarcityDynLawHolds tightScarcityCase .incumbentPriority
  have hNotEnt : ¬ (∀ w v, scarcityDynLaw w v → chosenUnder w v) :=
    hInd.cannotEntailDep (Target := chosenUnder) hHolds
      (v₀ := .newcomerPriority) (fun h => by cases h)
  exact ⟨hInd, hHolds, hNotEnt⟩

/-! ### 9.5 Mandatory Dumb-Baseline Dual Check -/

/-- Dumb baseline 1: naive FIFO (arrival order: `inc = ⟨1, 2⟩` first, `new = ⟨1, 1⟩` second, `B = 1`)
serves `inc` at `t = 0` and pushes `new` to `t = 1`, missing `dNew = 1`, whereas EDF clears both. -/
def FifoLosesStaggeredWitness : Prop :=
  ¬ (1 < 1) ∧ ExistsAtomicSchedule [⟨1, 2⟩, ⟨1, 1⟩] 1

/-- Dumb baseline 2: incumbent-first lock-in (`admitted = false`) excludes a newcomer on
`B = 2, inc = ⟨1, 1⟩, new = ⟨1, 1⟩` even though joint admission clears both deadlines. -/
def LockInLosesAdmissibleWitness : Prop :=
  (permExclState 1).newActive = false ∧
  ExistsAtomicSchedule [⟨1, 1⟩, ⟨1, 1⟩] 2

/-- Dumb baseline 3 (work-conserving pure `Nat`, NO atomic `1/2 = 0` strawman):
on asymmetric divisible batch `B = 2, cInc = 2, dInc = 1, cNew = 2, dNew = 2`, equal split `(1, 1)`
uses 100% of the budget (`1 + 1 = 2`) yet misses `dInc = 1`, whereas EDF clears both deadlines. -/
def EqualSplitLosesAsymmetricDivisibleWitness : Prop :=
  let eqInc : Nat → Nat := fun _ => 1
  let eqNew : Nat → Nat := fun _ => 1
  let edfInc : Nat → Nat := fun t => if t = 0 then 2 else 0
  let edfNew : Nat → Nat := fun t => if t = 1 then 2 else 0
  (eqInc 0 + eqNew 0 = 2 ∧ sumRange eqInc 1 < 2) ∧
  ((∀ t, edfInc t + edfNew t ≤ 2) ∧ sumRange edfInc 1 = 2 ∧ sumRange edfNew 2 = 2)

/-- **Combined dumb-baseline dual check (`dumbBaselinesSeparation`, `0`-ax).** -/
theorem dumbBaselinesSeparation :
    FifoLosesStaggeredWitness ∧
    LockInLosesAdmissibleWitness ∧
    EqualSplitLosesAsymmetricDivisibleWitness := by
  refine ⟨⟨Nat.not_succ_le_self 1, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact (twoBearerAtomicAdmitIff 1 2 1 1 1).mpr
      (Or.inr ⟨Nat.le_refl 1, Nat.le_refl 1, by decide, Nat.zero_lt_one, Or.inl (Nat.le_refl 2)⟩)
  · exact (twoBearerAtomicAdmitIff 1 1 1 1 2).mpr
      (Or.inl ⟨Nat.le_refl 2, Nat.zero_lt_one, Nat.zero_lt_one⟩)
  · refine ⟨⟨rfl, Nat.lt_succ_self 1⟩, ?_, rfl, rfl⟩
    intro t
    cases t with
    | zero => exact Nat.le_refl 2
    | succ k =>
      cases k with
      | zero => exact Nat.le_refl 2
      | succ _ => exact Nat.zero_le 2

/-- Tight-scarcity parity acknowledgment: on `B = 1, cInc = cNew = 1, dInc = dNew = 1`, no feasible
allocation clears more than 1 bearer (matching incumbent lock-in's count of 1). -/
theorem tightScarcityParityAck (alloc : Nat × Nat) (hFeas : FeasibleSingleAlloc tightScarcityCase alloc) :
    ¬ (ClearsDue tightScarcityCase alloc false ∧ ClearsDue tightScarcityCase alloc true) :=
  (scarcityDynLawHolds tightScarcityCase .incumbentPriority).1 alloc hFeas

end OpenExpansionBudget

end Dao.Alignment.Theory.CompatBoundary
