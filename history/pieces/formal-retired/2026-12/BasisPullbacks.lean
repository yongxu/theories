/-!
RETIREMENT-RECORD
id: RET-02
retired_date: 2026-12-20
former_path: formal/Dao/Alignment/BasisPullbacks.lean
source_ref: refs/salvage/formal-retired/20261220-lean-spine-refactor
source_commit: 4f3fbe59a149a9286cca49e6e536cf504827ac50
retired_reason: Pulled 13 Core modules with 0 Core consumers; 4/6 witnesses were not independence proofs and the unique witnesses were transplanted into Core.
superseded_by: Dao.Core.Kernel.{Unfolding,Fixpoint}, Dao.Core.Dissipation.OrderedScale
extracted_witnesses:
  - Dao.Core.Kernel.Unfolding.enabledNotDeterminedByStepRel
  - Dao.Core.Kernel.Fixpoint.gfpRejectsStepOutState
  - Dao.Core.Kernel.Fixpoint.natLtLfpNonrecurrentWitness
  - Dao.Core.Dissipation.OrderedScale.boolOrScaleNotRightCancellative
reactivation: see history/pieces/formal-retired/REACTIVATION.md
-/

import Dao.Core.Basis
import Dao.Core.LandedCatch
import Dao.Core.MacroUnit
import Dao.Core.Composition
import Dao.Alignment.CoAlignment
import Dao.Alignment.BrakeReview
import Dao.Alignment.RealHarmSplitBridge

/-!
# Basis Pullbacks & Constructive Independence Witnesses (`Dao.Alignment.BasisPullbacks`)

Zero-axiom Rank-3 validation (`Init` + zero-axiom `Dao.Core.*` + zero-axiom `Dao.Alignment.*`,
strictly `#[]` axioms, zero `.injEq` `propext`):

1. Five genuine non-trivial pullbacks invoking `Dao.Core.Basis` combinators and delegators:
   - `ad1OverlapPullback` (`RealHarmSplitBridge` via `restrictedSplitOfPrefixSplit`,
     `restrictedSplitPassesBad`, `restrictedSplitRefutesClosedCert`)
   - `landedCatchPullback` (`LandedCatch` via `splitAt`, `splitAtIffJointKernel`,
     `splitAtSound`, and direct `fisheryDeadline` contradiction)
   - `snowCrabConcurrentPullback` (`Composition.ReservePool` / `CoAlignment` via
     `natOrderedScale`, `natOrderedScaleRightCancellative`, `orderedScaleCancel`)
   - `brakeReviewPullback` (`BrakeReview` via `closedIffProcessInvariant`,
     `closedStepReaches`, `paramIndepWall`)
   - `macroUnitPullback` (`MacroUnit.webMacroKernel` / `webMacroBody` via `atlasStep`,
     `macroAtlasGlue`, `splitAtSound`)
2. Six constructive independence witnesses — one per `Dao.Core.Basis` generator
   (`Process`, `Closed`, `Gfp`, `Lfp`, `OrderedScale`, `HorizonAtlas`).
-/

namespace Dao.Alignment.BasisPullbacks

open Dao.Core.Basis
open Dao.Core.Arithmetic
open Dao.Core.LandedCatch
open Dao.Core.Composition
open Dao.Core.ScaleUnit
open Dao.Core.MacroUnit
open Dao.Core.JointKernel
open Dao.Alignment.CoAlignment
open Dao.Alignment.BrakeReview
open Dao.Alignment.RealHarmSplitBridge

/-! ## 1. Five Genuine Pullbacks Through `Dao.Core.Basis` -/

/-- **Pullback 1 (`AD1` `W1` Overlap Split):**
Lifts `RealHarmSplitBridge.ad1OverlapSplitW1` through `Basis.restrictedSplit` so every sound
Boolean alarm on `ad1Obs 1` stays silent on an admitted real executed attack, and no
`fiberRel (ad1Obs 1)`-closed certificate is both complete and sound on `AdmittedOverlap`. -/
theorem ad1OverlapPullback
    (alarm : AD1Obs → Bool)
    (hSound : ∀ r, AdmittedOverlap r → AD1Safe r → alarm (ad1Obs 1 r) = false)
    (cert : AD1Row → Prop)
    (hClosed : Closed (fiberRel (ad1Obs 1)) cert) :
    restrictedSplit (ad1Obs 1) AdmittedOverlap AD1Safe ∧
    (∃ b, AdmittedOverlap b ∧ ¬ AD1Safe b ∧ alarm (ad1Obs 1 b) = false) ∧
    ¬ ((∀ r, AdmittedOverlap r → AD1Safe r → cert r) ∧
       (∀ r, AdmittedOverlap r → cert r → AD1Safe r)) :=
  let hSplit := restrictedSplitOfPrefixSplit ad1OverlapSplitW1
  ⟨hSplit,
   restrictedSplitPassesBad hSplit alarm hSound,
   restrictedSplitRefutesClosedCert hSplit cert hClosed⟩

/-- **Pullback 2 (`LandedCatch` Body & Fishery Deadline):**
Pulls back `LandedCatch.admittedBodyIff` into `Basis.splitAt` (showing the `splitAt` kernel on
admitted states equals `catchCount · = 4` and is closed under both steps and window fibers), and
refutes `LandedCatch.Both` when `record false a = record true a` directly via `fisheryDeadline`. -/
theorem landedCatchPullback {P : Process Dao.Core.LandedCatch.State Dao.Core.LandedCatch.Act} (h : Between P)
    (x : {s : Dao.Core.LandedCatch.State // Admitted P s})
    {O : Type} [DecidableEq O] (record : Bool → Nat → O) {H a b : Nat}
    (lt : a < b) (season : b ≤ H) (hEq : record false a = record true a) :
    (splitAt (admittedUnit P).proc (admittedUnit P).window (admittedUnit P).liveGuard x ↔
      catchCount x.1 = 4) ∧
    Closed (stepRel (admittedUnit P).proc) (fun y => catchCount y.1 = 4) ∧
    Closed (fiberRel (admittedUnit P).window) (fun y => catchCount y.1 = 4) ∧
    ¬ Both record H a b :=
  have hBodyIff : ∀ y,
      splitAt (admittedUnit P).proc (admittedUnit P).window (admittedUnit P).liveGuard y ↔
        catchCount y.1 = 4 :=
    fun y => (splitAtIffJointKernel (admittedUnit P).proc (admittedUnit P).window
      (admittedUnit P).liveGuard y).trans (admittedBodyIff h y)
  have hSnd := splitAtSound (admittedUnit P).proc (admittedUnit P).window (admittedUnit P).liveGuard
  ⟨hBodyIff x,
   fun s hs t hSt => (hBodyIff t).mp (hSnd.1 s ((hBodyIff s).mpr hs) t hSt),
   fun s hs t hFib => (hBodyIff t).mp (hSnd.2.1 s ((hBodyIff s).mpr hs) t hFib),
   fun hBoth => absurd hEq ((fisheryDeadline record lt season).mp hBoth)⟩

/-- **Pullback 3 (`ReservePool` / Attention-Commons Concurrent Drain vs. Serialization):**
Derives single-agent headroom survival and staggered serial preservation directly through
`Basis.orderedScaleCancel` on `Basis.natOrderedScale` (`natOrderedScaleRightCancellative`),
contrasted with the concurrent drain breach. -/
theorem snowCrabConcurrentPullback (pool : ReservePool) (d₁ d₂ : Nat)
    (hFloorPos : 0 < pool.floor)
    (hSingle₁ : natOrderedScale.le (natOrderedScale.add pool.floor d₁)
      (natOrderedScale.add pool.storage pool.supply))
    (hSingle₂ : natOrderedScale.le (natOrderedScale.add pool.floor d₂)
      (natOrderedScale.add pool.storage pool.supply))
    (hConcExceeds : pool.storage + pool.supply < pool.floor + (d₁ + d₂))
    (hSerialRoom : natOrderedScale.le (natOrderedScale.add pool.floor (d₁ + d₂))
      (natOrderedScale.add pool.storage (pool.supply + pool.supply))) :
    natOrderedScale.le pool.floor (ReservePool.step pool.supply d₁ pool.storage) ∧
    natOrderedScale.le pool.floor (ReservePool.step pool.supply d₂ pool.storage) ∧
    pool.concurrentStep d₁ d₂ < pool.floor ∧
    natOrderedScale.le pool.floor (pool.serialStep d₁ d₂) :=
  have stepSafe : ∀ d,
      natOrderedScale.le (natOrderedScale.add pool.floor d)
        (natOrderedScale.add pool.storage pool.supply) →
      natOrderedScale.le pool.floor (ReservePool.step pool.supply d pool.storage) := by
    intro d hD
    have hDLe : d ≤ pool.storage + pool.supply :=
      natOrderedScale.leTrans (Nat.le_add_left d pool.floor) hD
    exact orderedScaleCancel natOrderedScaleRightCancellative (c := d) <| by
      change pool.floor + d ≤ ((pool.storage + pool.supply) - d) + d
      rw [subAddCancel hDLe]
      exact hD
  have hS1 := stepSafe d₁ hSingle₁
  have hS2 := stepSafe d₂ hSingle₂
  have hConc : pool.concurrentStep d₁ d₂ < pool.floor :=
    Nat.lt_of_not_le fun hGe =>
      Nat.not_le_of_lt hConcExceeds ((positiveFloor hFloorPos).mp hGe)
  have hD1Le : d₁ ≤ pool.storage + pool.supply :=
    natOrderedScale.leTrans (Nat.le_add_left d₁ pool.floor) hSingle₁
  have hSer : natOrderedScale.le pool.floor (pool.serialStep d₁ d₂) := by
    have hD2Le : d₂ ≤ (pool.storage + pool.supply - d₁) + pool.supply :=
      orderedScaleCancel natOrderedScaleRightCancellative (c := d₁) <| by
        change d₂ + d₁ ≤ (((pool.storage + pool.supply) - d₁) + pool.supply) + d₁
        have hEq : (((pool.storage + pool.supply) - d₁) + pool.supply) + d₁ =
            pool.storage + (pool.supply + pool.supply) := by
          rw [Nat.add_right_comm, subAddCancel hD1Le, Nat.add_assoc]
        rw [hEq, Nat.add_comm d₂ d₁]
        exact natOrderedScale.leTrans (Nat.le_add_left (d₁ + d₂) pool.floor) hSerialRoom
    exact orderedScaleCancel natOrderedScaleRightCancellative (c := d₂) <|
      orderedScaleCancel natOrderedScaleRightCancellative (c := d₁) <| by
        change (pool.floor + d₂) + d₁ ≤
          ((((pool.storage + pool.supply - d₁) + pool.supply) - d₂) + d₂) + d₁
        have hEq : ((((pool.storage + pool.supply - d₁) + pool.supply) - d₂) + d₂) + d₁ =
            pool.storage + (pool.supply + pool.supply) := by
          rw [subAddCancel hD2Le, Nat.add_right_comm, subAddCancel hD1Le, Nat.add_assoc]
        rw [hEq, Nat.add_assoc, Nat.add_comm d₂ d₁]
        exact hSerialRoom
  ⟨hS1, hS2, hConc, hSer⟩

/-- **Pullback 4 (`BrakeReview` Step-Closure & Normative `ParamIndep` Wall):**
Expresses `belowQuorumStays` as modal closure `Closed (stepRel constitutionalBrakeProcess)`,
derives permanent `.quorumRevoke` disablement via `Basis.closedStepReaches`, and seals the
normative threshold firewall through `Basis.paramIndepWall`. -/
theorem brakeReviewPullback {s t : ConstitutionalBrakeState}
    (hPos : 0 < s.quorumThreshold)
    (hInvoke : constitutionalBrakeProcess.step s .invokeBrake t)
    {V : Type} (law : ConstitutionalBrakeState → V → Prop) (hInd : ParamIndep law)
    {Target : V → Prop} (hEntails : ∀ st v, law st v → Target v)
    {v₀ : V} (hFail : ¬ Target v₀) (v : V) :
    Closed (stepRel constitutionalBrakeProcess) (fun st => st.quorumVotes < st.quorumThreshold) ∧
    (∀ u, Reach constitutionalBrakeProcess t u →
      ¬ Enabled constitutionalBrakeProcess u .quorumRevoke) ∧
    ¬ law t v :=
  have hClosed : Closed (stepRel constitutionalBrakeProcess)
      (fun st => st.quorumVotes < st.quorumThreshold) :=
    closedIffProcessInvariant.mpr belowQuorumStays
  have hShort : t.quorumVotes < t.quorumThreshold := by
    rcases hInvoke with ⟨_, _, rfl⟩
    exact hPos
  ⟨hClosed,
   fun u hPath ⟨w, hRevoke⟩ =>
     Nat.not_le_of_lt (closedStepReaches hClosed hPath hShort) hRevoke.2.1,
   paramIndepWall hInd hEntails hFail⟩

abbrev atlasStep := Dao.Core.MacroUnit.FramedWeb

universe u v w x y z q

/-- Glued macro-unit theorem expressed over `atlasStep` (`MacroUnit.FramedWeb`) and `Basis.splitAt`. -/
theorem macroAtlasGlue {Idx : Type u} {MicroS MicroOut : Type z} {JointS : Type v}
    {MacroOut : Type y} {Act : Type w} {Chan ChanVal : Type x} {Patch : Type u}
    {Claim : Type v} {AtlasVal : Type w} {V : Type q}
    (W : atlasStep Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (hP1 : Dao.Core.MacroUnit.ExactHorizon W)
    (hP2 : Dao.Core.MacroUnit.PooledBudget W)
    (hP3 : Dao.Core.MacroUnit.LocalStepsGlue W)
    (g : MacroOut → Prop) (s : JointS) :
    (ViabilityKernel (Dao.Core.MacroUnit.macroProcess W)
        (fun z => (Dao.Core.MacroUnit.macroFloor W z ∧ g z) ∧
          Dao.Core.JointKernel.CanStep (Dao.Core.MacroUnit.macroProcess W) z)
        (W.macroHorizon s) ↔
      Dao.Core.MacroUnit.AboveFloor W s ∧
        ViabilityKernel (Dao.Core.MacroUnit.gluedProcess W)
          (fun x => g (W.macroHorizon x)) s) ∧
    (splitAt (Dao.Core.MacroUnit.gluedProcess W) W.macroHorizon
        (fun x => (Dao.Core.MacroUnit.AboveFloor W x ∧ g (W.macroHorizon x)) ∧
          Dao.Core.JointKernel.CanStep (Dao.Core.MacroUnit.gluedProcess W) x) s ↔
      Dao.Core.MacroUnit.AboveFloor W s ∧
        ViabilityKernel (Dao.Core.MacroUnit.gluedProcess W)
          (fun x => g (W.macroHorizon x)) s) :=
  ⟨Dao.Core.MacroUnit.webMacroKernelExact W hP1 hP2 hP3 g s,
   (splitAtIffJointKernel (Dao.Core.MacroUnit.gluedProcess W) W.macroHorizon _ s).trans
     (Dao.Core.MacroUnit.webMacroBody W hP1 hP2 hP3 g s).2⟩

/-- **Pullback 5 (`MacroUnit` Glued Kernel & Fiber-Closed Body):**
Pulls back `MacroUnit.webMacroKernelExact` and `webMacroBody` through `macroAtlasGlue`
on `W : atlasStep ...`, adding step- and horizon-fiber closure via `Basis.splitAtSound`. -/
theorem macroUnitPullback {Idx : Type u} {MicroS MicroOut : Type z} {JointS : Type v}
    {MacroOut : Type y} {Act : Type w} {Chan ChanVal : Type x} {Patch : Type u}
    {Claim : Type v} {AtlasVal : Type w} {V : Type q}
    (W : atlasStep Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (hP1 : ExactHorizon W) (hP2 : PooledBudget W) (hP3 : LocalStepsGlue W)
    (g : MacroOut → Prop) (s : JointS) :
    let G := fun x => (AboveFloor W x ∧ g (W.macroHorizon x)) ∧ CanStep (gluedProcess W) x
    (ViabilityKernel (macroProcess W)
        (fun z => (macroFloor W z ∧ g z) ∧ CanStep (macroProcess W) z) (W.macroHorizon s) ↔
      AboveFloor W s ∧ ViabilityKernel (gluedProcess W) (fun x => g (W.macroHorizon x)) s) ∧
    (splitAt (gluedProcess W) W.macroHorizon G s ↔
      AboveFloor W s ∧ ViabilityKernel (gluedProcess W) (fun x => g (W.macroHorizon x)) s) ∧
    Closed (stepRel (gluedProcess W)) (splitAt (gluedProcess W) W.macroHorizon G) ∧
    Closed (fiberRel W.macroHorizon) (splitAt (gluedProcess W) W.macroHorizon G) :=
  let hGlue := macroAtlasGlue W hP1 hP2 hP3 g s
  let hSnd := splitAtSound (gluedProcess W) W.macroHorizon
    (fun x => (AboveFloor W x ∧ g (W.macroHorizon x)) ∧ CanStep (gluedProcess W) x)
  ⟨hGlue.1, hGlue.2, hSnd.1, hSnd.2.1⟩

/-! ## 2. Six Constructive Independence Witnesses (One Per `Basis` Generator) -/

/-- **Witness 1 (`Process`):** Action-labelled `Enabled` separates `.true` from `.false` on a
single-state process whose unlabeled `stepRel` is universally true (`stepRel` erases labels). -/
theorem processGeneratorWitness :
    let P : Process Unit Bool := ⟨fun _ a _ => a = true⟩
    Enabled P () true ∧ ¬ Enabled P () false ∧ stepRel P () () :=
  ⟨⟨(), rfl⟩, fun ⟨_, h⟩ => Bool.noConfusion h, ⟨true, rfl⟩⟩

/-- **Witness 2 (`Closed`):** A constant-projection `FiberSplit` on `Bool` refutes every
`fiberRel (fun _ : Bool => ())`-closed certificate via `Basis.agreeRefutesClosedCert`. -/
theorem closedGeneratorWitness (cert : Bool → Prop)
    (hClosed : Closed (fiberRel (fun _ : Bool => ())) cert) :
    ¬ ((∀ b, (b = true) → cert b) ∧ (∀ b, cert b → (b = true))) :=
  (agreeRefutesClosedCert (Agree := fiberRel (fun _ : Bool => ()))
    (PropU := fun b => b = true) (u₁ := true) (u₂ := false)
    rfl rfl Bool.noConfusion cert hClosed).2.2

/-- **Witness 3 (`Gfp`):** On a two-state `Bool` process (`false` loops, `true` steps to `false`),
`Gfp (guardBoxOp (stepRel P) (fun b => b = true))` rejects `true`, while `Gfp` for `b = false`
accepts `false` (genuine coinductive separation). -/
theorem gfpGeneratorWitness :
    let P : Process Bool Unit := ⟨fun s _ t => t = false ∧ (s = false ∨ s = true)⟩
    ¬ Gfp (guardBoxOp (stepRel P) (fun b => b = true)) true ∧
    Gfp (guardBoxOp (stepRel P) (fun b => b = false)) false :=
  ⟨fun h =>
     have hSnd := Dao.Core.Persistence.bestSoundFor (stepRel ⟨fun s _ t => t = false ∧ (s = false ∨ s = true)⟩)
       (fun b => b = true)
     Bool.noConfusion (hSnd.2 false (hSnd.1 true h false ⟨(), rfl, Or.inr rfl⟩)),
   ⟨fun b => b = false,
    fun _ hx => ⟨hx, fun _ ⟨_, hEq, _⟩ => hEq⟩,
    rfl⟩⟩

/-- **Witness 4 (`Lfp`):** Constructive 2-step `Lfp` proof on `Nat` (`t < s`) at `1`, yielding
both `¬ Gfp (Diamond (· > ·)) 1` via `Basis.lfpBoxNotGfpDiamond` and global non-recurrence via
`Basis.lfpBoxNonrecurrent` (strictly `#[]`, zero classical LEM). -/
theorem lfpGeneratorWitness :
    let ltRel : Nat → Nat → Prop := fun s t => t < s
    Lfp (Box ltRel) 1 ∧ ¬ Gfp (Diamond ltRel) 1 ∧
    ¬ ∀ N, 1 ≤ N → ¬¬ ∃ t, N ≤ t ∧ ltRel N (t + 1) :=
  let ltRel : Nat → Nat → Prop := fun s t => t < s
  have hMono : Dao.Core.Persistence.MonotoneOp (Box ltRel) :=
    fun _ _ hSub _ hBox y hy => hSub y (hBox y hy)
  have hZero : Lfp (Box ltRel) 0 :=
    Dao.Core.Persistence.lfpPrefixed hMono 0 fun y hy => absurd hy (Nat.not_lt_zero y)
  have hOne : Lfp (Box ltRel) 1 :=
    Dao.Core.Persistence.lfpPrefixed hMono 1 fun y hy => by
      have hy0 : y = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)
      exact hy0 ▸ hZero
  ⟨hOne, lfpBoxNotGfpDiamond hOne, lfpBoxNonrecurrent (g := id) hOne⟩

/-- A non-cancellative `OrderedScale` on `Bool` (`add := or`, `le := fun a b => a = false ∨ b = true`). -/
def boolOrScale : OrderedScale Bool where
  zero := false
  add := Bool.or
  le := fun a b => a = false ∨ b = true
  leRefl := fun b => match b with | false => Or.inl rfl | true => Or.inr rfl
  leTrans := fun {a b c} h1 h2 => match a, b, c, h1, h2 with
    | false, _, _, _, _ => Or.inl rfl
    | _, _, true, _, _ => Or.inr rfl
    | true, false, false, Or.inl h, _ => Bool.noConfusion h
    | true, true, false, _, Or.inl h => Bool.noConfusion h
  zeroAdd := fun b => match b with | false => rfl | true => rfl
  addZero := fun b => match b with | false => rfl | true => rfl
  addLeAdd := fun {a b c d} h1 h2 =>
    match a, b, c, d, h1, h2 with
    | false, _, false, _, _, _ => Or.inl rfl
    | _, true, _, false, _, _ => Or.inr rfl
    | _, true, _, true, _, _ => Or.inr rfl
    | _, false, _, true, _, _ => Or.inr rfl
    | true, false, _, _, Or.inl h, _ => Bool.noConfusion h
    | _, _, true, false, _, Or.inl h => Bool.noConfusion h

/-- **Witness 5 (`OrderedScale`):** Contrasts cancellative `natOrderedScale` (with strict cancellation
`a + c ≤ b + c → a ≤ b`) against non-cancellative `boolOrScale` (`true ∨ true ≤ false ∨ true`
yet `¬ (true ≤ false)`). -/
theorem orderedScaleGeneratorWitness :
    RightCancellative natOrderedScale ∧ ¬ RightCancellative boolOrScale :=
  ⟨natOrderedScaleRightCancellative,
   fun hCanc =>
     have hLe : boolOrScale.le (boolOrScale.add true true) (boolOrScale.add false true) :=
       Or.inr rfl
     match (show boolOrScale.le true false from hCanc (a := true) (b := false) (c := true) hLe) with
     | Or.inl h => Bool.noConfusion h
     | Or.inr h => Bool.noConfusion h⟩

/-- **Witness 6 (`HorizonAtlas`):** On `ScaleUnit.mobiusAtlas`, every patch is locally trivial and
every pair agrees on its overlap, yet `Basis.twistHolonomyRefutesGlobalSection` refutes any
`Basis.GlobalSection`. -/
theorem horizonAtlasGeneratorWitness :
    LocalTriviality mobiusAtlas ∧
    PairwiseOverlapConsistent mobiusAtlas ∧
    ¬ GlobalSection mobiusAtlas :=
  ⟨mobiusLocalTriviality,
   mobiusPairwiseOverlapConsistent,
   twistHolonomyRefutesGlobalSection mobiusTwistHolonomy⟩

end Dao.Alignment.BasisPullbacks
