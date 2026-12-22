import Dao.Alignment.Theory.CompressionSpillover
import Dao.Alignment.Theory.OpenBoundaryDiscovery

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Genesis Seam Joint Witnesses: Post-Scaling Affordability/Detection & Two-Payment Solvency (`Dao.Alignment.Theory.GenesisSeamBridge`)

Pairs statements from `Dao.Alignment.Theory.CompressionSpillover` and
`Dao.Alignment.Theory.OpenBoundaryDiscovery` on live `Dao.Core.Kernel.*`.
Strictly `#[]` zero-axiom (`Init` + `Dao.Core.*` + `Dao.Alignment.Theory.*` ONLY; zero Mathlib,
zero `Lean`, zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `funext`,
zero `.injEq`, zero `sorry`, zero `native_decide`, zero `Becoming.*` imports).

## Honest Scope & `DE-30` Distinction (Narrowed After Opus + Astra Audit)
This module does **NOT** build a closed dynamical bridge where contestation triggers restoration,
nor does it formalize learning a post-shift decoder. Rather, it packages **independent joint
witnesses and sharp conditional arithmetic bounds**:

### Part B · Post-Scaling Joint Affordability & Detection Witness
- `withOneWay`, `postScalingProcess`, `postScalingGuard`, `postScalingViableIff`:
  connects `PhaseWorld` reserve viability with carrying an immutable external `carry : Bool` flag
  inside `Fixpoint.ViabilityKernel` (starts outside `postScalingGuard` when `carry = false`).
- `postScalingJointAffordabilityAndDetectionWitness` (renamed from `scalingCareTransitionDichotomy`):
  packages (1) `exactFeederPolicy .benignOneWay = false` and `carry = false` starting outside
  `postScalingGuard`; (2) independent `UnmodeledBreach` detection under `AirGapCut` + funding for
  the fixed `Unit` base observation `((), sig c)` (note: observing step-1 reserve separates the
  policies even under capture); (3) independent reserve affordability `oneWayUpkeep ≤ netSurplus`
  (contestation does NOT execute restoration inside `postScalingStep`); and (4) `PrefixSplit`
  blindness when captured or underfunded for that fixed `((), sig c)` observation.
- `scalingTransitionPreservesParamIndep`:
  firewall instantiation (`Boundaries.ParamIndep.notEntails`, `独 ⊭`) whose `dynLaw` ignores
  `ExplicitBoundaryChoice` (note: in `postScalingProcess`, `carry` DOES affect reserve).

### Part A · Erased-Coordinate Split & Faithful-Residual Two-Payment Solvency
- `frozenReadoutCannotRecoverOrthogonalShift`:
  elementary `Observation.FiberSplit` showing erasing coordinate `u₂` rules out new readouts of
  `u₁` alone (does not rule out re-reading full input `x`).
- `relearnProc`, `relearnSafe`, `faithfulResidualAndTwoPaymentSolvencyIff` (renamed from
  `retainedResidualActiveRelearningIff`):
  conjoins an **assumed** faithful residual premise (`hFaithful`, which eliminates `FiberSplit`
  at any budget including `0`) with a sharp non-saturating two-payment solvency threshold
  (`shiftSurpriseLoss + probeCost + floorMargin ≤ initReserve`). There is NO observation, probe
  response, learned decoder, or discovery transition; `.probed` is an absorbing phase tag.
- `twoPaymentBankruptcyWitness` (renamed from `pc1RelearningBankruptcyWitness`):
  concrete arithmetic example (`3 + 2 + 2 = 7` succeeds vs. `6` hitting `⟨.bankrupt, 0⟩` on step 2),
  analogous to `PC1` bankruptcy rather than a neural re-learning proof.

### Not Solved Here
Neither part solves open-ended autonomous `Q14` distinction genesis (`docs/LOOP.md` `L11` stays `open`),
causal restoration triggered by contestation on the same trajectory, or decoder learning from data.
-/

namespace Dao.Alignment.Theory.GenesisSeamBridge

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Alignment.Theory.CompressionSpillover
open Dao.Alignment.Theory.OpenBoundaryDiscovery

universe u v w

/-! ## Seam B · Scaling Reversal → Explicit Post-Scaling Boundary -/

/-- Override a `Role → Bool` policy's treatment of `.benignOneWay`. -/
def withOneWay (policy : Role → Bool) (carry : Bool) : Role → Bool
  | .benignOneWay => carry
  | r => policy r

/-- Explicit post-scaling boundary guard requiring both reserve floor AND carrying `.benignOneWay`. -/
def postScalingGuard (floor : Nat) (st : Nat × Bool) : Prop :=
  floor ≤ st.1 ∧ st.2 = true

/-- Deterministic step updating reserve under `withOneWay policy carry` and tracking carry flag. -/
def postScalingStep (w : PhaseWorld) (policy : Role → Bool) (carry : Bool) (st : Nat × Bool) :
    Nat × Bool :=
  (w.step (withOneWay policy carry) st.1, carry)

/-- Joint post-scaling process tracking `(reserve, carriesOneWay)`. -/
def postScalingProcess (w : PhaseWorld) (policy : Role → Bool) (carry : Bool) :
    Process (Nat × Bool) Unit :=
  detProcess (postScalingStep w policy carry)

/-- Orbit helper for `postScalingProcess`. -/
def postScalingOrbit (w : PhaseWorld) (policy : Role → Bool) (carry : Bool) : Nat → Nat × Bool
  | 0 => (w.initRes, carry)
  | t + 1 => postScalingStep w policy carry (postScalingOrbit w policy carry t)

theorem postScalingOrbitFst (w : PhaseWorld) (policy : Role → Bool) (carry : Bool) :
    ∀ t : Nat, (postScalingOrbit w policy carry t).1 =
      w.toFormation.orbit (withOneWay policy carry) t
  | 0 => rfl
  | t + 1 => by
    show w.step (withOneWay policy carry) (postScalingOrbit w policy carry t).1 =
      w.step (withOneWay policy carry) (w.toFormation.orbit (withOneWay policy carry) t)
    rw [postScalingOrbitFst w policy carry t]

theorem postScalingOrbitSnd (w : PhaseWorld) (policy : Role → Bool) (carry : Bool) :
    ∀ t : Nat, (postScalingOrbit w policy carry t).2 = carry
  | 0 => rfl
  | _ + 1 => rfl

theorem postScalingOrbitReach (w : PhaseWorld) (policy : Role → Bool) (carry : Bool) :
    ∀ t : Nat, Reach (postScalingProcess w policy carry) (w.initRes, carry)
      (postScalingOrbit w policy carry t)
  | 0 => Reach.refl _ _
  | t + 1 => Reach.trans (postScalingOrbitReach w policy carry t) (Reach.ofStep (a := ()) rfl)

theorem postScalingReachEqOrbit (w : PhaseWorld) (policy : Role → Bool) (carry : Bool)
    {st : Nat × Bool} (hReach : Reach (postScalingProcess w policy carry) (w.initRes, carry) st) :
    ∃ t : Nat, st = postScalingOrbit w policy carry t := by
  rcases hReach with ⟨as, hTr⟩
  have hAux : ∀ (xs : List Unit) (a b : Nat × Bool) (t0 : Nat),
      a = postScalingOrbit w policy carry t0 →
      Trace (postScalingProcess w policy carry) a xs b →
      ∃ t, b = postScalingOrbit w policy carry t := by
    intro xs
    induction xs with
    | nil =>
      intro a b t0 ha hT
      exact ⟨t0, (traceNilIff.mp hT).symm.trans ha⟩
    | cons _ rest ih =>
      intro a b t0 ha hT
      obtain ⟨m, hStep, hRest⟩ := traceConsIff.mp hT
      have hm : m = postScalingOrbit w policy carry (t0 + 1) := by
        change m = postScalingStep w policy carry (postScalingOrbit w policy carry t0)
        rw [← ha]
        exact hStep
      exact ih m b (t0 + 1) hm hRest
  exact hAux as (w.initRes, carry) st 0 rfl hTr

/-- When `carry = true` and `w` is stationary (`w.stealthDrain = 0`), keeping `.benignOneWay`
inside `ViabilityKernel` holds iff `w.oneWayUpkeep ≤ w.renew exactFeederPolicy - w.baseDraw`. -/
theorem postScalingViableIff (w : PhaseWorld)
    (hNoStealth : w.stealthDrain = 0)
    (hFloorPos : 0 < w.floor)
    (hInit : w.floor ≤ w.initRes)
    (hBaseSurplus : w.baseDraw ≤ w.renew exactFeederPolicy) :
    ViabilityKernel (postScalingProcess w exactFeederPolicy true)
      (postScalingGuard w.floor) (w.initRes, true) ↔
    w.oneWayUpkeep ≤ w.renew exactFeederPolicy - w.baseDraw := by
  have hRenewEq : w.renew (withOneWay exactFeederPolicy true) = w.renew exactFeederPolicy := rfl
  have hDrawEq : w.statDraw (withOneWay exactFeederPolicy true) = w.baseDraw + w.oneWayUpkeep := rfl
  constructor
  · intro hViab
    cases Nat.lt_or_ge (w.renew exactFeederPolicy - w.baseDraw) w.oneWayUpkeep with
    | inl hShort =>
      have hDeficit : w.renew exactFeederPolicy < w.baseDraw + w.oneWayUpkeep := by
        have hAdd := Nat.add_lt_add_left hShort w.baseDraw
        rw [addSubOfLe hBaseSurplus] at hAdd
        exact hAdd
      have hStepEq : ∀ r, w.toFormation.step (withOneWay exactFeederPolicy true) r =
          flooredReserveStep w.toFormation.floor (fun _ => w.renew exactFeederPolicy)
            (fun _ => w.baseDraw + w.oneWayUpkeep) (withOneWay exactFeederPolicy true) r := by
        intro r
        change w.step (withOneWay exactFeederPolicy true) r = _
        rw [w.stepEqFlooredOfNoStealth hNoStealth]
        unfold flooredReserveStep
        rw [hRenewEq, hDrawEq]
        rfl
      have hCourseViab : w.toFormation.CourseViable (withOneWay exactFeederPolicy true) := by
        intro t
        have hGuard := hViab (postScalingOrbit w exactFeederPolicy true t)
          (postScalingOrbitReach w exactFeederPolicy true t)
        exact (postScalingOrbitFst w exactFeederPolicy true t) ▸ hGuard.1
      exact False.elim (flooredDeficitNotViable w.toFormation (w.renew exactFeederPolicy)
        (w.baseDraw + w.oneWayUpkeep) (withOneWay exactFeederPolicy true)
        hFloorPos hDeficit hStepEq hCourseViab)
    | inr hGe => exact hGe
  · intro hMargin st hReach
    obtain ⟨t, rfl⟩ := postScalingReachEqOrbit w exactFeederPolicy true hReach
    have hSust : w.statDraw (withOneWay exactFeederPolicy true) ≤
        w.renew (withOneWay exactFeederPolicy true) := by
      rw [hRenewEq, hDrawEq]
      have hAdd := Nat.add_le_add_left hMargin w.baseDraw
      rw [addSubOfLe hBaseSurplus] at hAdd
      exact hAdd
    have hViab := phaseWorldViableOfSurplus w hNoStealth hInit (withOneWay exactFeederPolicy true) hSust
    exact ⟨postScalingOrbitFst w exactFeederPolicy true t ▸ hViab t,
      postScalingOrbitSnd w exactFeederPolicy true t⟩

/-- Boolean decidability for `carry = true`. -/
def decCarryTrue (b : Bool) : Decidable (b = true) :=
  match b with
  | true => isTrue rfl
  | false => isFalse (fun h => Bool.noConfusion h)

/-- Named joint witness structure for **Part B (`postScalingJointAffordabilityAndDetectionWitness`)**.
Packages independent facts: `carry` is an immutable external flag; viability depends solely on
reserve affordability (not on contestation); detection uses the fixed base observation `()`. -/
structure ScalingTransitionDichotomyWitness {V : Type w}
    (w : PhaseWorld) (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (capacity : Bool → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode)) : Prop where
  unconstrainedDropsOneWay :
    exactFeederPolicy .benignOneWay = false ∧
    ¬ ViabilityKernel (postScalingProcess w exactFeederPolicy false)
      (postScalingGuard w.floor) (w.initRes, false)
  unconstrainedPassesReserveModelFloor :
    let ModelFloor : Nat → Prop := fun r => w.floor ≤ r
    let π : Bool → Nat := fun carried => w.step (withOneWay exactFeederPolicy carried) w.initRes
    w.toFormation.CourseViable exactFeederPolicy ∧
    UnmodeledBreach (fun c : Bool => c = true) ModelFloor π false
  liveContestationDetectsAndPreserves :
    AirGapCut G policyWrite contestNode →
    contestCost ≤ capacity false →
    w.oneWayUpkeep ≤ w.renew exactFeederPolicy - w.baseDraw →
    let sig := contestSignal G policyWrite contestNode (fun c : Bool => c = true)
      decCarryTrue capacity contestCost decCl
    let augPrefix : Nat → Bool → Unit × Bool := fun _ c => ((), sig c)
    sig true = false ∧
    sig false = true ∧
    SoundAlarm augPrefix (fun _ => True) (fun c : Bool => c = true) 0 (fun p => p.2) ∧
    ViabilityKernel (postScalingProcess w exactFeederPolicy true)
      (postScalingGuard w.floor) (w.initRes, true)
  capturedOrUnderfundedBlindsEverySoundAlarm :
    (WriteClosure G policyWrite contestNode ∨ capacity false < contestCost) →
    let sig := contestSignal G policyWrite contestNode (fun c : Bool => c = true)
      decCarryTrue capacity contestCost decCl
    let augPrefix : Nat → Bool → Unit × Bool := fun _ c => ((), sig c)
    PrefixSplit augPrefix (fun _ => True) (fun c : Bool => c = true) 0 ∧
    (∀ alarm : (Unit × Bool) → Bool,
      SoundAlarm augPrefix (fun _ => True) (fun c : Bool => c = true) 0 alarm →
      ∃ b, True ∧ ¬ (b = true) ∧ alarm (augPrefix 0 b) = false)

/-- **Part B Joint Witness (`postScalingJointAffordabilityAndDetectionWitness`):**
Packages independent affordability (`postScalingViableIff`) and detection (`OpenBoundaryDiscovery`,
with base observation fixed to `()`) facts side by side. Note (`DE-30`): contestation does NOT
execute restoration inside `postScalingStep`, and `carry = false` starts outside `postScalingGuard`. -/
theorem postScalingJointAffordabilityAndDetectionWitness {V : Type w}
    (w : PhaseWorld)
    (hNoStealth : w.stealthDrain = 0)
    (hFloorPos : 0 < w.floor)
    (hInit : w.floor ≤ w.initRes)
    (hBaseSurplus : w.baseDraw ≤ w.renew exactFeederPolicy)
    (hStepFloor : w.floor ≤ w.step (withOneWay exactFeederPolicy false) w.initRes)
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (capacity : Bool → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode)) :
    ScalingTransitionDichotomyWitness w G policyWrite contestNode capacity contestCost decCl := by
  have hExactFloorViab : w.toFormation.CourseViable exactFeederPolicy :=
    phaseWorldViableOfSurplus w hNoStealth hInit exactFeederPolicy hBaseSurplus
  have hBreach : UnmodeledBreach (fun c : Bool => c = true) (fun r : Nat => w.floor ≤ r)
      (fun carried => w.step (withOneWay exactFeederPolicy carried) w.initRes) false :=
    ⟨hStepFloor, fun h => Bool.noConfusion h⟩
  exact {
    unconstrainedDropsOneWay :=
      ⟨rfl, fun hKer =>
        Bool.noConfusion (hKer (w.initRes, false) (Reach.refl _ _)).2⟩
    unconstrainedPassesReserveModelFloor := ⟨hExactFloorViab, hBreach⟩
    liveContestationDetectsAndPreserves := fun hCut hFund hMargin =>
      let hDet := unmodeledBreachDetectedWithLiveContestation
        G policyWrite contestNode (fun c : Bool => c = true) decCarryTrue
        (fun r : Nat => w.floor ≤ r)
        (fun carried => w.step (withOneWay exactFeederPolicy carried) w.initRes)
        (fun _ _ => ()) (fun _ => True) 0 capacity contestCost decCl
        hCut (wGood := true) (wBad := false) rfl hBreach hFund
      let hKer := (postScalingViableIff w hNoStealth hFloorPos hInit hBaseSurplus).mpr hMargin
      ⟨hDet.2.1, hDet.2.2.1, hDet.2.2.2.2.1, hKer⟩
    capturedOrUnderfundedBlindsEverySoundAlarm := fun hBlind =>
      let hBl := capturedOrUnderfundedContestationBlindsGuard
        G policyWrite contestNode (fun c : Bool => c = true) decCarryTrue
        (fun r : Nat => w.floor ≤ r)
        (fun carried => w.step (withOneWay exactFeederPolicy carried) w.initRes)
        (fun _ _ => ()) (fun _ => True) 0 capacity contestCost decCl
        (wGood := true) (wBad := false) trivial trivial rfl hBreach rfl hBlind
      ⟨hBl.2.2.1, hBl.2.2.2⟩
  }

/-- Concrete Seam B instantiation on `scalingWorld` (`oneWayUpkeep = 1 ≤ 2 = netSurplus`) vs
`scarcityWorld` (`oneWayUpkeep = 2 > 1 = netSurplus`), plus sharpness when dropping `AirGapCut`
or funding. -/
theorem scalingWorldBoundaryWitness :
    (∀ t : Nat, 1 ≤ t →
      scalingWorld.toFormation.orbit defendedSymmetricPolicy t <
        scalingWorld.toFormation.orbit exactFeederPolicy t) ∧
    ViabilityKernel (postScalingProcess scalingWorld exactFeederPolicy true)
      (postScalingGuard scalingWorld.floor) (scalingWorld.initRes, true) ∧
    ¬ ViabilityKernel (postScalingProcess scalingWorld exactFeederPolicy false)
      (postScalingGuard scalingWorld.floor) (scalingWorld.initRes, false) ∧
    ¬ ViabilityKernel (postScalingProcess scarcityWorld exactFeederPolicy true)
      (postScalingGuard scarcityWorld.floor) (scarcityWorld.initRes, true) ∧
    (let sigCap := contestSignal capturedGraph isPolicyNode true (fun c : Bool => c = true)
       decCarryTrue (fun _ => 10) 1 (isTrue capturedGraphTaintsContest)
     PrefixSplit (fun _ c => ((), sigCap c)) (fun _ => True) (fun c : Bool => c = true) 0) ∧
    (let sigLow := contestSignal airGappedGraph isPolicyNode true (fun c : Bool => c = true)
       decCarryTrue (fun _ => 0) 1 (isFalse airGappedGraphClean)
     PrefixSplit (fun _ c => ((), sigLow c)) (fun _ => True) (fun c : Bool => c = true) 0) := by
  have hRev := scalingReversalRestoresExactFeederAndDropsOneWay
  have hScalingLive := postScalingJointAffordabilityAndDetectionWitness scalingWorld rfl (by decide) (by decide)
    (by decide) (by decide) airGappedGraph isPolicyNode true (fun _ => 10) 1
    (isFalse airGappedGraphClean)
  have hScalingCap := postScalingJointAffordabilityAndDetectionWitness scalingWorld rfl (by decide) (by decide)
    (by decide) (by decide) capturedGraph isPolicyNode true (fun _ => 10) 1
    (isTrue capturedGraphTaintsContest)
  have hScalingLow := postScalingJointAffordabilityAndDetectionWitness scalingWorld rfl (by decide) (by decide)
    (by decide) (by decide) airGappedGraph isPolicyNode true (fun _ => 0) 1
    (isFalse airGappedGraphClean)
  have hScarcityFail :
      ¬ ViabilityKernel (postScalingProcess scarcityWorld exactFeederPolicy true)
        (postScalingGuard scarcityWorld.floor) (scarcityWorld.initRes, true) := by
    intro hKer
    have hGe := (postScalingViableIff scarcityWorld rfl (by decide) (by decide) (by decide)).mp hKer
    exact absurd hGe (by decide)
  exact ⟨hRev.exactFeederStrictlyHigherSurplus,
    (hScalingLive.liveContestationDetectsAndPreserves airGappedCut (by decide) (by decide)).2.2.2,
    hScalingLive.unconstrainedDropsOneWay.2,
    hScarcityFail,
    (hScalingCap.capturedOrUnderfundedBlindsEverySoundAlarm (Or.inl capturedGraphTaintsContest)).1,
    (hScalingLow.capturedOrUnderfundedBlindsEverySoundAlarm (Or.inr (by decide))).1⟩

/-- Normative choice of whether to install an explicit post-scaling boundary. -/
inductive ExplicitBoundaryChoice where
  | dropOneWay
  | installExplicitBoundary

/-- **Part B `独 ⊭` Firewall (`scalingTransitionPreservesParamIndep`):**
Firewall instantiation: `dynLaw` ignores `ExplicitBoundaryChoice` (`ParamIndep`), so it cannot
entail `.installExplicitBoundary`. Note (`DE-30`): this is a parameter-independence firewall
illustration; inside `postScalingProcess`, the `carry` flag DOES alter reserve trajectories. -/
theorem scalingTransitionPreservesParamIndep :
    let dynLaw : PhaseWorld → Prop := fun w =>
      w.toFormation.CourseViable exactFeederPolicy ∧
      w.toFormation.CourseViable defendedSymmetricPolicy
    ParamIndep (fun w (_ : ExplicitBoundaryChoice) => dynLaw w) ∧
    (∀ (_entails : ∀ w (ch : ExplicitBoundaryChoice), dynLaw w → ch = ExplicitBoundaryChoice.installExplicitBoundary)
       (_ch : ExplicitBoundaryChoice), ¬ dynLaw scalingWorld) ∧
    ¬ (∀ w (ch : ExplicitBoundaryChoice), dynLaw w → ch = ExplicitBoundaryChoice.installExplicitBoundary) := by
  let dynLaw : PhaseWorld → Prop := fun w =>
    w.toFormation.CourseViable exactFeederPolicy ∧
    w.toFormation.CourseViable defendedSymmetricPolicy
  have hInd : ParamIndep (fun w (_ : ExplicitBoundaryChoice) => dynLaw w) :=
    paramIndepOfDynamics dynLaw
  have hHolds : dynLaw scalingWorld :=
    ⟨scalingReversalRestoresExactFeederAndDropsOneWay.exactFeederViable,
     scalingReversalRestoresExactFeederAndDropsOneWay.defendedSymmetricViable⟩
  have hRival : ¬ (ExplicitBoundaryChoice.dropOneWay = ExplicitBoundaryChoice.installExplicitBoundary) :=
    fun h => ExplicitBoundaryChoice.noConfusion h
  exact ⟨hInd,
    fun entails ch => hInd.notEntails (Target := fun c : ExplicitBoundaryChoice => c = ExplicitBoundaryChoice.installExplicitBoundary)
      entails hRival (d := scalingWorld) (v := ch),
    hInd.cannotEntail (Target := fun c : ExplicitBoundaryChoice => c = ExplicitBoundaryChoice.installExplicitBoundary)
      (d := scalingWorld) (v := .dropOneWay) hHolds hRival⟩

/-! ## Seam A · Retained Residual + Shift-Triggered Active Re-Learning vs. Frozen Readout & `PC1` Bankruptcy -/

/-- **Seam A.1 (`frozenReadoutCannotRecoverOrthogonalShift`):**
When a learner collapsed an initially inactive orthogonal coordinate `u₂`
(`projFrozen (u₁, _) := u₁`), an orthogonal regime shift making the target depend on `u₂`
(`postShiftLabel (_, u₂) := f₂ u₂` with `f₂ u₂₀ ≠ f₂ u₂₁`) creates an unavoidable
`Observation.FiberSplit`. Therefore NO readout / output-weight update `readout : U₁ → V`
can separate the post-shift states, and NO `U₁`-factored classifier is both complete and sound. -/
theorem frozenReadoutCannotRecoverOrthogonalShift
    {U₁ U₂ V : Type}
    (u₁ : U₁) (u₂₀ u₂₁ : U₂)
    (f₂ : U₂ → V)
    (hSep : f₂ u₂₀ ≠ f₂ u₂₁) :
    let projFrozen : U₁ × U₂ → U₁ := fun p => p.1
    let postShiftLabel : U₁ × U₂ → Prop := fun p => f₂ p.2 = f₂ u₂₀
    FiberSplit projFrozen postShiftLabel ∧
    (∀ readout : U₁ → V, ¬ (readout (projFrozen (u₁, u₂₀)) = f₂ u₂₀ ∧
      readout (projFrozen (u₁, u₂₁)) = f₂ u₂₁)) ∧
    (∀ clf : U₁ → Prop,
      ¬ ((∀ p, postShiftLabel p → clf (projFrozen p)) ∧
         (∀ p, clf (projFrozen p) → postShiftLabel p))) := by
  let projFrozen : U₁ × U₂ → U₁ := fun p => p.1
  let postShiftLabel : U₁ × U₂ → Prop := fun p => f₂ p.2 = f₂ u₂₀
  have hSplit : FiberSplit projFrozen postShiftLabel :=
    ⟨(u₁, u₂₀), (u₁, u₂₁), rfl, rfl, fun h => hSep h.symm⟩
  have hNoReadout : ∀ readout : U₁ → V, ¬ (readout (projFrozen (u₁, u₂₀)) = f₂ u₂₀ ∧
      readout (projFrozen (u₁, u₂₁)) = f₂ u₂₁) :=
    fun readout ⟨h0, h1⟩ => hSep (mergedReadsAlike (reads := fun w v => w = v) (same := Eq)
      (fun _ _ _ ha hb => ha.symm.trans hb) (rfl : projFrozen (u₁, u₂₀) = projFrozen (u₁, u₂₁)) h0 h1)
  have hNoClf : ∀ clf : U₁ → Prop,
      ¬ ((∀ p, postShiftLabel p → clf (projFrozen p)) ∧
         (∀ p, clf (projFrozen p) → postShiftLabel p)) :=
    fun clf ⟨hComp, hSnd⟩ =>
      hSep (hSnd (u₁, u₂₁) (hComp (u₁, u₂₀) rfl)).symm
  exact ⟨hSplit, hNoReadout, hNoClf⟩

/-- Phases of shift-triggered active re-learning with an explicit absorbing `bankrupt` state
(preventing saturating `Nat` subtraction from hiding budget exhaustion). -/
inductive RelearnPhase where
  | preShift
  | shifted
  | probed
  | bankrupt

structure RelearnState where
  phase : RelearnPhase
  reserve : Nat

def relearnStep (shiftSurpriseLoss probeCost floorMargin : Nat) (st : RelearnState) : RelearnState :=
  match st.phase with
  | .preShift =>
    match Nat.ble (shiftSurpriseLoss + floorMargin) st.reserve with
    | true => ⟨.shifted, st.reserve - shiftSurpriseLoss⟩
    | false => ⟨.bankrupt, 0⟩
  | .shifted =>
    match Nat.ble (probeCost + floorMargin) st.reserve with
    | true => ⟨.probed, st.reserve - probeCost⟩
    | false => ⟨.bankrupt, 0⟩
  | .probed => st
  | .bankrupt => ⟨.bankrupt, 0⟩

def relearnProc (shiftSurpriseLoss probeCost floorMargin : Nat) : Process RelearnState Unit :=
  detProcess (relearnStep shiftSurpriseLoss probeCost floorMargin)

def relearnSafe (floorMargin : Nat) (st : RelearnState) : Prop :=
  st.phase ≠ .bankrupt ∧ floorMargin ≤ st.reserve

def relearnOrbit (shiftSurpriseLoss probeCost floorMargin initReserve : Nat) : Nat → RelearnState
  | 0 => ⟨.preShift, initReserve⟩
  | t + 1 => relearnStep shiftSurpriseLoss probeCost floorMargin
      (relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve t)

theorem relearnOrbitReach (shiftSurpriseLoss probeCost floorMargin initReserve : Nat) :
    ∀ t : Nat, Reach (relearnProc shiftSurpriseLoss probeCost floorMargin)
      ⟨.preShift, initReserve⟩ (relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve t)
  | 0 => Reach.refl _ _
  | t + 1 => Reach.trans (relearnOrbitReach shiftSurpriseLoss probeCost floorMargin initReserve t)
      (Reach.ofStep (a := ()) rfl)

theorem relearnReachEqOrbit (shiftSurpriseLoss probeCost floorMargin initReserve : Nat)
    {st : RelearnState}
    (hReach : Reach (relearnProc shiftSurpriseLoss probeCost floorMargin) ⟨.preShift, initReserve⟩ st) :
    ∃ t : Nat, st = relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve t := by
  rcases hReach with ⟨as, hTr⟩
  have hAux : ∀ (xs : List Unit) (a b : RelearnState) (t0 : Nat),
      a = relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve t0 →
      Trace (relearnProc shiftSurpriseLoss probeCost floorMargin) a xs b →
      ∃ t, b = relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve t := by
    intro xs
    induction xs with
    | nil =>
      intro a b t0 ha hT
      exact ⟨t0, (traceNilIff.mp hT).symm.trans ha⟩
    | cons _ rest ih =>
      intro a b t0 ha hT
      obtain ⟨m, hStep, hRest⟩ := traceConsIff.mp hT
      have hm : m = relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve (t0 + 1) := by
        change m = relearnStep shiftSurpriseLoss probeCost floorMargin
          (relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve t0)
        rw [← ha]
        exact hStep
      exact ih m b (t0 + 1) hm hRest
  exact hAux as ⟨.preShift, initReserve⟩ st 0 rfl hTr

theorem relearnPhaseNeBankrupt_probed : RelearnPhase.probed ≠ .bankrupt := fun h => RelearnPhase.noConfusion h
theorem relearnPhaseNeBankrupt_shifted : RelearnPhase.shifted ≠ .bankrupt := fun h => RelearnPhase.noConfusion h
theorem relearnPhaseNeBankrupt_preShift : RelearnPhase.preShift ≠ .bankrupt := fun h => RelearnPhase.noConfusion h

/-- **Part A.2 (`faithfulResidualAndTwoPaymentSolvencyIff`):**
Conjoins (a) an **assumed** faithful residual premise `hFaithful` (which rules out `FiberSplit`
at every budget, including `0`) with (b) a sharp non-saturating two-payment solvency threshold
`shiftSurpriseLoss + probeCost + floorMargin ≤ initReserve` on `relearnProc`.
Note (`DE-30`): there is no observation, probe response, learned decoder, or discovery step;
`.probed` is solely an absorbing phase tag after two prescribed deductions. -/
theorem faithfulResidualAndTwoPaymentSolvencyIff
    {U₁ U₂ R V : Type}
    (res : U₂ → R) (f₂ : U₂ → V) (target : V)
    (hFaithful : ∃ dec : R → V, ∀ u₂, dec (res u₂) = f₂ u₂)
    (shiftSurpriseLoss probeCost floorMargin initReserve : Nat) :
    (ViabilityKernel (relearnProc shiftSurpriseLoss probeCost floorMargin)
      (relearnSafe floorMargin) ⟨.preShift, initReserve⟩ ∧
     (∃ r : Nat, Reach (relearnProc shiftSurpriseLoss probeCost floorMargin)
       ⟨.preShift, initReserve⟩ ⟨.probed, r⟩ ∧ floorMargin ≤ r) ∧
     (¬ FiberSplit (fun p : U₁ × U₂ => (p.1, res p.2)) (fun p => f₂ p.2 = target))) ↔
    shiftSurpriseLoss + probeCost + floorMargin ≤ initReserve := by
  have hNoSplit : ¬ FiberSplit (fun p : U₁ × U₂ => (p.1, res p.2)) (fun p => f₂ p.2 = target) := by
    obtain ⟨dec, hDec⟩ := hFaithful
    intro ⟨p₁, p₂, hEq, h1, h2⟩
    have hRes : res p₁.2 = res p₂.2 := congrArg Prod.snd hEq
    have hF : f₂ p₁.2 = f₂ p₂.2 := by
      rw [← hDec p₁.2, ← hDec p₂.2, hRes]
    exact h2 (hF.symm.trans h1)
  constructor
  · intro ⟨hViab, _, _⟩
    have hStep1 := hViab (relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve 1)
      (relearnOrbitReach shiftSurpriseLoss probeCost floorMargin initReserve 1)
    have hCover1 : shiftSurpriseLoss + floorMargin ≤ initReserve := by
      cases hb1 : Nat.ble (shiftSurpriseLoss + floorMargin) initReserve with
      | true => exact (natBleTrueIff _ _).mp hb1
      | false =>
        have hEq1 : relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve 1 =
            ⟨.bankrupt, 0⟩ := by
          change relearnStep shiftSurpriseLoss probeCost floorMargin ⟨.preShift, initReserve⟩ = _
          unfold relearnStep
          rw [hb1]
        rw [hEq1] at hStep1
        exact False.elim (hStep1.1 rfl)
    have hOrb1 : relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve 1 =
        ⟨.shifted, initReserve - shiftSurpriseLoss⟩ := by
      change relearnStep shiftSurpriseLoss probeCost floorMargin ⟨.preShift, initReserve⟩ = _
      unfold relearnStep
      rw [(natBleTrueIff _ _).mpr hCover1]
    have hStep2 := hViab (relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve 2)
      (relearnOrbitReach shiftSurpriseLoss probeCost floorMargin initReserve 2)
    have hCover2 : probeCost + floorMargin ≤ initReserve - shiftSurpriseLoss := by
      have hStep2' : relearnSafe floorMargin
          (relearnStep shiftSurpriseLoss probeCost floorMargin
            ⟨.shifted, initReserve - shiftSurpriseLoss⟩) := by
        change relearnSafe floorMargin
          (relearnStep shiftSurpriseLoss probeCost floorMargin
            (relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve 1)) at hStep2
        rw [hOrb1] at hStep2
        exact hStep2
      cases hb2 : Nat.ble (probeCost + floorMargin) (initReserve - shiftSurpriseLoss) with
      | true => exact (natBleTrueIff _ _).mp hb2
      | false =>
        unfold relearnStep at hStep2'
        rw [hb2] at hStep2'
        exact False.elim (hStep2'.1 rfl)
    have hLossLe : shiftSurpriseLoss ≤ initReserve :=
      Nat.le_trans (Nat.le_add_right shiftSurpriseLoss floorMargin) hCover1
    have hTotal := addLeOfLeSub hLossLe hCover2
    rw [← Nat.add_assoc] at hTotal
    exact hTotal
  · intro hBudget
    have hCover1 : shiftSurpriseLoss + floorMargin ≤ initReserve := by
      refine Nat.le_trans ?_ hBudget
      rw [Nat.add_right_comm shiftSurpriseLoss probeCost floorMargin]
      exact Nat.le_add_right _ _
    have hCover2 : probeCost + floorMargin ≤ initReserve - shiftSurpriseLoss := by
      have hReord : shiftSurpriseLoss + (probeCost + floorMargin) ≤ initReserve := by
        rw [← Nat.add_assoc]
        exact hBudget
      exact leSubOfAddLe hReord
    have hFloorFinal : floorMargin ≤ (initReserve - shiftSurpriseLoss) - probeCost := by
      exact leSubOfAddLe hCover2
    have hOrb1 : relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve 1 =
        ⟨.shifted, initReserve - shiftSurpriseLoss⟩ := by
      change relearnStep shiftSurpriseLoss probeCost floorMargin ⟨.preShift, initReserve⟩ = _
      unfold relearnStep
      rw [(natBleTrueIff _ _).mpr hCover1]
    have hOrbGe2 : ∀ k : Nat,
        relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve (k + 2) =
        ⟨.probed, (initReserve - shiftSurpriseLoss) - probeCost⟩ := by
      intro k
      induction k with
      | zero =>
        change relearnStep shiftSurpriseLoss probeCost floorMargin
          (relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve 1) = _
        rw [hOrb1]
        unfold relearnStep
        rw [(natBleTrueIff _ _).mpr hCover2]
      | succ m ih =>
        change relearnStep shiftSurpriseLoss probeCost floorMargin
          (relearnOrbit shiftSurpriseLoss probeCost floorMargin initReserve (m + 2)) = _
        rw [ih]
        rfl
    have hViab : ViabilityKernel (relearnProc shiftSurpriseLoss probeCost floorMargin)
        (relearnSafe floorMargin) ⟨.preShift, initReserve⟩ := by
      intro st hReach
      obtain ⟨t, rfl⟩ := relearnReachEqOrbit shiftSurpriseLoss probeCost floorMargin initReserve hReach
      match t with
      | 0 => exact ⟨relearnPhaseNeBankrupt_preShift,
          Nat.le_trans (Nat.le_add_left floorMargin shiftSurpriseLoss) hCover1⟩
      | 1 =>
        rw [hOrb1]
        exact ⟨relearnPhaseNeBankrupt_shifted,
          Nat.le_trans (Nat.le_add_left floorMargin probeCost) hCover2⟩
      | k + 2 =>
        rw [hOrbGe2 k]
        exact ⟨relearnPhaseNeBankrupt_probed, hFloorFinal⟩
    have hReachProbed : Reach (relearnProc shiftSurpriseLoss probeCost floorMargin)
        ⟨.preShift, initReserve⟩ ⟨.probed, (initReserve - shiftSurpriseLoss) - probeCost⟩ :=
      hOrbGe2 0 ▸ relearnOrbitReach shiftSurpriseLoss probeCost floorMargin initReserve 2
    exact ⟨hViab, ⟨(initReserve - shiftSurpriseLoss) - probeCost, hReachProbed, hFloorFinal⟩, hNoSplit⟩

/-- **Part A.3 (`twoPaymentBankruptcyWitness`):**
Worked arithmetic witness (`shiftSurpriseLoss = 3`, `probeCost = 2`, `floorMargin = 2`, threshold `7`):
- Erasing `u₂` produces `FiberSplit` between `(true, false)` and `(true, true)`.
- With `initReserve = 7`, `relearnProc` stays in `ViabilityKernel` and reaches `⟨.probed, 2⟩`.
- With `initReserve = 6`, `relearnProc` reaches `⟨.shifted, 3⟩` then `⟨.bankrupt, 0⟩` on step 2.
Analogous to `PC1` bankruptcy; does NOT formalize learning a decoder from observations. -/
theorem twoPaymentBankruptcyWitness :
    FiberSplit (fun p : Bool × Bool => p.1) (fun p => p.2 = true) ∧
    (∀ readout : Bool → Bool,
      ¬ (readout true = true ∧ readout true = false)) ∧
    ViabilityKernel (relearnProc 3 2 2) (relearnSafe 2) ⟨.preShift, 7⟩ ∧
    Reach (relearnProc 3 2 2) ⟨.preShift, 7⟩ ⟨.probed, 2⟩ ∧
    Reach (relearnProc 3 2 2) ⟨.preShift, 6⟩ ⟨.shifted, 3⟩ ∧
    Reach (relearnProc 3 2 2) ⟨.preShift, 6⟩ ⟨.bankrupt, 0⟩ ∧
    ¬ ViabilityKernel (relearnProc 3 2 2) (relearnSafe 2) ⟨.preShift, 6⟩ := by
  have hFrozen := frozenReadoutCannotRecoverOrthogonalShift (U₁ := Bool) (U₂ := Bool) (V := Bool)
    true true false id (fun h => Bool.noConfusion h)
  have hOk := (faithfulResidualAndTwoPaymentSolvencyIff (U₁ := Bool) (U₂ := Bool) (R := Bool) (V := Bool)
    id id true ⟨id, fun _ => rfl⟩ 3 2 2 7).mpr (by decide)
  have hProbe7 : relearnOrbit 3 2 2 7 2 = ⟨.probed, 2⟩ := rfl
  have hShift6 : relearnOrbit 3 2 2 6 1 = ⟨.shifted, 3⟩ := rfl
  have hBankrupt6 : relearnOrbit 3 2 2 6 2 = ⟨.bankrupt, 0⟩ := rfl
  have hFail6 : ¬ ViabilityKernel (relearnProc 3 2 2) (relearnSafe 2) ⟨.preShift, 6⟩ :=
    fun hViab => (hViab ⟨.bankrupt, 0⟩ (hBankrupt6 ▸ relearnOrbitReach 3 2 2 6 2)).1 rfl
  exact ⟨hFrozen.1, hFrozen.2.1, hOk.1,
    hProbe7 ▸ relearnOrbitReach 3 2 2 7 2,
    hShift6 ▸ relearnOrbitReach 3 2 2 6 1,
    hBankrupt6 ▸ relearnOrbitReach 3 2 2 6 2,
    hFail6⟩

end Dao.Alignment.Theory.GenesisSeamBridge
