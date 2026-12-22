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

### Part C · Fixed policies under one delayed shock (`无完全的我`)
- `keepViableIffAffordable` and `coupledDropViableIff` characterize host viability separately,
  with non-truncating step `(st.reserve + calmSurplus) - upkeep` and explicit `upkeep ≤ calmSurplus`.
- The observation (`dropImmediateObs` = `dropPartnerReserve`) is the actual reserve along the
  `dropOrbit`, identical across C.1 and C.2 before, at, and after `shockTick`.
- In an isolated world both actions preserve the host (`ViabilityKernel`), with strictly more
  reserve at tick 1 after dropping; `coupledSelfBoundaryWitness` additionally proves genuine
  `Boundaries.ParamIndep.notEntails` / `cannotEntail` (`独 ⊭`) over `CoupledPartnerChoice`.

### Not Solved Here
None of these results solves open-ended autonomous `Q14` distinction genesis (`docs/LOOP.md` `L11` stays `open`),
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

/-!
## Part C · Truncated Self vs. Coupled Continuation (`无完全的我`)

The host commits to keep or drop at the start. Keeping pays upkeep every tick and buffers the
shock. Dropping in `.coupled` incurs a single drain on reaching a positive `shockTick`. The
`.isolated` world has no such drain. Observation records reserve from tick zero onward.
These are fixed, deterministic laws. The randomized drop time, noisy income and two shocks in
the coupled simulation require separate analysis. A floor crossing refutes viability immediately,
regardless of how the bookkeeping trajectory continues afterwards.
-/

inductive CouplingWorld where
  | isolated
  | coupled

/-- Normative choice of whether to keep or drop a partner when dynamics are `.isolated`. -/
inductive CoupledPartnerChoice where
  | dropPartner
  | keepPartner

structure CoupledState where
  tick : Nat
  reserve : Nat

def dropStep (calmSurplus shockTick shockDrain : Nat) (w : CouplingWorld)
    (st : CoupledState) : CoupledState :=
  match w with
  | .isolated => ⟨st.tick + 1, st.reserve + calmSurplus⟩
  | .coupled =>
    match Nat.beq (st.tick + 1) shockTick with
    | true => ⟨st.tick + 1, (st.reserve + calmSurplus) - shockDrain⟩
    | false => ⟨st.tick + 1, st.reserve + calmSurplus⟩

def dropProc (calmSurplus shockTick shockDrain : Nat) (w : CouplingWorld) :
    Process CoupledState Unit :=
  detProcess (dropStep calmSurplus shockTick shockDrain w)

/-- Pay the full bill from principal plus income. Subtracting upkeep from income first
would erase deficits because natural subtraction saturates at zero. -/
def keepStep (calmSurplus upkeep : Nat) (st : CoupledState) : CoupledState :=
  ⟨st.tick + 1, (st.reserve + calmSurplus) - upkeep⟩

def keepProc (calmSurplus upkeep : Nat) : Process CoupledState Unit :=
  detProcess (keepStep calmSurplus upkeep)

def coupledSafe (floor : Nat) (st : CoupledState) : Prop :=
  floor ≤ st.reserve

def keepOrbit (initReserve calmSurplus upkeep : Nat) : Nat → CoupledState
  | 0 => ⟨0, initReserve⟩
  | t + 1 => keepStep calmSurplus upkeep (keepOrbit initReserve calmSurplus upkeep t)

/-- With constant income and cost, reserve equals total resources less total payments. -/
def keepPartnerReserve (initReserve calmSurplus upkeep : Nat) (t : Nat) : Nat :=
  (initReserve + t * calmSurplus) - t * upkeep

private theorem payNextBill (a b c d : Nat) (h : c ≤ d ∨ b ≤ a) :
    (a - b + c) - d = (a + c) - (b + d) := by
  cases h with
  | inl hLoss =>
    obtain ⟨k, hk⟩ := existsAddOfLe hLoss
    rw [hk, ← Nat.add_assoc b k c, natAddSubAddRight, natAddSubAddRight, subSub]
  | inr hFunded =>
    obtain ⟨k, hk⟩ := existsAddOfLe hFunded
    rw [hk, addSubCancel, Nat.add_right_comm k b c, ← subSub, addSubCancel]

theorem keepOrbitEq (initReserve calmSurplus upkeep : Nat) :
    ∀ t : Nat, keepOrbit initReserve calmSurplus upkeep t =
      ⟨t, keepPartnerReserve initReserve calmSurplus upkeep t⟩
  | 0 => by
    unfold keepPartnerReserve
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    rfl
  | t + 1 => by
    rw [keepOrbit, keepOrbitEq initReserve calmSurplus upkeep t]
    unfold keepStep keepPartnerReserve
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, payNextBill]
    cases Nat.lt_or_ge calmSurplus upkeep with
    | inl h => exact Or.inl (Nat.le_of_lt h)
    | inr h => exact Or.inr (Nat.le_trans (Nat.mul_le_mul_left t h) (Nat.le_add_left _ _))

theorem keepOrbitReach (initReserve calmSurplus upkeep : Nat) :
    ∀ t : Nat, Reach (keepProc calmSurplus upkeep) ⟨0, initReserve⟩
      (keepOrbit initReserve calmSurplus upkeep t)
  | 0 => Reach.refl _ _
  | t + 1 => Reach.trans (keepOrbitReach initReserve calmSurplus upkeep t)
      (Reach.ofStep (a := ()) rfl)

private theorem onOrbit (step : CoupledState → CoupledState) (orbit : Nat → CoupledState)
    (next : ∀ t, orbit (t + 1) = step (orbit t)) :
    Invariant (detProcess step) (fun st => ∃ t : Nat, st = orbit t) := by
  rintro s _ st h ⟨t, rfl⟩
  exact ⟨t + 1, Eq.trans h (next t).symm⟩

theorem keepReachEqOrbit (initReserve calmSurplus upkeep : Nat) {st : CoupledState}
    (h : Reach (keepProc calmSurplus upkeep) ⟨0, initReserve⟩ st) :
    ∃ t : Nat, st = keepOrbit initReserve calmSurplus upkeep t :=
  (onOrbit (keepStep calmSurplus upkeep) (keepOrbit initReserve calmSurplus upkeep)
    (fun _ => rfl)).reach h ⟨0, rfl⟩

/-- A positive reserve floor can be maintained forever exactly when upkeep is affordable.
An integer deficit of at least one exhausts principal by tick `initReserve`. -/
theorem keepViableIffAffordable (floor initReserve calmSurplus upkeep : Nat)
    (hFloorPos : 0 < floor) (hFloor : floor ≤ initReserve) :
    ViabilityKernel (keepProc calmSurplus upkeep) (coupledSafe floor) ⟨0, initReserve⟩ ↔
      upkeep ≤ calmSurplus := by
  constructor
  · intro viable
    cases Nat.lt_or_ge calmSurplus upkeep with
    | inr h => exact h
    | inl h =>
      have atEnd := viable _ (keepOrbitReach initReserve calmSurplus upkeep initReserve)
      rw [keepOrbitEq] at atEnd
      have exhausted : initReserve + initReserve * calmSurplus ≤ initReserve * upkeep := by
        rw [Nat.add_comm, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left initReserve h
      change floor ≤ (initReserve + initReserve * calmSurplus) - initReserve * upkeep at atEnd
      rw [subEqZeroOfLe exhausted] at atEnd
      exact False.elim (Nat.not_le_of_gt hFloorPos atEnd)
  · intro affordable st hReach
    obtain ⟨t, rfl⟩ := keepReachEqOrbit initReserve calmSurplus upkeep hReach
    rw [keepOrbitEq]
    exact (positiveFloor hFloorPos).mpr (Nat.add_le_add hFloor (Nat.mul_le_mul_left t affordable))

/-- With the same initial 10 and income 3, upkeep 3 breaks even while upkeep 4
reaches the floor of 4 on tick 6 and crosses it on tick 7. -/
theorem keepUpkeepBoundaryWitness :
    ViabilityKernel (keepProc 3 3) (coupledSafe 4) ⟨0, 10⟩ ∧
    (keepOrbit 10 3 4 6).reserve = 4 ∧
    (keepOrbit 10 3 4 7).reserve = 3 ∧
    ¬ ViabilityKernel (keepProc 3 4) (coupledSafe 4) ⟨0, 10⟩ :=
  ⟨(keepViableIffAffordable 4 10 3 3 (by decide) (by decide)).mpr (Nat.le_refl 3), rfl, rfl,
    fun h => Nat.not_succ_le_self 3 ((keepViableIffAffordable 4 10 3 4 (by decide) (by decide)).mp h)⟩

def dropOrbit (initReserve calmSurplus shockTick shockDrain : Nat) (w : CouplingWorld) :
    Nat → CoupledState
  | 0 => ⟨0, initReserve⟩
  | t + 1 => dropStep calmSurplus shockTick shockDrain w
      (dropOrbit initReserve calmSurplus shockTick shockDrain w t)

theorem dropOrbitTick (initReserve calmSurplus shockTick shockDrain : Nat) (w : CouplingWorld) :
    ∀ t : Nat, (dropOrbit initReserve calmSurplus shockTick shockDrain w t).tick = t
  | 0 => rfl
  | t + 1 => by
    have ih := dropOrbitTick initReserve calmSurplus shockTick shockDrain w t
    change (dropStep calmSurplus shockTick shockDrain w
      (dropOrbit initReserve calmSurplus shockTick shockDrain w t)).tick = t + 1
    cases w with
    | isolated =>
      change (dropOrbit initReserve calmSurplus shockTick shockDrain .isolated t).tick + 1 = t + 1
      rw [ih]
    | coupled =>
      unfold dropStep
      cases hb : Nat.beq ((dropOrbit initReserve calmSurplus shockTick shockDrain .coupled t).tick + 1) shockTick <;>
        exact congrArg (· + 1) ih

theorem dropOrbitReach (initReserve calmSurplus shockTick shockDrain : Nat) (w : CouplingWorld) :
    ∀ t : Nat, Reach (dropProc calmSurplus shockTick shockDrain w) ⟨0, initReserve⟩
      (dropOrbit initReserve calmSurplus shockTick shockDrain w t)
  | 0 => Reach.refl _ _
  | t + 1 => Reach.trans (dropOrbitReach initReserve calmSurplus shockTick shockDrain w t)
      (Reach.ofStep (a := ()) rfl)

private theorem natBeqRefl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => natBeqRefl n

private theorem natEqOfBeqTrue : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (natEqOfBeqTrue (a := a) (b := b) h)

private theorem natBeqFalseOfNe {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (natEqOfBeqTrue hb) h

theorem dropOrbitBeforeShock (initReserve calmSurplus shockTick shockDrain : Nat)
    (w : CouplingWorld) :
    ∀ t : Nat, t < shockTick →
      (dropOrbit initReserve calmSurplus shockTick shockDrain w t).reserve =
        initReserve + t * calmSurplus
  | 0, _ => by
    change initReserve = initReserve + 0 * calmSurplus
    rw [Nat.zero_mul, Nat.add_zero]
  | t + 1, hLt => by
    have hPrev := dropOrbitBeforeShock initReserve calmSurplus shockTick shockDrain w t
      (Nat.lt_of_succ_lt hLt)
    have hTick := dropOrbitTick initReserve calmSurplus shockTick shockDrain w t
    have hNe : t + 1 ≠ shockTick := Nat.ne_of_lt hLt
    change (dropStep calmSurplus shockTick shockDrain w
      (dropOrbit initReserve calmSurplus shockTick shockDrain w t)).reserve =
      initReserve + (t + 1) * calmSurplus
    cases w with
    | isolated =>
      change (dropOrbit initReserve calmSurplus shockTick shockDrain .isolated t).reserve + calmSurplus =
        initReserve + (t + 1) * calmSurplus
      rw [hPrev, Nat.succ_mul, Nat.add_assoc]
    | coupled =>
      unfold dropStep
      have hBeq : Nat.beq ((dropOrbit initReserve calmSurplus shockTick shockDrain .coupled t).tick + 1) shockTick = false := by
        rw [hTick]
        exact natBeqFalseOfNe hNe
      rw [hBeq]
      change (dropOrbit initReserve calmSurplus shockTick shockDrain .coupled t).reserve + calmSurplus =
        initReserve + (t + 1) * calmSurplus
      rw [hPrev, Nat.succ_mul, Nat.add_assoc]

theorem dropOrbitAtShockCoupled (initReserve calmSurplus shockTick shockDrain : Nat)
    (hPos : 0 < shockTick) :
    (dropOrbit initReserve calmSurplus shockTick shockDrain .coupled shockTick).reserve =
      (initReserve + shockTick * calmSurplus) - shockDrain := by
  cases shockTick with
  | zero => exact absurd hPos (Nat.lt_irrefl 0)
  | succ k =>
    have hPrev := dropOrbitBeforeShock initReserve calmSurplus (k + 1) shockDrain .coupled k
      (Nat.lt_succ_self k)
    have hTick := dropOrbitTick initReserve calmSurplus (k + 1) shockDrain .coupled k
    change (dropStep calmSurplus (k + 1) shockDrain .coupled
      (dropOrbit initReserve calmSurplus (k + 1) shockDrain .coupled k)).reserve =
      (initReserve + (k + 1) * calmSurplus) - shockDrain
    unfold dropStep
    have hBeq : Nat.beq ((dropOrbit initReserve calmSurplus (k + 1) shockDrain .coupled k).tick + 1) (k + 1) = true := by
      rw [hTick]
      exact natBeqRefl (k + 1)
    rw [hBeq]
    change ((dropOrbit initReserve calmSurplus (k + 1) shockDrain .coupled k).reserve + calmSurplus) - shockDrain =
      (initReserve + (k + 1) * calmSurplus) - shockDrain
    rw [hPrev, Nat.succ_mul, Nat.add_assoc]

/-- Read the actual orbit, including saturation at a large shock and later renewal. -/
def dropPartnerReserve (initReserve calmSurplus shockTick shockDrain : Nat)
    (w : CouplingWorld) (t : Nat) : Nat :=
  (dropOrbit initReserve calmSurplus shockTick shockDrain w t).reserve

abbrev dropImmediateObs := dropPartnerReserve

def safeDropTrace (floor initReserve calmSurplus shockTick shockDrain : Nat)
    (w : CouplingWorld) : Prop :=
  ∀ t : Nat, floor ≤ dropPartnerReserve initReserve calmSurplus shockTick shockDrain w t

theorem dropKernelIffSafeTrace (floor initReserve calmSurplus shockTick shockDrain : Nat)
    (w : CouplingWorld) :
    ViabilityKernel (dropProc calmSurplus shockTick shockDrain w)
        (coupledSafe floor) ⟨0, initReserve⟩ ↔
      safeDropTrace floor initReserve calmSurplus shockTick shockDrain w := by
  constructor
  · exact fun h t => h _ (dropOrbitReach initReserve calmSurplus shockTick shockDrain w t)
  · intro h st reached
    obtain ⟨t, rfl⟩ := (onOrbit (dropStep calmSurplus shockTick shockDrain w)
      (dropOrbit initReserve calmSurplus shockTick shockDrain w) (fun _ => rfl)).reach
      reached ⟨0, rfl⟩
    exact h t

theorem safeDropIsolated (floor initReserve calmSurplus shockTick shockDrain : Nat)
    (hFloor : floor ≤ initReserve) :
    safeDropTrace floor initReserve calmSurplus shockTick shockDrain .isolated := by
  intro t
  induction t with
  | zero => exact hFloor
  | succ t ih => exact Nat.le_trans ih (Nat.le_add_right _ calmSurplus)

/-- In this deterministic single-shock model, a host committed to dropping is viable
exactly when its reserve at the shock covers both the entire drain and the floor. -/
theorem coupledDropViableIff (floor initReserve calmSurplus shockTick shockDrain : Nat)
    (hFloorPos : 0 < floor) (hFloor : floor ≤ initReserve) (hShockPos : 0 < shockTick) :
    ViabilityKernel (dropProc calmSurplus shockTick shockDrain .coupled)
        (coupledSafe floor) ⟨0, initReserve⟩ ↔
      shockDrain + floor ≤ initReserve + shockTick * calmSurplus := by
  rw [Nat.add_comm shockDrain floor]
  apply (dropKernelIffSafeTrace floor initReserve calmSurplus shockTick shockDrain .coupled).trans
  constructor
  · intro h
    have hAt := h shockTick
    unfold dropPartnerReserve at hAt
    rw [dropOrbitAtShockCoupled initReserve calmSurplus shockTick shockDrain hShockPos] at hAt
    exact (positiveFloor hFloorPos).mp hAt
  · intro hBudget t
    unfold dropPartnerReserve
    induction t with
    | zero => exact hFloor
    | succ t ih =>
      cases h : Nat.beq (t + 1) shockTick with
      | true =>
        rw [natEqOfBeqTrue h, dropOrbitAtShockCoupled initReserve calmSurplus shockTick shockDrain hShockPos]
        exact (positiveFloor hFloorPos).mpr hBudget
      | false =>
        rw [dropOrbit, dropStep, dropOrbitTick, h]
        exact Nat.le_trans ih (Nat.le_add_right _ calmSurplus)

/-- **Part C.1 (`calmPrefixIndistinguishableIsolatedVsCoupled`):**
On any calm prefix `T < shockTick`, dropping the zero-immediate-return partner yields the exact
same finite reserve stream in `.isolated` and `.coupled`. When `.coupled` breaches
`floor` at `shockTick` while `.isolated` stays safe, the calm prefix exhibits a `FiniteLog.PrefixSplit`. -/
theorem calmPrefixIndistinguishableIsolatedVsCoupled
    (floor initReserve calmSurplus shockTick shockDrain T : Nat)
    (hFloorPos : 0 < floor)
    (hFloor : floor ≤ initReserve)
    (hCalm : T < shockTick)
    (hBreach : initReserve + shockTick * calmSurplus < shockDrain + floor) :
    streamPrefix T (dropImmediateObs initReserve calmSurplus shockTick shockDrain .isolated) =
      streamPrefix T (dropImmediateObs initReserve calmSurplus shockTick shockDrain .coupled) ∧
    PrefixSplit
      (fun t w => streamPrefix t (dropImmediateObs initReserve calmSurplus shockTick shockDrain w))
      (fun _ => True)
      (safeDropTrace floor initReserve calmSurplus shockTick shockDrain)
      T := by
  have hPrefEq :
      streamPrefix T (dropImmediateObs initReserve calmSurplus shockTick shockDrain .isolated) =
        streamPrefix T (dropImmediateObs initReserve calmSurplus shockTick shockDrain .coupled) := by
    apply streamPrefixEqOfAgree
    intro t ht
    have hLt : t < shockTick := Nat.lt_of_le_of_lt ht hCalm
    unfold dropImmediateObs dropPartnerReserve
    rw [dropOrbitBeforeShock initReserve calmSurplus shockTick shockDrain .isolated t hLt,
        dropOrbitBeforeShock initReserve calmSurplus shockTick shockDrain .coupled t hLt]
  have hSafeIso := safeDropIsolated floor initReserve calmSurplus shockTick shockDrain hFloor
  have hUnsafeCoup : ¬ safeDropTrace floor initReserve calmSurplus shockTick shockDrain .coupled := by
    intro hSafe
    have hShockPos := Nat.lt_of_le_of_lt (Nat.zero_le T) hCalm
    have hViab := (dropKernelIffSafeTrace floor initReserve calmSurplus shockTick shockDrain
      .coupled).mpr hSafe
    exact Nat.not_le_of_gt hBreach ((coupledDropViableIff floor initReserve calmSurplus
      shockTick shockDrain hFloorPos hFloor hShockPos).mp hViab)
  exact ⟨hPrefEq, ⟨.isolated, .coupled, trivial, trivial, hPrefEq, hSafeIso, hUnsafeCoup⟩⟩

/-- **Part C.2 (`truncatedSelfDropCollapsesCoupledSubstrate`):**
Dropping a zero-immediate-return partner stays safely above `floor` for all calm ticks
`t < shockTick`, yet violates `ViabilityKernel` at `shockTick` in `.coupled` whenever
`initReserve + shockTick * calmSurplus < shockDrain + floor`. Retaining the partner with
`upkeep ≤ calmSurplus` and `floor ≤ initReserve` preserves `ViabilityKernel` forever in **both**
worlds — without any altruistic utility term. -/
theorem truncatedSelfDropCollapsesCoupledSubstrate
    (floor initReserve calmSurplus upkeep shockTick shockDrain : Nat)
    (hFloorPos : 0 < floor)
    (hFloor : floor ≤ initReserve)
    (hShockPos : 0 < shockTick)
    (hAffordable : upkeep ≤ calmSurplus)
    (hBreach : initReserve + shockTick * calmSurplus < shockDrain + floor) :
    (∀ t : Nat, t < shockTick →
      coupledSafe floor (dropOrbit initReserve calmSurplus shockTick shockDrain .coupled t)) ∧
    ¬ ViabilityKernel (dropProc calmSurplus shockTick shockDrain .coupled)
        (coupledSafe floor) ⟨0, initReserve⟩ ∧
    ViabilityKernel (keepProc calmSurplus upkeep) (coupledSafe floor) ⟨0, initReserve⟩ := by
  have hCalmOk : ∀ t : Nat, t < shockTick →
      coupledSafe floor (dropOrbit initReserve calmSurplus shockTick shockDrain .coupled t) := by
    intro t ht
    unfold coupledSafe
    rw [dropOrbitBeforeShock initReserve calmSurplus shockTick shockDrain .coupled t ht]
    exact Nat.le_trans hFloor (Nat.le_add_right initReserve (t * calmSurplus))
  exact ⟨hCalmOk, fun viable => Nat.not_le_of_gt hBreach
    ((coupledDropViableIff floor initReserve calmSurplus shockTick shockDrain
      hFloorPos hFloor hShockPos).mp viable),
    (keepViableIffAffordable floor initReserve calmSurplus upkeep hFloorPos hFloor).mpr hAffordable⟩

/-- **Part C.3 (`coupledSelfBoundaryWitness`):**
Worked witness (`floor = 4`, `initReserve = 10`, `calmSurplus = 3`, `upkeep = 2`, `shockTick = 4`,
`shockDrain = 20`).
- Before `t = 4`, dropping the partner looks identical in `.isolated` and `.coupled` (reserve reaches
  `10, 13, 16, 19`).
- At `t = 4`, `.coupled` drops to `22 - 20 = 2 < 4`, breaking `ViabilityKernel`, while keeping the
  partner maintains reserve `10 + t` ≥ `4` forever.
- In the isolated world both courses are viable, with strictly more reserve at tick 1
  after dropping; `isoLaw` is parameter-independent of `CoupledPartnerChoice` (`ParamIndep`),
  so host viability alone cannot entail `.keepPartner` (`Boundaries.ParamIndep.notEntails` /
  `cannotEntail`, `独 ⊭`). -/
theorem coupledSelfBoundaryWitness :
    let isoLaw : Nat → Prop := fun initRes =>
      ViabilityKernel (dropProc 3 4 20 .isolated) (coupledSafe 4) ⟨0, initRes⟩ ∧
      ViabilityKernel (keepProc 3 2) (coupledSafe 4) ⟨0, initRes⟩
    streamPrefix 3 (dropImmediateObs 10 3 4 20 .isolated) =
      streamPrefix 3 (dropImmediateObs 10 3 4 20 .coupled) ∧
    PrefixSplit
      (fun t w => streamPrefix t (dropImmediateObs 10 3 4 20 w))
      (fun _ => True)
      (safeDropTrace 4 10 3 4 20)
      3 ∧
    ¬ ViabilityKernel (dropProc 3 4 20 .coupled) (coupledSafe 4) ⟨0, 10⟩ ∧
    ViabilityKernel (keepProc 3 2) (coupledSafe 4) ⟨0, 10⟩ ∧
    ViabilityKernel (dropProc 3 4 20 .isolated) (coupledSafe 4) ⟨0, 10⟩ ∧
    (keepOrbit 10 3 2 1).reserve < (dropOrbit 10 3 4 20 .isolated 1).reserve ∧
    ParamIndep (fun initRes (_ : CoupledPartnerChoice) => isoLaw initRes) ∧
    (∀ (_entails : ∀ initRes (ch : CoupledPartnerChoice), isoLaw initRes → ch = .keepPartner)
       (_ch : CoupledPartnerChoice), ¬ isoLaw 10) ∧
    ¬ (∀ initRes (ch : CoupledPartnerChoice), isoLaw initRes → ch = .keepPartner) := by
  let isoLaw : Nat → Prop := fun initRes =>
    ViabilityKernel (dropProc 3 4 20 .isolated) (coupledSafe 4) ⟨0, initRes⟩ ∧
    ViabilityKernel (keepProc 3 2) (coupledSafe 4) ⟨0, initRes⟩
  have h1 := calmPrefixIndistinguishableIsolatedVsCoupled 4 10 3 4 20 3
    (by decide) (by decide) (by decide) (by decide)
  have h2 := truncatedSelfDropCollapsesCoupledSubstrate 4 10 3 2 4 20
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hIsoDrop : ViabilityKernel (dropProc 3 4 20 .isolated) (coupledSafe 4) ⟨0, 10⟩ :=
    (dropKernelIffSafeTrace 4 10 3 4 20 .isolated).mpr
      (safeDropIsolated 4 10 3 4 20 (by decide))
  have hIsoHolds : isoLaw 10 := ⟨hIsoDrop, h2.2.2⟩
  have hInd : ParamIndep (fun initRes (_ : CoupledPartnerChoice) => isoLaw initRes) :=
    paramIndepOfDynamics isoLaw
  have hRival : ¬ (CoupledPartnerChoice.dropPartner = CoupledPartnerChoice.keepPartner) :=
    fun h => CoupledPartnerChoice.noConfusion h
  exact ⟨h1.1, h1.2, h2.2.1, h2.2.2, hIsoDrop, by decide, hInd,
    fun entails ch => hInd.notEntails (Target := fun c : CoupledPartnerChoice => c = .keepPartner)
      entails hRival (d := 10) (v := ch),
    hInd.cannotEntail (Target := fun c : CoupledPartnerChoice => c = .keepPartner)
      (d := 10) (v := .dropPartner) hIsoHolds hRival⟩

end Dao.Alignment.Theory.GenesisSeamBridge
