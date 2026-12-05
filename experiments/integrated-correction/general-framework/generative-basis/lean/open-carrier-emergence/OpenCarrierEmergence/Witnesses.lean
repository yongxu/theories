import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Viability
import Becoming.Weightings
import Becoming.ScopeDynamics
import OpenCarrierEmergence.CarrierDynamics
import OpenCarrierEmergence.MultiAgentHistory
import OpenCarrierEmergence.RenewalRichness
import OpenCarrierEmergence.Firewall

/-!
# Concrete `Type 0` Master Witness and Four Sharp Countermodel Walls (`OpenCarrierEmergence.Witnesses`)

Pure `0`-axiom, `Init`-only witness and countermodel wall module depending only on `Becoming.*`
and `OpenCarrierEmergence.{CarrierDynamics,MultiAgentHistory,RenewalRichness,Firewall}`
(`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings).

## What this module establishes
1. **Concrete Inhabited `Type 0` Open-Carrier Witness (`witnessOpenWeb`, `witnessRunCode`,
   `master_open_carrier_witness`):**
   - Exhibits genuine birth (`IsBirth 0 .retNewborn` and `IsBirth 0 .oneWayDep`),
     split `1 → 2` (`IsSplit 0 .core .branchL .branchR`) with split-allocation conservation
     (`2 + 2 = 4 ≤ 4`), merge `2 → 1` (`IsMerge 1 .branchL .branchR .merged`),
     delayed-return (`d = 2`) scope convergence at `t = 3` (`posAt = 2, liveScopeAt = true`)
     inducing non-vacuous `Weighting.IncreasingInOwn`,
     `StrictStructuralRenewalDominates witnessRenewalWeb baselineRenewalWeb 3`,
     `Modal.Gfp` + `Viability.Kernel` + infinite continuing `Run` via `witnessHeadroomCert`,
     and full `open_carrier_emergence_non_entailment` instantiation on `Type 0`.
2. **Four Sharp Countermodel Walls:**
   - **Wall 1 (`wall1_fixed_carrier_projection_blindness`):** old fixed-carrier projection onto
     `.core` merges `worldWithNewborn` and `worldWithoutNewborn`, refuting every sound-and-complete
     fixed-carrier-closed certificate via `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
   - **Wall 2 (`wall2_delayed_return_d2_trap`):** concrete `d = 2` delayed-return trap on
     `(0, 0, 0)` vs `(1, 0, 0)` where every `HistoryPolicy` with `window ≤ 2` (including
     `Markov1Policy`) fails while constructive `delay3Policy` (`window = 3`) succeeds.
   - **Wall 3 (`wall3_split_dilution_vs_joint_pooling`):** multi-agent split dilution (`1 < 2`)
     vs joint-interface pooling (`1 + 1 = 2 ≥ 2`) respecting
     `Becoming.Kernel.DissipativeOpen.Network.pooled_le`.
   - **Wall 4 (`wall4_one_way_newborn_dependent_vs_returning`):** inside `witnessRunCode`,
     `.oneWayDep` stays `posAt = 0, liveScopeAt = false` forever under the exact same update rules
     that activate `.retNewborn` at `t = 3`, coupled with both `ParamIndep.cannot_entail_dep` and
     `ScopeDynamics.scopeLaw_cannot_entail_unrestricted`.
-/

namespace OpenCarrierEmergence

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen

/-! ## 1. Concrete `Type 0` Carrier Tag and Master Open-Carrier Web -/

set_option genInjectivity false in
/-- Concrete `Type 0` formation tag supporting birth, `1 → 2` split, `2 → 1` merge, returning
newborn activation, and a one-way newborn dependent. -/
inductive WitnessTag : Type where
  | core
  | branchL
  | branchR
  | merged
  | retNewborn
  | oneWayDep

theorem distinct_witness_t0 : Distinct ([WitnessTag.core]) :=
  ⟨ListTests.not_mem_nil, trivial⟩

theorem distinct_witness_t1 :
    Distinct ([WitnessTag.branchL, WitnessTag.branchR, WitnessTag.retNewborn, WitnessTag.oneWayDep]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr hm1 => match mem_cons_cases hm1 with
      | .inl h => nomatch h
      | .inr hm2 => match mem_cons_cases hm2 with
        | .inl h => nomatch h
        | .inr h => nomatch h),
   ⟨(fun hm => match mem_cons_cases hm with
     | .inl h => nomatch h
     | .inr hm1 => match mem_cons_cases hm1 with
       | .inl h => nomatch h
       | .inr h => nomatch h),
    ⟨(fun hm => match mem_cons_cases hm with
      | .inl h => nomatch h
      | .inr h => nomatch h),
     ⟨ListTests.not_mem_nil, trivial⟩⟩⟩⟩

theorem distinct_witness_t2 :
    Distinct ([WitnessTag.merged, WitnessTag.retNewborn, WitnessTag.oneWayDep]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr hm1 => match mem_cons_cases hm1 with
      | .inl h => nomatch h
      | .inr h => nomatch h),
   ⟨(fun hm => match mem_cons_cases hm with
     | .inl h => nomatch h
     | .inr h => nomatch h),
    ⟨ListTests.not_mem_nil, trivial⟩⟩⟩

/-- Constructive lineage relation exhibiting `1 → 2` split at `t = 0`, two births at `t = 0`,
`2 → 1` merge at `t = 1`, and steady lineage for `t ≥ 2`. -/
def witnessLineage (t : Nat) (f g : WitnessTag) : Bool :=
  match t with
  | Nat.zero =>
    match f with
    | .core =>
      match g with
      | .branchL => true
      | .branchR => true
      | .core => false
      | .merged => false
      | .retNewborn => false
      | .oneWayDep => false
    | .branchL => false
    | .branchR => false
    | .merged => false
    | .retNewborn => false
    | .oneWayDep => false
  | Nat.succ t1 =>
    match t1 with
    | Nat.zero =>
      match f with
      | .branchL => match g with | .merged => true | .core => false | .branchL => false | .branchR => false | .retNewborn => false | .oneWayDep => false
      | .branchR => match g with | .merged => true | .core => false | .branchL => false | .branchR => false | .retNewborn => false | .oneWayDep => false
      | .retNewborn => match g with | .retNewborn => true | .core => false | .branchL => false | .branchR => false | .merged => false | .oneWayDep => false
      | .oneWayDep => match g with | .oneWayDep => true | .core => false | .branchL => false | .branchR => false | .merged => false | .retNewborn => false
      | .core => false
      | .merged => false
    | Nat.succ _ =>
      match f with
      | .merged => match g with | .merged => true | .core => false | .branchL => false | .branchR => false | .retNewborn => false | .oneWayDep => false
      | .retNewborn => match g with | .retNewborn => true | .core => false | .branchL => false | .branchR => false | .merged => false | .oneWayDep => false
      | .oneWayDep => match g with | .oneWayDep => true | .core => false | .branchL => false | .branchR => false | .merged => false | .retNewborn => false
      | .core => false
      | .branchL => false
      | .branchR => false

/-- Concrete `OpenCarrierWeb` exhibiting birth, `1 → 2` split with conserved gives (`2 + 2 ≤ 4`),
and `2 → 1` merge. -/
def witnessOpenWeb : OpenCarrierWeb (fun _ => WitnessTag) (fun _ => Unit) where
  activeList t := match t with
    | Nat.zero => [.core]
    | Nat.succ t1 => match t1 with
      | Nat.zero => [.branchL, .branchR, .retNewborn, .oneWayDep]
      | Nat.succ _ => [.merged, .retNewborn, .oneWayDep]
  activeDistinct t := match t with
    | Nat.zero => distinct_witness_t0
    | Nat.succ t1 => match t1 with
      | Nat.zero => distinct_witness_t1
      | Nat.succ _ => distinct_witness_t2
  condList _ := [()]
  condDistinct _ := ⟨ListTests.not_mem_nil, trivial⟩
  lineage := witnessLineage
  admits _ _ := True
  gives t f _ := match t with
    | Nat.zero => match f with | .core => 4 | .branchL => 0 | .branchR => 0 | .merged => 0 | .retNewborn => 0 | .oneWayDep => 0
    | Nat.succ t1 => match t1 with
      | Nat.zero => match f with | .branchL => 2 | .branchR => 2 | .retNewborn => 2 | .core => 0 | .merged => 0 | .oneWayDep => 0
      | Nat.succ _ => match f with | .merged => 4 | .retNewborn => 2 | .core => 0 | .branchL => 0 | .branchR => 0 | .oneWayDep => 0
  takes t f _ := match t with
    | Nat.zero => match f with | .core => 1 | .branchL => 0 | .branchR => 0 | .merged => 0 | .retNewborn => 0 | .oneWayDep => 0
    | Nat.succ t1 => match t1 with
      | Nat.zero => match f with | .branchL => 1 | .branchR => 1 | .core => 0 | .merged => 0 | .retNewborn => 0 | .oneWayDep => 0
      | Nat.succ _ => match f with | .merged => 1 | .core => 0 | .branchL => 0 | .branchR => 0 | .retNewborn => 0 | .oneWayDep => 0

/-- Symmetric relational coupling linking active branches and merged trunk with `.retNewborn`. -/
def witnessCoupled (_ : Nat) (f g : WitnessTag) : Bool :=
  match f with
  | .branchL => match g with | .retNewborn => true | .core => false | .branchL => false | .branchR => false | .merged => false | .oneWayDep => false
  | .branchR => match g with | .retNewborn => true | .core => false | .branchL => false | .branchR => false | .merged => false | .oneWayDep => false
  | .merged => match g with | .retNewborn => true | .core => false | .branchL => false | .branchR => false | .merged => false | .oneWayDep => false
  | .retNewborn => match g with | .branchL => true | .branchR => true | .merged => true | .core => false | .retNewborn => false | .oneWayDep => false
  | .core => false
  | .oneWayDep => false

/-- Renewal web lifting `witnessOpenWeb` with `.oneWayDep` marked non-renewing. -/
def witnessRenewalWeb : RenewalWeb (fun _ => WitnessTag) (fun _ => Unit) where
  web := witnessOpenWeb
  renewing _ f := match f with
    | .core => true
    | .branchL => true
    | .branchR => true
    | .merged => true
    | .retNewborn => true
    | .oneWayDep => false
  coupled := witnessCoupled
  floorNeed _ := 2

/-- Static fixed-carrier baseline renewal web on `[.core]` with `gives = 4, takes = 1, floor = 2`. -/
def baselineRenewalWeb : RenewalWeb (fun _ => WitnessTag) (fun _ => Unit) where
  web :=
    { activeList := fun _ => [.core]
      activeDistinct := fun _ => distinct_witness_t0
      condList := fun _ => [()]
      condDistinct := fun _ => ⟨ListTests.not_mem_nil, trivial⟩
      lineage := fun _ f g => match f with
        | .core => match g with | .core => true | .branchL => false | .branchR => false | .merged => false | .retNewborn => false | .oneWayDep => false
        | .branchL => false
        | .branchR => false
        | .merged => false
        | .retNewborn => false
        | .oneWayDep => false
      admits := fun _ _ => True
      gives := fun _ f _ => match f with | .core => 4 | .branchL => 0 | .branchR => 0 | .merged => 0 | .retNewborn => 0 | .oneWayDep => 0
      takes := fun _ f _ => match f with | .core => 1 | .branchL => 0 | .branchR => 0 | .merged => 0 | .retNewborn => 0 | .oneWayDep => 0 }
  renewing _ _ := true
  coupled _ _ _ := false
  floorNeed _ := 2

/-- Concrete `Type 0` run code on `witnessOpenWeb`: `.retNewborn` delivers delayed return `4 > 1`
at `t = 3`, while `.oneWayDep` delivers `0 ≤ 1` forever. -/
def witnessRunCode : OpenRunCode (fun _ => WitnessTag) (fun _ => Unit) where
  web := witnessOpenWeb
  initPos _ := 0
  measuredReturn t f := match f with
    | .retNewborn => match t with
      | Nat.zero => 0
      | Nat.succ t1 => match t1 with
        | Nat.zero => 0
        | Nat.succ t2 => match t2 with
          | Nat.zero => 0
          | Nat.succ t3 => match t3 with
            | Nat.zero => 4
            | Nat.succ _ => 0
    | .core => 0
    | .branchL => 0
    | .branchR => 0
    | .merged => 0
    | .oneWayDep => 0
  baseReturn _ _ := 1
  stepGain := 2
  threshold := 1

/-- Multi-agent system wrapper on `witnessOpenWeb` with two distinct agents `[false, true]`. -/
def witnessMultiAgentSystem :
    MultiAgentOpenSystem Bool Nat Bool (fun _ => WitnessTag) (fun _ => Unit) where
  agents := [false, true]
  agentsDistinct :=
    ⟨(fun hm => match mem_cons_cases hm with
      | .inl h => Bool.noConfusion h
      | .inr h => nomatch h),
     ⟨ListTests.not_mem_nil, trivial⟩⟩
  web := witnessOpenWeb
  obsAt t _ f := match t with
    | Nat.zero => match f with | .core => 1 | .branchL => 0 | .branchR => 0 | .merged => 0 | .retNewborn => 0 | .oneWayDep => 0
    | Nat.succ _ => 0
  actAt _ _ hist := delay3Policy.choose hist
  measuredReturn := witnessRunCode.measuredReturn
  baseReturn := witnessRunCode.baseReturn
  stepGain := witnessRunCode.stepGain
  threshold := witnessRunCode.threshold

/-- Concrete reserve transition process preserving `2 ≤ r` under hold (`false`) and probe (`true`). -/
def witnessReserveProcess : Process Nat Bool where
  step r a r' := match a with
    | false => r' = r
    | true => 2 ≤ r ∧ r' = r + 1

/-- Constructive `ProbeHeadroomCert` certifying `Modal.Gfp`, `Viability.Kernel`, and an infinite
continuing safe run on `witnessReserveProcess`. -/
def witnessHeadroomCert : ProbeHeadroomCert witnessReserveProcess (fun r => 2 ≤ r) where
  band r := 2 ≤ r
  within _ hr := hr
  preserved _ a _ hStep hr := match a, hStep with
    | false, hEq => Eq.subst (motive := fun z => 2 ≤ z) hEq.symm hr
    | true, ⟨_, hEq⟩ => Eq.subst (motive := fun z => 2 ≤ z) hEq.symm (Nat.le_succ_of_le hr)
  nextAct _ := true
  nextState r := r + 1
  stepValid _ hr := ⟨hr, rfl⟩

/-! ## 2. Verification of Birth, Split, Merge, Delayed Scope Convergence, Dominance, and One-Way Lineage -/

theorem witness_carrier_events :
    witnessOpenWeb.IsBirth 0 .retNewborn ∧
    witnessOpenWeb.IsBirth 0 .oneWayDep ∧
    witnessOpenWeb.IsSplit 0 .core .branchL .branchR ∧
    witnessOpenWeb.SplitAllocationBound 0 .core (witnessOpenWeb.totalGivesAt 0 .core) ∧
    witnessOpenWeb.totalGivesAt 1 .branchL + witnessOpenWeb.totalGivesAt 1 .branchR ≤
      witnessOpenWeb.totalGivesAt 0 .core ∧
    witnessOpenWeb.IsMerge 1 .branchL .branchR .merged := by
  have hSplit : witnessOpenWeb.IsSplit 0 .core .branchL .branchR :=
    ⟨List.Mem.head _,
     List.Mem.head _,
     List.Mem.tail _ (List.Mem.head _),
     (fun h => nomatch h),
     rfl, rfl⟩
  have hBound : witnessOpenWeb.SplitAllocationBound 0 .core (witnessOpenWeb.totalGivesAt 0 .core) := by
    show 4 ≤ 4
    exact Nat.le_refl 4
  exact ⟨⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩,
         ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl⟩,
         hSplit,
         hBound,
         hSplit.allocation_conserved hBound,
         ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.head _,
          (fun h => nomatch h), rfl, rfl⟩⟩

theorem witness_strict_renewal_dominance :
    StrictStructuralRenewalDominates witnessRenewalWeb baselineRenewalWeb 3 := by
  have hDom : StructuralRenewalDominates witnessRenewalWeb baselineRenewalWeb 3 := by
    intro t _
    cases t with
    | zero =>
      exact ⟨(by show 1 + 2 ≤ 4; decide), (by show 1 + 4 ≤ 1 + 4; decide),
             (by show 0 ≤ 0; decide), (by show 1 ≤ 1; decide)⟩
    | succ t1 =>
      cases t1 with
      | zero =>
        exact ⟨(by show 2 + 2 ≤ 6; decide), (by show 2 + 4 ≤ 1 + 6; decide),
               (by show 0 ≤ 2; decide), (by show 1 ≤ 3; decide)⟩
      | succ _ =>
        exact ⟨(by show 1 + 2 ≤ 6; decide), (by show 1 + 4 ≤ 1 + 6; decide),
               (by show 0 ≤ 1; decide), (by show 1 ≤ 2; decide)⟩
  exact ⟨hDom, ⟨1, by decide, .inl (by show 2 + 4 < 1 + 6; decide)⟩⟩

theorem witness_oneWayDep_lineage :
    OneWayNewbornLineage witnessRunCode 0 (fun _ f => f = .oneWayDep) where
  birthStep g hg := by
    subst hg
    exact ⟨witness_carrier_events.2.1, rfl⟩
  closedDown k g hg := by
    subst hg
    cases k with
    | zero =>
      refine ⟨rfl, fun p hp => ?_⟩
      cases mem_cons_cases hp with
      | inl hEq => exact hEq
      | inr hNo => nomatch hNo
    | succ m =>
      have hIdx : 0 + 1 + (m + 1) = m + 2 := Nat.add_comm 1 (m + 1)
      refine ⟨?_, fun p hp => ?_⟩
      · show measuredFeedback witnessRunCode.measuredReturn witnessRunCode.baseReturn
            (0 + 1 + (m + 1)) .oneWayDep = false
        rw [hIdx]
        rfl
      · rw [hIdx] at hp
        cases mem_cons_cases hp with
        | inl hEq => exact hEq
        | inr hNo => nomatch hNo

/-- End-to-end instantiation of Pillar B's flagship theorem on `witnessMultiAgentSystem`,
`delay3Policy` (`window = 3 ≥ 2 + 1`), and `witnessHeadroomCert`. -/
theorem witness_nonMarkov_emergence_instantiation :
    takePrefix 3 delay2Branch0 ≠ takePrefix 3 delay2Branch1 ∧
    delay3Policy.choose delay2Branch0 ≠ delay3Policy.choose delay2Branch1 ∧
    liveScopeAt witnessMultiAgentSystem.web witnessRunCode.initPos
      (measuredFeedback witnessMultiAgentSystem.measuredReturn witnessMultiAgentSystem.baseReturn)
      witnessMultiAgentSystem.stepGain witnessMultiAgentSystem.threshold 3 .retNewborn = true ∧
    Weighting.IncreasingInOwn (witnessMultiAgentSystem.web.activeList 3)
      (liveScopeAt witnessMultiAgentSystem.web witnessRunCode.initPos
        (measuredFeedback witnessMultiAgentSystem.measuredReturn witnessMultiAgentSystem.baseReturn)
        witnessMultiAgentSystem.stepGain witnessMultiAgentSystem.threshold 3)
      (Weighting.ranksNet (witnessMultiAgentSystem.web.activeList 3)
        (posAt witnessMultiAgentSystem.web witnessRunCode.initPos
          (measuredFeedback witnessMultiAgentSystem.measuredReturn witnessMultiAgentSystem.baseReturn)
          witnessMultiAgentSystem.stepGain 3)
        (fun _ => 0)) ∧
    Weighting.ranksNet (witnessMultiAgentSystem.web.activeList 3)
      (posAt witnessMultiAgentSystem.web witnessRunCode.initPos
        (measuredFeedback witnessMultiAgentSystem.measuredReturn witnessMultiAgentSystem.baseReturn)
        witnessMultiAgentSystem.stepGain 3)
      (fun _ => 0) (fun _ => false) (fun _ => true) ∧
    PostFixed (guardBoxOp (procStepRel witnessReserveProcess) (fun r => 2 ≤ r)) (fun r => 2 ≤ r) ∧
    Gfp (guardBoxOp (procStepRel witnessReserveProcess) (fun r => 2 ≤ r)) 4 ∧
    Viability.Kernel witnessReserveProcess (fun r => 2 ≤ r) 4 ∧
    ∃ r : Run witnessReserveProcess, r.state 0 = 4 ∧ ∀ n, 2 ≤ r.state n :=
  (nonMarkov_open_scope_emergence_and_obstructions witnessMultiAgentSystem witnessRunCode.initPos
    (d := 2) (w := 3) (Nat.le_refl 3) delay3Policy
    (hLo := delay2Branch0) (hHi := delay2Branch1)
    (fun hEq => Nat.noConfusion
      (congrArg (fun l => match l with
        | [] => 0
        | _ :: [] => 0
        | _ :: _ :: [] => 0
        | _ :: _ :: (o, _) :: _ => o) hEq))
    (fun _ h => Bool.noConfusion h)
    (t := 2) (g := .retNewborn) (List.Mem.tail _ (List.Mem.head _))
    (fun _ => (by show 1 < 4; decide)) (by show 1 < 2; decide)
    witnessHeadroomCert (s₀ := 4) (by show 2 ≤ 4; decide)).1

/-- **Master Concrete `Type 0` Inhabited Witness (`master_open_carrier_witness`, `0` axioms):**
Simultaneously instantiates birth, split `1 → 2` with split-allocation conservation, merge `2 → 1`,
delayed-return scope convergence at `t = 3` (after `t = 1, 2` remain at `0, false`),
non-vacuous `Weighting.IncreasingInOwn` + strict ranking,
`StrictStructuralRenewalDominates`, `Modal.Gfp` + continuing `Run`, and the full
`open_carrier_emergence_non_entailment`. -/
theorem master_open_carrier_witness :
    (witnessOpenWeb.IsBirth 0 .retNewborn ∧
     witnessOpenWeb.IsBirth 0 .oneWayDep ∧
     witnessOpenWeb.IsSplit 0 .core .branchL .branchR ∧
     witnessOpenWeb.IsMerge 1 .branchL .branchR .merged) ∧
    (witnessRunCode.posAt 1 .retNewborn = 0 ∧
     witnessRunCode.liveScopeAt 1 .retNewborn = false ∧
     witnessRunCode.posAt 2 .retNewborn = 0 ∧
     witnessRunCode.liveScopeAt 2 .retNewborn = false ∧
     witnessRunCode.posAt 3 .retNewborn = 2 ∧
     witnessRunCode.liveScopeAt 3 .retNewborn = true) ∧
    (Weighting.IncreasingInOwn (witnessOpenWeb.activeList 3) (witnessRunCode.liveScopeAt 3)
       (Weighting.ranksNet (witnessOpenWeb.activeList 3) (witnessRunCode.posAt 3) (fun _ => 0)) ∧
     Weighting.ranksNet (witnessOpenWeb.activeList 3) (witnessRunCode.posAt 3) (fun _ => 0)
       (fun _ => false) (fun _ => true)) ∧
    StrictStructuralRenewalDominates witnessRenewalWeb baselineRenewalWeb 3 ∧
    (Gfp (guardBoxOp (procStepRel witnessReserveProcess) (fun r => 2 ≤ r)) 4 ∧
     Viability.Kernel witnessReserveProcess (fun r => 2 ≤ r) 4 ∧
     ∃ r : Run witnessReserveProcess, r.state 0 = 4 ∧ ∀ n, 2 ≤ r.state n) ∧
    ((∀ k, witnessRunCode.posAt (1 + k) .oneWayDep = 0 ∧
           witnessRunCode.liveScopeAt (1 + k) .oneWayDep = false) ∧
     ¬ (∀ (d' : OpenRunCode (fun _ => WitnessTag) (fun _ => Unit))
          (v' : OpenStanding Unit (fun _ => WitnessTag)),
          (d'.liveScopeAt 3 .retNewborn = true) → OpenUnrestricted d' v') ∧
     ¬ (∀ (d' : OpenRunCode (fun _ => WitnessTag) (fun _ => Unit))
          (sig : Unit → Nat → WitnessTag → Prop),
          (d'.liveScopeAt 3 .retNewborn = true) → Unrestricted sig)) := by
  have hEv := witness_carrier_events
  have hInc := liveScope_increasingInOwn_strict witnessOpenWeb witnessRunCode.initPos
    witnessRunCode.feedback witnessRunCode.stepGain witnessRunCode.threshold 3 (fun _ => 0)
    (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
    (List.Mem.tail _ (List.Mem.head _)) rfl
  have hGfp := witnessHeadroomCert.certifies_gfp_and_run (s₀ := 4) (by show 2 ≤ 4; decide)
  have hFw :=
    open_carrier_emergence_non_entailment (Pos := Unit) (F := WitnessTag)
      (OpenDynamicsLaw := fun d (_ : OpenStanding Unit (fun _ => WitnessTag)) =>
        d.liveScopeAt 3 .retNewborn = true)
      (paramIndep_of_dynamics (fun (d : OpenRunCode (fun _ => WitnessTag) (fun _ => Unit)) =>
        d.liveScopeAt 3 .retNewborn = true))
      (scopeLaw := fun (d : OpenRunCode (fun _ => WitnessTag) (fun _ => Unit)) =>
        d.liveScopeAt 3 .retNewborn = true)
      (d := witnessRunCode) (v := fun _ _ _ => True)
      rfl rfl () .oneWayDep (t₀ := 1) (g₀ := .oneWayDep)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      witness_oneWayDep_lineage (tRet := 2) (r := .retNewborn)
      (by show 1 < 4; decide) (by show 1 < 2; decide)
  exact ⟨⟨hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.2.2⟩,
         ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨hInc.1, hInc.2.2.2⟩,
         witness_strict_renewal_dominance,
         ⟨hGfp.2.1, hGfp.2.2.1, hGfp.2.2.2⟩,
         ⟨fun k => hFw.1.1 k .oneWayDep rfl, hFw.2.1, hFw.2.2.1⟩⟩

/-! ## 3. Four Sharp Countermodel Walls -/

/-! ### Wall 1 — Fixed-Carrier Projection Blindness -/

/-- Open world where `.core` persists and `.retNewborn` is born and admitted from `t ≥ 1`. -/
def worldWithNewborn : OpenCarrierWeb (fun _ => WitnessTag) (fun _ => Unit) where
  activeList t := match t with
    | 0 => [.core]
    | _ + 1 => [.core, .retNewborn]
  activeDistinct t := match t with
    | 0 => distinct_witness_t0
    | _ + 1 =>
      ⟨(fun hm => match mem_cons_cases hm with
        | .inl h => nomatch h
        | .inr h => nomatch h),
       ⟨ListTests.not_mem_nil, trivial⟩⟩
  condList _ := [()]
  condDistinct _ := ⟨ListTests.not_mem_nil, trivial⟩
  lineage _ f g := match f with
    | .core => match g with | .core => true | .branchL => false | .branchR => false | .merged => false | .retNewborn => false | .oneWayDep => false
    | .branchL => false
    | .branchR => false
    | .merged => false
    | .retNewborn => false
    | .oneWayDep => false
  admits _ _ := True
  gives _ f _ := match f with | .core => 4 | .retNewborn => 2 | .branchL => 0 | .branchR => 0 | .merged => 0 | .oneWayDep => 0
  takes _ f _ := match f with | .core => 1 | .branchL => 0 | .branchR => 0 | .merged => 0 | .retNewborn => 0 | .oneWayDep => 0

/-- Open world identical on the old fixed carrier `.core`, with no newborn ever active. -/
def worldWithoutNewborn : OpenCarrierWeb (fun _ => WitnessTag) (fun _ => Unit) where
  activeList _ := [.core]
  activeDistinct _ := distinct_witness_t0
  condList _ := [()]
  condDistinct _ := ⟨ListTests.not_mem_nil, trivial⟩
  lineage _ f g := match f with
    | .core => match g with | .core => true | .branchL => false | .branchR => false | .merged => false | .retNewborn => false | .oneWayDep => false
    | .branchL => false
    | .branchR => false
    | .merged => false
    | .retNewborn => false
    | .oneWayDep => false
  admits _ f := match f with | .core => True | .branchL => False | .branchR => False | .merged => False | .retNewborn => False | .oneWayDep => False
  gives _ f _ := match f with | .core => 4 | .branchL => 0 | .branchR => 0 | .merged => 0 | .retNewborn => 0 | .oneWayDep => 0
  takes _ f _ := match f with | .core => 1 | .branchL => 0 | .branchR => 0 | .merged => 0 | .retNewborn => 0 | .oneWayDep => 0

/-- Old fixed-carrier projection reading ONLY `.core`'s `(gives, takes)` at step `t`. -/
def projFixedCore (W : OpenCarrierWeb (fun _ => WitnessTag) (fun _ => Unit)) (t : Nat) :
    Nat × Nat :=
  (W.gives t .core (), W.takes t .core ())

/-- Fixed-carrier indistinguishability relation induced by `projFixedCore`. -/
def FixedCarrierAgree (W₁ W₂ : OpenCarrierWeb (fun _ => WitnessTag) (fun _ => Unit)) : Prop :=
  ∀ t, projFixedCore W₁ t = projFixedCore W₂ t

/-- Predicate detecting admitted newborn `.retNewborn` activity at some step `t + 1`. -/
def HasAdmittedNewborn (W : OpenCarrierWeb (fun _ => WitnessTag) (fun _ => Unit)) : Prop :=
  ∃ t, W.ActiveAdmits (t + 1) .retNewborn

/-- **Wall 1 (`wall1_fixed_carrier_projection_blindness`, `0` axioms):**
The fixed-carrier projection `projFixedCore` merges `worldWithNewborn` and `worldWithoutNewborn`,
yet `HasAdmittedNewborn` separates them; by `Becoming.Kernel.Modal.agree_refutes_closed_cert`,
NO fixed-carrier-closed certificate can be both complete and sound for newborn emergence. -/
theorem wall1_fixed_carrier_projection_blindness :
    FixedCarrierAgree worldWithNewborn worldWithoutNewborn ∧
    HasAdmittedNewborn worldWithNewborn ∧
    ¬ HasAdmittedNewborn worldWithoutNewborn ∧
    ∀ cert : OpenCarrierWeb (fun _ => WitnessTag) (fun _ => Unit) → Prop,
      Closed FixedCarrierAgree cert →
      ¬ ((∀ W, HasAdmittedNewborn W → cert W) ∧ (∀ W, cert W → HasAdmittedNewborn W)) := by
  have hAgree : FixedCarrierAgree worldWithNewborn worldWithoutNewborn := fun _ => rfl
  have hYes : HasAdmittedNewborn worldWithNewborn :=
    ⟨0, ⟨List.Mem.tail _ (List.Mem.head _), trivial⟩⟩
  have hNo : ¬ HasAdmittedNewborn worldWithoutNewborn := fun ⟨_, ⟨_, hAdm⟩⟩ => hAdm
  exact ⟨hAgree, hYes, hNo, fun cert hClosed =>
    (agree_refutes_closed_cert hAgree hYes hNo cert hClosed).2.2⟩

/-! ### Wall 2 — Concrete `d = 2` Delayed-Return Trap -/

/-- **Wall 2 (`wall2_delayed_return_d2_trap`, `0` axioms):**
On legal `d = 2` delayed-return histories `(0, 0, 0)` vs `(1, 0, 0)`, every `HistoryPolicy` of
window `w ≤ 2` (specifically `Markov1Policy` at `w = 1` and every `w = 2` policy) fails, while
the constructive `window = 3` policy `delay3Policy` succeeds. -/
theorem wall2_delayed_return_d2_trap :
    (∀ (π₁ : Markov1Policy Nat Bool),
      π₁.choose delay2Branch0 = π₁.choose delay2Branch1 ∧
      ¬ (π₁.choose delay2Branch0 = false ∧ π₁.choose delay2Branch1 = true)) ∧
    (∀ (w : Nat), w ≤ 2 → ∀ (π : HistoryPolicy Nat Bool w),
      π.choose delay2Branch0 = π.choose delay2Branch1 ∧
      ¬ (π.choose delay2Branch0 = false ∧ π.choose delay2Branch1 = true)) ∧
    (delay3Policy.choose delay2Branch0 = false ∧ delay3Policy.choose delay2Branch1 = true) :=
  ⟨fun π₁ => delay2_lockstep_wall (by decide : 1 ≤ 2) π₁,
   fun _ hle π => delay2_lockstep_wall hle π,
   delay3Policy_succeeds⟩

/-! ### Wall 3 — Multi-Agent Split Dilution (`1 < 2`) vs Joint-Interface Pooling (`1 + 1 = 2`) -/

/-- **Wall 3 (`wall3_split_dilution_vs_joint_pooling`, `0` axioms):**
Two uncoupled agents each contributing `1` below threshold `2` fail individually, while joint
action `(true, true)` pools `1 + 1 = 2 ≥ 2` and obeys `DissipativeOpen.Network.pooled_le`. -/
theorem wall3_split_dilution_vs_joint_pooling (r₁ r₂ : Nat) :
    UncoupledAgentsFail 1 1 2 ∧
    (2 ≤ twoAgentPoolNetwork.outRate false (r₁, r₂) (true, true) +
         twoAgentPoolNetwork.outRate true (r₁, r₂) (true, true) ∧
     Nat.ble 2 (twoAgentPoolNetwork.outRate false (r₁, r₂) (true, true) +
         twoAgentPoolNetwork.outRate true (r₁, r₂) (true, true)) = true) ∧
    ((r₁ + r₂) + (1 + 1) ≤ (r₁ + r₂) + (1 + 1)) :=
  twoAgentPool_split_vs_joint r₁ r₂

/-! ### Wall 4 — One-Way Newborn Dependent vs Returning Newborn Inside Identical Update Rules -/

/-- **Wall 4 (`wall4_one_way_newborn_dependent_vs_returning`, `0` axioms):**
Inside `witnessRunCode` under the exact same update rules, `.retNewborn` activates at `t = 3`
(`posAt = 2, liveScopeAt = true`) while `.oneWayDep` remains `posAt = 0, liveScopeAt = false`
forever, AND no satisfiable dynamics-only law entails `OpenUnrestricted`, `Becoming.Unrestricted`,
or either mixed renewal-vs-richness weighting resolution. -/
theorem wall4_one_way_newborn_dependent_vs_returning :
    (∀ k, witnessRunCode.posAt (1 + k) .oneWayDep = 0 ∧
          witnessRunCode.liveScopeAt (1 + k) .oneWayDep = false) ∧
    (1 < witnessRunCode.posAt 3 .retNewborn ∧
     witnessRunCode.liveScopeAt 3 .retNewborn = true) ∧
    ¬ (∀ (d' : OpenRunCode (fun _ => WitnessTag) (fun _ => Unit))
         (v' : OpenStanding Unit (fun _ => WitnessTag)),
         (d'.liveScopeAt 3 .retNewborn = true) → OpenUnrestricted d' v') ∧
    ¬ (∀ (d' : OpenRunCode (fun _ => WitnessTag) (fun _ => Unit))
         (sig : Unit → Nat → WitnessTag → Prop),
         (d'.liveScopeAt 3 .retNewborn = true) → Unrestricted sig) ∧
    (¬ (∀ (d' : OpenRunCode (fun _ => WitnessTag) (fun _ => Unit)) (w : Nat × Nat),
          (d'.liveScopeAt 3 .retNewborn = true) → PositiveWeightPrefersA w) ∧
     ¬ (∀ (d' : OpenRunCode (fun _ => WitnessTag) (fun _ => Unit)) (w : Nat × Nat),
          (d'.liveScopeAt 3 .retNewborn = true) → PositiveWeightPrefersB w)) := by
  have hFw :=
    open_carrier_emergence_non_entailment (Pos := Unit) (F := WitnessTag)
      (OpenDynamicsLaw := fun d (_ : OpenStanding Unit (fun _ => WitnessTag)) =>
        d.liveScopeAt 3 .retNewborn = true)
      (paramIndep_of_dynamics (fun (d : OpenRunCode (fun _ => WitnessTag) (fun _ => Unit)) =>
        d.liveScopeAt 3 .retNewborn = true))
      (scopeLaw := fun (d : OpenRunCode (fun _ => WitnessTag) (fun _ => Unit)) =>
        d.liveScopeAt 3 .retNewborn = true)
      (d := witnessRunCode) (v := fun _ _ _ => True)
      rfl rfl () .oneWayDep (t₀ := 1) (g₀ := .oneWayDep)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      witness_oneWayDep_lineage (tRet := 2) (r := .retNewborn)
      (by show 1 < 4; decide) (by show 1 < 2; decide)
  exact ⟨fun k => hFw.1.1 k .oneWayDep rfl, hFw.1.2, hFw.2.1, hFw.2.2.1, hFw.2.2.2⟩

end OpenCarrierEmergence
