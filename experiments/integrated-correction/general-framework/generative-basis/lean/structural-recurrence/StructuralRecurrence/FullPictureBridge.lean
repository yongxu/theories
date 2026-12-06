import StructuralRecurrence.Core
import StructuralRecurrence.DynamicalVitality
import StructuralRecurrence.VitalitySpectrum
import StructuralRecurrence.Witnesses
import GenerativeViability.CoreTheory
import GenerativeViability.CoreComposition
import BipolarOpenTower.FourWallUnifiedCone
import Becoming.DeadlineCore
import Becoming.DownstreamConcernAndMediatedReturn
import Becoming.ClosedCapture
import Becoming.FinitePrefixFirewall
import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal

/-!
# StructuralRecurrence.FullPictureBridge — Unifying the Five Evaluative Axes & Non-Entailments (`L1`, `0` axioms)

AI-written (Rows `SR2`–`SR3`, 7 December 2026). Pure `0`-axiom, `Init`-only bridge unifying the five
evaluative axes (`理—真假`, `验—对错`, `用—好坏`, `生—善恶`, `公—通隔`) across `StructuralRecurrence`
and the `Becoming` core spine:
1. **Model–World Boundary (`理: 真 ⊭ 验: 对`):** Joins
   `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` and
   `StructuralRecurrence.finite_prefix_cannot_certify_classUnceasing`.
2. **Closing Dynamical Feasibility Boundary (`验: 对 ⊭ 用: 好`, NOT a third permanent firewall):**
   Joins `Becoming.CutAt.late_turn_fails`, `Becoming.CutAt.turn_in_time_iff`,
   `Becoming.ClosedCapture.Thinned.inTime_turned` / `late_kept`, and
   `Becoming.DownstreamConcernAndMediatedReturn.mediated_chain_impossible_of_gt_two_h` to show
   that exact diagnosis (`0` detection delay) still fails when switching arrives past the deadline,
   whereas in-time turnaround closes the gap and restores viability.
3. **Is–Ought Boundary & `L4` Bifurcation (`用: 好 ⊭ 生: 善`, `智 ⊭ 仁`):** Uses
   `Becoming.Kernel.Modal.ParamIndep.cannot_entail` on `VitalityProfile` projections and directly on
   `DynSystem` (`dynL4_not_entails_towardLife`, `dynA2_not_entails_towardLife`,
   `dynL4_admits_clearEyed_extractor_witness`), backed by concrete `DynamicalVitality` systems.
4. **Orthogonal Common Ground (`通 ⊭ 善`, `通 ⊭ 对`) & Reverse Breaks (`善 ⊭ 好/对/真`):**
   `Type 0` witnesses over `JointAgentPair` / `MutualAgreement` (backed by real `Becoming.Web` and
   `Becoming.Flow` components, with zero raw `Bool` renewal shells) and `DynPairAgreement` /
   `DynSystem` (`dynCollusive_not_entails_external_renewal`), plus reverse breaks
   (`towardLife_not_entails_viability`, `towardLife_not_entails_classUnceasing`).
5. **Bounded Local Agency vs. Unenclosed Cross-Scale Unfolding & External Orientation:**
   Joins `Becoming.Kernel.Diagonal` (`Unfolds`, `gap_unsaid`, `complete_iff_alike`, `unfolding`)
   to prove no local bounded readout exhausts open unfolding (`local_family_never_exhausts_unfolding`,
   `no_complete_internal_readout_of_nontrivial_domain`, `open_unfolding_constructive_witness`) and
   even the full open dynamical nexus (`OpenDynamicalNexus`, backed by `reflectiveSymbiosisSystem.toVitalityProfile`)
   never entails `Orientation.towardLife` (`dynamical_nexus_with_unfolding_not_entails_towardLife`, `独 ⊭`).
6. **Four Structural Laws of the 4×2 Dynamical Matrix (`NX1`):**
   Formalizes the bipolar persistence law (`left_pole_only_depletes_or_blinds`,
   `bipolar_renewal_necessary_not_sufficient`), stratified 4-layer non-entailment & non-totality
   (`stratified_poset_non_total_and_no_terminal_stage`), cross-diagonal non-exhaustiveness
   (`cross_diagonal_no_exhaustive_certification_or_readout`), and external orientation asymmetry with
   causal writeback (`external_orientation_asymmetry_and_writeback_law`).
7. **Grand Unification (`NX2` — Bipolar Persistence ↔ `GenerativeViability` Two-Wall Cone):**
   Welds `GenerativeViability.Core.{worstTotalBurden, fiberHeadroom, FiberViable, boundary_sweet_spot_sandwich}`
   directly onto `StructuralRecurrence.DiverseReinstantiation` with exact `iff` boundaries
   (`bipolarConeFeasible_iff_all_fibers_viable`, `bipolarCone_exact_reserve_threshold_iff`,
   `bipolarConeFeasible_excludes_both_walls`, `bipolarConeWeb_all_diverse_iff_cone_feasible`,
   `bipolarCone_sweet_spot_interior_and_recurrence`, and
   `bipolarCone_either_wall_breaks_all_carrier_recurrence`).

Not proved and outside this module (Rule 2 limitations): empirical premise recognition on physical,
biological, or neural substrates; certification of eternal recurrence from finite logs; or
derivation of normative commitments from dynamical or capability laws (`智 ⊭ 仁`).
-/

namespace StructuralRecurrence.FullPictureBridge

/-! ## 1. Model–World Boundary (`理—真假 ⊭ 验—对错`) -/

/-- **Model–World Boundary (`truth_not_entails_empirical_certification`):**
Joining `StructuralRecurrence.finite_prefix_cannot_certify_classUnceasing` and
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, any prefix-closed monitor `cert`
cannot be both sound and complete for `ClassUnceasing` whenever two webs agree on `Agree` and split
on `ClassUnceasing`. -/
theorem truth_not_entails_empirical_certification
    {F C S : Type} {cls : F → S} {s : S}
    {Agree : Becoming.Web F C → Becoming.Web F C → Prop}
    {w₁ w₂ : Becoming.Web F C}
    (hAgree : Agree w₁ w₂)
    (hYes : ClassUnceasing w₁ cls s)
    (hNo : ¬ ClassUnceasing w₂ cls s)
    (cert : Becoming.Web F C → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed Agree cert) :
    ((∀ w, cert w → ClassUnceasing w cls s) → ¬ cert w₁) ∧
    ¬ ((∀ w, ClassUnceasing w cls s → cert w) ∧ (∀ w, cert w → ClassUnceasing w cls s)) :=
  let h := finite_prefix_cannot_certify_classUnceasing hAgree hYes hNo cert hClosed
  ⟨h.1, h.2.2⟩

/-- Direct bridge to `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` on arbitrary
indistinguishable pairs `(u₁, u₂)`. -/
theorem prefix_monitor_cannot_certify_eternal
    {U : Type} {Agree : U → U → Prop} {TailProp : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : TailProp u₁) (hNo : ¬ TailProp u₂)
    (cert : U → Prop) (hClosed : Becoming.Kernel.Modal.Closed Agree cert) :
    ¬ ((∀ u, TailProp u → cert u) ∧ (∀ u, cert u → TailProp u)) :=
  (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    hAgree hYes hNo cert hClosed).2.2

/-! ## 2. Closing Dynamical Feasibility Boundary (`验—对错 ⊭ 用—好坏`) -/

/-- **Closing Dynamical Feasibility Boundary (`feasibility_boundary_diagnosis_vs_turnaround`):**
Explicitly a closing competing-clocks feasibility boundary (`对 ⊭ 好`), **not** a third permanent
firewall: for any antitone viability predicate `Rec` with deadline cut `Becoming.CutAt Rec N`,
turning at `t` with actuation delay `δ` past the cut (`N ≤ t + δ`) fails (`¬ Rec (t + δ)`, via
`Becoming.CutAt.late_turn_fails`), whereas in-time turnaround (`t' + δ' < N`) closes the gap and
preserves viability (`Rec (t' + δ')`, via `Becoming.CutAt.turn_in_time_iff`). -/
theorem feasibility_boundary_diagnosis_vs_turnaround
    {Rec : Nat → Prop} (hAnti : Becoming.AntitoneNat Rec) {N t δ t' δ' : Nat}
    (hCut : Becoming.CutAt Rec N) (hLate : N ≤ t + δ) (hInTime : t' + δ' < N) :
    ¬ Rec (t + δ) ∧ Rec (t' + δ') :=
  ⟨hCut.late_turn_fails hAnti hLate, (hCut.turn_in_time_iff hAnti t' δ').mpr hInTime⟩

/-- **Exact Diagnosis (`0` Detection Delay) Witness — Late Turn Fails vs. In-Time Turn Succeeds:**
On reserve `5`, viability floor `2`, and unit drain `fun k => k` (cut at `N = 4`), an `L4`/`A2`
detector `detect` with `0` detection delay accurately separates `DrainState.healthy` from
`DrainState.hiddenDrain` at `t = 1`, yet turnaround delay `δ = 3` (`1 + 3 = 4`) fails viability
while faster turnaround `δ' = 2` (`1 + 2 = 3 < 4`) succeeds. -/
theorem exact_diagnosis_late_vs_in_time_witness :
    let detect : DrainState → Bool := fun s => match s with | .healthy => false | .hiddenDrain => true
    let Rec : Nat → Prop := fun k => 2 ≤ 5 - k
    (detect DrainState.healthy ≠ detect DrainState.hiddenDrain) ∧
    ¬ Rec (1 + 3) ∧
    Rec (1 + 2) := by
  have hAnti : Becoming.AntitoneNat (fun k => 2 ≤ 5 - k) :=
    Becoming.monotone_reserve_antitone (Nat.zero_lt_succ 1) (by decide) (fun _ _ h => h)
  have hCut : Becoming.CutAt (fun k => 2 ≤ 5 - k) 4 :=
    ⟨by decide, fun n hn => match n with
      | 0 => by decide
      | 1 => by decide
      | 2 => by decide
      | 3 => by decide
      | k + 4 => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 k) hn)⟩
  have hBound := feasibility_boundary_diagnosis_vs_turnaround
    (t := 1) (δ := 3) (t' := 1) (δ' := 2) hAnti hCut (by decide) (by decide)
  exact ⟨fun h => Bool.noConfusion h, hBound.1, hBound.2⟩

/-- **Closed-Capture Timing Contrast (`Becoming.ClosedCapture.Thinned`):**
With identical readers and unit-step loss, reading the loss early (`inTime`, `N = 0`) turns the
captured share down at step `3`, whereas reading the same loss late (`late`, `N = 3`) leaves the
capture lock in place forever. -/
theorem closed_capture_inTime_vs_late_boundary (k : Nat) :
    (¬ Becoming.RuleCapture.CarrierCounts.order.le
        (Becoming.ClosedCapture.Thinned.inTime 2).1.1
        (Becoming.ClosedCapture.Thinned.inTime 3).1.1) ∧
    Becoming.RuleCapture.Locked Becoming.RuleCapture.CarrierCounts.order
      Becoming.RuleCapture.CarrierCounts.favours
      (Becoming.ClosedCapture.Drawn.poolRead
        Becoming.RuleCapture.CarrierCounts.hi Becoming.RuleCapture.CarrierCounts.lo)
      ((Becoming.ClosedCapture.Thinned.late (3 + (1 + k))).1.1,
       (Becoming.ClosedCapture.Thinned.late (3 + (1 + k))).2) :=
  ⟨(Becoming.ClosedCapture.Thinned.inTime_turned k).2.2,
   (Becoming.ClosedCapture.Thinned.late_kept k).2.1⟩

/-- **Mediated-Return Latency Excess (`Becoming.DownstreamConcernAndMediatedReturn`):**
When mediated return latency exceeds `2 * reserve`, no adaptive mechanism preserves `1 ≤ d_t` across
both branch choices `θ ∈ {true, false}`. -/
theorem mediated_latency_excess_impossibility {S' Dist : Type}
    (S : Becoming.DownstreamConcernAndMediatedReturn.MediatedChainSpec)
    (M : Becoming.CausalConeDownstream.AdaptiveMech S' (Option Bool) Bool Dist)
    (δ : Nat → Dist)
    (hTooLate : 2 * S.reserve + 1 ≤
      Becoming.DownstreamConcernAndMediatedReturn.mediatedLatency S + 1) :
    ¬ ((∀ t, 1 ≤ (Becoming.CausalConeDownstream.coneOrbit
          (Becoming.CausalConeDownstream.delayedSignalExt
            (Becoming.DownstreamConcernAndMediatedReturn.mediatedLatency S) true)
          M δ 0 (S.reserve + 1) t).d) ∧
       (∀ t, 1 ≤ (Becoming.CausalConeDownstream.coneOrbit
          (Becoming.CausalConeDownstream.delayedSignalExt
            (Becoming.DownstreamConcernAndMediatedReturn.mediatedLatency S) false)
          M δ 0 (S.reserve + 1) t).d)) :=
  Becoming.DownstreamConcernAndMediatedReturn.mediated_chain_impossible_of_gt_two_h S M δ hTooLate

/-! ## 3. Is–Ought Boundary & `L4` Bifurcation (`用—好坏 ⊭ 生—善恶`, `智 ⊭ 仁`) -/

/-- **Firewall 2 (`l4_not_entails_towardLife`, `智 ⊭ 仁`):**
Full `L4` structural capability (`MeetsL4`) is parameter-independent of `Orientation` and never
entails `Orientation.towardLife` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`), witnessed by
`reflectiveSymbiosisSystem.toVitalityProfile`. -/
theorem l4_not_entails_towardLife :
    ¬ (∀ (v : VitalityProfile) (o : Orientation), MeetsL4 v → o = Orientation.towardLife) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (D := VitalityProfile) (V := Orientation)
    (law := fun v (_ : Orientation) => MeetsL4 v)
    (Becoming.Kernel.Modal.paramIndep_of_dynamics MeetsL4)
    (Target := fun o => o = Orientation.towardLife)
    (d := reflectiveSymbiosisSystem.toVitalityProfile) (v := Orientation.towardLife)
    (v₀ := Orientation.againstLife)
    reflectiveSymbiosisSystem_l4
    (fun hEq => Orientation.noConfusion hEq)

/-- **Disembodied AI Bifurcation (`a2_not_entails_towardLife`):**
Reflective software agency (`MeetsA2` without native `MeetsL2`, witnessed by
`softwareAgentSystem.toVitalityProfile`) likewise never entails `Orientation.towardLife`. -/
theorem a2_not_entails_towardLife :
    ¬ (∀ (v : VitalityProfile) (o : Orientation), MeetsA2 v → o = Orientation.towardLife) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (D := VitalityProfile) (V := Orientation)
    (law := fun v (_ : Orientation) => MeetsA2 v)
    (Becoming.Kernel.Modal.paramIndep_of_dynamics MeetsA2)
    (Target := fun o => o = Orientation.towardLife)
    (d := softwareAgentSystem.toVitalityProfile) (v := Orientation.towardLife)
    (v₀ := Orientation.againstLife)
    softwareAgentSystem_a2
    (fun hEq => Orientation.noConfusion hEq)

/-- **Clear-Eyed One-Way Drain Witness (`l4_admits_clearEyed_one_way_drain`):**
An `L4`-capable agent (`extractorL4System.toVitalityProfile`) with an exact detector separating
`DrainState.healthy` from `DrainState.hiddenDrain` can still hold `Orientation.againstLife`
(`智 ⊭ 仁`). -/
theorem l4_admits_clearEyed_one_way_drain :
    ∃ (v : VitalityProfile) (detect : DrainState → Bool) (o : Orientation),
      MeetsL4 v ∧
      (detect DrainState.healthy ≠ detect DrainState.hiddenDrain) ∧
      o = Orientation.againstLife :=
  ⟨extractorL4System.toVitalityProfile,
   (fun s => match s with | .healthy => false | .hiddenDrain => true),
   Orientation.againstLife,
   extractorL4System_l4,
   fun h => Bool.noConfusion h,
   rfl⟩

/-- **`DynSystem`-level `L4` Non-Entailment (`dynL4_not_entails_towardLife`):**
At the full `DynSystem` level, `D.L4` is parameter-independent of `Orientation` and never entails
`Orientation.towardLife` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem dynL4_not_entails_towardLife :
    ¬ (∀ (D : DynSystem) (o : Orientation), D.L4 → o = Orientation.towardLife) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (D := DynSystem) (V := Orientation)
    (law := fun D (_ : Orientation) => D.L4)
    (Becoming.Kernel.Modal.paramIndep_of_dynamics DynSystem.L4)
    (Target := fun o => o = Orientation.towardLife)
    (d := toDynSystem reflectiveSymbiosisSystem)
    (v := Orientation.towardLife) (v₀ := Orientation.againstLife)
    reflectiveSymbiosisSystem_l4
    (fun hEq => Orientation.noConfusion hEq)

/-- **`DynSystem`-level `A2` Non-Entailment (`dynA2_not_entails_towardLife`):**
At the full `DynSystem` level, `D.A2` (witnessed by `softwareAgentSystem`) never entails
`Orientation.towardLife`. -/
theorem dynA2_not_entails_towardLife :
    ¬ (∀ (D : DynSystem) (o : Orientation), D.A2 → o = Orientation.towardLife) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (D := DynSystem) (V := Orientation)
    (law := fun D (_ : Orientation) => D.A2)
    (Becoming.Kernel.Modal.paramIndep_of_dynamics DynSystem.A2)
    (Target := fun o => o = Orientation.towardLife)
    (d := toDynSystem softwareAgentSystem)
    (v := Orientation.towardLife) (v₀ := Orientation.againstLife)
    softwareAgentSystem_a2
    (fun hEq => Orientation.noConfusion hEq)

/-- **`DynSystem`-level Clear-Eyed Extractor Witness (`dynL4_admits_clearEyed_extractor_witness`):**
A `DynSystem` satisfying `D.L4` whose refined readout separates coarse-merged states (`s₁`, `s₂`)
can still hold `Orientation.againstLife` (`ParamIndep.admits_rival`). -/
theorem dynL4_admits_clearEyed_extractor_witness :
    ∃ (D : DynSystem) (s₁ s₂ : D.St) (o : Orientation),
      D.L4 ∧
      (D.sys.qCoarse s₁ = D.sys.qCoarse s₂ ∧ D.sys.qFull s₁ ≠ D.sys.qFull s₂) ∧
      o = Orientation.againstLife :=
  let hAdmit :=
    (Becoming.Kernel.Modal.paramIndep_of_dynamics (V := Orientation) DynSystem.L4).admits_rival
      (Target := fun o => o = Orientation.towardLife)
      (d := toDynSystem extractorL4System) (v := Orientation.towardLife)
      (v₀ := Orientation.againstLife)
      extractorL4System_l4 (fun hEq => Orientation.noConfusion hEq)
  ⟨toDynSystem extractorL4System, AgentState.nominal, AgentState.hiddenDrain,
   Orientation.againstLife,
   hAdmit.1, ⟨rfl, fun h => AgentState.noConfusion h⟩, rfl⟩

/-! ## 4. Orthogonal Common Ground (`通 ⊭ 善`, `通 ⊭ 对`) & Reverse Breaks (`善 ⊭ 好/对/真`) -/

/-- Two-agent coordination profile pairing reflective capability profiles and shared legibility
codes (`codeA`, `codeB`, axis `公—通隔`) with an explicit `Becoming.Web` and `Becoming.Flow`
external substrate. -/
structure JointAgentPair : Type where
  agentA : VitalityProfile
  agentB : VitalityProfile
  codeA : Bool
  codeB : Bool
  extWeb : Becoming.Web Bool (Sum Bool Nat)
  extFlow : Becoming.Flow Bool (Sum Bool Nat)

/-- Derived boolean indicator of whether the pair's flow gives positively to the external
condition `Sum.inr 0` at step `0`. -/
def JointAgentPair.extRenewed (p : JointAgentPair) : Bool :=
  Nat.blt 0 (p.extFlow.given 0 (Sum.inr 0))

/-- Exact shared legibility / mutual protocol agreement (`通`) between two agents. -/
def MutualAgreement (p : JointAgentPair) : Prop :=
  p.codeA = p.codeB

/-- **Collusive Extraction Witness (`通 ⊭ 善`):**
Two reflective agents (`MeetsA2`, projected from `softwareAgentSystem`) with exact shared agreement
(`MutualAgreement p`) never entail `Orientation.towardLife`
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem collusive_agreement_not_entails_towardLife :
    ¬ (∀ (p : JointAgentPair) (o : Orientation),
        MeetsA2 p.agentA ∧ MeetsA2 p.agentB ∧ MutualAgreement p → o = Orientation.towardLife) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (D := JointAgentPair) (V := Orientation)
    (law := fun p (_ : Orientation) => MeetsA2 p.agentA ∧ MeetsA2 p.agentB ∧ MutualAgreement p)
    (Becoming.Kernel.Modal.paramIndep_of_dynamics
      (fun p => MeetsA2 p.agentA ∧ MeetsA2 p.agentB ∧ MutualAgreement p))
    (Target := fun o => o = Orientation.towardLife)
    (d := ⟨softwareAgentSystem.toVitalityProfile, softwareAgentSystem.toVitalityProfile,
           true, true, extractorWeb, collusiveFlow⟩)
    (v := Orientation.towardLife) (v₀ := Orientation.againstLife)
    ⟨softwareAgentSystem_a2, softwareAgentSystem_a2, rfl⟩
    (fun hEq => Orientation.noConfusion hEq)

/-- **Consensus vs. Reality (`通 ⊭ 对`):**
Exact mutual agreement (`MutualAgreement p`) between reflective agents never entails empirical
external renewal (`p.extRenewed = true`). -/
theorem agreement_not_entails_external_renewal :
    ¬ (∀ p : JointAgentPair,
        MeetsA2 p.agentA ∧ MeetsA2 p.agentB ∧ MutualAgreement p → p.extRenewed = true) := by
  intro h
  have hEq : false = true :=
    h ⟨softwareAgentSystem.toVitalityProfile, softwareAgentSystem.toVitalityProfile,
       true, true, extractorWeb, collusiveFlow⟩
      ⟨softwareAgentSystem_a2, softwareAgentSystem_a2, rfl⟩
  exact Bool.noConfusion hEq

/-- Protocol-code pair for `DynSystem`-level mutual legibility checks. -/
structure DynPairAgreement : Type where
  codeA : Bool
  codeB : Bool

/-- Mutual protocol code equality (`通`). -/
def DynPairAgreement.agree (c : DynPairAgreement) : Prop :=
  c.codeA = c.codeB

/-- **`DynSystem`-level Collusive Consensus Non-Entailment (`通 ⊭ 对`):**
Protocol agreement `c.agree` paired with `D.A2` never entails open external feeding `D.OpenFlux`
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`, witnessed by `collusivePairSystem`). -/
theorem dynCollusive_not_entails_external_renewal :
    ¬ (∀ (c : DynPairAgreement) (D : DynSystem), c.agree → D.A2 → D.OpenFlux) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (D := DynPairAgreement) (V := DynSystem)
    (law := fun c (_ : DynSystem) => c.agree)
    (Becoming.Kernel.Modal.paramIndep_of_dynamics DynPairAgreement.agree)
    (Target := fun D => D.A2 → D.OpenFlux)
    (d := ⟨true, true⟩)
    (v := toDynSystem reflectiveSymbiosisSystem)
    (v₀ := toDynSystem collusivePairSystem)
    rfl
    (fun hImp => collusivePairSystem_not_openFlux (hImp collusivePairSystem_a2))

/-- **Reverse Break 1 (`善 ⊭ 好`):**
Holding `Orientation.towardLife` is parameter-independent of `VitalityProfile` and never entails
persistence or viability (`MeetsL0`, witnessed by `rockSystem` vs. `collapsedSystem`). -/
theorem towardLife_not_entails_viability :
    ¬ (∀ (o : Orientation) (v : VitalityProfile), o = Orientation.towardLife → MeetsL0 v) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (D := Orientation) (V := VitalityProfile)
    (law := fun o (_ : VitalityProfile) => o = Orientation.towardLife)
    (Becoming.Kernel.Modal.paramIndep_of_dynamics (fun o => o = Orientation.towardLife))
    (Target := MeetsL0)
    (d := Orientation.towardLife)
    (v := rockSystem.toVitalityProfile)
    (v₀ := collapsedSystem.toVitalityProfile)
    rfl collapsedSystem_not_l0

/-- **Reverse Break 2 (`善 ⊭ 真/对`):**
Holding `Orientation.towardLife` never entails unceasing recurrence (`ClassUnceasing`) on an
exhausted web `w₀` (`¬ ClassUnceasing w₀ cls s`). -/
theorem towardLife_not_entails_classUnceasing {F C S : Type}
    (cls : F → S) (s : S) (w₀ : Becoming.Web F C) (hDead : ¬ ClassUnceasing w₀ cls s) :
    ¬ (∀ (o : Orientation) (w : Becoming.Web F C),
        o = Orientation.towardLife → ClassUnceasing w cls s) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (D := Orientation) (V := Becoming.Web F C)
    (law := fun o (_ : Becoming.Web F C) => o = Orientation.towardLife)
    (Becoming.Kernel.Modal.paramIndep_of_dynamics (fun o => o = Orientation.towardLife))
    (Target := fun w => ClassUnceasing w cls s)
    (d := Orientation.towardLife) (v := w₀) (v₀ := w₀)
    rfl hDead

/-! ## 5. Bounded Local Agency vs. Unenclosed Cross-Scale Unfolding & External Orientation -/

/-- **Unenclosed Cross-Scale Unfolding (`local_family_never_exhausts_unfolding`):**
Along any open diagonal unfolding `U` (`Becoming.Kernel.Diagonal.Unfolds`), every local stage `n`
misses its own diagonal gap, misses every later gap `n + k`, and never sees any later stage collapse
back to stage `n`'s expressive scope. -/
theorem local_family_never_exhausts_unfolding
    {A B : Type} {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Becoming.Kernel.Diagonal.Unfolds same f φ)
    (moves : Becoming.Kernel.Diagonal.Moves same f) (n k : Nat) :
    (¬ Becoming.Kernel.Diagonal.Says same (φ n) (Becoming.Kernel.Diagonal.gap f (φ n))) ∧
    (¬ Becoming.Kernel.Diagonal.Says same (φ n) (Becoming.Kernel.Diagonal.gap f (φ (n + k)))) ∧
    (¬ ∀ g, Becoming.Kernel.Diagonal.Says same (φ (n + 1 + k)) g →
        Becoming.Kernel.Diagonal.Says same (φ n) g) :=
  ⟨U.incomplete moves n, U.gap_new moves n k, U.never_returns moves n k⟩

/-- **No Exhaustive Local Readout on Non-Trivial Domains (`no_complete_internal_readout_of_nontrivial_domain`):**
Whenever `B` contains two distinct values `b₀ ≠ b₁`, no self-indexed readout family `ψ : A → A → B`
can realize every function `A → B` under equality (`Becoming.Kernel.Diagonal.complete_iff_alike`). -/
theorem no_complete_internal_readout_of_nontrivial_domain
    {A B : Type} [DecidableEq B] (a₀ : A) {b₀ b₁ : B} (hDiff : b₀ ≠ b₁) :
    ¬ ∃ ψ : A → A → B, ∀ g, Becoming.Kernel.Diagonal.Says Eq ψ g :=
  fun hAll =>
    hDiff (((Becoming.Kernel.Diagonal.complete_iff_alike a₀ b₀).mp hAll) b₀ b₁)

/-- **Constructive Open-Unfolding Witness (`open_unfolding_constructive_witness`):**
`Becoming.Kernel.Diagonal.unfolding` constructively inhabits unenclosed unfolding at every stage `n`
and offset `k`. -/
theorem open_unfolding_constructive_witness (n k : Nat) :
    (¬ Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding n)
        (Becoming.Kernel.Diagonal.gap (fun b => !b) (Becoming.Kernel.Diagonal.unfolding n))) ∧
    (¬ ∀ g, Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding (n + 1 + k)) g →
        Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding n) g) :=
  let h := local_family_never_exhausts_unfolding
    Becoming.Kernel.Diagonal.unfolding_unfolds
    Becoming.Kernel.Diagonal.flip_moves n k
  ⟨h.1, h.2.2⟩

/-- Combined local profile and open-unfolding state representing the full dynamical nexus (`物↔子 · 动↔生 · 位↔命 · 灵↔神`)
without embedding normative orientation inside the dynamics. -/
structure OpenDynamicalNexus : Type where
  profile : VitalityProfile
  stage : Nat
  horizon : Nat

/-- Predicate witnessing that an `OpenDynamicalNexus` instantiates full `L4` capability alongside
unenclosed diagonal unfolding (`Becoming.Kernel.Diagonal.Unfolds`). -/
def HoldsOpenDynamicalNexus (d : OpenDynamicalNexus) : Prop :=
  MeetsL4 d.profile ∧
  Becoming.Kernel.Diagonal.Unfolds Eq (fun b => !b) Becoming.Kernel.Diagonal.unfolding

/-- **External Orientation Across Firewall 2 (`dynamical_nexus_with_unfolding_not_entails_towardLife`, `独 ⊭`):**
Even when full `L4` capability (witnessed by `reflectiveSymbiosisSystem.toVitalityProfile`) and
unenclosed diagonal unfolding both hold (`HoldsOpenDynamicalNexus`), they remain
parameter-independent of `Orientation` and never entail `Orientation.towardLife`. -/
theorem dynamical_nexus_with_unfolding_not_entails_towardLife :
    ¬ (∀ (d : OpenDynamicalNexus) (o : Orientation),
        HoldsOpenDynamicalNexus d → o = Orientation.towardLife) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (D := OpenDynamicalNexus) (V := Orientation)
    (law := fun d (_ : Orientation) => HoldsOpenDynamicalNexus d)
    (Becoming.Kernel.Modal.paramIndep_of_dynamics HoldsOpenDynamicalNexus)
    (Target := fun o => o = Orientation.towardLife)
    (d := ⟨reflectiveSymbiosisSystem.toVitalityProfile, 0, 0⟩)
    (v := Orientation.towardLife) (v₀ := Orientation.againstLife)
    ⟨reflectiveSymbiosisSystem_l4, Becoming.Kernel.Diagonal.unfolding_unfolds⟩
    (fun hEq => Orientation.noConfusion hEq)

/-! ## 6. Four Structural Laws of the 4×2 Dynamical Matrix & External Orientation -/

/-- **Law 1a (Left-Pole Lock or Drain Failure):**
Closed stagnation without replenishment terminates class recurrence
(`dissipation_ends_classUnceasing`), while purely internal coarse readout merges distinct world
states blindly (`l3_lossy_summary_blind`). -/
theorem left_pole_only_depletes_or_blinds
    {F C S St Q Act : Type} {W : Becoming.Web F C} {cls : F → S} {s : S}
    {cs : List C} {T : Nat}
    (hDepletes : W.Depletes cs fun t => ∃ f, W.Arises t f)
    (hStill : ∀ t, T ≤ t → W.Still cs t)
    (q : St → Q) {s₁ s₂ : St} (hMerged : q s₁ = q s₂) :
    (¬ ClassUnceasing W cls s) ∧
    (∀ policy : Q → Act, policy (q s₁) = policy (q s₂)) :=
  ⟨fun hCls => classUnceasing_needs_renewal hDepletes hCls T hStill,
   fun policy => l3_lossy_summary_blind q policy hMerged⟩

/-- **Law 1b (Bipolar Persistence: Renewal Necessary Under Depletion, Never Sufficient Alone):**
On any depleting web achieving `DiverseReinstantiation`, conditions cannot stay permanently still,
while conversely infinite condition rising alone never implies `ClassUnceasing` across arbitrary webs
(`Becoming.Tide.still`). -/
theorem bipolar_renewal_necessary_not_sufficient
    {F C S Ctx : Type} {W : Becoming.Web F C} {cls : F → S} {ctx : Nat → F → Ctx} {s : S}
    {cs : List C} (hDepletes : W.Depletes cs fun t => ∃ f, W.Arises t f)
    (hDiv : DiverseReinstantiation W cls ctx s) (T : Nat) :
    (¬ ∀ t, T ≤ t → W.Still cs t) ∧
    (¬ ∀ w : Becoming.Web Becoming.Tide.Formation Unit,
        (∀ N, ∃ t, N ≤ t ∧ w.Rises t ()) → ClassUnceasing w (fun _ => ()) ()) :=
  ⟨diverseReinstantiation_needs_renewal hDepletes hDiv T,
   fun hAll =>
     Witnesses.renewal_without_classUnceasing_witness.2.2
       (hAll Becoming.Tide.still Witnesses.renewal_without_classUnceasing_witness.2.1)⟩

/-- **Law 2 (Stratified Poset Non-Totality & Absence of Any Terminal Unfolding Stage):**
`SpectrumLe` is strictly a partial order rather than a linear ladder (`¬ ∀ u v, SpectrumLe u v ∨ SpectrumLe v u`),
and along any open diagonal unfolding `U` no stage `n` ever dominates all later stages `m`. -/
theorem stratified_poset_non_total_and_no_terminal_stage
    {A B : Type} {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Becoming.Kernel.Diagonal.Unfolds same f φ)
    (moves : Becoming.Kernel.Diagonal.Moves same f) :
    (¬ ∀ u v : VitalityProfile, SpectrumLe u v ∨ SpectrumLe v u) ∧
    (¬ ∃ n, ∀ m g, Becoming.Kernel.Diagonal.Says same (φ m) g →
        Becoming.Kernel.Diagonal.Says same (φ n) g) :=
  ⟨fun hTotal =>
     match l2_a2_poset_incomparable with
     | ⟨u, v, hNotUV, hNotVU⟩ =>
       match hTotal u v with
       | Or.inl hUV => hNotUV hUV
       | Or.inr hVU => hNotVU hVU,
   fun ⟨n, hDom⟩ =>
     U.never_returns moves n 0 (hDom (n + 1))⟩

/-- **Law 3 (Cross-Diagonal Non-Exhaustiveness of Finite Logs & Internal Readouts):**
Neither can any prefix-closed finite monitor certify both soundness and completeness for
`ClassUnceasing`, nor can any self-indexed readout family exhaust a non-trivial target domain. -/
theorem cross_diagonal_no_exhaustive_certification_or_readout
    {A B : Type} [DecidableEq B] (a₀ : A) {b₀ b₁ : B} (hDiff : b₀ ≠ b₁)
    (T : Nat) (cert : Becoming.Web Witnesses.PairCarrier Unit → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed (Witnesses.ActiveAgreeUpTo T) cert) :
    (¬ ((∀ w, ClassUnceasing w (fun _ => ()) () → cert w) ∧
        (∀ w, cert w → ClassUnceasing w (fun _ => ()) ()))) ∧
    (¬ ∃ ψ : A → A → B, ∀ g, Becoming.Kernel.Diagonal.Says Eq ψ g) :=
  ⟨(Witnesses.finite_prefix_cannot_certify_witness T cert hClosed).2,
   no_complete_internal_readout_of_nontrivial_domain a₀ hDiff⟩

/-- **Law 4 (External Orientation Asymmetry & Landscape Writeback Condition):**
The full `OpenDynamicalNexus` never entails `Orientation.towardLife` (`独 ⊭`), whereas any goal
condition ensuring `ClassUnceasing` must be refuted whenever conditions stay exhausted on `W`
(`conditional_stewardship_bridge`). -/
theorem external_orientation_asymmetry_and_writeback_law
    {F C S : Type} {W : Becoming.Web F C} {cls : F → S} {s : S}
    {cs : List C} {T : Nat}
    (hDepletes : W.Depletes cs fun t => ∃ f, W.Arises t f)
    (hStill : ∀ t, T ≤ t → W.Still cs t) :
    (¬ (∀ (d : OpenDynamicalNexus) (o : Orientation),
          HoldsOpenDynamicalNexus d → o = Orientation.towardLife)) ∧
    (∀ Goal : Becoming.Web F C → Prop,
        (∀ w, Goal w → ClassUnceasing w cls s) → ¬ Goal W) :=
  ⟨dynamical_nexus_with_unfolding_not_entails_towardLife,
   fun _ hGoal => conditional_stewardship_bridge (hGoal W) hDepletes hStill⟩

/-! ## 7. Grand Unification: Bipolar Persistence Welded to the GenerativeViability Two-Wall Cone -/

/-- Two-wall cone feasibility on partition `O` against reserve `R`:
`floor + worstTotalBurden(O) ≤ R` (`GenerativeViability.Core.worstTotalBurden`). -/
def BipolarConeFeasible {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (R : Nat) : Prop :=
  Becoming.EndogenousHeadroomDP.ExtLe
    (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor)
      (GenerativeViability.Core.worstTotalBurden xs acts P.stepDebit ifaceDraw O))
    (.fin R)

/-- **Left Wall (Coarse Blindness & Reserve Drain):**
Partition `O` merges conflicting states so worst-case action headroom `V_O(b)` exceeds `R - floor`. -/
def LeftWallBreached {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) (xs : List X) (acts : List Act)
    (O : GenerativeViability.Core.Partition X) (R : Nat) : Prop :=
  ∃ x, x ∈ xs ∧ GenerativeViability.Core.ExtLt (.fin R)
    (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor)
      (GenerativeViability.Core.fiberHeadroom xs acts P.stepDebit O (O.obs x)))

/-- **Right Wall (Interface Exhaustion):**
Over-refined interface upkeep `ifaceDraw O` alone breaches `R - floor`. -/
def RightWallBreached {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act)
    (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (R : Nat) : Prop :=
  R < P.floor + ifaceDraw O

/-- Coupled bipolar web induced by plant `P`, partition `O`, and reserve trajectory `res`:
each member carrier `x ∈ xs` is realized at parity phase `isEvenNat t = b` iff its `O`-fiber is
feasible under reserve `res t`. -/
def bipolarConeWeb {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (res : Nat → Nat) :
    Becoming.Web (X × Bool) Unit where
  level t _ := res t
  active t xb :=
    xb.1 ∈ xs ∧ Witnesses.isEvenNat t = xb.2 ∧
    GenerativeViability.Core.FiberViable P xs acts ifaceDraw (fun _ => res t) O (O.obs xb.1)
  requires _ _ _ := True
  need _ _ _ := P.floor
  draws _ _ _ := False

theorem extAdd_fin_le_fst {k R : Nat} :
    ∀ u : Becoming.EndogenousHeadroomDP.ExtNat,
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k) u) (.fin R) →
      k ≤ R
  | .inf, h => Bool.noConfusion h
  | .fin n, h =>
    Nat.le_trans (Nat.le_add_right k n) ((Becoming.CoreHelpers.natBle_true_iff (k + n) R).mp h)

theorem extAdd_extMax_le {k R : Nat} :
    ∀ u v : Becoming.EndogenousHeadroomDP.ExtNat,
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k) u) (.fin R) →
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k) v) (.fin R) →
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
          (Becoming.EndogenousHeadroomDP.extMax u v)) (.fin R)
  | .inf, _, hu, _ => Bool.noConfusion hu
  | _, .inf, _, hv => Bool.noConfusion hv
  | .fin a, .fin b, hu, hv => by
    dsimp only [Becoming.EndogenousHeadroomDP.extMax]
    cases Becoming.EndogenousHeadroomDP.extLe (.fin a) (.fin b) with
    | true => exact hv
    | false => exact hu

theorem extAdd_foldExtMax_le_of_all {α : Type} {k R : Nat} (hk : k ≤ R)
    (f : α → Becoming.EndogenousHeadroomDP.ExtNat) :
    ∀ {l : List α},
      (∀ x, x ∈ l →
        Becoming.EndogenousHeadroomDP.ExtLe
          (Becoming.EndogenousHeadroomDP.extAdd (.fin k) (f x)) (.fin R)) →
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
          (Becoming.EndogenousHeadroomDP.foldExtMax l f)) (.fin R)
  | [], _ =>
    Eq.subst (motive := fun n => Becoming.EndogenousHeadroomDP.ExtLe (.fin n) (.fin R))
      (Nat.add_zero k).symm ((Becoming.CoreHelpers.natBle_true_iff k R).mpr hk)
  | a :: rest, hAll =>
    extAdd_extMax_le (f a) (Becoming.EndogenousHeadroomDP.foldExtMax rest f)
      (hAll a (.head _))
      (extAdd_foldExtMax_le_of_all hk f fun x hx => hAll x (.tail a hx))

theorem extAdd_foldExtMax_le_iff_of_ne {α : Type} {k R : Nat}
    (f : α → Becoming.EndogenousHeadroomDP.ExtNat) {l : List α} (hNe : l ≠ []) :
    Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
          (Becoming.EndogenousHeadroomDP.foldExtMax l f)) (.fin R) ↔
      ∀ x, x ∈ l →
        Becoming.EndogenousHeadroomDP.ExtLe
          (Becoming.EndogenousHeadroomDP.extAdd (.fin k) (f x)) (.fin R) :=
  ⟨fun hAll x hx =>
    Becoming.EndogenousHeadroomDP.extLe_trans
      (GenerativeViability.Core.extAdd_mono
        (Becoming.EndogenousHeadroomDP.extLe_refl (.fin k))
        (Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem (x := x) hx))
      hAll,
   match l, hNe with
   | [], hEmpty => fun _ => absurd rfl hEmpty
   | a :: _, _ => fun hAll =>
     extAdd_foldExtMax_le_of_all (extAdd_fin_le_fst (f a) (hAll a (.head _))) f hAll⟩

theorem extAdd_extAdd_extMax_le {k m R : Nat} :
    ∀ u v : Becoming.EndogenousHeadroomDP.ExtNat,
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
          (Becoming.EndogenousHeadroomDP.extAdd u (.fin m))) (.fin R) →
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
          (Becoming.EndogenousHeadroomDP.extAdd v (.fin m))) (.fin R) →
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
          (Becoming.EndogenousHeadroomDP.extAdd
            (Becoming.EndogenousHeadroomDP.extMax u v) (.fin m))) (.fin R)
  | .inf, _, hu, _ => Bool.noConfusion hu
  | _, .inf, _, hv => Bool.noConfusion hv
  | .fin a, .fin b, hu, hv => by
    dsimp only [Becoming.EndogenousHeadroomDP.extMax]
    cases Becoming.EndogenousHeadroomDP.extLe (.fin a) (.fin b) with
    | true => exact hv
    | false => exact hu

theorem extAdd_extAdd_foldExtMax_le_of_all {α : Type} {k m R : Nat} (hkm : k + m ≤ R)
    (f : α → Becoming.EndogenousHeadroomDP.ExtNat) :
    ∀ {l : List α},
      (∀ x, x ∈ l →
        Becoming.EndogenousHeadroomDP.ExtLe
          (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
            (Becoming.EndogenousHeadroomDP.extAdd (f x) (.fin m))) (.fin R)) →
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
          (Becoming.EndogenousHeadroomDP.extAdd
            (Becoming.EndogenousHeadroomDP.foldExtMax l f) (.fin m))) (.fin R)
  | [], _ =>
    Eq.subst (motive := fun n => Becoming.EndogenousHeadroomDP.ExtLe (.fin n) (.fin R))
      (congrArg (fun z => k + z) (Nat.zero_add m).symm)
      ((Becoming.CoreHelpers.natBle_true_iff (k + m) R).mpr hkm)
  | a :: rest, hAll =>
    extAdd_extAdd_extMax_le (f a) (Becoming.EndogenousHeadroomDP.foldExtMax rest f)
      (hAll a (.head _))
      (extAdd_extAdd_foldExtMax_le_of_all hkm f fun x hx => hAll x (.tail a hx))

theorem extAdd_extAdd_fin_le_fst {k m R : Nat} :
    ∀ u : Becoming.EndogenousHeadroomDP.ExtNat,
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
          (Becoming.EndogenousHeadroomDP.extAdd u (.fin m))) (.fin R) →
      k + m ≤ R
  | .inf, h => Bool.noConfusion h
  | .fin n, h =>
    have hLe : k + (n + m) ≤ R := (Becoming.CoreHelpers.natBle_true_iff (k + (n + m)) R).mp h
    have hMon : k + m ≤ k + (n + m) := Nat.add_le_add_left (Nat.le_add_left m n) k
    Nat.le_trans hMon hLe

theorem extAdd_extAdd_foldExtMax_le_iff_of_ne {α : Type} {k m R : Nat}
    (f : α → Becoming.EndogenousHeadroomDP.ExtNat) {l : List α} (hNe : l ≠ []) :
    Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
          (Becoming.EndogenousHeadroomDP.extAdd
            (Becoming.EndogenousHeadroomDP.foldExtMax l f) (.fin m))) (.fin R) ↔
      ∀ x, x ∈ l →
        Becoming.EndogenousHeadroomDP.ExtLe
          (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
            (Becoming.EndogenousHeadroomDP.extAdd (f x) (.fin m))) (.fin R) :=
  ⟨fun hAll x hx =>
    Becoming.EndogenousHeadroomDP.extLe_trans
      (GenerativeViability.Core.extAdd_mono
        (Becoming.EndogenousHeadroomDP.extLe_refl (.fin k))
        (GenerativeViability.Core.extAdd_mono
          (Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem (x := x) hx)
          (Becoming.EndogenousHeadroomDP.extLe_refl (.fin m))))
      hAll,
   match l, hNe with
   | [], hEmpty => fun _ => absurd rfl hEmpty
   | a :: _, _ => fun hAll =>
     extAdd_extAdd_foldExtMax_le_of_all (extAdd_extAdd_fin_le_fst (f a) (hAll a (.head _))) f hAll⟩

theorem extAdd_extAdd_extMin_le_iff {k m R : Nat} :
    ∀ u v : Becoming.EndogenousHeadroomDP.ExtNat,
      Becoming.EndogenousHeadroomDP.ExtLe
          (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
            (Becoming.EndogenousHeadroomDP.extAdd
              (Becoming.EndogenousHeadroomDP.extMin u v) (.fin m))) (.fin R) ↔
        (Becoming.EndogenousHeadroomDP.ExtLe
            (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
              (Becoming.EndogenousHeadroomDP.extAdd u (.fin m))) (.fin R) ∨
         Becoming.EndogenousHeadroomDP.ExtLe
            (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
              (Becoming.EndogenousHeadroomDP.extAdd v (.fin m))) (.fin R))
  | .inf, .inf =>
    ⟨fun h => Bool.noConfusion h, fun h => h.elim (fun ha => Bool.noConfusion ha) (fun hb => Bool.noConfusion hb)⟩
  | .inf, .fin b =>
    ⟨fun h => Or.inr h, fun h => h.elim (fun ha => Bool.noConfusion ha) id⟩
  | .fin a, .inf =>
    ⟨fun h => Or.inl h, fun h => h.elim id (fun hb => Bool.noConfusion hb)⟩
  | .fin a, .fin b => by
    dsimp only [Becoming.EndogenousHeadroomDP.extMin]
    cases hCmp : Becoming.EndogenousHeadroomDP.extLe (.fin a) (.fin b) with
    | true =>
      have hab : a ≤ b := (Becoming.CoreHelpers.natBle_true_iff a b).mp hCmp
      refine ⟨fun ha => Or.inl ha, fun h => h.elim id fun hb => ?_⟩
      have hbNat : k + (b + m) ≤ R := (Becoming.CoreHelpers.natBle_true_iff (k + (b + m)) R).mp hb
      have hMon : k + (a + m) ≤ k + (b + m) :=
        Nat.add_le_add_left (Nat.add_le_add_right hab m) k
      exact (Becoming.CoreHelpers.natBle_true_iff (k + (a + m)) R).mpr (Nat.le_trans hMon hbNat)
    | false =>
      have hba : b ≤ a :=
        Nat.le_of_lt (Nat.lt_of_not_ge fun hab =>
          Bool.noConfusion (((Becoming.CoreHelpers.natBle_true_iff a b).mpr hab).symm.trans hCmp))
      refine ⟨fun hb => Or.inr hb, fun h => h.elim (fun ha => ?_) id⟩
      have haNat : k + (a + m) ≤ R := (Becoming.CoreHelpers.natBle_true_iff (k + (a + m)) R).mp ha
      have hMon : k + (b + m) ≤ k + (a + m) :=
        Nat.add_le_add_left (Nat.add_le_add_right hba m) k
      exact (Becoming.CoreHelpers.natBle_true_iff (k + (b + m)) R).mpr (Nat.le_trans hMon haNat)

theorem extAdd_extAdd_foldExtMin_le_iff {α : Type} {k m R : Nat}
    (g : α → Becoming.EndogenousHeadroomDP.ExtNat) :
    ∀ acts : List α,
      Becoming.EndogenousHeadroomDP.ExtLe
          (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
            (Becoming.EndogenousHeadroomDP.extAdd
              (Becoming.EndogenousHeadroomDP.foldExtMin acts g) (.fin m))) (.fin R) ↔
        ∃ a, a ∈ acts ∧
          Becoming.EndogenousHeadroomDP.ExtLe
            (Becoming.EndogenousHeadroomDP.extAdd (.fin k)
              (Becoming.EndogenousHeadroomDP.extAdd (g a) (.fin m))) (.fin R)
  | [] =>
    ⟨fun h => Bool.noConfusion h,
     fun ⟨_, ha, _⟩ => absurd ha Becoming.ListTests.not_mem_nil⟩
  | a :: rest =>
    let ih := extAdd_extAdd_foldExtMin_le_iff g rest
    ⟨fun h =>
       match (extAdd_extAdd_extMin_le_iff (g a) (Becoming.EndogenousHeadroomDP.foldExtMin rest g)).mp h with
       | Or.inl ha => ⟨a, .head _, ha⟩
       | Or.inr hr =>
         match ih.mp hr with
         | ⟨b, hbMem, hbLe⟩ => ⟨b, .tail a hbMem, hbLe⟩,
     fun ⟨b, hbMem, hbLe⟩ =>
       (extAdd_extAdd_extMin_le_iff (g a) (Becoming.EndogenousHeadroomDP.foldExtMin rest g)).mpr
         (match hbMem with
          | .head _ => Or.inl hbLe
          | .tail _ hm => Or.inr (ih.mpr ⟨b, hm, hbLe⟩))⟩

theorem extAdd_stepDebit_le_iff {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) (y : X) (a : Act) (m R : Nat) :
    Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor)
          (Becoming.EndogenousHeadroomDP.extAdd (P.stepDebit y a) (.fin m))) (.fin R) ↔
      P.infeasible y a = false ∧ P.floor + P.stepDraw y a + m ≤ R := by
  dsimp only [GenerativeViability.Core.Plant.stepDebit]
  cases hInf : P.infeasible y a with
  | true =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨hEq, _⟩ => Bool.noConfusion hEq⟩
  | false =>
    have hAssoc : P.floor + (P.stepDraw y a + m) = P.floor + P.stepDraw y a + m :=
      (Nat.add_assoc P.floor (P.stepDraw y a) m).symm
    exact ⟨fun h => ⟨rfl, Eq.subst (motive := fun n => n ≤ R) hAssoc
        ((Becoming.CoreHelpers.natBle_true_iff _ _).mp h)⟩,
     fun ⟨_, hLe⟩ => (Becoming.CoreHelpers.natBle_true_iff _ _).mpr
        (Eq.subst (motive := fun n => n ≤ R) hAssoc.symm hLe)⟩

/-- **Unified Cone–Fiber Equivalence (`bipolarConeFeasible_iff_all_fibers_viable`):**
Two-wall cone feasibility on non-empty `xs` holds if and only if every `x ∈ xs` has an admissible
safe action keeping every member of its `O`-fiber feasible under reserve `R`. -/
theorem bipolarConeFeasible_iff_all_fibers_viable {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (R : Nat) :
    BipolarConeFeasible P xs acts ifaceDraw O R ↔
      ∀ x, x ∈ xs → GenerativeViability.Core.FiberViable P xs acts ifaceDraw (fun _ => R) O (O.obs x) := by
  unfold BipolarConeFeasible GenerativeViability.Core.worstTotalBurden GenerativeViability.Core.totalBurden
  refine Iff.trans (extAdd_foldExtMax_le_iff_of_ne _ hNe) ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have hFibNe : GenerativeViability.Core.fiber xs O (O.obs x) ≠ [] :=
      fun hEmp => Becoming.ListTests.not_mem_nil
        (Eq.subst (motive := fun l => x ∈ l) hEmp (GenerativeViability.Core.mem_fiber_iff.mpr ⟨hx, rfl⟩))
    have hMin := Eq.subst
      (motive := fun v => Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor)
          (Becoming.EndogenousHeadroomDP.extAdd v (.fin (ifaceDraw O)))) (.fin R))
      (GenerativeViability.Core.fiberHeadroom_eq_foldExtMin xs acts P.stepDebit O (O.obs x))
      (h x hx)
    obtain ⟨a, haMem, haMax⟩ :=
      (extAdd_extAdd_foldExtMin_le_iff
        (fun act => Becoming.EndogenousHeadroomDP.foldExtMax
          (GenerativeViability.Core.fiber xs O (O.obs x)) (fun y => P.stepDebit y act))
        acts).mp hMin
    have haAll := (extAdd_extAdd_foldExtMax_le_iff_of_ne (fun y => P.stepDebit y a) hFibNe).mp haMax
    exact ⟨a, haMem, fun y hy => (extAdd_stepDebit_le_iff P y a (ifaceDraw O) R).mp (haAll y hy)⟩
  · have hFibNe : GenerativeViability.Core.fiber xs O (O.obs x) ≠ [] :=
      fun hEmp => Becoming.ListTests.not_mem_nil
        (Eq.subst (motive := fun l => x ∈ l) hEmp (GenerativeViability.Core.mem_fiber_iff.mpr ⟨hx, rfl⟩))
    obtain ⟨a, haMem, haFib⟩ := h x hx
    have haAll : ∀ y, y ∈ GenerativeViability.Core.fiber xs O (O.obs x) →
        Becoming.EndogenousHeadroomDP.ExtLe
          (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor)
            (Becoming.EndogenousHeadroomDP.extAdd (P.stepDebit y a) (.fin (ifaceDraw O)))) (.fin R) :=
      fun y hy => (extAdd_stepDebit_le_iff P y a (ifaceDraw O) R).mpr (haFib y hy)
    have haMax := (extAdd_extAdd_foldExtMax_le_iff_of_ne (fun y => P.stepDebit y a) hFibNe).mpr haAll
    have hMin :=
      (extAdd_extAdd_foldExtMin_le_iff
        (fun act => Becoming.EndogenousHeadroomDP.foldExtMax
          (GenerativeViability.Core.fiber xs O (O.obs x)) (fun y => P.stepDebit y act))
        acts).mpr ⟨a, haMem, haMax⟩
    exact Eq.subst
      (motive := fun v => Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor)
          (Becoming.EndogenousHeadroomDP.extAdd v (.fin (ifaceDraw O)))) (.fin R))
      (GenerativeViability.Core.fiberHeadroom_eq_foldExtMin xs acts P.stepDebit O (O.obs x)).symm
      hMin

/-- **Exact Reserve Threshold Boundary (`bipolarCone_exact_reserve_threshold_iff`):**
When the worst total burden on `O` is `.fin B`, all-fiber viability holds if and only if
`P.floor + B ≤ R`. -/
theorem bipolarCone_exact_reserve_threshold_iff {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) {B : Nat} (R : Nat)
    (hBurden : GenerativeViability.Core.worstTotalBurden xs acts P.stepDebit ifaceDraw O = .fin B) :
    (∀ x, x ∈ xs → GenerativeViability.Core.FiberViable P xs acts ifaceDraw (fun _ => R) O (O.obs x)) ↔
      P.floor + B ≤ R :=
  Iff.trans
    (bipolarConeFeasible_iff_all_fibers_viable P hNe acts ifaceDraw O R).symm
    (Eq.subst
      (motive := fun w => Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor) w) (.fin R) ↔ P.floor + B ≤ R)
      hBurden.symm (Becoming.CoreHelpers.natBle_true_iff (P.floor + B) R))

/-- **Two-Wall Mutual Exclusion (`bipolarConeFeasible_excludes_both_walls`):**
Cone feasibility excludes both the coarse left wall (fiber blindness) and the fine right wall
(interface exhaustion). -/
theorem bipolarConeFeasible_excludes_both_walls {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (R : Nat)
    (hCone : BipolarConeFeasible P xs acts ifaceDraw O R) :
    ¬ LeftWallBreached P xs acts O R ∧ ¬ RightWallBreached P ifaceDraw O R := by
  refine ⟨?_, ?_⟩
  · intro ⟨x, hx, hLt⟩
    have hMax : Becoming.EndogenousHeadroomDP.ExtLe
        (GenerativeViability.Core.totalBurden xs acts P.stepDebit ifaceDraw O (O.obs x))
        (GenerativeViability.Core.worstTotalBurden xs acts P.stepDebit ifaceDraw O) :=
      Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
        (f := fun y => GenerativeViability.Core.totalBurden xs acts P.stepDebit ifaceDraw O (O.obs y)) hx
    have hTotalViable : Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor)
          (GenerativeViability.Core.totalBurden xs acts P.stepDebit ifaceDraw O (O.obs x))) (.fin R) :=
      Becoming.EndogenousHeadroomDP.extLe_trans
        (GenerativeViability.Core.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin P.floor)) hMax)
        hCone
    have hHeadViable : Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor)
          (GenerativeViability.Core.fiberHeadroom xs acts P.stepDebit O (O.obs x))) (.fin R) :=
      Becoming.EndogenousHeadroomDP.extLe_trans
        (GenerativeViability.Core.extAdd_mono
          (Becoming.EndogenousHeadroomDP.extLe_refl (.fin P.floor))
          (GenerativeViability.Core.extLe_add_right _ (ifaceDraw O)))
        hTotalViable
    exact GenerativeViability.Core.extLt_not_le hLt hHeadViable
  · intro hRight
    match xs, hNe with
    | [], hEmpty => exact absurd rfl hEmpty
    | x :: rest, _ =>
      have hx : x ∈ x :: rest := .head _
      have hMax : Becoming.EndogenousHeadroomDP.ExtLe
          (GenerativeViability.Core.totalBurden (x :: rest) acts P.stepDebit ifaceDraw O (O.obs x))
          (GenerativeViability.Core.worstTotalBurden (x :: rest) acts P.stepDebit ifaceDraw O) :=
        Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
          (f := fun y => GenerativeViability.Core.totalBurden (x :: rest) acts P.stepDebit ifaceDraw O (O.obs y)) hx
      have hTotalViable : Becoming.EndogenousHeadroomDP.ExtLe
          (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor)
            (GenerativeViability.Core.totalBurden (x :: rest) acts P.stepDebit ifaceDraw O (O.obs x))) (.fin R) :=
        Becoming.EndogenousHeadroomDP.extLe_trans
          (GenerativeViability.Core.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin P.floor)) hMax)
          hCone
      have hGeIface : Becoming.EndogenousHeadroomDP.ExtLe
          (.fin (P.floor + ifaceDraw O))
          (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor)
            (GenerativeViability.Core.totalBurden (x :: rest) acts P.stepDebit ifaceDraw O (O.obs x))) := by
        dsimp only [GenerativeViability.Core.totalBurden]
        exact Eq.subst
          (motive := fun z => Becoming.EndogenousHeadroomDP.ExtLe z
            (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor)
              (Becoming.EndogenousHeadroomDP.extAdd
                (GenerativeViability.Core.fiberHeadroom (x :: rest) acts P.stepDebit O (O.obs x))
                (.fin (ifaceDraw O)))))
          rfl
          (Eq.subst
            (motive := fun z => Becoming.EndogenousHeadroomDP.ExtLe
              (Becoming.EndogenousHeadroomDP.extAdd (.fin P.floor) (.fin (ifaceDraw O))) z)
            (GenerativeViability.Core.extAdd_assoc (.fin P.floor) _ (.fin (ifaceDraw O)))
            (GenerativeViability.Core.extAdd_mono
              (GenerativeViability.Core.extLe_add_left P.floor _)
              (Becoming.EndogenousHeadroomDP.extLe_refl (.fin (ifaceDraw O)))))
      have hLe : P.floor + ifaceDraw O ≤ R :=
        (Becoming.CoreHelpers.natBle_true_iff _ _).mp
          (Becoming.EndogenousHeadroomDP.extLe_trans hGeIface hTotalViable)
      exact Nat.not_le_of_lt hRight hLe

/-- **Crown Jewel Mother Theorem (`bipolarConeWeb_all_diverse_iff_cone_feasible`):**
Every member carrier `x ∈ xs` achieves `DiverseReinstantiation` on `bipolarConeWeb P xs acts ifaceDraw O (fun _ => R)`
if and only if `(P, O, R)` satisfies the two-wall `GenerativeViability` feasibility cone
`BipolarConeFeasible P xs acts ifaceDraw O R`. -/
theorem bipolarConeWeb_all_diverse_iff_cone_feasible {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (R : Nat) :
    (∀ x, x ∈ xs →
        DiverseReinstantiation (bipolarConeWeb P xs acts ifaceDraw O (fun _ => R))
          Prod.fst (fun t _ => Witnesses.isEvenNat t) x) ↔
      BipolarConeFeasible P xs acts ifaceDraw O R :=
  ⟨fun hDiv => (bipolarConeFeasible_iff_all_fibers_viable P hNe acts ifaceDraw O R).mpr
     (fun x hx =>
       match hDiv x hx 0 with
       | ⟨_, _, _, _, _, _, hCls₁, _, ⟨_, hAct₁⟩, _, _⟩ =>
         Eq.subst
           (motive := fun y => GenerativeViability.Core.FiberViable P xs acts ifaceDraw (fun _ => R) O (O.obs y))
           hCls₁ hAct₁.2.2),
   fun hCone x hx N =>
     let hFib := (bipolarConeFeasible_iff_all_fibers_viable P hNe acts ifaceDraw O R).mp hCone x hx
     ⟨2 * N, 2 * N + 1, (x, false), (x, true),
       Nat.le_mul_of_pos_left N Nat.zero_lt_two,
       Nat.le_succ_of_le (Nat.le_mul_of_pos_left N Nat.zero_lt_two),
       rfl, rfl,
       ⟨fun hAct => Bool.noConfusion ((Witnesses.isEvenNat_two_mul N).symm.trans hAct.2.1),
        hx, Witnesses.isEvenNat_two_mul_add_one N, hFib⟩,
       ⟨fun hAct => Bool.noConfusion ((Witnesses.isEvenNat_two_mul_add_one N).symm.trans hAct.2.1),
        hx, Witnesses.isEvenNat_two_mul (N + 1), hFib⟩,
       fun hEq => Bool.noConfusion
         ((Witnesses.isEvenNat_two_mul N).symm.trans (hEq.trans (Witnesses.isEvenNat_two_mul_add_one N)))⟩⟩

/-- **Sweet-Spot Interior & Plural Recurrence (`bipolarCone_sweet_spot_interior_and_recurrence`):**
Directly joins `GenerativeViability.Core.boundary_sweet_spot_sandwich` with `bipolarConeWeb_all_diverse_iff_cone_feasible`:
whenever `O_coarse` hits the left wall and `O_fine` hits the right wall while `O_star` refines `O_coarse`
and stays feasible, `O_star` sits strictly in the interior `classCount O_coarse < classCount O_star < classCount O_fine`
and realizes `DiverseReinstantiation` for every carrier `x ∈ xs`. -/
theorem bipolarCone_sweet_spot_interior_and_recurrence {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (hIfaceMono : ∀ O₁ O₂, GenerativeViability.Core.classCount xs O₁ ≤ GenerativeViability.Core.classCount xs O₂ →
      ifaceDraw O₁ ≤ ifaceDraw O₂)
    (O_coarse O_star O_fine : GenerativeViability.Core.Partition X) (R : Nat)
    (hCoarse : LeftWallBreached P xs acts O_coarse R)
    (hFine : RightWallBreached P ifaceDraw O_fine R)
    (hStar : BipolarConeFeasible P xs acts ifaceDraw O_star R)
    (hRefCoarse : GenerativeViability.Core.Refines xs O_star O_coarse) :
    (GenerativeViability.Core.classCount xs O_coarse < GenerativeViability.Core.classCount xs O_star ∧
     GenerativeViability.Core.classCount xs O_star < GenerativeViability.Core.classCount xs O_fine) ∧
    (∀ x, x ∈ xs →
      DiverseReinstantiation (bipolarConeWeb P xs acts ifaceDraw O_star (fun _ => R))
        Prod.fst (fun t _ => Witnesses.isEvenNat t) x) :=
  let hSw := GenerativeViability.Core.boundary_sweet_spot_sandwich xs hNe acts P.stepDebit ifaceDraw
    hIfaceMono O_coarse O_star O_fine P.floor R hCoarse hFine hStar hRefCoarse
  ⟨hSw.2.2, (bipolarConeWeb_all_diverse_iff_cone_feasible P hNe acts ifaceDraw O_star R).mpr hStar⟩

/-- **Wall-Impossibility Corollary (`bipolarCone_either_wall_breaks_all_carrier_recurrence`):**
For any partition `O` hitting either the coarse left wall or the fine right wall, all-carrier
`DiverseReinstantiation` on `bipolarConeWeb` fails. -/
theorem bipolarCone_either_wall_breaks_all_carrier_recurrence {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (R : Nat)
    (hWall : LeftWallBreached P xs acts O R ∨ RightWallBreached P ifaceDraw O R) :
    ¬ (∀ x, x ∈ xs →
        DiverseReinstantiation (bipolarConeWeb P xs acts ifaceDraw O (fun _ => R))
          Prod.fst (fun t _ => Witnesses.isEvenNat t) x) :=
  fun hAll =>
    let hCone := (bipolarConeWeb_all_diverse_iff_cone_feasible P hNe acts ifaceDraw O R).mp hAll
    let hEx := bipolarConeFeasible_excludes_both_walls P hNe acts ifaceDraw O R hCone
    match hWall with
    | Or.inl hL => hEx.1 hL
    | Or.inr hR => hEx.2 hR

/-! ## 8. Cross-Package Grand Unification: Two-Wall Cone as Exact Zero-Lag / Zero-Pooled Slice of `BipolarOpenTower.FourWallEnvelope` -/

theorem fourWall_lhs_eq_of_zeroLag_zeroPooled
    (E : BipolarOpenTower.FourWall.FourWallEnvelope)
    {f : Nat} (hFloor : E.floor = f) (hLag : E.lagSteps = 0)
    (hPool : E.pooledDeficit = 0) :
    E.floor + E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit =
      f + (E.coarseDraw + E.ifaceDraw) := by
  rw [hFloor, hLag, Nat.zero_mul, Nat.add_zero, hPool, Nat.add_zero, Nat.add_assoc]

/-- **Cross-Package Exact Slice Equivalence (`bipolarCone_iff_fourWall_zeroLag_zeroPooled`, `0` axioms):**
Under zero turnaround lag (`lagSteps = 0`) and zero pooled deficit (`pooledDeficit = 0`), two-wall
cone feasibility in `StructuralRecurrence` (`BipolarConeFeasible`) holds if and only if the matching
`BipolarOpenTower.FourWall.FourWallEnvelope` satisfies `E.withinEnvelope`. -/
theorem bipolarCone_iff_fourWall_zeroLag_zeroPooled {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) (xs : List X)
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (R : Nat)
    (E : BipolarOpenTower.FourWall.FourWallEnvelope)
    (hFloor : E.floor = P.floor) (hRes : E.reserve = R)
    (hLag : E.lagSteps = 0) (hPool : E.pooledDeficit = 0)
    (hBurden : GenerativeViability.Core.worstTotalBurden xs acts P.stepDebit ifaceDraw O =
      .fin (E.coarseDraw + E.ifaceDraw)) :
    BipolarConeFeasible P xs acts ifaceDraw O R ↔ E.withinEnvelope := by
  unfold BipolarConeFeasible BipolarOpenTower.FourWall.FourWallEnvelope.withinEnvelope
  rw [hBurden, hRes]
  refine Iff.trans (Becoming.CoreHelpers.natBle_true_iff _ _) ?_
  rw [fourWall_lhs_eq_of_zeroLag_zeroPooled E hFloor hLag hPool]

/-- **All-Carrier Plural Recurrence ↔ Zero-Lag/Zero-Pooled Four-Wall Envelope (`0` axioms):**
Direct cross-package specialization unifying `bipolarConeWeb_all_diverse_iff_cone_feasible` with
`BipolarOpenTower.FourWall.FourWallEnvelope.withinEnvelope`. -/
theorem bipolarConeWeb_all_diverse_iff_fourWall_zeroLag_zeroPooled {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (R : Nat)
    (E : BipolarOpenTower.FourWall.FourWallEnvelope)
    (hFloor : E.floor = P.floor) (hRes : E.reserve = R)
    (hLag : E.lagSteps = 0) (hPool : E.pooledDeficit = 0)
    (hBurden : GenerativeViability.Core.worstTotalBurden xs acts P.stepDebit ifaceDraw O =
      .fin (E.coarseDraw + E.ifaceDraw)) :
    (∀ x, x ∈ xs →
        DiverseReinstantiation (bipolarConeWeb P xs acts ifaceDraw O (fun _ => R))
          Prod.fst (fun t _ => Witnesses.isEvenNat t) x) ↔
      E.withinEnvelope :=
  (bipolarConeWeb_all_diverse_iff_cone_feasible P hNe acts ifaceDraw O R).trans
    (bipolarCone_iff_fourWall_zeroLag_zeroPooled P xs acts ifaceDraw O R E hFloor hRes hLag hPool hBurden)

/-- **Four-Wall Envelope Implies Two-Wall Feasibility and Plural Recurrence (`0` axioms):**
For arbitrary non-negative lag and pooled external deficit, every `FourWallEnvelope.withinEnvelope`
projects downward into `BipolarConeFeasible` and guarantees all-carrier `DiverseReinstantiation`. -/
theorem fourWall_withinEnvelope_implies_bipolarCone_and_diverse {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (R : Nat)
    (E : BipolarOpenTower.FourWall.FourWallEnvelope)
    (hFloor : E.floor = P.floor) (hRes : E.reserve = R)
    (hBurden : GenerativeViability.Core.worstTotalBurden xs acts P.stepDebit ifaceDraw O =
      .fin (E.coarseDraw + E.ifaceDraw))
    (hEnv : E.withinEnvelope) :
    BipolarConeFeasible P xs acts ifaceDraw O R ∧
      (∀ x, x ∈ xs →
        DiverseReinstantiation (bipolarConeWeb P xs acts ifaceDraw O (fun _ => R))
          Prod.fst (fun t _ => Witnesses.isEvenNat t) x) := by
  have hBase : P.floor + (E.coarseDraw + E.ifaceDraw) ≤ R := by
    have hSub : E.floor + E.coarseDraw + E.ifaceDraw ≤
        E.floor + E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate + E.pooledDeficit :=
      Nat.le_trans (Nat.le_add_right _ (E.lagSteps * E.lagRate)) (Nat.le_add_right _ E.pooledDeficit)
    have hLe : E.floor + E.coarseDraw + E.ifaceDraw ≤ E.reserve := Nat.le_trans hSub hEnv
    have hAssoc : P.floor + (E.coarseDraw + E.ifaceDraw) = E.floor + E.coarseDraw + E.ifaceDraw := by
      rw [hFloor, Nat.add_assoc]
    rw [hAssoc, ← hRes]
    exact hLe
  have hCone : BipolarConeFeasible P xs acts ifaceDraw O R := by
    unfold BipolarConeFeasible
    rw [hBurden]
    exact (Becoming.CoreHelpers.natBle_true_iff _ _).mpr hBase
  exact ⟨hCone, (bipolarConeWeb_all_diverse_iff_cone_feasible P hNe acts ifaceDraw O R).mpr hCone⟩

/-- **Strict Refinement Witness (`fourWall_strictly_refines_twoWall_via_lag_or_pooled`, `0` axioms):**
The four-wall cone strictly refines the two-wall slice: concrete reserve/floor configuration
satisfying `floor + (coarseDraw + ifaceDraw) ≤ reserve` that still fails `E.withinEnvelope`
under turnaround lag `lagSteps * lagRate = 2 * 2 = 4`. -/
theorem fourWall_strictly_refines_twoWall_via_lag_or_pooled :
    ∃ E : BipolarOpenTower.FourWall.FourWallEnvelope,
      E.floor + (E.coarseDraw + E.ifaceDraw) ≤ E.reserve ∧ ¬ E.withinEnvelope := by
  let E : BipolarOpenTower.FourWall.FourWallEnvelope :=
    { floor := 2
      reserve := 6
      coarseDraw := 1
      ifaceDraw := 1
      lagSteps := 2
      lagRate := 2
      pooledDeficit := 0 }
  refine ⟨E, Nat.le_add_right 4 2, fun hEnv => Nat.not_le_of_lt (Nat.lt_succ_of_le (Nat.le_succ 6)) hEnv⟩

/-- **Turnaround `CutAt` Controls All-Carrier Recurrence (`0` axioms):**
Joins `BipolarOpenTower.FourWall.lag_turnaround_fits_cutAt` directly with
`fourWall_withinEnvelope_implies_bipolarCone_and_diverse`: whenever detection + intervention lag
`t + δ < N` stays inside deadline `cut`, plural `DiverseReinstantiation` holds across all `xs`. -/
theorem fourWall_cutAt_turnaround_controls_bipolarCone_recurrence {X Act : Type}
    (P : GenerativeViability.Core.Plant X Act) {xs : List X} (hNe : xs ≠ [])
    (acts : List Act) (ifaceDraw : GenerativeViability.Core.Partition X → Nat)
    (O : GenerativeViability.Core.Partition X) (R : Nat)
    (E : BipolarOpenTower.FourWall.FourWallEnvelope)
    (hFloor : E.floor = P.floor) (hRes : E.reserve = R)
    (hBurden : GenerativeViability.Core.worstTotalBurden xs acts P.stepDebit ifaceDraw O =
      .fin (E.coarseDraw + E.ifaceDraw))
    (hPosFloor : 0 < E.floor) (hInit : E.floor ≤ E.reserve)
    {N t δ : Nat} (cut : Becoming.CutAt (BipolarOpenTower.FourWall.lagReserveViable E) N)
    (hSteps : E.lagSteps = t + δ) (hInTime : t + δ < N) :
    ∀ x, x ∈ xs →
      DiverseReinstantiation (bipolarConeWeb P xs acts ifaceDraw O (fun _ => R))
        Prod.fst (fun t _ => Witnesses.isEvenNat t) x :=
  let hEnv := (BipolarOpenTower.FourWall.lag_turnaround_fits_cutAt E hPosFloor hInit cut hSteps).mpr hInTime
  (fourWall_withinEnvelope_implies_bipolarCone_and_diverse P hNe acts ifaceDraw O R E hFloor hRes hBurden hEnv).2

/-- **Late Turnaround Breaches Four-Wall Envelope (`0` axioms):**
Whenever `N ≤ t + δ`, `CutAt` turnaround failure breaks `E.withinEnvelope`. -/
theorem fourWall_late_turnaround_breaches_envelope
    (E : BipolarOpenTower.FourWall.FourWallEnvelope)
    (hPosFloor : 0 < E.floor) (hInit : E.floor ≤ E.reserve)
    {N t δ : Nat} (cut : Becoming.CutAt (BipolarOpenTower.FourWall.lagReserveViable E) N)
    (hSteps : E.lagSteps = t + δ) (hLate : N ≤ t + δ) :
    ¬ E.withinEnvelope :=
  BipolarOpenTower.FourWall.lag_late_turnaround_breaches_cutAt E hPosFloor hInit cut hSteps hLate

end StructuralRecurrence.FullPictureBridge
