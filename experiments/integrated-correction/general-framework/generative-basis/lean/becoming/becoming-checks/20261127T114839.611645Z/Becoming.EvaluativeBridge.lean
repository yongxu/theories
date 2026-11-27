import Becoming.EvaluativeIndependence
import Becoming.Boundaries
import Becoming.Clearing
import Becoming.PremiseWitnesses
import Becoming.RoutesToC

/-!
# Evaluative Independence Spine Bridge (`Becoming.EvaluativeBridge`)

AI-written (27 November 2026). `L2`, `0`-axiom, `0`-`sorry`, pure-`Init` bridge connecting
`Becoming.EvaluativeIndependence` to the spine's `Significance`, `PremiseWitnesses`, `RoutesToC`,
`Boundaries`, and `Clearing` modules:

1. **Definitional Bridges:**
   - `readsOnlyDynamics_eq_independent`: `ReadsOnlyDynamics law = Independent law`.
   - `readsNoOrder_eq_independent`: `ReadsNoOrder law = Independent law`.
2. **Clearing 5-Rung Scope Ladder Witness (`ClearingWithBystander`, `clearing_scope_ladder_witness`):**
   - Rung 2 (`Clearing.dependenceRegion` and `Clearing.flow.WithinFeeding Clearing.web`): retains
     from `.clearer`'s standpoint while losing `.dweller` (`Clearing.centers_disagree` /
     `Clearing.within_closure_yet_loses`).
   - Rung 3 (`boundedInTime 1`): permits clearing the habitat even though `.dweller` is lost at
     step 2 (`Clearing.time_bounded_permits`).
   - Rung 4 (`rungAffectedVeto` with `affected` marking `.dweller` from step 2 on): detects and
     loses under `Web.Retains` on both `Clearing.web` and `clearingBystanderWeb`, while remaining
     strictly weaker than `Unrestricted` (`ScopeLt ... rungUnrestricted`) whenever the unaffected
     `.bystander` formation exists.
   - Rung 5 (`StandpointInvariant` + center covering + sub-true presupposition): yields full
     `Unrestricted` via `unrestricted_of_standpointInvariant`.
3. **Master Synthesis (`evaluative_independence_master_theorem`):**
   - Combines `Independent.entails_iff_universal` instantiated on `Clearing.balances`,
     `positive_everywhere_yet_myopic_witness`, `mixed_aggregation_reversal_witness`,
     `stochastic_risk_attitude_reversal`, `triangle_no_global_classical_assignment`,
     `endogenous_downstream_split_witness`, `unreturned_outlay_selected_out`,
     `mediated_return_stabilizes_wide`, and `scope_ladder_strict_separations`.
-/

namespace Becoming

namespace EvaluativeBridge

/-! ## Section 1: Definitional Spine Bridges -/

/-- `ReadsOnlyDynamics` is definitionally `EvaluativeIndependence.Independent`. -/
theorem readsOnlyDynamics_eq_independent {F Pos D : Type}
    (law : D → (Pos → Nat → F → Prop) → Prop) :
    ReadsOnlyDynamics law = EvaluativeIndependence.Independent law :=
  rfl

/-- `ReadsNoOrder` is definitionally `EvaluativeIndependence.Independent`. -/
theorem readsNoOrder_eq_independent {S D : Type}
    (law : D → (S → S → Prop) → Prop) :
    ReadsNoOrder law = EvaluativeIndependence.Independent law :=
  rfl

/-! ## Section 2: `ClearingWithBystander` and the Scope Ladder Witness -/

/-- `Clearing.Formation` extended with an unaffected `.bystander` formation. -/
inductive ClearingWithBystander where
  | source
  | clearer
  | dweller
  | bystander

/-- Embed `Clearing.Formation` into `ClearingWithBystander`. -/
def ClearingWithBystander.ofClearing : Clearing.Formation → ClearingWithBystander
  | .source => .source
  | .clearer => .clearer
  | .dweller => .dweller

/-- `Clearing.web` lifted onto `ClearingWithBystander` with an idle `.bystander`. -/
def clearingBystanderWeb : Web ClearingWithBystander Clearing.Place where
  level := Clearing.web.level
  active t f := match f with
    | .source => Clearing.web.active t .source
    | .clearer => Clearing.web.active t .clearer
    | .dweller => Clearing.web.active t .dweller
    | .bystander => True
  requires t f c := match f with
    | .source => Clearing.web.requires t .source c
    | .clearer => Clearing.web.requires t .clearer c
    | .dweller => Clearing.web.requires t .dweller c
    | .bystander => False
  need _ _ _ := 1
  draws t f c := match f with
    | .source => Clearing.web.draws t .source c
    | .clearer => Clearing.web.draws t .clearer c
    | .dweller => Clearing.web.draws t .dweller c
    | .bystander => False

/-- Direct dependence relation on `Clearing.Formation` (`.clearer` depends on `.source`). -/
def clearingRel (a b : Clearing.Formation) : Prop :=
  a = .clearer ∧ b = .source

/-- Habitat-affected formations on `Clearing.Formation`: `.dweller` from step 2 on. -/
def clearingAffected (_ : Clearing.Formation) (t : Nat) (f : Clearing.Formation) : Prop :=
  f = .dweller ∧ 2 ≤ t

/-- Direct dependence relation lifted onto `ClearingWithBystander`. -/
def bystanderRel (a b : ClearingWithBystander) : Prop :=
  a = .clearer ∧ b = .source

/-- Habitat-affected formations lifted onto `ClearingWithBystander`. -/
def bystanderAffected (_ : ClearingWithBystander) (t : Nat) (f : ClearingWithBystander) : Prop :=
  f = .dweller ∧ 2 ≤ t

theorem reaches_bystanderRel_iff {f : ClearingWithBystander} :
    EvaluativeIndependence.ReachesAlong bystanderRel .clearer f ↔
      f = .clearer ∨ f = .source :=
  ⟨fun h => by
    induction h with
    | refl => exact Or.inl rfl
    | @step y z _ hstep _ => exact Or.inr hstep.2,
   fun h => match h with
    | .inl hc => hc.symm ▸ EvaluativeIndependence.ReachesAlong.refl ClearingWithBystander.clearer
    | .inr hs => hs.symm ▸ EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl ClearingWithBystander.clearer) ⟨rfl, rfl⟩⟩

theorem bystander_unreached_and_unaffected (t : Nat) :
    ¬ EvaluativeIndependence.ReachesAlong bystanderRel .clearer .bystander ∧
      ¬ bystanderAffected .clearer t .bystander :=
  ⟨fun h => match reaches_bystanderRel_iff.mp h with
    | .inl hc => ClearingWithBystander.noConfusion hc
    | .inr hs => ClearingWithBystander.noConfusion hs,
   fun ha => ClearingWithBystander.noConfusion ha.1⟩

/-- **Clearing Five-Rung Scope Ladder Witness:**
- Rung 2 (`Clearing.dependenceRegion` and `WithinFeeding`): retains from `.clearer`'s standpoint
  while losing `.dweller` (`Clearing.centers_disagree`, `Clearing.within_closure_yet_loses`).
- Rung 3 (`boundedInTime 1`): permits clearing the habitat even though `.dweller` is lost at step 2
  (`Clearing.time_bounded_permits`).
- Rung 4 (`rungAffectedVeto` marking `.dweller` from step 2 on): detects and loses under
  `Web.Retains` on both `Clearing.web` and `clearingBystanderWeb`, while remaining strictly weaker
  than `Unrestricted` (`ScopeLt ... rungUnrestricted`) because `.bystander` is unreached and
  unaffected.
- Rung 5 (`StandpointInvariant` + center covering + sub-true presupposition): yields full
  `Unrestricted` via `unrestricted_of_standpointInvariant` and detects the loss of `.dweller`. -/
theorem clearing_scope_ladder_witness {l : Nat → Clearing.Place → Nat}
    (without : Clearing.flow.WithheldLevels Clearing.clearerPart Clearing.web l) :
    (Clearing.web.Retains (bounded Clearing.dependenceRegion) .clearer Clearing.web.level l ∧
      Clearing.web.Adds (bounded Clearing.dependenceRegion) .dweller l Clearing.web.level ∧
      Clearing.web.Retains (bounded (Clearing.flow.WithinFeeding Clearing.web))
        .clearer Clearing.web.level l ∧
      Clearing.web.Adds (bounded (Clearing.flow.WithinFeeding Clearing.web))
        .dweller l Clearing.web.level) ∧
    (Clearing.web.Retains (boundedInTime 1) Clearing.Formation.clearer Clearing.web.level l ∧
      ¬ Clearing.web.Retains EvaluativeIndependence.rungUnrestricted
        Clearing.Formation.clearer Clearing.web.level l) ∧
    (Clearing.web.Adds
        (EvaluativeIndependence.rungAffectedVeto clearingRel id clearingAffected)
        .clearer l Clearing.web.level ∧
      ¬ Clearing.web.Retains
        (EvaluativeIndependence.rungAffectedVeto clearingRel id clearingAffected)
        .clearer Clearing.web.level l ∧
      clearingBystanderWeb.Adds
        (EvaluativeIndependence.rungAffectedVeto bystanderRel id bystanderAffected)
        .clearer l clearingBystanderWeb.level ∧
      ¬ clearingBystanderWeb.Retains
        (EvaluativeIndependence.rungAffectedVeto bystanderRel id bystanderAffected)
        .clearer clearingBystanderWeb.level l ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungAffectedVeto bystanderRel id bystanderAffected)
        EvaluativeIndependence.rungUnrestricted ∧
      ¬ Unrestricted
        (EvaluativeIndependence.rungAffectedVeto bystanderRel id bystanderAffected)) ∧
    ((∀ (rel : Clearing.Formation → Clearing.Formation → Prop)
        (center : Clearing.Formation → Clearing.Formation)
        (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
        (∀ g, ∃ q, WithinClosure rel (center q) g) →
        (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
        StandpointInvariant sig →
        Unrestricted sig ∧ ¬ Clearing.web.Retains sig .clearer Clearing.web.level l) ∧
      (Unrestricted (EvaluativeIndependence.rungUnrestricted
          (Pos := Clearing.Formation) (F := Clearing.Formation)) ∧
        ¬ Clearing.web.Retains EvaluativeIndependence.rungUnrestricted
          Clearing.Formation.clearer Clearing.web.level l)) := by
  have hDisagree := Clearing.centers_disagree without
  have hClosure := Clearing.within_closure_yet_loses without
    (sig := EvaluativeIndependence.rungUnrestricted) (fun _ => trivial) Clearing.Formation.clearer
  have hTime := Clearing.time_bounded_permits without
    (sig := EvaluativeIndependence.rungUnrestricted) (fun _ => trivial) Clearing.Formation.clearer
  have hRung4Adds : Clearing.web.Adds
      (EvaluativeIndependence.rungAffectedVeto clearingRel id clearingAffected)
      .clearer l Clearing.web.level :=
    ⟨2, .dweller, Or.inr ⟨rfl, Nat.le_refl 2⟩,
      Clearing.admitted_without without 2, Clearing.unsupported_with 0⟩
  have hRung4Loses : ¬ Clearing.web.Retains
      (EvaluativeIndependence.rungAffectedVeto clearingRel id clearingAffected)
      .clearer Clearing.web.level l :=
    fun retains => retains.not_added hRung4Adds
  have hByAdds : clearingBystanderWeb.Adds
      (EvaluativeIndependence.rungAffectedVeto bystanderRel id bystanderAffected)
      .clearer l clearingBystanderWeb.level :=
    ⟨2, .dweller, Or.inr ⟨rfl, Nat.le_refl 2⟩,
      Clearing.admitted_without without 2, Clearing.unsupported_with 0⟩
  have hByLoses : ¬ clearingBystanderWeb.Retains
      (EvaluativeIndependence.rungAffectedVeto bystanderRel id bystanderAffected)
      .clearer clearingBystanderWeb.level l :=
    fun retains => retains.not_added hByAdds
  have hSweet := EvaluativeIndependence.affectedVeto_strictly_weaker_yet_blocks_one_way_harm
    bystanderRel id bystanderAffected
    ⟨.clearer, 2, .bystander, bystander_unreached_and_unaffected 2⟩
  have hNotUnr : ¬ Unrestricted
      (EvaluativeIndependence.rungAffectedVeto bystanderRel id bystanderAffected) := by
    intro hunr
    have hmem := hunr (.clearer, 2, .bystander)
    cases hmem with
    | inl hr => exact (bystander_unreached_and_unaffected 2).1 hr
    | inr ha => exact (bystander_unreached_and_unaffected 2).2 ha
  have hRung5Gen : ∀ (rel : Clearing.Formation → Clearing.Formation → Prop)
      (center : Clearing.Formation → Clearing.Formation)
      (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
      (∀ g, ∃ q, WithinClosure rel (center q) g) →
      (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
      StandpointInvariant sig →
      Unrestricted sig ∧ ¬ Clearing.web.Retains sig .clearer Clearing.web.level l := by
    intro rel center sig hCov hPres hInv
    have hunr : Unrestricted sig := unrestricted_of_standpointInvariant hCov hPres hInv
    exact ⟨hunr, (Clearing.clearer_loses_dweller without hunr .clearer).2.1⟩
  have hRung5Inst := hRung5Gen
    (Clearing.flow.Shares Clearing.web) id EvaluativeIndependence.rungUnrestricted
    (fun g => ⟨.clearer, Clearing.system_whole.1 .clearer g⟩)
    (fun p => ⟨fun _ => True, Boundary.whole p, fun _ _ _ => trivial⟩)
    (fun _ _ _ _ _ => trivial)
  exact ⟨⟨hDisagree.1, hDisagree.2, hClosure.1, hClosure.2.2⟩,
    ⟨hTime.1, hTime.2⟩,
    ⟨hRung4Adds, hRung4Loses, hByAdds, hByLoses, hSweet.1, hNotUnr⟩,
    ⟨hRung5Gen, hRung5Inst⟩⟩

/-! ## Section 3: Master Theorem -/

/-- **Evaluative Independence Master Theorem:**
Synthesizes the non-entailment equivalence on `Clearing.balances`, the four free-parameter
separation witnesses (graded/myopic, mixed-course aggregation, stochastic risk attitude, and
incompatible contexts), endogenous observational invariance and selection vs. mediated return,
and the six-rung scope ladder separations. -/
theorem evaluative_independence_master_theorem :
    (((∀ (dw : Flow Clearing.Formation Clearing.Place × Web Clearing.Formation Clearing.Place)
        (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
        dw.1.Balances dw.2 → Unrestricted sig) ↔
      ∀ sig : Clearing.Formation → Nat → Clearing.Formation → Prop, Unrestricted sig) ∧
     ¬ (∀ (dw : Flow Clearing.Formation Clearing.Place × Web Clearing.Formation Clearing.Place)
        (sig : Clearing.Formation → Nat → Clearing.Formation → Prop),
        dw.1.Balances dw.2 → Unrestricted sig)) ∧
    (EvaluativeIndependence.PositiveWeight
        (EvaluativeIndependence.myopicPositiveWeight
          (Pos := Clearing.Formation) (F := Clearing.Formation)) ∧
      EvaluativeIndependence.HorizonDominated
        (EvaluativeIndependence.myopicPositiveWeight
          (Pos := Clearing.Formation) (F := Clearing.Formation)) 0 99 ∧
      ¬ EvaluativeIndependence.NonMyopic
        (EvaluativeIndependence.myopicPositiveWeight
          (Pos := Clearing.Formation) (F := Clearing.Formation)) 0 99) ∧
    (EvaluativeIndependence.MixedCourses
        EvaluativeIndependence.courseA EvaluativeIndependence.courseB ∧
      EvaluativeIndependence.StrictParetoMonotone EvaluativeIndependence.UtilitarianBetter ∧
      EvaluativeIndependence.StrictParetoMonotone EvaluativeIndependence.LeximinBetter ∧
      EvaluativeIndependence.UtilitarianBetter
        EvaluativeIndependence.courseA EvaluativeIndependence.courseB ∧
      EvaluativeIndependence.LeximinBetter
        EvaluativeIndependence.courseB EvaluativeIndependence.courseA ∧
      (EvaluativeIndependence.VetoFree EvaluativeIndependence.courseB ∧
        ¬ EvaluativeIndependence.VetoFree EvaluativeIndependence.courseA)) ∧
    (EvaluativeIndependence.StochasticDominanceMonotone EvaluativeIndependence.ExpectedBetter ∧
      EvaluativeIndependence.StochasticDominanceMonotone EvaluativeIndependence.LexiFloorBetter ∧
      EvaluativeIndependence.ExpectedBetter
        EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery ∧
      EvaluativeIndependence.FloorBetter
        EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery ∧
      EvaluativeIndependence.LexiFloorBetter
        EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery ∧
      ¬ EvaluativeIndependence.FloorBetter
        EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery ∧
      ¬ EvaluativeIndependence.ExpectedBetter
        EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery) ∧
    (¬ ∃ g : EvaluativeIndependence.TriVar → Bool,
      g .v0 ≠ g .v1 ∧ g .v1 ≠ g .v2 ∧ g .v2 ≠ g .v0) ∧
    (∀ {V : Type} (v₀ : V) (policy : Nat → V → Bool) (upd : V → Nat → V),
      (∀ u v, policy u v = true) →
      (∀ t,
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ t).1.upstream =
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.downstreamTwinSystem false policy upd) ⟨0, 1⟩ v₀ t).1.upstream ∧
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ t).2 =
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.downstreamTwinSystem false policy upd) ⟨0, 1⟩ v₀ t).2) ∧
      (∀ t,
        (EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ t).1.downstream = 1) ∧
      ((EvaluativeIndependence.coupledOrbit
          (EvaluativeIndependence.downstreamTwinSystem false policy upd) ⟨0, 1⟩ v₀ 1).1.downstream = 0)) ∧
    ((∀ m : EvaluativeIndependence.PopulationScopeModel,
        0 < m.careOutlay → m.mediatedReturn = 0 → m.wideYield < m.narrowYield) ∧
      (∀ m : EvaluativeIndependence.PopulationScopeModel,
        m.careOutlay < m.mediatedReturn → m.narrowYield < m.wideYield)) ∧
    (EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungEmpty
          (Pos := Unit) (F := EvaluativeIndependence.LadderFormation))
        (EvaluativeIndependence.rungSelf EvaluativeIndependence.ladderCenter) ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungSelf EvaluativeIndependence.ladderCenter)
        (EvaluativeIndependence.rungSustaining
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter) ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungSustaining
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter)
        (EvaluativeIndependence.rungHorizon
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter 1) ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungSustaining
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter)
        (EvaluativeIndependence.rungAffectedVeto
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected) ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungHorizon
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter 1)
        EvaluativeIndependence.rungUnrestricted ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungAffectedVeto
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected)
        EvaluativeIndependence.rungUnrestricted ∧
      (¬ EvaluativeIndependence.ScopeLe
        (EvaluativeIndependence.rungHorizon
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter 1)
        (EvaluativeIndependence.rungAffectedVeto
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected)) ∧
      (¬ EvaluativeIndependence.ScopeLe
        (EvaluativeIndependence.rungAffectedVeto
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected)
        (EvaluativeIndependence.rungHorizon
          EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter 1))) := by
  have ind : EvaluativeIndependence.Independent
      (D := Flow Clearing.Formation Clearing.Place × Web Clearing.Formation Clearing.Place)
      (V := Clearing.Formation → Nat → Clearing.Formation → Prop)
      (fun dw _ => dw.1.Balances dw.2) :=
    EvaluativeIndependence.independent_of_dynamics
      (fun dw : Flow Clearing.Formation Clearing.Place × Web Clearing.Formation Clearing.Place =>
        dw.1.Balances dw.2)
  have hIff := ind.entails_iff_universal
    (Target := Unrestricted)
    (d := (Clearing.flow, Clearing.web))
    (v := EvaluativeIndependence.rungUnrestricted)
    Clearing.balances
  have hNot := ind.cannot_entail
    (Target := Unrestricted)
    (d := (Clearing.flow, Clearing.web))
    (v := EvaluativeIndependence.rungUnrestricted)
    Clearing.balances
    (v₀ := fun _ _ _ => False)
    (fun u => u (.clearer, 0, .dweller))
  refine ⟨⟨hIff, hNot⟩,
    EvaluativeIndependence.positive_everywhere_yet_myopic_witness,
    EvaluativeIndependence.mixed_aggregation_reversal_witness,
    EvaluativeIndependence.stochastic_risk_attitude_reversal,
    EvaluativeIndependence.triangle_no_global_classical_assignment,
    fun v₀ policy upd hAllTrue =>
      EvaluativeIndependence.endogenous_downstream_split_witness v₀ policy upd hAllTrue,
    ⟨EvaluativeIndependence.unreturned_outlay_selected_out,
     EvaluativeIndependence.mediated_return_stabilizes_wide⟩,
    EvaluativeIndependence.scope_ladder_strict_separations⟩

end EvaluativeBridge

end Becoming
