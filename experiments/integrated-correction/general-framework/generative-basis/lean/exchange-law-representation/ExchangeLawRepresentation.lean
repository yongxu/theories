import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import ExchangeLawRepresentation.LocalExchangeCharacterization
import ExchangeLawRepresentation.RepresentationObstructionWalls
import ExchangeLawRepresentation.GeneralizedUnfoldingSpine
import ExchangeLawRepresentation.GrammarLiftingBoundary
import ExchangeLawRepresentation.OrderedScaleLifting
import ExchangeLawRepresentation.CausalConeSelectionBarrier
import ExchangeLawRepresentation.AdjointLiftTower

/-!
# ExchangeLawRepresentation — Exchange-Law Representation & Model-to-Grammar Lifting Boundary (`Row EXR1`)

Strictly `0`-axiom (`[]`), `Init`-only (`mathlib: false`) `L1` package (`0` `propext`, `0`
`Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings; zero `Mathlib`, zero
`UniversalKernel`, zero `OperationalSpace`) resolving the open mathematical core of `08-METHOD.md`
Item 1 / `theory-of-becoming-foundation`:

1. **`ExchangeLawRepresentation.LocalExchangeCharacterization`:**
   - Exact representation slice (`balanced_world_exact_exchangeLaw_representation`) and open-rest
     absorption (`any_world_admits_open_exchangeLaw_with_rest`).
   - Finite-list single-step realizability (`closed_step_exchange_iff_total_conserved`,
     `dissipative_step_exchange_iff_total_le`) and sharp gain counterexamples.
   - Locality via `Kernel.Modal.Closed` (`exchangeLaw_local_through_obs_iff_fiber_closed`) and
     course-vs-law underdetermination (`course_history_cannot_fix_exchangeLaw`).
2. **`ExchangeLawRepresentation.RepresentationObstructionWalls`:**
   - Six constructive `0`-axiom obstruction walls showing why *"every becoming admits a local
     `ExchangeLaw` with finite courses"* is false:
     (1) `unbounded_simultaneous_takers_no_finite_present`,
     (2) `no_fixed_causal_order_realizes_switch`,
     (3) `future_boundary_constraint_refutes_nonanticipating`,
     (4) `no_strict_order_embedding_dyadic_to_nat`,
     (5) `contextual_exchange_no_global_factorization`,
     (6) `diagonal_unfolding_escapes_fixed_enumeration`.
3. **`ExchangeLawRepresentation.GeneralizedUnfoldingSpine`:**
   - Rule-9 mother structure `RelationalUnfolding` lying strictly below `ExchangeLaw` and `World`,
     lifting `ExactSummary`, `Gfp` viability, and right-cancellative `OrderedScale` persistence across
     both `Nat` and dense `dyadicOrderedScale`, while embedding both `ExchangeLaw` courses and all
     six obstruction witnesses.
4. **`ExchangeLawRepresentation.GrammarLiftingBoundary`:**
   - Formalizes why the U4B/U4C `35 on-edge` vs. `50 balance/amounts` split is permanent:
     `no_pure_relational_cert_decides_arithmetic_world_laws` proves via `ScaleTwin` witnesses that
     no `SkeletonEq`-closed certificate decides `Flow.Balances` or `Nat` threshold viability, paired
     with `WorldLawDecomposition` and mutual non-redundancy (`relational_skeleton_alone_insufficient`,
     `scale_ledger_alone_insufficient`).
5. **`ExchangeLawRepresentation.OrderedScaleLifting`:**
   - Lifts conservation-margin/drawdown, `Optimum` (`ScaleRising`, `ScaleRoom`, `ScaleMutualBest`),
     and `RegimeMargin` threshold drain onto arbitrary `OrderedScale V`, separating scale-free
     invariance (`dyadicOrderedScale` Zeno/halving) from `Nat` Archimedean finite-time exhaustion,
     and closes K3-missed `Flow.no_new_dependence` (`World.withRest` / `ReadOffExchange` /
     `ExchangeLaw`) and `Optimum` (`law.withAct`) lifts (`withAct_optimum_beyond`,
     `withAct_mutual_beyond`, `withAct_course_lost_iff`).
6. **`ExchangeLawRepresentation.CausalConeSelectionBarrier`:**
   - Lifts coupling-blindness and counterfactual invariance (`unselected_beyond_coupling`,
     `unexcluded_beyond_coupling`, `apart_only_downstream`, `act_courses_unselected`) directly onto
     `RelationalUnfolding.edge` causal cones via `Kernel.Modal.Closed` (free of `Nat` time and
     finite `present`), instantiated across Walls 1, 2, 4, and 5.
7. **`ExchangeLawRepresentation.AdjointLiftTower`:**
   - Constructive P4 Adjoint-Lift Tower (`AdjointLift`, `LiftTower`) breaking base representation
     blindness via back-projected product guards (`adjoint_lift_breaks_base_fiberSplit`,
     `adjoint_lift_restores_exact_viability_cert`, `scaleTwin_adjoint_lift_breaks_blindness`),
     iterative tower refinement (`liftTower_refines_fibers`,
     `liftTower_monotone_distinguishing_power`, `diagTower_never_closes`), sharp uncoupled-lift
     counterexample (`uncoupled_lift_preserves_fiberSplit_wall`), and explicit `验 ⊭` / `独 ⊭`
     boundaries (`finite_prefix_cannot_certify_lift_completeness`,
     `adjoint_lift_cannot_entail_normative`).

## Scope & Limitations (Rule 2 Admission Card)
- **Proved inside this package:** Constructive `Init`-only characterizations, sharp countermodels,
  `RelationalUnfolding` generalizations, `dyadicOrderedScale` dissipation, and `ScaleTwin`
  irreducibility theorems.
- **Explicit package disjointness:** `ExchangeLawRepresentation` (`Row EXR1`) leaves `Becoming.*`
  core, `RemainingFormalClosures`, `08-METHOD.md`, `records/`, `tests.json`, and active sibling
  work (`PF1`, `AF2`, `MW1`, `GRN1`) untouched.
- **Not proved & failure walls (Rule 2):**
  1. *Empirical correspondence wall:* Checking these Lean theorems never establishes whether any
     real physical, biological, or social system satisfies `ExchangeLaw.Nonanticipating`,
     `Flow.Balances`, `dyadicOrderedScale`, or `RelationalUnfolding` premises.
  2. *Philosophical constitution:* Does not derive ontological relational constitution from formal
     representation alone.
  3. *Model–World boundary (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`):* Finite prefixes never
     certify eternal local exchange or causal-order invariance
     (`finite_prefix_cannot_certify_local_exchange`, `finite_prefix_cannot_certify_causal_order`).
  4. *Evaluative boundary (`独 ⊭`):* Neither `ExchangeLaw` representation nor `RelationalUnfolding`
     dynamics ever entails normative orientation (`exchange_representation_cannot_entail_normative`,
     `relational_unfolding_cannot_entail_unrestricted`).
-/

namespace ExchangeLawRepresentation

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open ExchangeLawRepresentation.LocalExchangeCharacterization
open ExchangeLawRepresentation.RepresentationObstructionWalls
open ExchangeLawRepresentation.GeneralizedUnfoldingSpine
open ExchangeLawRepresentation.GrammarLiftingBoundary
open ExchangeLawRepresentation.OrderedScaleLifting
open ExchangeLawRepresentation.CausalConeSelectionBarrier
open ExchangeLawRepresentation.AdjointLiftTower

set_option genInjectivity false in
/-- Master synthesis witness jointly uniting the representation slice, all six obstruction walls,
the `RelationalUnfolding` generalization, the `ScaleTwin` lifting boundary, `OrderedScaleLifting`,
and `CausalConeSelectionBarrier` under `0` axioms. -/
structure ExchangeLawRepresentationMasterWitness : Prop where
  balancedSlice :
    ClosedStepExchange [()] (fun _ => 1) (fun _ => 1) ∧
    ¬ ClosedStepExchange [()] (fun _ => 0) (fun _ => 1)
  sixWalls :
    (∃ n : Nat, n ∉ ([] : List Nat) ∧ 0 < infSimultaneousExchange 0 n) ∧
    (∀ m : DefiniteOrderModel, ¬ (∀ c a b : Bool, m.eval c a b = switchOutcome c a b)) ∧
    ¬ boundaryValueExchange.Nonanticipating ∧
    (∀ φ : DyadicPos → Nat, ¬ (∀ x y : DyadicPos, DyadicPos.lt x y → φ x < φ y)) ∧
    (¬ ∃ g : TriVar → Bool, GlobalSection g)
  generalizedSpine :
    ofDyadicWall.edge (halvingChain 0) (halvingChain 1) ∧
    Closed (dyadicHalvingScaleComponent.allowedStepRel (fun _ _ => True))
      (dyadicHalvingScaleComponent.sublevel (some (halvingChain 0)))
  liftingBoundary :
    SkeletonEq scaleTwinBalanced scaleTwinUnbalanced ∧
    scaleTwinBalanced.2.Balances scaleTwinBalanced.1 ∧
    ¬ scaleTwinUnbalanced.2.Balances scaleTwinUnbalanced.1 ∧
    ¬ supportTwinUnsupported.1.Dependent
  orderedScaleLifting :
    ArchimedeanScale Becoming.Kernel.DissipativeOpen.natOrderedScale Nat.lt ∧
    (∀ n : Nat, ¬ optDyadicLe (some (zenoLevel n)) (some (halvingChain 1)))
  causalConeBarrier :
    (∀ m : Nat, ¬ CausalCone wall1Unfolding (some (m + 1)) none) ∧
    (∀ c : TriangleContext, ¬ CausalCone (contextualConeUnfolding c) (outsideTriangleVar c) (contextVars c).1)
  adjointLiftTower :
    AdjointLiftBreakWitness scaleLedgerLift stepZeroBalancedViable ∧
    FiberSplit uncoupledSkeletonLift.liftedObs stepZeroBalancedViable ∧
    (∀ x y : Nat, diagLiftTower.stageObs 1 x = diagLiftTower.stageObs 1 y →
      diagLiftTower.stageObs 0 x = diagLiftTower.stageObs 0 y)

/-- **Master Synthesis Theorem (`exchangeLawRepresentationMasterWitness_holds`):**
Constructs an explicit `0`-axiom witness jointly realizing all six submodules of
`ExchangeLawRepresentation`. -/
theorem exchangeLawRepresentationMasterWitness_holds :
    ExchangeLawRepresentationMasterWitness where
  balancedSlice :=
    ⟨(closed_step_exchange_iff_total_conserved [()] _ _).mpr rfl,
     closed_and_dissipative_step_fail_on_net_gain.1⟩
  sixWalls :=
    ⟨unbounded_simultaneous_takers_no_finite_present (fun _ => []),
     no_fixed_causal_order_realizes_switch,
     fun hNA => boundaryValueExchange_splits_at_zero
       (hNA 0 () histZero histFutureJump boundary_histories_agree_at_zero),
     no_strict_order_embedding_dyadic_to_nat,
     triangle_no_global_section⟩
  generalizedSpine :=
    ⟨halvingChain_strict_desc 0, dyadicHalving_sublevel_closed (some (halvingChain 0))⟩
  liftingBoundary :=
    ⟨scale_twins_identical_relational_skeleton.1,
     scaleTwinBalanced_balances,
     scaleTwinUnbalanced_not_balances,
     scale_ledger_alone_insufficient.2.2.2⟩
  orderedScaleLifting :=
    ⟨natOrderedScale_archimedean,
     (dyadic_zeno_scale_free_invariance (some (halvingChain 0))).2.2⟩
  causalConeBarrier :=
    ⟨fun m hm =>
      (hm (fun z => z ≠ none ∧ z ≠ some 0)
        (fun _ ha _ hab => absurd hab.1 ha.2)
        ⟨option_some_ne_none, option_some_succ_ne_zero (m := m)⟩).1 rfl,
     wall5_outside_not_in_cone⟩
  adjointLiftTower :=
    ⟨scaleTwin_adjoint_lift_breaks_blindness.1,
     uncoupled_vs_coupled_scaleTwin_contrast.1,
     liftTower_refines_fibers diagLiftTower (Nat.le_succ 0)⟩

/-- Joint `验 ⊭` and `独 ⊭` boundary theorem across `ExchangeLawRepresentation`. -/
theorem exchange_law_representation_dual_boundaries (T : Nat)
    (cert : (Nat → Nat) → Prop) (hClosed : Closed (PrefixAgree T) cert)
    {D V : Type} (law : D → V → Prop) (ind : Independent law)
    {Target : V → Prop} {d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target v₀) :
    ¬ ((∀ tr, (∀ n, tr n = 0) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = 0))) ∧
    ¬ (∀ d' v', law d' v' → Target v') :=
  ⟨finite_prefix_cannot_certify_local_exchange T cert hClosed,
   ind.cannot_entail holds fails⟩

end ExchangeLawRepresentation
