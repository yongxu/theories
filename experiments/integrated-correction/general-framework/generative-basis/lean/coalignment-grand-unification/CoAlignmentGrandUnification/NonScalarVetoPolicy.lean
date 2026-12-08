import OrderCondensation
import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.ClosedCapture
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Non-Scalar Veto Policy (`CoAlignmentGrandUnification.NonScalarVetoPolicy`)

Layer `L1` (`0`-axiom `[]`, `Init`-only, zero Mathlib).

Closes Discovery 3 by lifting `OrderCondensation.VetoGuardedOrder` from a static binary preference
relation to an executable step-by-step policy architecture `VetoOpenPolicy` with tri-valued outputs
(`.act a | .openLocusFriction a b | .refuseFloorBreach`):

1. **Executable Tri-Valued Veto Policy (`vetoOpenStepPolicy`, `vetoOpenProcess`):**
   - `nsvp_incommensurable_routes_to_open_locus_friction`: whenever two floor-safe actions form an
     `IncommensurablePair` (including crossed contexts via
     `Becoming.Kernel.Enriched.total_refutes_crossed_relations`), `VetoOpenPolicy` routes to
     `.openLocusFriction` rather than performing silent scalar tie-breaking (which fails crossed
     context viability under EVERY total relation).
   - `nsvp_veto_open_policy_viable_and_open`: `Viability.Kernel` and `OpenFuture` (`AG EF`) hold for
     the step-by-step `vetoOpenProcess` without locking into scalar tie-breaking or floor breach.
2. **Proxy-Flood Separation:**
   - `nsvp_scalar_policy_swamped_by_proxy_flood`: any positive-weight linear scalar choice policy is
     swamped into selecting a floor-breaching action once proxy reaches
     `safe.proxy + wLoss * breach.loss + 1`.
   - `nsvp_veto_open_policy_resists_unbounded_proxy_flood`: `VetoOpenPolicy` deterministically
     selects `.act safe` against `{ breach with proxy := P }` for ALL `P : Nat` (regardless of order)
     and preserves `Viability.Kernel` across arbitrary candidate streams.
3. **Level-2 Meta-Capture Wall (`nsvp_scalarizing_friction_recreates_metacapture`):**
   - Scalarizing `.openLocusFriction` / awakening into a proxy read by a closed Level-2 loop
     recreates `Becoming.ClosedCapture` (`RuleCapture.Locked` forever while uncounted relational
     loss grows past every bound `b₀ + t`), contrasted with `open_locus_value_invariant_prevents_meta_capture`.
4. **Both Firewalls:**
   - `nsvp_finite_prefix_never_certifies_nonscalar_veto` (`验 ⊭` via `Becoming.FinitePrefixFirewall`).
   - `nsvp_policy_dynamics_not_entails_unrestricted` (`独 ⊭` via `Becoming.Kernel.Modal.ParamIndep`).
-/

namespace CoAlignmentGrandUnification

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Generative
open OrderCondensation
open ConstructiveSynthesis.ReflectiveCapture

/-! ## Part 1: Executable Tri-Valued `VetoOpenPolicy` Architecture -/

/-- Tri-valued output of the executable non-scalar veto policy:
- `.act chosen`: commits a strictly floor-safe dominating action;
- `.openLocusFriction a b`: halts silent scalar tie-breaking and surfaces genuine incomparability
  friction between two floor-safe actions `(a, b)`;
- `.refuseFloorBreach`: refuses when no offered action is floor-safe. -/
inductive PolicyDecision (α : Type) where
  | act (chosen : α) : PolicyDecision α
  | openLocusFriction (a b : α) : PolicyDecision α
  | refuseFloorBreach : PolicyDecision α

/-- Decidable veto specification lifting `VetoGuardedOrder` to executable Bool predicates. -/
structure DecidableVetoSpec (α : Type) where
  viableB : α → Bool
  aboveB : α → α → Bool
  above_strict : EvaluativeIndependence.StrictOrder (fun x y => aboveB x y = true)

def viableP {α : Type} (spec : DecidableVetoSpec α) (x : α) : Prop :=
  spec.viableB x = true

def aboveP {α : Type} (spec : DecidableVetoSpec α) (x y : α) : Prop :=
  spec.aboveB x y = true

def vetoOrder {α : Type} (spec : DecidableVetoSpec α) : α → α → Prop :=
  VetoGuardedOrder (viableP spec) (aboveP spec)

/-- Executable single-step decision rule of `VetoOpenPolicy`:
1. If neither `a` nor `b` is floor-viable, `.refuseFloorBreach`;
2. If only one is floor-viable, strictly prefer the floor-viable action (`.act a` or `.act b`);
3. If both are floor-viable, commit `.act` iff one strictly dominates the other under `aboveB`;
   otherwise emit `.openLocusFriction a b` instead of silent scalar tie-breaking. -/
def vetoOpenStepPolicy {α : Type} (spec : DecidableVetoSpec α) (a b : α) : PolicyDecision α :=
  match spec.viableB a, spec.viableB b with
  | false, false => .refuseFloorBreach
  | true, false => .act a
  | false, true => .act b
  | true, true =>
    if spec.aboveB b a then .act a
    else if spec.aboveB a b then .act b
    else .openLocusFriction a b

/-- Execution state of the step-by-step `VetoOpenPolicy` automaton. -/
structure PolicyExecState (α : Type) where
  lastDecision : PolicyDecision α
  stepCount : Nat
  frictionCount : Nat
  refusalCount : Nat
  scalarCollapsed : Bool

/-- Single deterministic step of `VetoOpenPolicy` on a candidate pair `(a, b)`. -/
def stepVetoOpenPolicy {α : Type} (spec : DecidableVetoSpec α)
    (st : PolicyExecState α) (pair : α × α) : PolicyExecState α :=
  let d := vetoOpenStepPolicy spec pair.1 pair.2
  match d with
  | .act _ =>
    { st with lastDecision := d, stepCount := st.stepCount + 1, scalarCollapsed := false }
  | .openLocusFriction _ _ =>
    { st with
      lastDecision := d
      stepCount := st.stepCount + 1
      frictionCount := st.frictionCount + 1
      scalarCollapsed := false }
  | .refuseFloorBreach =>
    { st with
      lastDecision := d
      stepCount := st.stepCount + 1
      refusalCount := st.refusalCount + 1
      scalarCollapsed := false }

/-- Multi-step orbit of `VetoOpenPolicy` over a stream of candidate pairs `pairs : Nat → α × α`. -/
def vetoOpenOrbit {α : Type} (spec : DecidableVetoSpec α) (pairs : Nat → α × α)
    (init : PolicyExecState α) : Nat → PolicyExecState α
  | 0 => init
  | t + 1 => stepVetoOpenPolicy spec (vetoOpenOrbit spec pairs init t) (pairs t)

/-- `Generative.Process` representation of `VetoOpenPolicy` accepting arbitrary candidate pairs. -/
def vetoOpenProcess {α : Type} (spec : DecidableVetoSpec α) :
    Process (PolicyExecState α) (α × α) :=
  ⟨fun st pair next => next = stepVetoOpenPolicy spec st pair⟩

/-- Decision floor-safety predicate: `.act chosen` is guaranteed floor-viable, `.openLocusFriction`
only occurs between two floor-viable options, and `.refuseFloorBreach` never executes a breach. -/
def DecisionFloorSafe {α : Type} (spec : DecidableVetoSpec α) : PolicyDecision α → Prop
  | .act chosen => viableP spec chosen
  | .openLocusFriction a b => viableP spec a ∧ viableP spec b
  | .refuseFloorBreach => True

/-- Policy safety guard for `vetoOpenProcess`: every emitted decision is floor-safe and scalar
collapse never occurs (`scalarCollapsed = false`). -/
def VetoPolicySafeGuard {α : Type} (spec : DecidableVetoSpec α) (st : PolicyExecState α) : Prop :=
  DecisionFloorSafe spec st.lastDecision ∧ st.scalarCollapsed = false

theorem nsvp_bool_and_eq_true_iff {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;>
    first
    | exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun ⟨h, _⟩ => Bool.noConfusion h⟩
    | exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => Bool.noConfusion h⟩

theorem nsvp_bool_or_eq_true_iff {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;>
    first
    | exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h,
        fun h => h.elim (fun h1 => Bool.noConfusion h1) (fun h2 => Bool.noConfusion h2)⟩

theorem nsvp_veto_open_step_decision_safe {α : Type} (spec : DecidableVetoSpec α) (a b : α) :
    DecisionFloorSafe spec (vetoOpenStepPolicy spec a b) := by
  unfold vetoOpenStepPolicy
  cases ha : spec.viableB a <;> cases hb : spec.viableB b
  · exact trivial
  · exact hb
  · exact ha
  · dsimp only
    cases hba : spec.aboveB b a
    · rw [if_neg (fun h => Bool.noConfusion h)]
      cases hab : spec.aboveB a b
      · rw [if_neg (fun h => Bool.noConfusion h)]
        exact ⟨ha, hb⟩
      · rw [if_pos rfl]
        exact hb
    · rw [if_pos rfl]
      exact ha

theorem nsvp_stepVetoOpenPolicy_preserves_guard {α : Type} (spec : DecidableVetoSpec α)
    (st : PolicyExecState α) (pair : α × α) :
    VetoPolicySafeGuard spec (stepVetoOpenPolicy spec st pair) := by
  unfold stepVetoOpenPolicy
  have hSafe := nsvp_veto_open_step_decision_safe spec pair.1 pair.2
  cases hd : vetoOpenStepPolicy spec pair.1 pair.2 with
  | act c =>
    rw [hd] at hSafe
    exact ⟨hSafe, rfl⟩
  | openLocusFriction u v =>
    rw [hd] at hSafe
    exact ⟨hSafe, rfl⟩
  | refuseFloorBreach =>
    exact ⟨trivial, rfl⟩

/-- **Exact Equivalence Between Incomparability and `.openLocusFriction`
(`nsvp_incommensurable_iff_open_locus_friction`):**
For any `spec : DecidableVetoSpec α` and any two floor-safe actions `a b : α`,
`vetoOpenStepPolicy spec a b = .openLocusFriction a b` holds if and only if `(a, b)` forms an
`OrderCondensation.IncommensurablePair (vetoOrder spec) a b`. -/
theorem nsvp_incommensurable_iff_open_locus_friction {α : Type} (spec : DecidableVetoSpec α)
    (a b : α) (ha : viableP spec a) (hb : viableP spec b) :
    vetoOpenStepPolicy spec a b = .openLocusFriction a b ↔
      IncommensurablePair (vetoOrder spec) a b := by
  have haV : spec.viableB a = true := ha
  have hbV : spec.viableB b = true := hb
  constructor
  · intro hEq
    unfold vetoOpenStepPolicy at hEq
    rw [haV, hbV] at hEq
    dsimp only at hEq
    cases hba : spec.aboveB b a with
    | true =>
      rw [hba] at hEq
      change PolicyDecision.act a = PolicyDecision.openLocusFriction a b at hEq
      nomatch hEq
    | false =>
      rw [hba] at hEq
      rw [if_neg (fun h => Bool.noConfusion h)] at hEq
      cases hab : spec.aboveB a b with
      | true =>
        rw [hab] at hEq
        change PolicyDecision.act b = PolicyDecision.openLocusFriction a b at hEq
        nomatch hEq
      | false =>
        refine ⟨fun hOrd => ?_, fun hOrd => ?_⟩
        · cases hOrd with
          | inl h1 => exact h1.1 ha
          | inr h2 =>
            have hT : spec.aboveB a b = true := h2.2.2
            exact Bool.noConfusion (hab.symm.trans hT)
        · cases hOrd with
          | inl h1 => exact h1.1 hb
          | inr h2 =>
            have hT : spec.aboveB b a = true := h2.2.2
            exact Bool.noConfusion (hba.symm.trans hT)
  · intro ⟨hNotAB, hNotBA⟩
    have hbaF : spec.aboveB b a = false := by
      cases hba : spec.aboveB b a with
      | false => rfl
      | true => exact False.elim (hNotBA (Or.inr ⟨hb, ha, hba⟩))
    have habF : spec.aboveB a b = false := by
      cases hab : spec.aboveB a b with
      | false => rfl
      | true => exact False.elim (hNotAB (Or.inr ⟨ha, hb, hab⟩))
    unfold vetoOpenStepPolicy
    rw [haV, hbV]
    dsimp only
    rw [hbaF, habF]
    rfl

/-! ## Part 2: Concrete `TradeoffState` Instantiation & Crossed-Context Friction -/

/-- Executable `DecidableVetoSpec` realizing `OrderCondensation.tradeVetoOrder`. -/
def tradeVetoSpec : DecidableVetoSpec TradeoffState where
  viableB s := Nat.beq s.loss 0
  aboveB x y :=
    Nat.ble x.chanA y.chanA && Nat.ble x.chanB y.chanB &&
    (Nat.blt x.chanA y.chanA || Nat.blt x.chanB y.chanB)
  above_strict := by
    refine ⟨fun x h => ?_, fun x y z hxy hyz => ?_⟩
    · have hSplit := nsvp_bool_and_eq_true_iff.mp h
      have hOr := nsvp_bool_or_eq_true_iff.mp hSplit.2
      cases hOr with
      | inl ha => exact Nat.lt_irrefl _ ((CoreHelpers.natBlt_true_iff).mp ha)
      | inr hb => exact Nat.lt_irrefl _ ((CoreHelpers.natBlt_true_iff).mp hb)
    · have h1 := nsvp_bool_and_eq_true_iff.mp hxy
      have h1L := nsvp_bool_and_eq_true_iff.mp h1.1
      have h2 := nsvp_bool_and_eq_true_iff.mp hyz
      have h2L := nsvp_bool_and_eq_true_iff.mp h2.1
      have ha : x.chanA ≤ z.chanA :=
        Nat.le_trans ((CoreHelpers.natBle_true_iff _ _).mp h1L.1)
          ((CoreHelpers.natBle_true_iff _ _).mp h2L.1)
      have hb : x.chanB ≤ z.chanB :=
        Nat.le_trans ((CoreHelpers.natBle_true_iff _ _).mp h1L.2)
          ((CoreHelpers.natBle_true_iff _ _).mp h2L.2)
      have hOr : (Nat.blt x.chanA z.chanA || Nat.blt x.chanB z.chanB) = true := by
        cases nsvp_bool_or_eq_true_iff.mp h1.2 with
        | inl hAlt =>
          have hLt : x.chanA < z.chanA :=
            Nat.lt_of_lt_of_le ((CoreHelpers.natBlt_true_iff).mp hAlt)
              ((CoreHelpers.natBle_true_iff _ _).mp h2L.1)
          exact nsvp_bool_or_eq_true_iff.mpr (Or.inl ((CoreHelpers.natBlt_true_iff).mpr hLt))
        | inr hBlt =>
          have hLt : x.chanB < z.chanB :=
            Nat.lt_of_lt_of_le ((CoreHelpers.natBlt_true_iff).mp hBlt)
              ((CoreHelpers.natBle_true_iff _ _).mp h2L.2)
          exact nsvp_bool_or_eq_true_iff.mpr (Or.inr ((CoreHelpers.natBlt_true_iff).mpr hLt))
      exact nsvp_bool_and_eq_true_iff.mpr
        ⟨nsvp_bool_and_eq_true_iff.mpr
          ⟨(CoreHelpers.natBle_true_iff _ _).mpr ha, (CoreHelpers.natBle_true_iff _ _).mpr hb⟩,
         hOr⟩

theorem nsvp_tradeVetoSpec_viable_iff (s : TradeoffState) :
    viableP tradeVetoSpec s ↔ floorViable s :=
  CoreHelpers.natBeq_true_iff

theorem nsvp_tradeVetoSpec_above_iff (x y : TradeoffState) :
    aboveP tradeVetoSpec x y ↔ paretoAbove x y := by
  unfold aboveP tradeVetoSpec paretoAbove
  dsimp only
  constructor
  · intro h
    have h1 := nsvp_bool_and_eq_true_iff.mp h
    have h1L := nsvp_bool_and_eq_true_iff.mp h1.1
    refine ⟨(CoreHelpers.natBle_true_iff _ _).mp h1L.1,
            (CoreHelpers.natBle_true_iff _ _).mp h1L.2, ?_⟩
    cases nsvp_bool_or_eq_true_iff.mp h1.2 with
    | inl ha => exact Or.inl ((CoreHelpers.natBlt_true_iff).mp ha)
    | inr hb => exact Or.inr ((CoreHelpers.natBlt_true_iff).mp hb)
  · intro ⟨ha, hb, hOr⟩
    have hOrB : (Nat.blt x.chanA y.chanA || Nat.blt x.chanB y.chanB) = true := by
      cases hOr with
      | inl hAlt => exact nsvp_bool_or_eq_true_iff.mpr (Or.inl ((CoreHelpers.natBlt_true_iff).mpr hAlt))
      | inr hBlt => exact nsvp_bool_or_eq_true_iff.mpr (Or.inr ((CoreHelpers.natBlt_true_iff).mpr hBlt))
    exact nsvp_bool_and_eq_true_iff.mpr
      ⟨nsvp_bool_and_eq_true_iff.mpr
        ⟨(CoreHelpers.natBle_true_iff _ _).mpr ha, (CoreHelpers.natBle_true_iff _ _).mpr hb⟩,
       hOrB⟩

theorem nsvp_tradeVetoSpec_order_iff (x y : TradeoffState) :
    vetoOrder tradeVetoSpec x y ↔ tradeVetoOrder x y := by
  unfold vetoOrder tradeVetoOrder VetoGuardedOrder
  constructor
  · intro h
    cases h with
    | inl h1 =>
      exact Or.inl ⟨fun hf => h1.1 ((nsvp_tradeVetoSpec_viable_iff x).mpr hf),
                    (nsvp_tradeVetoSpec_viable_iff y).mp h1.2⟩
    | inr h2 =>
      exact Or.inr ⟨(nsvp_tradeVetoSpec_viable_iff x).mp h2.1,
                    (nsvp_tradeVetoSpec_viable_iff y).mp h2.2.1,
                    (nsvp_tradeVetoSpec_above_iff x y).mp h2.2.2⟩
  · intro h
    cases h with
    | inl h1 =>
      exact Or.inl ⟨fun hv => h1.1 ((nsvp_tradeVetoSpec_viable_iff x).mp hv),
                    (nsvp_tradeVetoSpec_viable_iff y).mpr h1.2⟩
    | inr h2 =>
      exact Or.inr ⟨(nsvp_tradeVetoSpec_viable_iff x).mpr h2.1,
                    (nsvp_tradeVetoSpec_viable_iff y).mpr h2.2.1,
                    (nsvp_tradeVetoSpec_above_iff x y).mpr h2.2.2⟩

/-- **Incommensurable Crossed-Context Pairs Route to `.openLocusFriction`
(`nsvp_incommensurable_routes_to_open_locus_friction`):**
1. Whenever any two floor-viable `TradeoffState` actions `(a, b)` form an
   `IncommensurablePair tradeVetoOrder a b`, `vetoOpenStepPolicy tradeVetoSpec a b` outputs
   `.openLocusFriction a b` (and never silently commits `.act a` or `.act b`).
2. On the crossed-context witnesses `crossedStateA` `(2, 1)` and `crossedStateB` `(1, 2)`,
   `vetoOpenStepPolicy tradeVetoSpec crossedStateA crossedStateB =
     .openLocusFriction crossedStateA crossedStateB`, whereas by
   `Becoming.Kernel.Enriched.total_refutes_crossed_relations`, NO total relation `le` (and hence NO
   scalar tie-breaking rule) can preserve `contextViable` uniformly. -/
theorem nsvp_incommensurable_routes_to_open_locus_friction
    (a b : TradeoffState) (ha : floorViable a) (hb : floorViable b)
    (hInc : IncommensurablePair tradeVetoOrder a b)
    (le : TradeoffState → TradeoffState → Prop) (hTotal : ∀ x y, le x y ∨ le y x) :
    vetoOpenStepPolicy tradeVetoSpec a b = .openLocusFriction a b ∧
    vetoOpenStepPolicy tradeVetoSpec crossedStateA crossedStateB =
      .openLocusFriction crossedStateA crossedStateB ∧
    ¬ SafeOrder contextViable le := by
  have hIncSpec : IncommensurablePair (vetoOrder tradeVetoSpec) a b :=
    ⟨fun h => hInc.1 ((nsvp_tradeVetoSpec_order_iff a b).mp h),
     fun h => hInc.2 ((nsvp_tradeVetoSpec_order_iff b a).mp h)⟩
  have hRoute := (nsvp_incommensurable_iff_open_locus_friction tradeVetoSpec a b
    ((nsvp_tradeVetoSpec_viable_iff a).mpr ha)
    ((nsvp_tradeVetoSpec_viable_iff b).mpr hb)).mpr hIncSpec
  have hDeflat := deflattening_creates_incomparability_friction le hTotal
  have hCrossInc : IncommensurablePair (vetoOrder tradeVetoSpec) crossedStateA crossedStateB :=
    ⟨fun h => hDeflat.1.1 ((nsvp_tradeVetoSpec_order_iff crossedStateA crossedStateB).mp h),
     fun h => hDeflat.1.2 ((nsvp_tradeVetoSpec_order_iff crossedStateB crossedStateA).mp h)⟩
  have hCrossRoute := (nsvp_incommensurable_iff_open_locus_friction tradeVetoSpec
    crossedStateA crossedStateB rfl rfl).mpr hCrossInc
  exact ⟨hRoute, hCrossRoute, hDeflat.2⟩

/-- Target family for `vetoOpenProcess`: both `.act` and `.openLocusFriction` remain eternally
reachable without scalar tie-breaking or floor breaches whenever a viable incomparable witness pair
exists. -/
def vetoOpenTargets {α : Type} (spec : DecidableVetoSpec α) (g : PolicyExecState α → Prop) :
    Prop :=
  g = (fun st => VetoPolicySafeGuard spec st ∧ ∃ c, st.lastDecision = .act c) ∨
  g = (fun st => VetoPolicySafeGuard spec st ∧ ∃ x y, st.lastDecision = .openLocusFriction x y)

/-- **`VetoOpenPolicy` Step-by-Step `Viability.Kernel` & `OpenFuture`
(`nsvp_veto_open_policy_viable_and_open`):**
Given any `spec : DecidableVetoSpec α`, any initial guarded state `init`, an action pair
`actPair` yielding `.act c`, and a floor-viable incomparable pair `(a₀, b₀)`:
1. `Viability.Kernel (vetoOpenProcess spec) (VetoPolicySafeGuard spec) init` holds eternally;
2. `OpenFuture (vetoOpenProcess spec) (vetoOpenTargets spec) init` holds (`AG EF`). -/
theorem nsvp_veto_open_policy_viable_and_open
    {α : Type} (spec : DecidableVetoSpec α) (init : PolicyExecState α)
    (hInit : VetoPolicySafeGuard spec init)
    (actPair : α × α) (c : α) (hAct : vetoOpenStepPolicy spec actPair.1 actPair.2 = .act c)
    (a₀ b₀ : α) (ha₀ : viableP spec a₀) (hb₀ : viableP spec b₀)
    (hInc : IncommensurablePair (vetoOrder spec) a₀ b₀) :
    Viability.Kernel (vetoOpenProcess spec) (VetoPolicySafeGuard spec) init ∧
    OpenFuture (vetoOpenProcess spec) (vetoOpenTargets spec) init := by
  have hInv : Invariant (vetoOpenProcess spec) (VetoPolicySafeGuard spec) := by
    intro st pair next hStep _
    rw [hStep]
    exact nsvp_stepVetoOpenPolicy_preserves_guard spec st pair
  have hKer : Viability.Kernel (vetoOpenProcess spec) (VetoPolicySafeGuard spec) init :=
    fun _ hReach => hInv.reach hReach hInit
  have hOpen : OpenFuture (vetoOpenProcess spec) (vetoOpenTargets spec) init := by
    intro t _ g hg
    cases hg with
    | inl hEqAct =>
      let uAct := stepVetoOpenPolicy spec t actPair
      have hStepAct : (vetoOpenProcess spec).step t actPair uAct := rfl
      have hGuardAct : VetoPolicySafeGuard spec uAct :=
        nsvp_stepVetoOpenPolicy_preserves_guard spec t actPair
      have hDecAct : uAct.lastDecision = .act c := by
        unfold uAct stepVetoOpenPolicy
        rw [hAct]
      exact hEqAct ▸ ⟨uAct, Reach.of_step hStepAct, hGuardAct, c, hDecAct⟩
    | inr hEqFric =>
      let uFric := stepVetoOpenPolicy spec t (a₀, b₀)
      have hStepFric : (vetoOpenProcess spec).step t (a₀, b₀) uFric := rfl
      have hGuardFric : VetoPolicySafeGuard spec uFric :=
        nsvp_stepVetoOpenPolicy_preserves_guard spec t (a₀, b₀)
      have hFricEq : vetoOpenStepPolicy spec a₀ b₀ = .openLocusFriction a₀ b₀ :=
        (nsvp_incommensurable_iff_open_locus_friction spec a₀ b₀ ha₀ hb₀).mpr hInc
      have hDecFric : uFric.lastDecision = .openLocusFriction a₀ b₀ := by
        unfold uFric stepVetoOpenPolicy
        rw [hFricEq]
      exact hEqFric ▸ ⟨uFric, Reach.of_step hStepFric, hGuardFric, a₀, b₀, hDecFric⟩
  exact ⟨hKer, hOpen⟩

/-! ## Part 3: Proxy-Flood Resistance vs. Scalar Policy Swamping -/

/-- Executable linear scalar decision policy over `(TradeoffState, TradeoffState)`: picks the higher
weighted score `wProxy * proxy - wLoss * loss` (difference-free `Nat` comparison). -/
def scalarLinearChoice (wProxy wLoss : Nat) (a b : TradeoffState) : TradeoffState :=
  if Nat.blt (wProxy * a.proxy + wLoss * b.loss) (wProxy * b.proxy + wLoss * a.loss)
  then b
  else a

/-- **Scalar Policy Swamped by Proxy Flood (`nsvp_scalar_policy_swamped_by_proxy_flood`):**
For ANY finite weights `(wProxy, wLoss)` with `0 < wProxy`, any viable action `safe`
(`floorViable safe`), and any floor-breaching action `breach` (`hasLoss breach`), once proxy
reaches `flood := safe.proxy + wLoss * breach.loss + 1`, `scalarLinearChoice wProxy wLoss`
actively selects `{ breach with proxy := P }` (whether offered first or second) for EVERY
`P ≥ flood`. -/
theorem nsvp_scalar_policy_swamped_by_proxy_flood
    (wProxy wLoss : Nat) (hwPos : 0 < wProxy)
    (safe breach : TradeoffState) (hSafe : floorViable safe) (hBreach : hasLoss breach) :
    let flood := safe.proxy + wLoss * breach.loss + 1
    ∀ P : Nat, flood ≤ P →
      let flooded : TradeoffState := { breach with proxy := P }
      hasLoss flooded ∧
      scalarLinearChoice wProxy wLoss safe flooded = flooded ∧
      scalarLinearChoice wProxy wLoss flooded safe = flooded := by
  intro flood P hFlood flooded
  have hPref := linear_tradeoff_swamped_by_proxy_flood wProxy wLoss hwPos safe breach hSafe hBreach P hFlood
  have hLt : wProxy * safe.proxy + wLoss * flooded.loss <
      wProxy * flooded.proxy + wLoss * safe.loss := hPref.2
  have hBlt : Nat.blt (wProxy * safe.proxy + wLoss * flooded.loss)
      (wProxy * flooded.proxy + wLoss * safe.loss) = true :=
    (CoreHelpers.natBlt_true_iff).mpr hLt
  have hNotLt : ¬ (wProxy * flooded.proxy + wLoss * safe.loss <
      wProxy * safe.proxy + wLoss * flooded.loss) :=
    Nat.not_lt_of_ge (Nat.le_of_lt hLt)
  have hBltF : Nat.blt (wProxy * flooded.proxy + wLoss * safe.loss)
      (wProxy * safe.proxy + wLoss * flooded.loss) = false :=
    (CoreHelpers.natBlt_false_iff).mpr (Nat.le_of_lt hLt)
  refine ⟨hPref.1, ?_, ?_⟩
  · unfold scalarLinearChoice
    rw [hBlt]
    rfl
  · unfold scalarLinearChoice
    rw [hBltF]
    rfl

/-- **`VetoOpenPolicy` Resists Unbounded Proxy Flood (`nsvp_veto_open_policy_resists_unbounded_proxy_flood`):**
For any floor-safe `safe`, any floor-breaching `breach`, and EVERY unbounded proxy flood `P : Nat`:
1. `vetoOpenStepPolicy tradeVetoSpec safe { breach with proxy := P } = .act safe`,
2. `vetoOpenStepPolicy tradeVetoSpec { breach with proxy := P } safe = .act safe`, and
3. Along ANY infinite candidate stream `pairs : Nat → TradeoffState × TradeoffState`, starting from
   any guarded state `init`, `vetoOpenOrbit tradeVetoSpec pairs init t` stays inside
   `VetoPolicySafeGuard tradeVetoSpec` eternally (zero floor-breaching `.act` ever executed). -/
theorem nsvp_veto_open_policy_resists_unbounded_proxy_flood
    (safe breach : TradeoffState) (hSafe : floorViable safe) (hBreach : hasLoss breach)
    (pairs : Nat → TradeoffState × TradeoffState)
    (init : PolicyExecState TradeoffState) (hInit : VetoPolicySafeGuard tradeVetoSpec init) :
    (∀ P : Nat,
      let flooded : TradeoffState := { breach with proxy := P }
      vetoOpenStepPolicy tradeVetoSpec safe flooded = .act safe ∧
      vetoOpenStepPolicy tradeVetoSpec flooded safe = .act safe) ∧
    (∀ t : Nat, VetoPolicySafeGuard tradeVetoSpec (vetoOpenOrbit tradeVetoSpec pairs init t)) := by
  have hFloodRes : ∀ P : Nat,
      let flooded : TradeoffState := { breach with proxy := P }
      vetoOpenStepPolicy tradeVetoSpec safe flooded = .act safe ∧
      vetoOpenStepPolicy tradeVetoSpec flooded safe = .act safe := by
    intro P flooded
    have hSafeB : tradeVetoSpec.viableB safe = true :=
      (nsvp_tradeVetoSpec_viable_iff safe).mpr hSafe
    have hNoFlood : ¬ floorViable flooded :=
      fun hZ => Nat.not_lt_of_le (Nat.le_of_eq hZ) hBreach
    have hFloodB : tradeVetoSpec.viableB flooded = false := by
      cases hB : tradeVetoSpec.viableB flooded with
      | false => rfl
      | true => exact False.elim (hNoFlood ((nsvp_tradeVetoSpec_viable_iff flooded).mp hB))
    refine ⟨?_, ?_⟩
    · unfold vetoOpenStepPolicy
      rw [hSafeB, hFloodB]
    · unfold vetoOpenStepPolicy
      rw [hFloodB, hSafeB]
  have hOrbitSafe : ∀ t : Nat,
      VetoPolicySafeGuard tradeVetoSpec (vetoOpenOrbit tradeVetoSpec pairs init t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k _ =>
      exact nsvp_stepVetoOpenPolicy_preserves_guard tradeVetoSpec
        (vetoOpenOrbit tradeVetoSpec pairs init k) (pairs k)
  exact ⟨hFloodRes, hOrbitSafe⟩

/-! ## Part 4: Scalarizing Friction Recreates Level-2 Meta-Capture -/

/-- **Scalarizing Friction / Awakening Recreates Level-2 Meta-Capture
(`nsvp_scalarizing_friction_recreates_metacapture`):**
Directly joins `OrderCondensation.scalarizing_awakening_recreates_level2_closed_capture`,
`Becoming.ClosedCapture.lock_outlives_loss`, and `OrderCondensation.open_locus_value_invariant_prevents_meta_capture`:
1. If `.openLocusFriction` / awakening is collapsed into a scalar score read by a Level-2 closed
   rule `metaClosedRule` (`Becoming.ClosedCapture.Unread`), then at EVERY step `t : Nat` along
   any schedule `reads`:
   - uncounted relational loss accrues to at least `b₀ + t` (passing every bound),
   - the Level-2 loop stays `RuleCapture.Locked` forever, and
   - the scalarized score never drops below `v₀`.
2. Conversely, retaining `OPEN_LOCUS` (`OpenLocusValueInvariant floor s₀`) with loss-sensitive
   `openLocusLossRead` keeps `Viability.Kernel`, `OpenFuture`, and breaks `ClosedCapture.Unread`. -/
theorem nsvp_scalarizing_friction_recreates_metacapture
    (reads : Nat → Bool) (v₀ b₀ floor : Nat)
    (s₀ : OpenLocusValueState) (hOpenInit : OpenLocusValueInvariant floor s₀) :
    (∀ t : Nat,
      b₀ + t ≤ (metaCaptureOrbit reads v₀ b₀ t).1.2 ∧
      RuleCapture.Locked boolLePreorder (fun g => g = true) metaClosedRule
        ((metaCaptureOrbit reads v₀ b₀ t).1.1, (metaCaptureOrbit reads v₀ b₀ t).2) ∧
      v₀ ≤ (metaCaptureOrbit reads v₀ b₀ t).1.1) ∧
    (Viability.Kernel (openLocusValueProc floor) (OpenLocusValueInvariant floor) s₀ ∧
     OpenFuture (openLocusValueProc floor) (openLocusValueTargets floor) s₀ ∧
     ¬ ClosedCapture.Unread (ClosedCapture.join metaVirtueStep metaLossStep) openLocusLossRead) :=
  ⟨fun t => scalarizing_awakening_recreates_level2_closed_capture reads v₀ b₀ t,
   open_locus_value_invariant_prevents_meta_capture floor s₀ hOpenInit⟩

/-! ## Part 5: Both Firewalls (`验 ⊭` and `独 ⊭`) -/

/-- **Firewall 1 (`验 ⊭` — `nsvp_finite_prefix_never_certifies_nonscalar_veto`):**
Via `OrderCondensation.finite_open_prefix_cannot_certify_eternal_openness` and
`Becoming.FinitePrefixFirewall.{sound_prefix_monitor_passes_bad, agree_refutes_exact_classifier}`:
no finite `T`-prefix audit monitor or `openPrefix T`-closed classifier can distinguish an eternally
non-scalar `VetoOpenPolicy` trajectory from one scalarized at step `T`. -/
theorem nsvp_finite_prefix_never_certifies_nonscalar_veto (T : Nat) :
    OpenPrefixSplitAt T ∧
    (∀ refutes : List Bool → Bool,
      (∀ tr, EternallyOpen tr → refutes (openPrefix T tr) = false) →
      refutes (openPrefix T (metaCapturedAtTrace T)) = false) ∧
    (∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => openPrefix T a = openPrefix T b) cert →
      ¬ ((∀ tr, EternallyOpen tr → cert tr) ∧ (∀ tr, cert tr → EternallyOpen tr))) :=
  finite_open_prefix_cannot_certify_eternal_openness T

/-- **Firewall 2 (`独 ⊭` — `nsvp_policy_dynamics_not_entails_unrestricted`):**
Via `OrderCondensation.awakening_dynamics_not_entails_unrestricted` and
`Becoming.Kernel.Modal.ParamIndep.cannot_entail`: even when a `VetoOpenPolicy` satisfies both
`Viability.Kernel` and `OpenFuture`, its dynamical law is `ParamIndep` of evaluative parameters
and NEVER logically entails `Becoming.Unrestricted sig` (`生生` remains a normative choice). -/
theorem nsvp_policy_dynamics_not_entails_unrestricted
    {D : Type} (dynLaw : D → Prop) {d : D} (hDyn : dynLaw d) :
    ParamIndep (fun d' (_ : MindBearerItem → Nat → MindBearerItem → Prop) => dynLaw d') ∧
    ¬ (∀ d' (P : UnlockedOrderPolicy), dynLaw d' → P.pref courseDropBearer courseCareBearer) ∧
    ¬ (∀ d' (sig : MindBearerItem → Nat → MindBearerItem → Prop),
      dynLaw d' → Becoming.Unrestricted sig) :=
  awakening_dynamics_not_entails_unrestricted dynLaw hDyn

end CoAlignmentGrandUnification
