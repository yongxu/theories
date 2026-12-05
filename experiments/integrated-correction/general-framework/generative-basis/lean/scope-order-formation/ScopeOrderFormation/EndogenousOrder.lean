import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.Viability
import Becoming.Weightings
import Becoming.Clearing
import Becoming.EvaluativeIndependence
import Becoming.FinitePrefixFirewall
import FrontierB.RevealedPreferenceCore

/-!
# Endogenous Self-Boundary & Revealed Order Formation (`ScopeOrderFormation.EndogenousOrder`)

Row `FPC7` (Deep-Water 3, Method §12 Open Item 12), Part 1. Pure `0`-axiom (`[]`), `Init`-only L1
module (`0` Mathlib, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`,
`0` warnings).

Formalizes how a persisting formation with finite reserve and selective action dynamics inside one
causal flow endogenously induces BOTH:
1. A **revealed causal scope** (`EndoRelevantAt`), read directly from reserve viability dynamics
   without pre-supplying `own` or a `Weighting`, matching the reciprocal dependence closure
   (`EvaluativeIndependence.ReachesAlong recRel · center`) under closed reciprocal coupling within
   viability horizon `H` (`endogenous_scope_matches_reciprocal_closure`,
   `endogenous_scope_iff_reciprocal_of_indicator`).
2. A **revealed partial order** over courses (`horizonViabilityPolicy` via
   `FrontierB.RevealedPreferenceCore.ChoicePolicy`, plus multi-context `SurvivalDominates`):
   - **(a) Self-Concerned Widening Alignment (`endogenous_viability_policy_induces_increasingInOwn`):**
     Under closed reciprocal coupling within horizon `H`, the reserve-maximizing operational policy
     is `MenuValid`, `ContractConsistent`, induces a `StrictOrder`, and satisfies
     `Becoming.Weighting.IncreasingInOwn` on its endogenously induced reciprocal scope (with
     non-vacuous non-additive reserve-flow witness `clearing_reserve_formation_witness`).
   - **(b) Strict Partiality & Anti-Collapse to Scalar Utility (`crossed_survival_refutes_scalar_utility`):**
     Under crossed survival contexts, endogenous multi-context survival dominance
     (`SurvivalDominates`) is a `StrictOrder` that stays strictly partial, and by
     `Becoming.Kernel.Enriched.total_refutes_crossed_relations` NO total relation and NO scalar
     utility `u : Course → Nat` can preserve viability uniformly across contexts (with concrete
     reserve-updating 2-context witness `crossed_context_reserve_witness`).
   - **(c) Sharp Failure Walls & Firewall 1:**
     - Short-horizon blindness (`short_horizon_blind_to_delayed_reflux`): a delayed-reflux feeder
       stays invisible within buffer horizon `H = 1` and enters revealed scope only at `H = 2`.
     - Firewall 1 (`finite_prefix_never_certifies_reciprocal_scope`): calling
       `Becoming.FinitePrefixFirewall`, no sound finite-prefix monitor up to any horizon `T` can
       certify eternal reciprocal scope membership.
     - Passive persistence vs. proxy capture (`passive_filter_and_proxy_capture_wall`): eternal
       viability alone is a unary filter on surviving courses, while myopic proxy selection stays a
       `StrictOrder` yet strictly inverts `Weighting.IncreasingInOwn`.

Rule-2 empirical falsifiers (what would refute applying these theorems to an actual agent):
1. Observed persistent choices that violate `MenuValid`, `ContractConsistent`, or transitivity
   (`RevealedPreferenceCore.cyclic_choice_refutes_transitivity`).
2. Observed persistence under a myopic proxy that sacrifices a delayed reciprocal feeder before its
   reflux arrives (`short_horizon_blind_to_delayed_reflux`).
3. Any empirical test treating a finite-horizon passing prefix as certification of eternal coupling
   (`finite_prefix_never_certifies_reciprocal_scope`, Firewall 1).
-/

namespace ScopeOrderFormation.EndogenousOrder

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Generative
open FrontierB.RevealedPreferenceCore

/-! ## Section 1: Finite-Reserve Formation Dynamics & Endogenous Revealed Scope -/

set_option genInjectivity false in
/-- A persisting formation inside one causal flow, tracking a finite reserve `Nat` above viability
`floor` under course-dependent discrete transition `step : (X → Bool) → Nat → Nat` over a finite
process list `items : List X`. No `own` predicate or `Weighting` is pre-supplied. -/
structure ReserveFormation (X : Type) where
  items : List X
  eqX : X → X → Bool
  eqX_true : ∀ x y, eqX x y = true ↔ x = y
  floor : Nat
  initRes : Nat
  step : (X → Bool) → Nat → Nat

/-- Deterministic reserve trajectory of formation `F` under course `c`. -/
def ReserveFormation.orbit {X : Type} (F : ReserveFormation X) (c : X → Bool) : Nat → Nat
  | 0 => F.initRes
  | t + 1 => F.step c (F.orbit c t)

/-- Deterministic single-action `Generative.Process` on reserve levels induced by course `c`. -/
def ReserveFormation.proc {X : Type} (F : ReserveFormation X) (c : X → Bool) : Process Nat Unit :=
  ⟨fun r _ r' => r' = F.step c r⟩

/-- Reserve viability guard: reserve remains at or above `F.floor`. -/
def ReserveFormation.guard {X : Type} (F : ReserveFormation X) (r : Nat) : Prop :=
  F.floor ≤ r

/-- Eternal viability of formation `F` under course `c` (`Becoming.Viability.Kernel`). -/
def ReserveFormation.CourseViable {X : Type} (F : ReserveFormation X) (c : X → Bool) : Prop :=
  Viability.Kernel (F.proc c) F.guard F.initRes

/-- Standard discrete reserve-updating step with absorbing collapse below `floor`:
while `floor ≤ r`, reserve updates to `(r + renew c) - draw c`; below `floor`, it collapses to `0`. -/
def flooredReserveStep {X : Type} (floor : Nat) (renew draw : (X → Bool) → Nat)
    (c : X → Bool) (r : Nat) : Nat :=
  match Nat.ble floor r with
  | false => 0
  | true => (r + renew c) - draw c

/-- Exact agreement between `F.orbit c t` and `Viability.iterMap (F.step c) t F.initRes`. -/
theorem ReserveFormation.orbit_eq_iterMap {X : Type} (F : ReserveFormation X) (c : X → Bool) :
    ∀ t : Nat, F.orbit c t = Viability.iterMap (F.step c) t F.initRes
  | 0 => rfl
  | k + 1 =>
    (congrArg (F.step c) (F.orbit_eq_iterMap c k)).trans
      (Viability.iterMap_succ_apply (F.step c) k F.initRes).symm

/-- Reachability along `F.proc c` coincides with lying on `F.orbit c`. -/
theorem ReserveFormation.reach_iff_orbit {X : Type} (F : ReserveFormation X) (c : X → Bool)
    (r : Nat) :
    Reach (F.proc c) F.initRes r ↔ ∃ t : Nat, F.orbit c t = r := by
  constructor
  · intro ⟨ws, hTr⟩
    have hEq := Viability.trace_detProcess_eq_iterMap (F.step c) hTr
    exact ⟨ws.length, (F.orbit_eq_iterMap c ws.length).trans hEq.symm⟩
  · intro ⟨t, ht⟩
    rw [F.orbit_eq_iterMap c t] at ht
    subst ht
    exact Viability.reach_detProcess_iterMap (F.step c) t F.initRes

/-- `CourseViable F c` holds iff `F.floor ≤ F.orbit c t` for every step `t : Nat`. -/
theorem ReserveFormation.courseViable_iff_all_orbit {X : Type} (F : ReserveFormation X)
    (c : X → Bool) :
    F.CourseViable c ↔ ∀ t : Nat, F.floor ≤ F.orbit c t := by
  constructor
  · intro hKer t
    exact hKer (F.orbit c t) ((F.reach_iff_orbit c (F.orbit c t)).mpr ⟨t, rfl⟩)
  · intro hAll r hReach
    obtain ⟨t, ht⟩ := (F.reach_iff_orbit c r).mp hReach
    rw [← ht]
    exact hAll t

/-- **Constructive Reserve Viability Certificate (`floored_sustainable_viable`):**
Whenever `floor ≤ initRes` and `draw c ≤ renew c`, a `flooredReserveStep` formation stays
at or above `initRes ≥ floor` eternally and belongs to `Viability.Kernel`. -/
theorem floored_sustainable_viable {X : Type} (floor : Nat) (renew draw : (X → Bool) → Nat)
    (F : ReserveFormation X)
    (hStep : ∀ c r, F.step c r = flooredReserveStep floor renew draw c r)
    (hFloor : F.floor = floor)
    {c : X → Bool} (hInit : floor ≤ F.initRes) (hSust : draw c ≤ renew c) :
    (∀ t : Nat, F.initRes ≤ F.orbit c t) ∧ F.CourseViable c := by
  have hStepMono : ∀ r, floor ≤ r → r ≤ flooredReserveStep floor renew draw c r := by
    intro r hr
    unfold flooredReserveStep
    have hBle : Nat.ble floor r = true := (CoreHelpers.natBle_true_iff floor r).mpr hr
    rw [hBle]
    have hLe : draw c + r ≤ r + renew c :=
      Nat.add_comm r (draw c) ▸ Nat.add_le_add_left hSust r
    exact Naturals.le_sub_of_add_le hLe
  have hGe : ∀ t : Nat, F.initRes ≤ F.orbit c t := by
    intro t
    induction t with
    | zero => exact Nat.le_refl F.initRes
    | succ k ih =>
      show F.initRes ≤ F.step c (F.orbit c k)
      rw [hStep c (F.orbit c k)]
      exact Nat.le_trans ih (hStepMono (F.orbit c k) (Nat.le_trans hInit ih))
  refine ⟨hGe, (F.courseViable_iff_all_orbit c).mpr fun t => ?_⟩
  rw [hFloor]
  exact Nat.le_trans hInit (hGe t)

/-- **Endogenous Revealed Causal Scope at Horizon `H` (`EndoRelevantAt`):**
Process `x` lies in formation `F`'s endogenously revealed viability scope at horizon `H` iff
admitting `x` strictly improves `F`'s horizon-`H` reserve on some course `c` not yet admitting `x`.
No `own` predicate or `Weighting` is pre-supplied. -/
def ReserveFormation.EndoRelevantAt {X : Type} (F : ReserveFormation X) (H : Nat) (x : X) : Prop :=
  ∃ c : X → Bool, c x = false ∧ F.orbit c H < F.orbit (admitOne F.eqX c x) H

/-- **Closed Reciprocal Coupling Within Horizon `H` (`ReciprocallyCoupledWithin`):**
Exact dynamical premises linking a causal-return relation `recRel` back to `center` with formation
`F`'s horizon-`H` reserve trajectory:
1. `F.orbit · H` depends only on `F.items`;
2. Admitting any listed process never lowers horizon-`H` reserve;
3. Every listed process in `ReachesAlong recRel · center` strictly raises horizon-`H` reserve when
   admitted;
4. Every listed process outside `ReachesAlong recRel · center` has zero effect on horizon-`H`
   reserve. -/
def ReserveFormation.ReciprocallyCoupledWithin {X : Type} (F : ReserveFormation X)
    (recRel : X → X → Prop) (center : X) (H : Nat) : Prop :=
  ScoreDependsOn F.items (fun c => F.orbit c H) ∧
  ScoreNonDecreasingOn F.items F.eqX (fun c => F.orbit c H) ∧
  ScoreRefluxSensitiveOn F.items F.eqX recRel center (fun c => F.orbit c H) ∧
  (∀ c x, x ∈ F.items → ¬ EvaluativeIndependence.ReachesAlong recRel x center → c x = false →
    F.orbit (admitOne F.eqX c x) H = F.orbit c H)

/-- **Theorem 1.1A (`endogenous_scope_matches_reciprocal_closure`, `0` axioms):**
Under `ReciprocallyCoupledWithin F recRel center H`, unconditionally (without even requiring
decidability of `ReachesAlong`):
1. Every listed process in `ReachesAlong recRel · center` IS endogenously revealed (`EndoRelevantAt`);
2. Every listed process outside `ReachesAlong recRel · center` is NOT endogenously revealed
   (`¬ EndoRelevantAt`). -/
theorem endogenous_scope_matches_reciprocal_closure {X : Type} (F : ReserveFormation X)
    (recRel : X → X → Prop) (center : X) (H : Nat)
    (hRecip : F.ReciprocallyCoupledWithin recRel center H) :
    (∀ x, x ∈ F.items → EvaluativeIndependence.ReachesAlong recRel x center →
      F.EndoRelevantAt H x) ∧
    (∀ x, x ∈ F.items → ¬ EvaluativeIndependence.ReachesAlong recRel x center →
      ¬ F.EndoRelevantAt H x) := by
  refine ⟨fun x hxMem hReach => ⟨fun _ => false, rfl, hRecip.2.2.1 (fun _ => false) x hxMem hReach rfl⟩,
    fun x hxMem hNotReach ⟨c, hcx, hLt⟩ => ?_⟩
  have hEq := hRecip.2.2.2 c x hxMem hNotReach hcx
  rw [hEq] at hLt
  exact Nat.lt_irrefl _ hLt

/-- **Theorem 1.1B (`endogenous_scope_iff_reciprocal_of_indicator`, `0` axioms):**
Given any Boolean indicator `endoScope : X → Bool` deciding `ReachesAlong recRel · center` on
`F.items`, `F.EndoRelevantAt H x`, `endoScope x = true`, and `ReachesAlong recRel x center` are
mutually equivalent on every listed process `x ∈ F.items`. -/
theorem endogenous_scope_iff_reciprocal_of_indicator {X : Type} (F : ReserveFormation X)
    (recRel : X → X → Prop) (center : X) (H : Nat)
    (endoScope : X → Bool)
    (hInd : ∀ x, x ∈ F.items →
      (endoScope x = true ↔ EvaluativeIndependence.ReachesAlong recRel x center))
    (hRecip : F.ReciprocallyCoupledWithin recRel center H) :
    ∀ x, x ∈ F.items →
      (F.EndoRelevantAt H x ↔ endoScope x = true) ∧
      (F.EndoRelevantAt H x ↔ EvaluativeIndependence.ReachesAlong recRel x center) := by
  have hMatch := endogenous_scope_matches_reciprocal_closure F recRel center H hRecip
  intro x hxMem
  have hIffInd : F.EndoRelevantAt H x ↔ endoScope x = true := by
    constructor
    · intro hRel
      cases hb : endoScope x with
      | true => rfl
      | false =>
        have hNotReach : ¬ EvaluativeIndependence.ReachesAlong recRel x center :=
          fun hr => Bool.noConfusion (hb.symm.trans ((hInd x hxMem).mpr hr))
        exact False.elim (hMatch.2 x hxMem hNotReach hRel)
    · intro hb
      exact hMatch.1 x hxMem ((hInd x hxMem).mp hb)
  exact ⟨hIffInd, hIffInd.trans (hInd x hxMem)⟩

/-! ## Section 2: Endogenous Revealed Preference & Self-Concerned Widening Alignment -/

/-- Bare operational menu choice policy induced by formation `F`'s horizon-`H` reserve dynamics
(no pre-supplied `Weighting`, utility table, or `own` predicate). -/
def horizonViabilityPolicy {X : Type} (F : ReserveFormation X) (H : Nat) :
    ChoicePolicy (X → Bool) :=
  scorePolicy (fun c => F.orbit c H)

/-- **Theorem 1.2 (`endogenous_viability_policy_induces_increasingInOwn`, `0` axioms):**
Under closed reciprocal coupling within viability horizon `H` (`ReciprocallyCoupledWithin`),
the bare reserve-viability policy `horizonViabilityPolicy F H`:
1. Is `MenuValid` and `ContractConsistent` (Sen's Property α);
2. Induces a `StrictOrder` `RevealedPref` over courses;
3. Endogenously identifies `endoScope` with `F.EndoRelevantAt H`;
4. Genuinely satisfies `Becoming.Weighting.IncreasingInOwn F.items endoScope` (self-concerned
   widening alignment), joining `Weighting.widensOwn_iff_every_increasingInOwn` and
   `Weighting.some_increasingInOwn_reverses`. -/
theorem endogenous_viability_policy_induces_increasingInOwn
    {X : Type} (F : ReserveFormation X)
    (recRel : X → X → Prop) (center : X) (H : Nat)
    (endoScope : X → Bool)
    (hInd : ∀ x, x ∈ F.items →
      (endoScope x = true ↔ EvaluativeIndependence.ReachesAlong recRel x center))
    (hRecip : F.ReciprocallyCoupledWithin recRel center H) :
    MenuValid (horizonViabilityPolicy F H) ∧
    ContractConsistent (horizonViabilityPolicy F H) ∧
    (∀ x, x ∈ F.items → (F.EndoRelevantAt H x ↔ endoScope x = true)) ∧
    EvaluativeIndependence.StrictOrder (RevealedPref (horizonViabilityPolicy F H)) ∧
    Weighting.IncreasingInOwn F.items endoScope (RevealedPref (horizonViabilityPolicy F H)) ∧
    (∀ a b : X → Bool,
      Weighting.WidensOn F.items a b →
      (∃ x, x ∈ F.items ∧ F.EndoRelevantAt H x ∧ a x = true ∧ b x = false) →
      RevealedPref (horizonViabilityPolicy F H) b a ∧
      (∀ R, Weighting.IncreasingInOwn F.items endoScope R → R b a)) ∧
    (∀ a b : X → Bool, Weighting.ExceedsOn F.items b a →
      ∃ R, Weighting.IncreasingInOwn F.items endoScope R ∧ R a b ∧ ¬ R b a) := by
  have hScope := endogenous_scope_iff_reciprocal_of_indicator F recRel center H endoScope hInd hRecip
  have hCore := revealed_reflux_policy_induces_increasingInOwn
    F.items F.eqX F.eqX_true recRel center endoScope hInd
    (horizonViabilityPolicy F H) (fun c => F.orbit c H)
    (scorePolicy_revealedPref_iff (fun c => F.orbit c H))
    hRecip.1 hRecip.2.1 hRecip.2.2.1
  refine ⟨scorePolicy_menuValid _, scorePolicy_contractConsistent _,
    fun x hx => (hScope x hx).1, hCore.1, hCore.2.1, ?_, hCore.2.2.2⟩
  intro a b hWid ⟨x, hxMem, hxRel, hax, hbx⟩
  exact hCore.2.2.1 a b hWid ⟨x, hxMem, (hScope x hxMem).2.mp hxRel, hax, hbx⟩

/-! ### Non-Vacuous Non-Additive Reserve-Flow Witness on `Becoming.Clearing` -/

/-- Non-additive synergistic renewal on `Clearing.Formation`:
- `∅ ↦ 0`
- `{.source} ↦ 1`, `{.clearer} ↦ 1`
- `{.source, .clearer} ↦ 4` (reciprocal sustenance strictly beats draw `2`)
- completely independent of the uncoupled one-way dependent `.dweller`. -/
def clearingRenew (c : Clearing.Formation → Bool) : Nat :=
  match c .source, c .clearer with
  | false, false => 0
  | true,  false => 1
  | false, true  => 1
  | true,  true  => 4

/-- Constant per-step metabolic draw `2`. -/
def clearingDraw (_ : Clearing.Formation → Bool) : Nat := 2

/-- Genuine finite-reserve formation on `Clearing.Formation` (`floor = 2`, `initRes = 4`). -/
def clearingReserveFormation : ReserveFormation Clearing.Formation where
  items := OpenFrontier.ConcernMorphogenesis.clearingItems
  eqX := clearingEq
  eqX_true := clearingEq_true_iff
  floor := 2
  initRes := 4
  step := flooredReserveStep 2 clearingRenew clearingDraw

/-- **Concrete Non-Vacuous Reserve-Formation Witness (`clearing_reserve_formation_witness`):**
On `clearingReserveFormation` (`floor = 2, initRes = 4`, `H = 1`):
1. Reciprocal coupling holds (`ReciprocallyCoupledWithin` for `clearingRefluxRel`, `.clearer`, `H = 1`);
2. Endogenous viability scope `EndoRelevantAt 1` matches `clearingRefluxClosure` (`{.source, .clearer}`),
   excluding `.dweller`;
3. `clearingRefluxClosure` (keeping `.source` and `.clearer`) lies in `Viability.Kernel`, whereas
   `clearingOnlyClearer` (dropping `.source`) crashes below `floor = 2` at step `3` (`reserve = 1 < 2`)
   and fails `CourseViable`;
4. `horizonViabilityPolicy clearingReserveFormation 1` is `MenuValid`, `ContractConsistent`,
   induces a `StrictOrder`, satisfies `Weighting.IncreasingInOwn` on `clearingRefluxClosure`,
   strictly prefers `clearingRefluxClosure` over `clearingOnlyClearer`, and leaves the one-way
   dependent `.dweller` unranked (`¬ RevealedPref ... clearingRefluxClosure clearingAll`). -/
theorem clearing_reserve_formation_witness :
    clearingReserveFormation.ReciprocallyCoupledWithin clearingRefluxRel .clearer 1 ∧
    (∀ x, x ∈ OpenFrontier.ConcernMorphogenesis.clearingItems →
      (clearingReserveFormation.EndoRelevantAt 1 x ↔
        OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure x = true)) ∧
    clearingReserveFormation.CourseViable OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure ∧
    ¬ clearingReserveFormation.CourseViable clearingOnlyClearer ∧
    Weighting.IncreasingInOwn OpenFrontier.ConcernMorphogenesis.clearingItems
      OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
      (RevealedPref (horizonViabilityPolicy clearingReserveFormation 1)) ∧
    RevealedPref (horizonViabilityPolicy clearingReserveFormation 1)
      clearingOnlyClearer OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure ∧
    ¬ RevealedPref (horizonViabilityPolicy clearingReserveFormation 1)
      OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
      OpenFrontier.ConcernMorphogenesis.clearingAll := by
  have hExt : ScoreDependsOn OpenFrontier.ConcernMorphogenesis.clearingItems
      (fun c => clearingReserveFormation.orbit c 1) := by
    intro c₁ c₂ hAgree
    have hs : c₁ .source = c₂ .source := hAgree .source (.head _)
    have hc : c₁ .clearer = c₂ .clearer := hAgree .clearer (.tail _ (.head _))
    change flooredReserveStep 2 clearingRenew clearingDraw c₁ 4 =
      flooredReserveStep 2 clearingRenew clearingDraw c₂ 4
    unfold flooredReserveStep clearingRenew clearingDraw
    rw [hs, hc]
  have hMono : ScoreNonDecreasingOn OpenFrontier.ConcernMorphogenesis.clearingItems clearingEq
      (fun c => clearingReserveFormation.orbit c 1) := by
    intro c x _ hcx
    change flooredReserveStep 2 clearingRenew clearingDraw c 4 ≤
      flooredReserveStep 2 clearingRenew clearingDraw (admitOne clearingEq c x) 4
    cases x with
    | source =>
      unfold flooredReserveStep clearingRenew clearingDraw admitOne clearingEq
      rw [hcx]
      cases c .clearer <;> exact by decide
    | clearer =>
      unfold flooredReserveStep clearingRenew clearingDraw admitOne clearingEq
      rw [hcx]
      cases c .source <;> exact by decide
    | dweller =>
      unfold flooredReserveStep clearingRenew clearingDraw admitOne clearingEq
      cases c .source <;> cases c .clearer <;> exact Nat.le_refl _
  have hStrict : ScoreRefluxSensitiveOn OpenFrontier.ConcernMorphogenesis.clearingItems clearingEq
      clearingRefluxRel .clearer (fun c => clearingReserveFormation.orbit c 1) := by
    intro c x _ hReach hcx
    have hBool : OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure x = true :=
      (clearingRefluxClosure_iff x).mpr hReach
    change flooredReserveStep 2 clearingRenew clearingDraw c 4 <
      flooredReserveStep 2 clearingRenew clearingDraw (admitOne clearingEq c x) 4
    cases x with
    | source =>
      unfold flooredReserveStep clearingRenew clearingDraw admitOne clearingEq
      rw [hcx]
      cases c .clearer <;> exact by decide
    | clearer =>
      unfold flooredReserveStep clearingRenew clearingDraw admitOne clearingEq
      rw [hcx]
      cases c .source <;> exact by decide
    | dweller => exact Bool.noConfusion hBool
  have hZeroOut : ∀ c x, x ∈ OpenFrontier.ConcernMorphogenesis.clearingItems →
      ¬ EvaluativeIndependence.ReachesAlong clearingRefluxRel x .clearer → c x = false →
      clearingReserveFormation.orbit (admitOne clearingEq c x) 1 =
        clearingReserveFormation.orbit c 1 := by
    intro c x _ hNotReach _
    cases x with
    | source =>
      exact False.elim (hNotReach ((clearingRefluxClosure_iff .source).mp rfl))
    | clearer =>
      exact False.elim (hNotReach ((clearingRefluxClosure_iff .clearer).mp rfl))
    | dweller =>
      change flooredReserveStep 2 clearingRenew clearingDraw (admitOne clearingEq c .dweller) 4 =
        flooredReserveStep 2 clearingRenew clearingDraw c 4
      unfold flooredReserveStep clearingRenew clearingDraw admitOne clearingEq
      cases c .source <;> cases c .clearer <;> rfl
  have hRecip : clearingReserveFormation.ReciprocallyCoupledWithin clearingRefluxRel .clearer 1 :=
    ⟨hExt, hMono, hStrict, hZeroOut⟩
  have hMain := endogenous_viability_policy_induces_increasingInOwn
    clearingReserveFormation clearingRefluxRel .clearer 1
    OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
    (fun x _ => clearingRefluxClosure_iff x)
    hRecip
  have hViabReflux : clearingReserveFormation.CourseViable
      OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure :=
    (floored_sustainable_viable 2 clearingRenew clearingDraw clearingReserveFormation
      (fun _ _ => rfl) rfl (by decide) (by decide)).2
  have hNotViabOnly : ¬ clearingReserveFormation.CourseViable clearingOnlyClearer := by
    intro hKer
    have hAt3 : 2 ≤ clearingReserveFormation.orbit clearingOnlyClearer 3 :=
      (clearingReserveFormation.courseViable_iff_all_orbit clearingOnlyClearer).mp hKer 3
    exact Nat.not_succ_le_self 1 hAt3
  refine ⟨hRecip, hMain.2.2.1, hViabReflux, hNotViabOnly, hMain.2.2.2.2.1, ?_, ?_⟩
  · exact (scorePolicy_revealedPref_iff (fun c => clearingReserveFormation.orbit c 1) _ _).mpr (by decide)
  · intro hPref
    have hLt := (scorePolicy_revealedPref_iff (fun c => clearingReserveFormation.orbit c 1) _ _).mp hPref
    exact Nat.lt_irrefl 6 hLt

/-! ## Section 3: Multi-Context Survival Orders & Anti-Collapse to Scalar Utility (Wall 1A) -/

/-- **Endogenous Multi-Context Survival-Dominance Order (`SurvivalDominates`):**
Course `a` strictly survival-dominates course `b` across context family `viableIn : Ctx → Course → Prop`
iff `a` preserves viability in every context where `b` survives (`ContextDominates viableIn b a`)
and strictly survives in at least one context where `b` collapses. -/
def SurvivalDominates {Ctx Course : Type} (viableIn : Ctx → Course → Prop)
    (b a : Course) : Prop :=
  Kernel.Modal.ContextDominates viableIn b a ∧ ∃ ctx, viableIn ctx a ∧ ¬ viableIn ctx b

/-- `SurvivalDominates` is unconditionally a `StrictOrder` (irreflexive and transitive, `0` axioms). -/
theorem survivalDominates_strictOrder {Ctx Course : Type} (viableIn : Ctx → Course → Prop) :
    EvaluativeIndependence.StrictOrder (SurvivalDominates viableIn) := by
  refine ⟨fun x ⟨_, ctx, hx, hnx⟩ => hnx hx, fun x y z ⟨hxy, ctx, hy, hnx⟩ ⟨hyz, _⟩ => ?_⟩
  exact ⟨fun c hc => hyz c (hxy c hc), ⟨ctx, hyz ctx hy, hnx⟩⟩

/-- **Sharp Impossibility Wall 1A — Anti-Collapse to Scalar Utility (`crossed_survival_refutes_scalar_utility`):**
Whenever two survival contexts `c₁, c₂` cross on two courses `a, b` (`viableIn c₁ a`,
`¬ viableIn c₁ b`, `viableIn c₂ b`, `¬ viableIn c₂ a`):
1. `SurvivalDominates viableIn` is a genuine `StrictOrder` that stays **strictly partial**
   (leaving `a` and `b` mutually incomparable);
2. Directly by `Becoming.Kernel.Enriched.total_refutes_crossed_relations`, NO total relation `le`
   on `Course` preserves viability uniformly across contexts (`¬ SafeOrder viableIn le`);
3. No `TotalPreorder` on `Course` is safe (`¬ ∃ P : TotalPreorder Course, SafeOrder viableIn P.le`,
   and `¬ NestedProfiles viableIn` via `total_safe_iff_nested`);
4. In particular, NO context-free scalar utility function `u : Course → Nat` induces a
   survival-safe ordering (`¬ SafeOrder viableIn (fun x y => u x ≤ u y)`). -/
theorem crossed_survival_refutes_scalar_utility {Ctx Course : Type}
    (viableIn : Ctx → Course → Prop)
    {c₁ c₂ : Ctx} {a b : Course}
    (h1a : viableIn c₁ a) (h1nb : ¬ viableIn c₁ b)
    (h2b : viableIn c₂ b) (h2na : ¬ viableIn c₂ a) :
    EvaluativeIndependence.StrictOrder (SurvivalDominates viableIn) ∧
    ¬ SurvivalDominates viableIn a b ∧
    ¬ SurvivalDominates viableIn b a ∧
    (∀ le : Course → Course → Prop, (∀ x y, le x y ∨ le y x) → ¬ SafeOrder viableIn le) ∧
    ¬ (∃ P : TotalPreorder Course, SafeOrder viableIn P.le) ∧
    ¬ NestedProfiles viableIn ∧
    (∀ u : Course → Nat, ¬ SafeOrder viableIn (fun x y => u x ≤ u y)) := by
  have hNoTotal : ∀ le : Course → Course → Prop, (∀ x y, le x y ∨ le y x) →
      ¬ SafeOrder viableIn le :=
    fun le hTot => total_refutes_crossed_relations viableIn le hTot h1a h1nb h2b h2na
  have hNoTP : ¬ (∃ P : TotalPreorder Course, SafeOrder viableIn P.le) :=
    fun ⟨P, hSafe⟩ => hNoTotal P.le P.total hSafe
  refine ⟨survivalDominates_strictOrder viableIn,
    fun ⟨hDom, _⟩ => h1nb (hDom c₁ h1a),
    fun ⟨hDom, _⟩ => h2na (hDom c₂ h2b),
    hNoTotal, hNoTP,
    fun hNest => hNoTP ((total_safe_iff_nested viableIn).mpr hNest),
    fun u => hNoTotal (fun x y => u x ≤ u y) (fun x y => Nat.le_total (u x) (u y))⟩

/-! ### Concrete Reserve-Updating 2-Context Crossed-Survival Witness -/

set_option genInjectivity false in
/-- Two ecological contexts with crossed viability requirements. -/
inductive EnvRegime where
  | dry
  | wet

set_option genInjectivity false in
/-- Two morphological strategies whose viability crosses across `dry` and `wet`. -/
inductive SurvivalCourse where
  | deepRoot
  | fastLeaf

/-- Context-dependent reserve renewal: `deepRoot` renews `3` in `dry` and `0` in `wet`;
`fastLeaf` renews `0` in `dry` and `3` in `wet`. -/
def regimeRenew (ctx : EnvRegime) (c : SurvivalCourse) : Nat :=
  match ctx, c with
  | .dry, .deepRoot => 3
  | .dry, .fastLeaf => 0
  | .wet, .deepRoot => 0
  | .wet, .fastLeaf => 3

/-- Reserve transition under context `ctx` and course `c` (`floor = 2`, `draw = 2`). -/
def regimeStep (ctx : EnvRegime) (c : SurvivalCourse) (r : Nat) : Nat :=
  match Nat.ble 2 r with
  | false => 0
  | true => (r + regimeRenew ctx c) - 2

/-- Deterministic reserve process under `(ctx, c)`. -/
def regimeProc (ctx : EnvRegime) (c : SurvivalCourse) : Process Nat Unit :=
  ⟨fun r _ r' => r' = regimeStep ctx c r⟩

/-- Eternal viability (`Viability.Kernel` from `initRes = 3`, `floor = 2`) in context `ctx`. -/
def regimeViable (ctx : EnvRegime) (c : SurvivalCourse) : Prop :=
  Viability.Kernel (regimeProc ctx c) (fun r => 2 ≤ r) 3

/-- **Concrete Crossed-Context Reserve Witness (`crossed_context_reserve_witness`):**
In genuine reserve-updating dynamics (`initRes = 3`, `floor = 2`, `draw = 2`):
- `deepRoot` stays in `Viability.Kernel` under `.dry` and crashes to `1 < 2` at step `1` under `.wet`;
- `fastLeaf` stays in `Viability.Kernel` under `.wet` and crashes to `1 < 2` at step `1` under `.dry`;
- Hence `SurvivalDominates regimeViable` stays strictly partial, and NO context-free scalar
  utility `u : SurvivalCourse → Nat` can preserve survival across both regimes. -/
theorem crossed_context_reserve_witness :
    regimeViable .dry .deepRoot ∧
    ¬ regimeViable .wet .deepRoot ∧
    regimeViable .wet .fastLeaf ∧
    ¬ regimeViable .dry .fastLeaf ∧
    ¬ SurvivalDominates regimeViable .deepRoot .fastLeaf ∧
    ¬ SurvivalDominates regimeViable .fastLeaf .deepRoot ∧
    (∀ u : SurvivalCourse → Nat, ¬ SafeOrder regimeViable (fun x y => u x ≤ u y)) := by
  have hDryDeep : regimeViable .dry .deepRoot := by
    have hCert : Viability.Certificate (regimeProc .dry .deepRoot) (fun r => 2 ≤ r) (fun r => 2 ≤ r) := by
      refine ⟨fun _ h => h, fun r _ r' hStep hr => ?_⟩
      subst hStep
      unfold regimeStep regimeRenew
      rw [(CoreHelpers.natBle_true_iff 2 r).mpr hr]
      have hLe : 2 + r ≤ r + 3 :=
        Nat.add_comm r 2 ▸ Nat.add_le_add_left (show 2 ≤ 3 by decide) r
      exact Nat.le_trans hr (Naturals.le_sub_of_add_le hLe)
    exact hCert.kernel (by decide)
  have hWetFast : regimeViable .wet .fastLeaf := by
    have hCert : Viability.Certificate (regimeProc .wet .fastLeaf) (fun r => 2 ≤ r) (fun r => 2 ≤ r) := by
      refine ⟨fun _ h => h, fun r _ r' hStep hr => ?_⟩
      subst hStep
      unfold regimeStep regimeRenew
      rw [(CoreHelpers.natBle_true_iff 2 r).mpr hr]
      have hLe : 2 + r ≤ r + 3 :=
        Nat.add_comm r 2 ▸ Nat.add_le_add_left (show 2 ≤ 3 by decide) r
      exact Nat.le_trans hr (Naturals.le_sub_of_add_le hLe)
    exact hCert.kernel (by decide)
  have hNotWetDeep : ¬ regimeViable .wet .deepRoot := by
    intro hKer
    have hGe : 2 ≤ regimeStep .wet .deepRoot 3 :=
      hKer (regimeStep .wet .deepRoot 3) (Reach.of_step (a := ()) rfl)
    exact Nat.not_succ_le_self 1 hGe
  have hNotDryFast : ¬ regimeViable .dry .fastLeaf := by
    intro hKer
    have hGe : 2 ≤ regimeStep .dry .fastLeaf 3 :=
      hKer (regimeStep .dry .fastLeaf 3) (Reach.of_step (a := ()) rfl)
    exact Nat.not_succ_le_self 1 hGe
  have hWall := crossed_survival_refutes_scalar_utility regimeViable
    hDryDeep hNotDryFast hWetFast hNotWetDeep
  exact ⟨hDryDeep, hNotWetDeep, hWetFast, hNotDryFast,
    hWall.2.1, hWall.2.2.1, hWall.2.2.2.2.2.2⟩

/-! ## Section 4: Short-Horizon Blindness, Firewall 1, & Passive/Proxy Obstruction Walls -/

set_option genInjectivity false in
/-- Two-process delayed-reflux setting: `.center` depends on `.feeder`, whose loss is buffered for
1 step (`t = 1`) before crashing `.center`'s reserve at `t = 2`. -/
inductive DelayedItem where
  | center
  | feeder

def delayedItems : List DelayedItem := [.center, .feeder]

def delayedEq : DelayedItem → DelayedItem → Bool
  | .center, .center => true
  | .center, .feeder => false
  | .feeder, .center => false
  | .feeder, .feeder => true

theorem delayedEq_true_iff : ∀ x y : DelayedItem, delayedEq x y = true ↔ x = y
  | .center, .center => ⟨fun _ => rfl, fun _ => rfl⟩
  | .feeder, .feeder => ⟨fun _ => rfl, fun _ => rfl⟩
  | .center, .feeder => ⟨fun h => Bool.noConfusion h, fun h => DelayedItem.noConfusion h⟩
  | .feeder, .center => ⟨fun h => Bool.noConfusion h, fun h => DelayedItem.noConfusion h⟩

def delayedRel (x y : DelayedItem) : Prop :=
  x = .feeder ∧ y = .center

def delayedClosure : DelayedItem → Bool
  | .center => true
  | .feeder => true

/-- Buffer-lagged reserve transition (`initRes = 5`, `floor = 3`):
- At `r = 5`: `center = true` transitions to `4` regardless of `c .feeder` (1-step buffer hides
  `.feeder` completely at `H = 1`); `center = false` drops to `2`.
- At `r = 4`: `feeder = true` restores `5` (eternal viability `5 → 4 → 5 → ... ≥ 3`), while
  `feeder = false` drops to `2 < 3` (viability failure at `t = 2`).
- At `r = 2`: `feeder = true` maintains ambient substrate `1 < 3`, while `feeder = false` drops to `0`.
- Below `2`: absorbing `0`. -/
def delayedStep (c : DelayedItem → Bool) (r : Nat) : Nat :=
  match r with
  | 5 => cond (c .center) 4 2
  | 4 => cond (c .feeder) 5 2
  | 2 => cond (c .feeder) 1 0
  | _ => 0

def delayedFormation : ReserveFormation DelayedItem where
  items := delayedItems
  eqX := delayedEq
  eqX_true := delayedEq_true_iff
  floor := 3
  initRes := 5
  step := delayedStep

def delayedOnlyCenter : DelayedItem → Bool
  | .center => true
  | .feeder => false

def delayedBoth : DelayedItem → Bool
  | .center => true
  | .feeder => true

/-- **Sharp Impossibility Wall 1B — Short-Horizon Blindness (`short_horizon_blind_to_delayed_reflux`):**
Because the 1-step buffer hides `.feeder`'s loss at `H = 1`:
1. At short horizon `H = 1`, `.feeder` is invisible (`¬ delayedFormation.EndoRelevantAt 1 .feeder`),
   and `horizonViabilityPolicy delayedFormation 1` FAILS `Weighting.IncreasingInOwn` on
   `delayedClosure`;
2. At horizon `H = 2`, `.feeder` enters `delayedFormation.EndoRelevantAt 2`, `delayedBoth` stays
   in `Viability.Kernel` eternally (`5 → 4 → 5 → 4 → ... ≥ 3`), `delayedOnlyCenter` crashes to
   `2 < 3` at `t = 2`, and `horizonViabilityPolicy delayedFormation 2` strictly prefers `delayedBoth`
   over `delayedOnlyCenter` AND satisfies `Weighting.IncreasingInOwn` on `delayedClosure`! -/
theorem short_horizon_blind_to_delayed_reflux :
    ¬ delayedFormation.EndoRelevantAt 1 .feeder ∧
    ¬ Weighting.IncreasingInOwn delayedItems delayedClosure
        (RevealedPref (horizonViabilityPolicy delayedFormation 1)) ∧
    delayedFormation.EndoRelevantAt 2 .feeder ∧
    delayedFormation.CourseViable delayedBoth ∧
    ¬ delayedFormation.CourseViable delayedOnlyCenter ∧
    RevealedPref (horizonViabilityPolicy delayedFormation 2) delayedOnlyCenter delayedBoth ∧
    Weighting.IncreasingInOwn delayedItems delayedClosure
      (RevealedPref (horizonViabilityPolicy delayedFormation 2)) := by
  have hNotRel1 : ¬ delayedFormation.EndoRelevantAt 1 .feeder := by
    rintro ⟨c, _, hLt⟩
    have hEq : delayedFormation.orbit (admitOne delayedFormation.eqX c .feeder) 1 =
        delayedFormation.orbit c 1 := by
      change delayedStep (admitOne delayedEq c .feeder) 5 = delayedStep c 5
      unfold delayedStep admitOne delayedEq
      cases c .center <;> rfl
    rw [hEq] at hLt
    exact Nat.lt_irrefl _ hLt
  have hNotInc1 : ¬ Weighting.IncreasingInOwn delayedItems delayedClosure
      (RevealedPref (horizonViabilityPolicy delayedFormation 1)) := by
    intro hInc
    have hWid : Weighting.WidensOn delayedItems delayedBoth delayedOnlyCenter :=
      ⟨fun x _ _ => by cases x <;> rfl, ⟨.feeder, .tail _ (.head _), rfl, rfl⟩⟩
    have hAdds : Weighting.AddsOwn delayedItems delayedClosure delayedBoth delayedOnlyCenter :=
      ⟨.feeder, .tail _ (.head _), rfl, rfl, rfl⟩
    have hPref := hInc delayedBoth delayedOnlyCenter hWid hAdds
    have hLt := (scorePolicy_revealedPref_iff (fun c => delayedFormation.orbit c 1) _ _).mp hPref
    exact Nat.lt_irrefl 4 hLt
  have hRel2 : delayedFormation.EndoRelevantAt 2 .feeder :=
    ⟨delayedOnlyCenter, rfl, by decide⟩
  have hViabBoth : delayedFormation.CourseViable delayedBoth := by
    have hCert : Viability.Certificate (delayedFormation.proc delayedBoth)
        delayedFormation.guard (fun r => r = 5 ∨ r = 4) := by
      refine ⟨fun r hr => ?_, fun r _ r' hStep hr => ?_⟩
      · cases hr with
        | inl h5 => rw [h5]; exact show 3 ≤ 5 by decide
        | inr h4 => rw [h4]; exact show 3 ≤ 4 by decide
      · subst hStep
        cases hr with
        | inl h5 => rw [h5]; exact Or.inr rfl
        | inr h4 => rw [h4]; exact Or.inl rfl
    exact hCert.kernel (Or.inl rfl)
  have hNotViabOnly : ¬ delayedFormation.CourseViable delayedOnlyCenter := by
    intro hKer
    have hAt2 : 3 ≤ delayedFormation.orbit delayedOnlyCenter 2 :=
      (delayedFormation.courseViable_iff_all_orbit delayedOnlyCenter).mp hKer 2
    exact Nat.not_succ_le_self 2 hAt2
  have hPref2 : RevealedPref (horizonViabilityPolicy delayedFormation 2)
      delayedOnlyCenter delayedBoth :=
    (scorePolicy_revealedPref_iff _ _ _).mpr (by decide)
  have hInc2 : Weighting.IncreasingInOwn delayedItems delayedClosure
      (RevealedPref (horizonViabilityPolicy delayedFormation 2)) := by
    have hClos : ∀ x, x ∈ delayedItems →
        (delayedClosure x = true ↔ EvaluativeIndependence.ReachesAlong delayedRel x .center) := by
      intro x _
      cases x with
      | center => exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.refl DelayedItem.center, fun _ => rfl⟩
      | feeder =>
        exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.step
            (EvaluativeIndependence.ReachesAlong.refl DelayedItem.feeder) ⟨rfl, rfl⟩,
          fun _ => rfl⟩
    have hExt : ScoreDependsOn delayedItems (fun c => delayedFormation.orbit c 2) := by
      intro c₁ c₂ hAgree
      have hc : c₁ .center = c₂ .center := hAgree .center (.head _)
      have hf : c₁ .feeder = c₂ .feeder := hAgree .feeder (.tail _ (.head _))
      change delayedStep c₁ (delayedStep c₁ 5) = delayedStep c₂ (delayedStep c₂ 5)
      unfold delayedStep
      rw [hc, hf]
    have hMono : ScoreNonDecreasingOn delayedItems delayedEq (fun c => delayedFormation.orbit c 2) := by
      intro c x _ hcx
      change delayedStep c (delayedStep c 5) ≤
        delayedStep (admitOne delayedEq c x) (delayedStep (admitOne delayedEq c x) 5)
      cases x with
      | center =>
        unfold delayedStep admitOne delayedEq
        rw [hcx]
        cases c .feeder <;> exact by decide
      | feeder =>
        unfold delayedStep admitOne delayedEq
        rw [hcx]
        cases c .center <;> exact by decide
    have hStrict : ScoreRefluxSensitiveOn delayedItems delayedEq delayedRel .center
        (fun c => delayedFormation.orbit c 2) := by
      intro c x _ _ hcx
      change delayedStep c (delayedStep c 5) <
        delayedStep (admitOne delayedEq c x) (delayedStep (admitOne delayedEq c x) 5)
      cases x with
      | center =>
        unfold delayedStep admitOne delayedEq
        rw [hcx]
        cases c .feeder <;> exact by decide
      | feeder =>
        unfold delayedStep admitOne delayedEq
        rw [hcx]
        cases c .center <;> exact by decide
    exact (revealed_reflux_policy_induces_increasingInOwn delayedItems delayedEq delayedEq_true_iff
      delayedRel .center delayedClosure hClos (horizonViabilityPolicy delayedFormation 2)
      (fun c => delayedFormation.orbit c 2) (scorePolicy_revealedPref_iff _) hExt hMono hStrict).2.1
  exact ⟨hNotRel1, hNotInc1, hRel2, hViabBoth, hNotViabOnly, hPref2, hInc2⟩

/-! ### Firewall 1: Finite Prefixes Never Certify Eternal Reciprocal Scope -/

/-- Finite prefix of a coupling trace `tr : Nat → Bool` over steps `0 .. T - 1`. -/
def couplingPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | T + 1, tr => tr T :: couplingPrefix T tr

/-- Eternally coupled trace (`true` at every step `t`). -/
def eternallyCoupledTrace (_ : Nat) : Bool := true

/-- Trace coupled throughout `0 .. T - 1` and silently decoupled from `T` onward (`t < T`). -/
def decoupledAtTrace (T t : Nat) : Bool := Nat.blt t T

theorem couplingPrefix_agree_before (T : Nat) :
    ∀ k : Nat, k ≤ T → couplingPrefix k eternallyCoupledTrace = couplingPrefix k (decoupledAtTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hkLt : k < T := hLe
    have hHead : eternallyCoupledTrace k = decoupledAtTrace T k := by
      unfold eternallyCoupledTrace decoupledAtTrace
      exact ((CoreHelpers.natBlt_true_iff (a := k) (b := T)).mpr hkLt).symm
    have hTail := couplingPrefix_agree_before T k (Nat.le_trans (Nat.le_succ k) hLe)
    show eternallyCoupledTrace k :: couplingPrefix k eternallyCoupledTrace =
      decoupledAtTrace T k :: couplingPrefix k (decoupledAtTrace T)
    rw [hHead, hTail]

/-- Eternal reciprocal coupling predicate: coupling holds at every step `t : Nat`. -/
def EternallyReciprocal (tr : Nat → Bool) : Prop :=
  ∀ t : Nat, tr t = true

/-- **Firewall 1 Wall (`finite_prefix_never_certifies_reciprocal_scope`, `0` axioms):**
Directly calls `Becoming.FinitePrefixFirewall.{sound_prefix_monitor_passes_bad,
agree_refutes_exact_classifier}`: for ANY finite observation horizon `T : Nat`,
`eternallyCoupledTrace` and `decoupledAtTrace T` agree on `couplingPrefix T`, yet
`EternallyReciprocal eternallyCoupledTrace` holds while `¬ EternallyReciprocal (decoupledAtTrace T)`.
Therefore:
1. Every sound finite-prefix Boolean refuter `refutes : List Bool → Bool` returns `false`
   (undecided / non-refuting) on `decoupledAtTrace T`;
2. NO `couplingPrefix T`-closed certificate can be both complete and sound for `EternallyReciprocal`. -/
theorem finite_prefix_never_certifies_reciprocal_scope (T : Nat) :
    couplingPrefix T eternallyCoupledTrace = couplingPrefix T (decoupledAtTrace T) ∧
    EternallyReciprocal eternallyCoupledTrace ∧
    ¬ EternallyReciprocal (decoupledAtTrace T) ∧
    (∀ refutes : List Bool → Bool,
      (∀ tr, EternallyReciprocal tr → refutes (couplingPrefix T tr) = false) →
      refutes (couplingPrefix T (decoupledAtTrace T)) = false) ∧
    (∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => couplingPrefix T a = couplingPrefix T b) cert →
      ¬ ((∀ tr, EternallyReciprocal tr → cert tr) ∧ (∀ tr, cert tr → EternallyReciprocal tr))) := by
  have hAgree : couplingPrefix T eternallyCoupledTrace = couplingPrefix T (decoupledAtTrace T) :=
    couplingPrefix_agree_before T T (Nat.le_refl T)
  have hYes : EternallyReciprocal eternallyCoupledTrace := fun _ => rfl
  have hNo : ¬ EternallyReciprocal (decoupledAtTrace T) := by
    intro hAll
    have hAtT : Nat.blt T T = true := hAll T
    exact Nat.lt_irrefl T ((CoreHelpers.natBlt_true_iff (a := T) (b := T)).mp hAtT)
  refine ⟨hAgree, hYes, hNo, ?_, ?_⟩
  · intro refutes hSound
    exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad couplingPrefix T hAgree hYes refutes hSound
  · intro cert hClosed
    exact (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => couplingPrefix T a = couplingPrefix T b)
      hAgree hYes hNo cert hClosed).2.2

/-! ### Wall 1C: Passive Persistence Is Only a Filter, and Proxy Capture Inverts `IncreasingInOwn` -/

/-- **Sharp Impossibility Wall 1C (`passive_filter_and_proxy_capture_wall`, `0` axioms):**
1. Bare persistence (`CourseViable` / `Viability.Kernel`) is a unary filter, not a preference
   order: on `clearingReserveFormation`, BOTH `clearingRefluxClosure` and `clearingAll` satisfy
   `CourseViable` eternally while remaining unranked by `horizonViabilityPolicy clearingReserveFormation 1`;
2. Selective action alone does not suffice either: joined directly to
   `FrontierB.RevealedPreferenceCore.proxy_captured_policy_inverts_increasingInOwn`, a myopic
   proxy-captured `ChoicePolicy` stays `MenuValid`, `ContractConsistent`, and a `StrictOrder`, yet
   strictly inverts `Weighting.IncreasingInOwn` on its own causal-reflux closure. -/
theorem passive_filter_and_proxy_capture_wall :
    clearingReserveFormation.CourseViable OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure ∧
    clearingReserveFormation.CourseViable OpenFrontier.ConcernMorphogenesis.clearingAll ∧
    ¬ RevealedPref (horizonViabilityPolicy clearingReserveFormation 1)
        OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
        OpenFrontier.ConcernMorphogenesis.clearingAll ∧
    ¬ RevealedPref (horizonViabilityPolicy clearingReserveFormation 1)
        OpenFrontier.ConcernMorphogenesis.clearingAll
        OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure ∧
    (EvaluativeIndependence.StrictOrder (RevealedPref proxyCapturedPolicy) ∧
      ¬ Weighting.IncreasingInOwn proxyItems proxyRefluxClosure (RevealedPref proxyCapturedPolicy)) := by
  have hViabReflux : clearingReserveFormation.CourseViable
      OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure :=
    clearing_reserve_formation_witness.2.2.1
  have hViabAll : clearingReserveFormation.CourseViable
      OpenFrontier.ConcernMorphogenesis.clearingAll :=
    (floored_sustainable_viable 2 clearingRenew clearingDraw clearingReserveFormation
      (fun _ _ => rfl) rfl (by decide) (by decide)).2
  have hProxy := proxy_captured_policy_inverts_increasingInOwn
  exact ⟨hViabReflux, hViabAll,
    fun h => Nat.lt_irrefl 6 ((scorePolicy_revealedPref_iff (fun c => clearingReserveFormation.orbit c 1) _ _).mp h),
    fun h => Nat.lt_irrefl 6 ((scorePolicy_revealedPref_iff (fun c => clearingReserveFormation.orbit c 1) _ _).mp h),
    ⟨hProxy.2.2.1, hProxy.2.2.2.2.2.2.2.2.2.1⟩⟩

end ScopeOrderFormation.EndogenousOrder
