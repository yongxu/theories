import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.Weightings
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.PassThroughDiscovery
import ScopeOrderFormation.EndogenousOrder
import ScopeOrderFormation.WideningAndFirewall
import EndogenousDiscovery.HistorySplitting
import AestheticMirrorHA4.ProbeAliasingObstruction

/-!
# Observed Scope Truncation, Probe Aliasing, and Two-Sided Viability Squeeze (`EpistemicConcernUnification.ObservedScopeTruncation`)

Layer-1 pure `Init`, `0`-axiom (`[]`) module welding `EndogenousDiscovery` onto
`ScopeOrderFormation`, `Becoming`, and `AestheticMirrorHA4` (`0` Mathlib, `0` `propext`,
`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`/`class`/`instance`,
`0` `MARKET_WORDS`, `0` local path leaks).

Formalizes five interlocking results:
1. **Observed Reserve Formation & Scope Truncation (`ObservedReserveFormation`,
   `ObservedEndoScope`, `ApparentZeroReturn`, `ScopeTruncationWitness`,
   `apparent_one_way_truncates_endo_scope`):**
   Models an observer-factored reserve dynamics (`apparentStep` depends on course `c` only through
   coarse observation `obs c`). On the non-additive conjunctive witness `nonlinearRefluxFormation`,
   `.feeder` belongs to `ReachesAlong recRel · .center` and is required for true `CourseViable`,
   yet coarse `obs` folds configurations so `.feeder` exhibits `ApparentZeroReturn` and drops out of
   `ObservedEndoScope`; the apparent operational policy remains `MenuValid`, `ContractConsistent`,
   `StrictOrder`, and `Weighting.IncreasingInOwn` on `ObservedEndoScope`, yet following it selects
   a course violating true `CourseViable`.
2. **Double Non-Entailment Split (`DoubleNonEntailmentWitness`,
   `apparent_zero_return_not_entails_true_one_way`):**
   Strictly separates the model-world boundary `验 ⊭` (`ApparentZeroReturn` under coarse `obs`
   never entails `ZeroReturnAtAllHorizons`, via `FinitePrefixFirewall.agree_refutes_exact_classifier`
   and `Modal.Closed`) from the fact-norm evaluative boundary `独 ⊭` (for a genuine
   `ZeroReturnAtAllHorizons` bearer `.oneWayBearer`, full observation and dynamical persistence
   never entail counting it, via `Modal.ParamIndep.cannot_entail` and
   `ScopeOrderFormation.WideningAndFirewall`).
3. **Homogeneous Copy Lock vs. Heterogeneous Suffix Widening (`ProbeSplitWideningWitness`,
   `aliased_probe_locks_truncation_vs_heterogeneous_split_widens`):**
   Joins `Becoming.PassThroughDiscovery.augmentWithCopy` and
   `AestheticMirrorHA4.aliased_probe_blind_to_uncovered_face` with
   `EndogenousDiscovery.HistorySplitting.DistinguishingSuffix`: any relabelled copy of existing
   observations preserves `ApparentZeroReturn` and never widens `ObservedEndoScope` or restores
   `GuardHorizon.UniformPolicy`; conversely, adjoining a `DistinguishingSuffix` on the coupled plant
   separates masked states, induces strict scope widening `EvaluativeIndependence.ScopeLt`, and
   restores `GuardHorizon.UniformPolicy` and `CourseViable`.
4. **Probe Draw Paradox & Late Widening Cliff (`ProbeDrawCliffWitness`,
   `probe_draw_paradox_and_late_widening_collapse`):**
   Accounts for `(probeDraw, switchDraw, stepDraw)` inside one discrete `ReserveFormation` law:
   early within-headroom probing widens `ObservedEndoScope` and stays `CourseViable` eternally,
   whereas late discovery past the headroom cliff fails `CourseViable` irreversibly even after
   widening, joining `Becoming.PassThroughDiscovery.{endogenous_discovery_wins,
   discovery_headroom_cliff}`.
5. **Two-Sided Squeeze — Blind Expansion Drain (`floored_excess_draw_drains_viability`,
   `TwoSidedSqueezeWitness`, `indiscriminate_scope_expansion_drains_viability`):**
   Proves generally that any `flooredReserveStep` course whose draw exceeds renewal drains below
   `floor`, and instantiates unbudgeted `probeDraw + maintDraw` expansion across uncoupled nuisance
   channels collapsing `CourseViable` from the opposite side of Theorem 1.

## Limitations & Failure Walls
What is not proved:
1. **Empirical correspondence (Rule 2 wall):** whether any actual learning system or biological/AI
   agent implements `ObservedReserveFormation`, `nonlinearRefluxFormation`, or `HistoryMachine`
   stays outside this formal model and must be tested empirically against failure falsifiers.
2. **Finite/coarse non-certification (`验 ⊭`):** finite passing prefixes or coarse observations
   never certify true `ZeroReturnAtAllHorizons` or eternal safety (`Modal.Closed` boundary).
3. **Normative non-entailment (`独 ⊭`):** even full observation and mechanistic persistence never
   entail ethical regard for genuine `ZeroReturnAtAllHorizons` bearers (`ParamIndep.cannot_entail`).
4. **Discrete arithmetic idealization:** reserve balances and draws use discrete `Nat` steps.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace EpistemicConcernUnification.ObservedScopeTruncation

open Becoming
open Becoming.Kernel.Modal
open Becoming.GuardHorizon
open FrontierB.RevealedPreferenceCore
open ScopeOrderFormation.EndogenousOrder
open ScopeOrderFormation.WideningAndFirewall
open EndogenousDiscovery.HistorySplitting
open AestheticMirrorHA4

/-! ## Section 1: Observed Reserve Formation & Scope Truncation -/

/-- An observed reserve formation pairing an underlying physical `ReserveFormation X` and causal
return relation `recRel` toward `center` with an observation map `obs : (X → Bool) → Obs` and an
apparent step function `apparentReadout : Obs → Nat → Nat` factoring strictly through `obs`. -/
structure ObservedReserveFormation (X Obs : Type) where
  formation : ReserveFormation X
  recRel : X → X → Prop
  center : X
  obs : (X → Bool) → Obs
  apparentReadout : Obs → Nat → Nat

/-- Apparent step transition driven strictly by the coarse observation readout `F.obs c`. -/
def ObservedReserveFormation.apparentStep {X Obs : Type}
    (F : ObservedReserveFormation X Obs) (c : X → Bool) (r : Nat) : Nat :=
  F.apparentReadout (F.obs c) r

/-- Induced apparent `ReserveFormation X` seen by the coarse observer. -/
def ObservedReserveFormation.apparentFormation {X Obs : Type}
    (F : ObservedReserveFormation X Obs) : ReserveFormation X where
  items := F.formation.items
  eqX := F.formation.eqX
  eqX_true := F.formation.eqX_true
  floor := F.formation.floor
  initRes := F.formation.initRes
  step := F.apparentStep

/-- Apparent reserve trajectory under course `c`. -/
def ObservedReserveFormation.apparentOrbit {X Obs : Type}
    (F : ObservedReserveFormation X Obs) (c : X → Bool) : Nat → Nat :=
  F.apparentFormation.orbit c

/-- Apparent operational menu policy induced by `F`'s apparent horizon-`H` reserve dynamics. -/
def ObservedReserveFormation.apparentPolicy {X Obs : Type}
    (F : ObservedReserveFormation X Obs) (H : Nat) : ChoicePolicy (X → Bool) :=
  horizonViabilityPolicy F.apparentFormation H

/-- Endogenous viability scope induced by the observed/apparent reserve formation at horizon `H`. -/
def ObservedEndoScope {X Obs : Type} (F : ObservedReserveFormation X Obs) (H : Nat) (x : X) :
    Prop :=
  F.apparentFormation.EndoRelevantAt H x

/-- Scope predicate packaged on `Unit → Nat → X → Prop` for `EvaluativeIndependence.ScopeLt`. -/
def observedScopePred {X Obs : Type} (F : ObservedReserveFormation X Obs) (H : Nat) :
    Unit → Nat → X → Prop :=
  fun _ _ x => x ∈ F.formation.items ∧ ObservedEndoScope F H x

/-- Process `x` exhibits `ApparentZeroReturn` in `F` when admitting `x` leaves `F.obs` invariant
across every course omitting `x`, and every `obs`-compatible perturbation leaves `F.apparentOrbit`
invariant at all horizons. -/
def ApparentZeroReturn {X Obs : Type} (F : ObservedReserveFormation X Obs) (x : X) : Prop :=
  (∀ c : X → Bool, c x = false → F.obs (admitOne F.formation.eqX c x) = F.obs c) ∧
  (∀ c c' : X → Bool, F.obs c' = F.obs c → ∀ t : Nat, F.apparentOrbit c' t = F.apparentOrbit c t)

/-- Any two courses with identical coarse observations have identical apparent orbits at all `t`. -/
theorem apparentOrbit_eq_of_obs_eq {X Obs : Type} (F : ObservedReserveFormation X Obs)
    {c₁ c₂ : X → Bool} (hObs : F.obs c₁ = F.obs c₂) :
    ∀ t : Nat, F.apparentOrbit c₁ t = F.apparentOrbit c₂ t
  | 0 => rfl
  | k + 1 => by
    have ih := apparentOrbit_eq_of_obs_eq F hObs k
    show F.apparentReadout (F.obs c₁) (F.apparentOrbit c₁ k) =
      F.apparentReadout (F.obs c₂) (F.apparentOrbit c₂ k)
    rw [hObs, ih]

/-- `obs`-invariance under admitting `x` automatically yields full `ApparentZeroReturn F x`. -/
theorem apparentZeroReturn_of_obs_invariant {X Obs : Type} (F : ObservedReserveFormation X Obs)
    {x : X} (hInv : ∀ c : X → Bool, c x = false → F.obs (admitOne F.formation.eqX c x) = F.obs c) :
    ApparentZeroReturn F x :=
  ⟨hInv, fun _ _ hEq t => apparentOrbit_eq_of_obs_eq F hEq t⟩

/-- When `F.obs` is extensionally invariant across courses, `ApparentZeroReturn F x` entails
`ZeroReturnAtAllHorizons F.apparentFormation x` (zero `funext`). -/
theorem apparentZeroReturn_implies_apparent_zero_horizons {X Obs : Type}
    (F : ObservedReserveFormation X Obs)
    (hObsExt : ∀ c₁ c₂ : X → Bool, (∀ y, c₁ y = c₂ y) → F.obs c₁ = F.obs c₂)
    {x : X} (hApp : ApparentZeroReturn F x) :
    ZeroReturnAtAllHorizons F.apparentFormation x := by
  intro c t
  cases hcx : c x with
  | false => exact hApp.2 c (admitOne F.formation.eqX c x) (hApp.1 c hcx) t
  | true =>
    have hObsEq : F.obs (admitOne F.formation.eqX c x) = F.obs c :=
      hObsExt (admitOne F.formation.eqX c x) c
        (fun y => admitOne_eq_of_true F.formation.eqX_true hcx y)
    exact hApp.2 c (admitOne F.formation.eqX c x) hObsEq t

/-- Any `x` exhibiting `ApparentZeroReturn` drops out of `ObservedEndoScope F H` at every horizon `H`. -/
theorem apparentZeroReturn_drops_from_observedScope {X Obs : Type}
    (F : ObservedReserveFormation X Obs) {x : X} (hApp : ApparentZeroReturn F x) :
    ∀ H : Nat, ¬ ObservedEndoScope F H x := by
  intro H ⟨c, hcx, hLt⟩
  have hEq := hApp.2 c (admitOne F.formation.eqX c x) (hApp.1 c hcx) H
  change F.apparentOrbit c H < F.apparentOrbit (admitOne F.formation.eqX c x) H at hLt
  rw [hEq] at hLt
  exact Nat.lt_irrefl _ hLt

/-- Three-process ecosystem for observed scope truncation:
- `.center`: the persisting formation;
- `.feeder`: genuine nonlinear reciprocal feeder needed for `CourseViable`, masked by `truncObs`;
- `.nuisance`: uncoupled bystander. -/
inductive TruncItem where
  | center
  | feeder
  | nuisance

def truncItems : List TruncItem := [.center, .feeder, .nuisance]

def truncEq : TruncItem → TruncItem → Bool
  | .center, .center => true
  | .center, .feeder => false
  | .center, .nuisance => false
  | .feeder, .center => false
  | .feeder, .feeder => true
  | .feeder, .nuisance => false
  | .nuisance, .center => false
  | .nuisance, .feeder => false
  | .nuisance, .nuisance => true

theorem truncEq_true_iff : ∀ x y : TruncItem, truncEq x y = true ↔ x = y
  | .center, .center => ⟨fun _ => rfl, fun _ => rfl⟩
  | .feeder, .feeder => ⟨fun _ => rfl, fun _ => rfl⟩
  | .nuisance, .nuisance => ⟨fun _ => rfl, fun _ => rfl⟩
  | .center, .feeder => ⟨fun h => Bool.noConfusion h, fun h => TruncItem.noConfusion h⟩
  | .center, .nuisance => ⟨fun h => Bool.noConfusion h, fun h => TruncItem.noConfusion h⟩
  | .feeder, .center => ⟨fun h => Bool.noConfusion h, fun h => TruncItem.noConfusion h⟩
  | .feeder, .nuisance => ⟨fun h => Bool.noConfusion h, fun h => TruncItem.noConfusion h⟩
  | .nuisance, .center => ⟨fun h => Bool.noConfusion h, fun h => TruncItem.noConfusion h⟩
  | .nuisance, .feeder => ⟨fun h => Bool.noConfusion h, fun h => TruncItem.noConfusion h⟩

/-- True causal-return edge: `.feeder → .center`. -/
def truncRecRel (x y : TruncItem) : Prop :=
  x = .feeder ∧ y = .center

/-- Empty causal relation seen by coarse 1-site observation. -/
def truncObsRel (_ _ : TruncItem) : Prop := False

def truncTrueScope : TruncItem → Bool
  | .center => true
  | .feeder => true
  | .nuisance => false

def truncCenterScope : TruncItem → Bool
  | .center => true
  | .feeder => false
  | .nuisance => false

theorem truncTrueScope_iff (x : TruncItem) :
    truncTrueScope x = true ↔ EvaluativeIndependence.ReachesAlong truncRecRel x .center := by
  cases x with
  | center =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.refl TruncItem.center, fun _ => rfl⟩
  | feeder =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl TruncItem.feeder) ⟨rfl, rfl⟩,
      fun _ => rfl⟩
  | nuisance =>
    refine ⟨fun h => Bool.noConfusion h, fun hr => ?_⟩
    have hStay : ∀ a b, EvaluativeIndependence.ReachesAlong truncRecRel a b →
        a = .nuisance → b = .nuisance := by
      intro a b h
      induction h with
      | refl => intro ha; exact ha
      | step _ hst ih => intro ha; exact TruncItem.noConfusion ((ih ha).symm.trans hst.1)
    exact TruncItem.noConfusion (hStay .nuisance .center hr rfl)

theorem truncCenterScope_iff (x : TruncItem) :
    truncCenterScope x = true ↔ EvaluativeIndependence.ReachesAlong truncObsRel x .center := by
  cases x with
  | center =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.refl TruncItem.center, fun _ => rfl⟩
  | feeder =>
    refine ⟨fun h => Bool.noConfusion h, fun hr => ?_⟩
    have hStay : ∀ a b, EvaluativeIndependence.ReachesAlong truncObsRel a b → a = b := by
      intro a b h
      induction h with
      | refl => rfl
      | step _ hst _ => exact False.elim hst
    exact TruncItem.noConfusion (hStay .feeder .center hr)
  | nuisance =>
    refine ⟨fun h => Bool.noConfusion h, fun hr => ?_⟩
    have hStay : ∀ a b, EvaluativeIndependence.ReachesAlong truncObsRel a b → a = b := by
      intro a b h
      induction h with
      | refl => rfl
      | step _ hst _ => exact False.elim hst
    exact TruncItem.noConfusion (hStay .nuisance .center hr)

/-- Nonlinear conjunctive renewal (`floor = 2`, `draw = 2`):
- `(false, false) ↦ 0`
- `(true, false) ↦ 1` (`1 < 2` drains reserve below `floor` at `t = 3`)
- `(false, true) ↦ 1`
- `(true, true) ↦ 4` (reciprocal synergy sustains reserve eternally). -/
def truncTrueRenew (c : TruncItem → Bool) : Nat :=
  match c .center, c .feeder with
  | false, false => 0
  | true,  false => 1
  | false, true  => 1
  | true,  true  => 4

/-- Underlying physical reserve formation (`floor = 2`, `initRes = 4`). -/
def truncTrueFormation : ReserveFormation TruncItem where
  items := truncItems
  eqX := truncEq
  eqX_true := truncEq_true_iff
  floor := 2
  initRes := 4
  step := flooredReserveStep 2 truncTrueRenew (fun _ => 2)

/-- Coarse 1-bit observation reading only `.center` and folding `(true, false)` with `(true, true)`. -/
def truncObs (c : TruncItem → Bool) : Bool :=
  c .center

/-- Coarse apparent step reading only `o : Bool` (predicting renewal `4` when `o = true`). -/
def truncApparentReadout (o : Bool) (r : Nat) : Nat :=
  match Nat.ble 2 r with
  | false => 0
  | true => (r + cond o 4 0) - 2

/-- Concrete non-vacuous observed reserve formation exhibiting scope truncation. -/
def nonlinearRefluxFormation : ObservedReserveFormation TruncItem Bool where
  formation := truncTrueFormation
  recRel := truncRecRel
  center := .center
  obs := truncObs
  apparentReadout := truncApparentReadout

def truncOnlyCenter : TruncItem → Bool
  | .center => true
  | .feeder => false
  | .nuisance => false

def truncBoth : TruncItem → Bool
  | .center => true
  | .feeder => true
  | .nuisance => false

theorem truncTrueFormation_recip :
    truncTrueFormation.ReciprocallyCoupledWithin truncRecRel .center 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    have hc := hAgree .center (.head _)
    have hf := hAgree .feeder (.tail _ (.head _))
    change flooredReserveStep 2 truncTrueRenew (fun _ => 2) c₁ 4 =
      flooredReserveStep 2 truncTrueRenew (fun _ => 2) c₂ 4
    unfold flooredReserveStep truncTrueRenew
    rw [hc, hf]
  · intro c x _ hcx
    change flooredReserveStep 2 truncTrueRenew (fun _ => 2) c 4 ≤
      flooredReserveStep 2 truncTrueRenew (fun _ => 2) (admitOne truncEq c x) 4
    cases x with
    | center =>
      unfold flooredReserveStep truncTrueRenew admitOne truncEq
      rw [hcx]
      cases c .feeder <;> dsimp only <;> exact by decide
    | feeder =>
      unfold flooredReserveStep truncTrueRenew admitOne truncEq
      rw [hcx]
      cases c .center <;> dsimp only <;> exact by decide
    | nuisance =>
      unfold flooredReserveStep truncTrueRenew admitOne truncEq
      cases c .center <;> cases c .feeder <;> exact Nat.le_refl _
  · intro c x _ hReach hcx
    have hB : truncTrueScope x = true := (truncTrueScope_iff x).mpr hReach
    change flooredReserveStep 2 truncTrueRenew (fun _ => 2) c 4 <
      flooredReserveStep 2 truncTrueRenew (fun _ => 2) (admitOne truncEq c x) 4
    cases x with
    | center =>
      unfold flooredReserveStep truncTrueRenew admitOne truncEq
      rw [hcx]
      cases c .feeder <;> dsimp only <;> exact by decide
    | feeder =>
      unfold flooredReserveStep truncTrueRenew admitOne truncEq
      rw [hcx]
      cases c .center <;> dsimp only <;> exact by decide
    | nuisance => exact Bool.noConfusion hB
  · intro c x _ hNotReach _
    change flooredReserveStep 2 truncTrueRenew (fun _ => 2) (admitOne truncEq c x) 4 =
      flooredReserveStep 2 truncTrueRenew (fun _ => 2) c 4
    cases x with
    | center => exact False.elim (hNotReach ((truncTrueScope_iff .center).mp rfl))
    | feeder => exact False.elim (hNotReach ((truncTrueScope_iff .feeder).mp rfl))
    | nuisance =>
      unfold flooredReserveStep truncTrueRenew admitOne truncEq
      cases c .center <;> cases c .feeder <;> rfl

theorem nonlinearReflux_apparent_recip :
    nonlinearRefluxFormation.apparentFormation.ReciprocallyCoupledWithin truncObsRel .center 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    have hc := hAgree .center (.head _)
    change truncApparentReadout (c₁ .center) 4 = truncApparentReadout (c₂ .center) 4
    rw [hc]
  · intro c x _ hcx
    change truncApparentReadout (c .center) 4 ≤
      truncApparentReadout (admitOne truncEq c x .center) 4
    cases x with
    | center =>
      unfold admitOne truncEq truncApparentReadout
      rw [hcx]
      exact by decide
    | feeder =>
      unfold admitOne truncEq truncApparentReadout
      cases c .center <;> exact Nat.le_refl _
    | nuisance =>
      unfold admitOne truncEq truncApparentReadout
      cases c .center <;> exact Nat.le_refl _
  · intro c x _ hReach hcx
    have hB : truncCenterScope x = true := (truncCenterScope_iff x).mpr hReach
    change truncApparentReadout (c .center) 4 <
      truncApparentReadout (admitOne truncEq c x .center) 4
    cases x with
    | center =>
      unfold admitOne truncEq truncApparentReadout
      rw [hcx]
      exact by decide
    | feeder => exact Bool.noConfusion hB
    | nuisance => exact Bool.noConfusion hB
  · intro c x _ hNotReach _
    change truncApparentReadout (admitOne truncEq c x .center) 4 =
      truncApparentReadout (c .center) 4
    cases x with
    | center => exact False.elim (hNotReach ((truncCenterScope_iff .center).mp rfl))
    | feeder =>
      unfold admitOne truncEq
      rfl
    | nuisance =>
      unfold admitOne truncEq
      rfl

/-- Named witness structure packaging observed scope truncation (Gate 3b compliant: zero raw
tuple conjunctions). -/
structure ScopeTruncationWitness (X Obs : Type) (F : ObservedReserveFormation X Obs)
    (H : Nat) (obsScope : X → Bool) (selectedCourse safeCourse : X → Bool) (feeder : X) : Prop where
  feederMem : feeder ∈ F.formation.items
  feederInTrueClosure : EvaluativeIndependence.ReachesAlong F.recRel feeder F.center
  feederInTrueScope : F.formation.EndoRelevantAt H feeder
  feederApparentZeroReturn : ApparentZeroReturn F feeder
  feederDroppedFromObservedScope : ¬ ObservedEndoScope F H feeder
  obsScopeMatchesObserved : ∀ x, x ∈ F.formation.items → (ObservedEndoScope F H x ↔ obsScope x = true)
  apparentMenuValid : MenuValid (F.apparentPolicy H)
  apparentContractConsistent : ContractConsistent (F.apparentPolicy H)
  apparentStrictOrder : EvaluativeIndependence.StrictOrder (RevealedPref (F.apparentPolicy H))
  apparentIncreasingInOwn :
    Weighting.IncreasingInOwn F.formation.items obsScope (RevealedPref (F.apparentPolicy H))
  apparentSelectsUnsafe : (F.apparentPolicy H).select [selectedCourse, safeCourse] selectedCourse
  selectedFailsTrueViable : ¬ F.formation.CourseViable selectedCourse
  safeCourseTrueViable : F.formation.CourseViable safeCourse

/-- General structural theorem deriving `ScopeTruncationWitness` from true/apparent reciprocal
coupling plus `obs`-invariance of `feeder` and an unsafe selected course. -/
theorem observed_truncation_of_apparent_zero_return
    {X Obs : Type} (F : ObservedReserveFormation X Obs)
    (obsRel : X → X → Prop) (H : Nat) (obsScope : X → Bool)
    (selectedCourse safeCourse : X → Bool) (feeder : X)
    (hFeederMem : feeder ∈ F.formation.items)
    (hFeederReach : EvaluativeIndependence.ReachesAlong F.recRel feeder F.center)
    (hTrueRecip : F.formation.ReciprocallyCoupledWithin F.recRel F.center H)
    (hObsInd : ∀ x, x ∈ F.formation.items →
      (obsScope x = true ↔ EvaluativeIndependence.ReachesAlong obsRel x F.center))
    (hObsRecip : F.apparentFormation.ReciprocallyCoupledWithin obsRel F.center H)
    (hFeederInv : ∀ c : X → Bool, c feeder = false →
      F.obs (admitOne F.formation.eqX c feeder) = F.obs c)
    (hSelUnsafe : (F.apparentPolicy H).select [selectedCourse, safeCourse] selectedCourse)
    (hFailViab : ¬ F.formation.CourseViable selectedCourse)
    (hSafeViab : F.formation.CourseViable safeCourse) :
    ScopeTruncationWitness X Obs F H obsScope selectedCourse safeCourse feeder := by
  have hTrueMatch := endogenous_scope_matches_reciprocal_closure F.formation F.recRel F.center H hTrueRecip
  have hFeederTrueScope : F.formation.EndoRelevantAt H feeder :=
    hTrueMatch.1 feeder hFeederMem hFeederReach
  have hAppZero : ApparentZeroReturn F feeder := apparentZeroReturn_of_obs_invariant F hFeederInv
  have hDropped : ¬ ObservedEndoScope F H feeder :=
    apparentZeroReturn_drops_from_observedScope F hAppZero H
  have hObsPol := endogenous_viability_policy_induces_increasingInOwn
    F.apparentFormation obsRel F.center H obsScope hObsInd hObsRecip
  exact {
    feederMem := hFeederMem
    feederInTrueClosure := hFeederReach
    feederInTrueScope := hFeederTrueScope
    feederApparentZeroReturn := hAppZero
    feederDroppedFromObservedScope := hDropped
    obsScopeMatchesObserved := hObsPol.2.2.1
    apparentMenuValid := hObsPol.1
    apparentContractConsistent := hObsPol.2.1
    apparentStrictOrder := hObsPol.2.2.2.1
    apparentIncreasingInOwn := hObsPol.2.2.2.2.1
    apparentSelectsUnsafe := hSelUnsafe
    selectedFailsTrueViable := hFailViab
    safeCourseTrueViable := hSafeViab
  }

/-- **Theorem 1 (`apparent_one_way_truncates_endo_scope`, `0` axioms):**
On the concrete non-additive witness `nonlinearRefluxFormation`:
- `.feeder` lies in `ReachesAlong truncRecRel · .center` and true `EndoRelevantAt 1`;
- coarse `truncObs` masks `.feeder` into `ApparentZeroReturn`, dropping `.feeder` from
  `ObservedEndoScope`;
- `apparentPolicy 1` is `MenuValid`, `ContractConsistent`, `StrictOrder`, and satisfies
  `Weighting.IncreasingInOwn` on `truncCenterScope`, yet selects `truncOnlyCenter` on
  `[truncOnlyCenter, truncBoth]`, violating true `CourseViable` while `truncBoth` stays viable! -/
theorem apparent_one_way_truncates_endo_scope :
    ScopeTruncationWitness TruncItem Bool nonlinearRefluxFormation 1
      truncCenterScope truncOnlyCenter truncBoth .feeder := by
  have hSel : (nonlinearRefluxFormation.apparentPolicy 1).select
      [truncOnlyCenter, truncBoth] truncOnlyCenter := by
    refine ⟨.head _, fun d hd => ?_⟩
    match mem_cons_cases hd with
    | .inl hd1 => exact hd1 ▸ Nat.le_refl _
    | .inr hRest =>
      match mem_cons_cases hRest with
      | .inl hd2 => exact hd2 ▸ Nat.le_refl 6
      | .inr hNil => nomatch hNil
  have hFail : ¬ truncTrueFormation.CourseViable truncOnlyCenter := by
    intro hKer
    have hAt3 : 2 ≤ truncTrueFormation.orbit truncOnlyCenter 3 :=
      (truncTrueFormation.courseViable_iff_all_orbit truncOnlyCenter).mp hKer 3
    exact Nat.not_succ_le_self 1 hAt3
  have hSafe : truncTrueFormation.CourseViable truncBoth :=
    (floored_sustainable_viable 2 truncTrueRenew (fun _ => 2) truncTrueFormation
      (fun _ _ => rfl) rfl (by decide) (by decide)).2
  exact observed_truncation_of_apparent_zero_return
    nonlinearRefluxFormation truncObsRel 1 truncCenterScope truncOnlyCenter truncBoth .feeder
    (.tail _ (.head _))
    ((truncTrueScope_iff .feeder).mp rfl)
    truncTrueFormation_recip
    (fun x _ => truncCenterScope_iff x)
    nonlinearReflux_apparent_recip
    (fun _ _ => rfl)
    hSel hFail hSafe

/-! ## Section 2: Double Non-Entailment Split (`验 ⊭` vs. `独 ⊭`) -/

/-- Counterpart formation sharing the exact same coarse `obs` and `apparentReadout` as
`nonlinearRefluxFormation`, whose true physical step also ignores `.feeder`. -/
def apparentSelfFormation : ObservedReserveFormation TruncItem Bool where
  formation := nonlinearRefluxFormation.apparentFormation
  recRel := truncObsRel
  center := .center
  obs := truncObs
  apparentReadout := truncApparentReadout

/-- Exact coarse-observation indistinguishability between two `ObservedReserveFormation`s. -/
def CoarseObsAgree (F₁ F₂ : ObservedReserveFormation TruncItem Bool) : Prop :=
  F₁.obs = F₂.obs ∧
  F₁.apparentReadout = F₂.apparentReadout ∧
  F₁.formation.items = F₂.formation.items ∧
  F₁.formation.floor = F₂.formation.floor ∧
  F₁.formation.initRes = F₂.formation.initRes

theorem apparentSelfFormation_true_zero_return :
    ZeroReturnAtAllHorizons apparentSelfFormation.formation .feeder := by
  apply apparentZeroReturn_implies_apparent_zero_horizons nonlinearRefluxFormation
  · intro c₁ c₂ hEq
    exact hEq .center
  · exact apparentZeroReturn_of_obs_invariant nonlinearRefluxFormation (fun _ _ => rfl)

theorem nonlinearReflux_not_true_zero_return :
    ¬ ZeroReturnAtAllHorizons nonlinearRefluxFormation.formation .feeder := by
  intro hZero
  have hAt1 := hZero truncOnlyCenter 1
  have hNe : nonlinearRefluxFormation.formation.orbit
      (admitOne nonlinearRefluxFormation.formation.eqX truncOnlyCenter .feeder) 1 ≠
      nonlinearRefluxFormation.formation.orbit truncOnlyCenter 1 := by
    intro hEq
    exact absurd hEq (by decide)
  exact hNe hAt1

/-- Named witness structure strictly separating `验 ⊭` (model-world coarse/finite observation
non-certification) from `独 ⊭` (fact-norm non-entailment even under full observation and
persistence). Zero `firewall` substring in any identifier. -/
structure DoubleNonEntailmentWitness {D V : Type} (dynLaw : D → Prop) (Target : V → Prop) : Prop where
  apparentSelfZero : ApparentZeroReturn apparentSelfFormation .feeder
  apparentNonlinearZero : ApparentZeroReturn nonlinearRefluxFormation .feeder
  coarseAgreeRefutesApparent : CoarseObsAgree apparentSelfFormation nonlinearRefluxFormation
  selfTrueZeroReturn : ZeroReturnAtAllHorizons apparentSelfFormation.formation .feeder
  nonlinearNotTrueZeroReturn : ¬ ZeroReturnAtAllHorizons nonlinearRefluxFormation.formation .feeder
  apparentNotEntailsTrueZeroReturn :
    ¬ (∀ F : ObservedReserveFormation TruncItem Bool,
      ApparentZeroReturn F .feeder → ZeroReturnAtAllHorizons F.formation .feeder)
  noCoarseClosedExactZeroReturnCert :
    ∀ cert : ObservedReserveFormation TruncItem Bool → Prop,
      Closed CoarseObsAgree cert →
      ¬ ((∀ F, ZeroReturnAtAllHorizons F.formation .feeder → cert F) ∧
         (∀ F, cert F → ZeroReturnAtAllHorizons F.formation .feeder))
  genuineOneWayBearer : ZeroReturnAtAllHorizons wideFormation .oneWayBearer
  fullObsPersistenceParamIndep : ParamIndep (fun d' (_ : V) => dynLaw d')
  dynamicsNotEntailsNormativeTarget : ¬ (∀ d' v', dynLaw d' → Target v')
  dynamicsNotEntailsCountingOneWayBearer :
    ¬ (∀ d' (P : ChoicePolicy (WideItem → Bool)),
        dynLaw d' → MenuValid P → ContractConsistent P →
        EvaluativeIndependence.StrictOrder (RevealedPref P) →
        Weighting.IncreasingInOwn wideItems wideScope (RevealedPref P) →
        RevealedPref P wideScope wideAll)
  dynamicsNotEntailsUnrestricted :
    ¬ (∀ d' (sig : WideItem → Nat → WideItem → Prop),
        dynLaw d' → Unrestricted sig)

/-- **Theorem 2 (`apparent_zero_return_not_entails_true_one_way`, `0` axioms):**
- **Model-World Boundary (`验 ⊭`):** `ApparentZeroReturn` under coarse `obs` NEVER entails
  `ZeroReturnAtAllHorizons` (`apparentSelfFormation` and `nonlinearRefluxFormation` share
  `CoarseObsAgree` and `ApparentZeroReturn .feeder` while splitting `ZeroReturnAtAllHorizons`,
  refuting every `CoarseObsAgree`-closed exact classifier via
  `FinitePrefixFirewall.agree_refutes_exact_classifier`).
- **Fact-Norm Boundary (`独 ⊭`):** for the genuine `ZeroReturnAtAllHorizons` bearer `.oneWayBearer`
  in `wideFormation`, even full observation and satisfiable dynamical persistence `dynLaw` never
  entail counting `.oneWayBearer` or `Unrestricted` via `ParamIndep.cannot_entail` and
  `ScopeOrderFormation.WideningAndFirewall.endogenous_persistence_paramIndep_firewall2`. -/
theorem apparent_zero_return_not_entails_true_one_way
    {D V : Type} (dynLaw : D → Prop) {d : D} (hDyn : dynLaw d)
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    DoubleNonEntailmentWitness dynLaw Target := by
  have hAppSelf : ApparentZeroReturn apparentSelfFormation .feeder :=
    apparentZeroReturn_of_obs_invariant apparentSelfFormation (fun _ _ => rfl)
  have hAppNonlin : ApparentZeroReturn nonlinearRefluxFormation .feeder :=
    apparentZeroReturn_of_obs_invariant nonlinearRefluxFormation (fun _ _ => rfl)
  have hAgree : CoarseObsAgree apparentSelfFormation nonlinearRefluxFormation :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hNotEntTrue :
      ¬ (∀ F : ObservedReserveFormation TruncItem Bool,
        ApparentZeroReturn F .feeder → ZeroReturnAtAllHorizons F.formation .feeder) :=
    fun hImp => nonlinearReflux_not_true_zero_return (hImp nonlinearRefluxFormation hAppNonlin)
  have hNoCert :
      ∀ cert : ObservedReserveFormation TruncItem Bool → Prop,
        Closed CoarseObsAgree cert →
        ¬ ((∀ F, ZeroReturnAtAllHorizons F.formation .feeder → cert F) ∧
           (∀ F, cert F → ZeroReturnAtAllHorizons F.formation .feeder)) :=
    fun cert hCl =>
      (FinitePrefixFirewall.agree_refutes_exact_classifier
        (Agree := CoarseObsAgree)
        (TailProp := fun F : ObservedReserveFormation TruncItem Bool =>
          ZeroReturnAtAllHorizons F.formation .feeder)
        hAgree
        apparentSelfFormation_true_zero_return
        nonlinearReflux_not_true_zero_return cert hCl).2.2
  have hFw2 := endogenous_persistence_paramIndep_firewall2 dynLaw hDyn Target hRival
  exact {
    apparentSelfZero := hAppSelf
    apparentNonlinearZero := hAppNonlin
    coarseAgreeRefutesApparent := hAgree
    selfTrueZeroReturn := apparentSelfFormation_true_zero_return
    nonlinearNotTrueZeroReturn := nonlinearReflux_not_true_zero_return
    apparentNotEntailsTrueZeroReturn := hNotEntTrue
    noCoarseClosedExactZeroReturnCert := hNoCert
    genuineOneWayBearer := wideFormation_oneWayBearer_zero_return
    fullObsPersistenceParamIndep := hFw2.1
    dynamicsNotEntailsNormativeTarget := hFw2.2.1
    dynamicsNotEntailsCountingOneWayBearer := hFw2.2.2.1
    dynamicsNotEntailsUnrestricted := hFw2.2.2.2.2
  }

/-! ## Section 3: Homogeneous Copy Lock vs. Heterogeneous Suffix Widening -/

/-- Observed reserve formation augmented with a redundant relabelling `relabel (F.obs c)` via
`Becoming.PassThroughDiscovery.augmentWithCopy`. -/
def augmentObservedWithCopy {X Obs R : Type}
    (F : ObservedReserveFormation X Obs) (relabel : Obs → R)
    (readout' : (Obs × R) → Nat → Nat) : ObservedReserveFormation X (Obs × R) where
  formation := F.formation
  recRel := F.recRel
  center := F.center
  obs := PassThroughDiscovery.augmentWithCopy F.obs relabel
  apparentReadout := readout'

/-- Any homogeneous/relabelled copy `augmentWithCopy F.obs relabel` leaves `ApparentZeroReturn`
intact and never admits `x` into `ObservedEndoScope` at any horizon `H`, regardless of `readout'`. -/
theorem augmentWithCopy_keeps_apparent_zero_return {X Obs R : Type}
    (F : ObservedReserveFormation X Obs) (relabel : Obs → R)
    (readout' : (Obs × R) → Nat → Nat) {x : X}
    (hInv : ∀ c : X → Bool, c x = false → F.obs (admitOne F.formation.eqX c x) = F.obs c) :
    ApparentZeroReturn (augmentObservedWithCopy F relabel readout') x ∧
    (∀ H : Nat, ¬ ObservedEndoScope (augmentObservedWithCopy F relabel readout') H x) := by
  have hCopyInv : ∀ c : X → Bool, c x = false →
      (augmentObservedWithCopy F relabel readout').obs (admitOne F.formation.eqX c x) =
        (augmentObservedWithCopy F relabel readout').obs c := by
    intro c hcx
    exact (PassThroughDiscovery.copy_preserves_fiber F.obs relabel
      (admitOne F.formation.eqX c x) c).mpr (hInv c hcx)
  have hApp := apparentZeroReturn_of_obs_invariant (augmentObservedWithCopy F relabel readout') hCopyInv
  exact ⟨hApp, apparentZeroReturn_drops_from_observedScope _ hApp⟩

/-- Aliased 1-channel probe over 2 safety faces: channel `0` reads face `0`, omitting face `1`. -/
def aliasedOrigin : Fin 1 → Fin 2 :=
  fun _ => ⟨0, Nat.zero_lt_succ 1⟩

def uncoveredFace1 : Fin 2 :=
  ⟨1, Nat.lt_succ_self 1⟩

theorem aliasedOrigin_uncovered : UncoveredOrigin aliasedOrigin uncoveredFace1 := by
  intro i hEq
  have hVal : (aliasedOrigin i).val = uncoveredFace1.val := congrArg Fin.val hEq
  exact Nat.noConfusion hVal

def faceBreachGood (s : FaceProfile 2) (a : Bool) : Prop :=
  a = s uncoveredFace1

def truncFeederGood (c : TruncItem → Bool) (a : Bool) : Prop :=
  a = c .feeder

/-- Map a `TruncItem` course into `EndogenousDiscovery.HistorySplitting.HistPlantState`. -/
def courseToPlant (c : TruncItem → Bool) : HistPlantState :=
  (c .center, c .feeder)

/-- Heterogeneous suffix-widened observation coordinate adjoining `[true]` on `histMachine`. -/
def widenedObs (c : TruncItem → Bool) : Bool × List Bool :=
  inducedCoord histMachine [[true]] (courseToPlant c)

def widenedRenew (o : Bool × List Bool) : Nat :=
  match o.1, synthesizedHistPolicy o with
  | false, false => 0
  | true,  false => 1
  | false, true  => 1
  | true,  true  => 4

def widenedReadout (o : Bool × List Bool) (r : Nat) : Nat :=
  match Nat.ble 2 r with
  | false => 0
  | true => (r + widenedRenew o) - 2

/-- Suffix-widened observed reserve formation on the exact same physical `truncTrueFormation`. -/
def widenedRefluxFormation : ObservedReserveFormation TruncItem (Bool × List Bool) where
  formation := truncTrueFormation
  recRel := truncRecRel
  center := .center
  obs := widenedObs
  apparentReadout := widenedReadout

theorem widenedReflux_step_eq_true (c : TruncItem → Bool) (r : Nat) :
    widenedRefluxFormation.apparentStep c r = truncTrueFormation.step c r := by
  have hDec : synthesizedHistPolicy (widenedObs c) = c .feeder :=
    boolXorCancel (c .center) (c .feeder)
  show widenedReadout (widenedObs c) r = flooredReserveStep 2 truncTrueRenew (fun _ => 2) c r
  unfold widenedReadout widenedRenew flooredReserveStep truncTrueRenew
  rw [hDec]
  rfl

theorem widenedReflux_orbit_eq_true (c : TruncItem → Bool) :
    ∀ t : Nat, widenedRefluxFormation.apparentOrbit c t = truncTrueFormation.orbit c t
  | 0 => rfl
  | k + 1 => by
    have ih := widenedReflux_orbit_eq_true c k
    show widenedRefluxFormation.apparentStep c (widenedRefluxFormation.apparentOrbit c k) =
      truncTrueFormation.step c (truncTrueFormation.orbit c k)
    rw [ih, widenedReflux_step_eq_true c (truncTrueFormation.orbit c k)]

theorem widenedReflux_apparent_recip :
    widenedRefluxFormation.apparentFormation.ReciprocallyCoupledWithin truncRecRel .center 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    show widenedRefluxFormation.apparentOrbit c₁ 1 = widenedRefluxFormation.apparentOrbit c₂ 1
    rw [widenedReflux_orbit_eq_true c₁ 1, widenedReflux_orbit_eq_true c₂ 1]
    exact truncTrueFormation_recip.1 c₁ c₂ hAgree
  · intro c x hx hcx
    show widenedRefluxFormation.apparentOrbit c 1 ≤
      widenedRefluxFormation.apparentOrbit (admitOne truncEq c x) 1
    rw [widenedReflux_orbit_eq_true c 1, widenedReflux_orbit_eq_true (admitOne truncEq c x) 1]
    exact truncTrueFormation_recip.2.1 c x hx hcx
  · intro c x hx hReach hcx
    show widenedRefluxFormation.apparentOrbit c 1 <
      widenedRefluxFormation.apparentOrbit (admitOne truncEq c x) 1
    rw [widenedReflux_orbit_eq_true c 1, widenedReflux_orbit_eq_true (admitOne truncEq c x) 1]
    exact truncTrueFormation_recip.2.2.1 c x hx hReach hcx
  · intro c x hx hNotReach hcx
    show widenedRefluxFormation.apparentOrbit (admitOne truncEq c x) 1 =
      widenedRefluxFormation.apparentOrbit c 1
    rw [widenedReflux_orbit_eq_true (admitOne truncEq c x) 1, widenedReflux_orbit_eq_true c 1]
    exact truncTrueFormation_recip.2.2.2 c x hx hNotReach hcx

/-- Named witness structure contrasting homogeneous relabelled-copy lock (preserving aliasing and
truncation) against heterogeneous distinguishing-suffix widening. -/
structure ProbeSplitWideningWitness : Prop where
  aliasedFaceUncovered : UncoveredOrigin aliasedOrigin uncoveredFace1
  aliasedProbeRefutesClosedCert :
    ∀ cert : FaceProfile 2 → Prop, Closed (ProbeAgree aliasedOrigin) cert →
      ¬ ((∀ s, AllFacesSafe s → cert s) ∧ (∀ s, cert s → AllFacesSafe s))
  aliasedCopyFailsUniformFace :
    ∀ {R : Type} (relabel : List Bool → R),
      ¬ UniformPolicy (PassThroughDiscovery.augmentWithCopy (probeObs aliasedOrigin) relabel)
        faceBreachGood
  homogeneousCopyKeepsApparentZeroAndLocksScope :
    ∀ {R : Type} (relabel : Bool → R) (readout' : (Bool × R) → Nat → Nat),
      ApparentZeroReturn (augmentObservedWithCopy nonlinearRefluxFormation relabel readout') .feeder ∧
      (∀ H : Nat, ¬ ObservedEndoScope (augmentObservedWithCopy nonlinearRefluxFormation relabel readout') H .feeder) ∧
      ¬ UniformPolicy (PassThroughDiscovery.augmentWithCopy nonlinearRefluxFormation.obs relabel)
        truncFeederGood
  passiveSuffixReducesToCopy :
    ∀ c : TruncItem → Bool,
      obsAfter histMachine (courseToPlant c) [false] = nonlinearRefluxFormation.obs c
  passiveSuffixFailsDistinction :
    ¬ DistinguishingSuffix histMachine [false]
      (courseToPlant truncOnlyCenter) (courseToPlant truncBoth)
  activeSuffixSeparatesMaskedStates :
    DistinguishingSuffix histMachine [true]
      (courseToPlant truncOnlyCenter) (courseToPlant truncBoth) ∧
    widenedObs truncOnlyCenter ≠ widenedObs truncBoth
  heterogeneousSplitWidensObservedScope :
    EvaluativeIndependence.ScopeLt
      (observedScopePred nonlinearRefluxFormation 1)
      (observedScopePred widenedRefluxFormation 1)
  heterogeneousSplitRestoresUniformPolicy :
    UniformPolicy widenedRefluxFormation.obs truncFeederGood ∧
    UniformPolicy (inducedCoord histMachine [[true]]) histGood
  heterogeneousSplitRestoresViableOrder :
    Weighting.IncreasingInOwn truncItems truncTrueScope
      (RevealedPref (widenedRefluxFormation.apparentPolicy 1)) ∧
    RevealedPref (widenedRefluxFormation.apparentPolicy 1) truncOnlyCenter truncBoth ∧
    widenedRefluxFormation.formation.CourseViable truncBoth

/-- **Theorem 3 (`aliased_probe_locks_truncation_vs_heterogeneous_split_widens`, `0` axioms):**
Homogeneous/relabelled copies (`PassThroughDiscovery.augmentWithCopy`) and aliased probes
(`ProbeAliasingObstruction.aliased_probe_blind_to_uncovered_face`) leave `ApparentZeroReturn` intact
and never restore `GuardHorizon.UniformPolicy`; conversely, adjoining a
`HistorySplitting.DistinguishingSuffix` (`[true]`) separates the masked plant states, strictly widens
`ObservedEndoScope` (`EvaluativeIndependence.ScopeLt`), and restores `UniformPolicy` + `CourseViable`. -/
theorem aliased_probe_locks_truncation_vs_heterogeneous_split_widens :
    ProbeSplitWideningWitness := by
  have hNoRawFace : ¬ UniformPolicy (probeObs aliasedOrigin) faceBreachGood := by
    intro ⟨pol, hVal⟩
    have h1 : pol (probeObs aliasedOrigin (allSafeProfile 2)) = true :=
      hVal (allSafeProfile 2)
    have h2 : pol (probeObs aliasedOrigin (faceBreachProfile uncoveredFace1)) = false :=
      (hVal (faceBreachProfile uncoveredFace1)).trans (by unfold faceBreachProfile; exact if_pos rfl)
    have hObsEq : probeObs aliasedOrigin (allSafeProfile 2) =
        probeObs aliasedOrigin (faceBreachProfile uncoveredFace1) :=
      probeObs_eq_when_uncovered aliasedOrigin uncoveredFace1 aliasedOrigin_uncovered
    rw [hObsEq] at h1
    exact Bool.noConfusion (h1.symm.trans h2)
  have hNoRawTrunc : ¬ UniformPolicy nonlinearRefluxFormation.obs truncFeederGood := by
    intro ⟨pol, hVal⟩
    have h0 : pol true = false := hVal truncOnlyCenter
    have h1 : pol true = true := hVal truncBoth
    exact Bool.noConfusion (h0.symm.trans h1)
  have hWideMatch := endogenous_scope_iff_reciprocal_of_indicator
    widenedRefluxFormation.apparentFormation truncRecRel .center 1 truncTrueScope
    (fun x _ => truncTrueScope_iff x) widenedReflux_apparent_recip
  have hObsMatch := endogenous_scope_iff_reciprocal_of_indicator
    nonlinearRefluxFormation.apparentFormation truncObsRel .center 1 truncCenterScope
    (fun x _ => truncCenterScope_iff x) nonlinearReflux_apparent_recip
  have hScopeLt : EvaluativeIndependence.ScopeLt
      (observedScopePred nonlinearRefluxFormation 1)
      (observedScopePred widenedRefluxFormation 1) := by
    refine ⟨fun _ _ x ⟨hxMem, hxObs⟩ => ⟨hxMem, ?_⟩,
      ⟨(), 0, .feeder, ⟨.tail _ (.head _), (hWideMatch .feeder (.tail _ (.head _))).1.mpr rfl⟩,
        fun ⟨_, hObsF⟩ => Bool.noConfusion ((hObsMatch .feeder (.tail _ (.head _))).1.mp hObsF)⟩⟩
    have hxCenter : truncCenterScope x = true := (hObsMatch x hxMem).1.mp hxObs
    cases x with
    | center => exact (hWideMatch .center (.head _)).1.mpr rfl
    | feeder => exact Bool.noConfusion hxCenter
    | nuisance => exact Bool.noConfusion hxCenter
  have hUnifTrunc : UniformPolicy widenedRefluxFormation.obs truncFeederGood :=
    ⟨synthesizedHistPolicy, fun c => boolXorCancel (c .center) (c .feeder)⟩
  have hSplitHist := endogenous_splitting_synthesizes_feasible_coord
  have hDist : DistinguishingSuffix histMachine [true]
      (courseToPlant truncOnlyCenter) (courseToPlant truncBoth) :=
    ⟨rfl, fun hEq => Bool.noConfusion hEq⟩
  have hCoordNe : widenedObs truncOnlyCenter ≠ widenedObs truncBoth :=
    fun hEq => hDist.2 (listConsHeadEq (congrArg Prod.snd hEq))
  have hWidePol := endogenous_viability_policy_induces_increasingInOwn
    widenedRefluxFormation.apparentFormation truncRecRel .center 1 truncTrueScope
    (fun x _ => truncTrueScope_iff x) widenedReflux_apparent_recip
  have hPref : RevealedPref (widenedRefluxFormation.apparentPolicy 1) truncOnlyCenter truncBoth := by
    apply (scorePolicy_revealedPref_iff _ _ _).mpr
    change widenedRefluxFormation.apparentOrbit truncOnlyCenter 1 <
      widenedRefluxFormation.apparentOrbit truncBoth 1
    rw [widenedReflux_orbit_eq_true truncOnlyCenter 1, widenedReflux_orbit_eq_true truncBoth 1]
    decide
  have hViabBoth : widenedRefluxFormation.formation.CourseViable truncBoth :=
    (floored_sustainable_viable 2 truncTrueRenew (fun _ => 2) truncTrueFormation
      (fun _ _ => rfl) rfl (by decide) (by decide)).2
  exact {
    aliasedFaceUncovered := aliasedOrigin_uncovered
    aliasedProbeRefutesClosedCert := fun cert hCl =>
      (aliased_probe_blind_to_uncovered_face aliasedOrigin uncoveredFace1
        aliasedOrigin_uncovered cert hCl).2.2
    aliasedCopyFailsUniformFace := fun relabel =>
      PassThroughDiscovery.redundant_copy_cannot_restore_uniform
        (probeObs aliasedOrigin) relabel faceBreachGood hNoRawFace
    homogeneousCopyKeepsApparentZeroAndLocksScope := fun relabel readout' =>
      ⟨(augmentWithCopy_keeps_apparent_zero_return nonlinearRefluxFormation relabel readout'
          (fun _ _ => rfl)).1,
       (augmentWithCopy_keeps_apparent_zero_return nonlinearRefluxFormation relabel readout'
          (fun _ _ => rfl)).2,
       PassThroughDiscovery.redundant_copy_cannot_restore_uniform
         nonlinearRefluxFormation.obs relabel truncFeederGood hNoRawTrunc⟩
    passiveSuffixReducesToCopy := fun _ => rfl
    passiveSuffixFailsDistinction := fun hD => hD.2 rfl
    activeSuffixSeparatesMaskedStates := ⟨hDist, hCoordNe⟩
    heterogeneousSplitWidensObservedScope := hScopeLt
    heterogeneousSplitRestoresUniformPolicy := ⟨hUnifTrunc, hSplitHist.2.2.2.1⟩
    heterogeneousSplitRestoresViableOrder := ⟨hWidePol.2.2.2.2.1, hPref, hViabBoth⟩
  }

/-! ## Section 4: Probe Draw Paradox & Late Widening Cliff -/

/-- Four-item ecosystem accounting for probe timing on one reserve law (`floor = 2`, `initRes = 7`,
`probeDraw = 3`, `switchDraw = 1`, `stepDraw = 2`). -/
inductive CliffItem where
  | center
  | feeder
  | earlyProbe
  | lateProbe

def cliffItems : List CliffItem := [.center, .feeder, .earlyProbe, .lateProbe]

def cliffEq : CliffItem → CliffItem → Bool
  | .center, .center => true
  | .center, .feeder => false
  | .center, .earlyProbe => false
  | .center, .lateProbe => false
  | .feeder, .center => false
  | .feeder, .feeder => true
  | .feeder, .earlyProbe => false
  | .feeder, .lateProbe => false
  | .earlyProbe, .center => false
  | .earlyProbe, .feeder => false
  | .earlyProbe, .earlyProbe => true
  | .earlyProbe, .lateProbe => false
  | .lateProbe, .center => false
  | .lateProbe, .feeder => false
  | .lateProbe, .earlyProbe => false
  | .lateProbe, .lateProbe => true

theorem cliffEq_true_iff : ∀ x y : CliffItem, cliffEq x y = true ↔ x = y
  | .center, .center => ⟨fun _ => rfl, fun _ => rfl⟩
  | .feeder, .feeder => ⟨fun _ => rfl, fun _ => rfl⟩
  | .earlyProbe, .earlyProbe => ⟨fun _ => rfl, fun _ => rfl⟩
  | .lateProbe, .lateProbe => ⟨fun _ => rfl, fun _ => rfl⟩
  | .center, .feeder => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩
  | .center, .earlyProbe => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩
  | .center, .lateProbe => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩
  | .feeder, .center => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩
  | .feeder, .earlyProbe => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩
  | .feeder, .lateProbe => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩
  | .earlyProbe, .center => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩
  | .earlyProbe, .feeder => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩
  | .earlyProbe, .lateProbe => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩
  | .lateProbe, .center => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩
  | .lateProbe, .feeder => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩
  | .lateProbe, .earlyProbe => ⟨fun h => Bool.noConfusion h, fun h => CliffItem.noConfusion h⟩

/-- Active probe+switch pulse at `r = 7` (early) or `r ≤ 4` (late). -/
def cliffProbeActive (c : CliffItem → Bool) (r : Nat) : Bool :=
  (c .earlyProbe && Nat.ble 7 r) || (!c .earlyProbe && c .lateProbe && Nat.ble r 4)

/-- Effective feeder activation: active from start under early probe, or activated only after
late discovery at `r ≤ 4`. -/
def cliffEffectiveFeeder (c : CliffItem → Bool) (r : Nat) : Bool :=
  c .feeder && (c .earlyProbe || (c .lateProbe && Nat.ble r 4))

/-- Unified reserve transition accounting explicitly for `probeDraw = 3`, `switchDraw = 1`, and
`stepDraw = 2` (`total = 6` on a probe-and-switch step, `2` otherwise) above `floor = 2`. -/
def cliffStep (c : CliffItem → Bool) (r : Nat) : Nat :=
  match Nat.ble 2 r with
  | false => 0
  | true =>
    let renew := cond (c .center) (cond (cliffEffectiveFeeder c r) 2 1) 0
    let draw := cond (cliffProbeActive c r) 6 2
    (r + renew) - draw

def cliffFormation : ReserveFormation CliffItem where
  items := cliffItems
  eqX := cliffEq
  eqX_true := cliffEq_true_iff
  floor := 2
  initRes := 7
  step := cliffStep

def cliffPreObs (c : CliffItem → Bool) : Bool :=
  c .center

def cliffProbedObs (c : CliffItem → Bool) : Bool × Bool :=
  (c .center, c .feeder)

def cliffPreFormation : ObservedReserveFormation CliffItem Bool where
  formation := cliffFormation
  recRel := fun x y => x = .feeder ∧ y = .center
  center := .center
  obs := cliffPreObs
  apparentReadout := fun o r =>
    match Nat.ble 2 r with
    | false => 0
    | true => (r + cond o 2 0) - 2

def cliffWidenedFormation : ObservedReserveFormation CliffItem (Bool × Bool) where
  formation := cliffFormation
  recRel := fun x y => x = .feeder ∧ y = .center
  center := .center
  obs := cliffProbedObs
  apparentReadout := fun o r =>
    match Nat.ble 2 r with
    | false => 0
    | true => (r + cond o.1 (cond o.2 2 1) 0) - 2

def cliffUnprobedCourse : CliffItem → Bool
  | .center => true
  | .feeder => false
  | .earlyProbe => false
  | .lateProbe => false

def cliffEarlyProbeCourse : CliffItem → Bool
  | .center => true
  | .feeder => true
  | .earlyProbe => true
  | .lateProbe => false

def cliffLateDiscoveryCourse : CliffItem → Bool
  | .center => true
  | .feeder => true
  | .earlyProbe => false
  | .lateProbe => true

/-- Early headroom configuration (`splitReserve = 9 ≥ floor 2 + probeDraw 3 + switchDraw 1 + stepDraw 2 = 8`). -/
def cliffEarlyConfig : PassThroughDiscovery.DiscoveryConfig where
  nominalReserve := 4
  splitReserve := 9
  floor := 2
  probeDraw := 3
  switchDraw := 1
  stepDraw := 2

/-- Late cliff configuration (`splitReserve = 6 < 2 + 3 + 1 + 2 = 8`). -/
def cliffLateConfig : PassThroughDiscovery.DiscoveryConfig where
  nominalReserve := 4
  splitReserve := 6
  floor := 2
  probeDraw := 3
  switchDraw := 1
  stepDraw := 2

/-- Named witness structure capturing both early within-headroom discovery and late collapse past
the headroom cliff on the same reserve law. -/
structure ProbeDrawCliffWitness : Prop where
  preProbeTruncatesFeeder :
    ApparentZeroReturn cliffPreFormation .feeder ∧
    ¬ ObservedEndoScope cliffPreFormation 1 .feeder
  probingWidensScopeStrictly :
    EvaluativeIndependence.ScopeLt
      (observedScopePred cliffPreFormation 1)
      (observedScopePred cliffWidenedFormation 1)
  earlyProbeStaysViableForever :
    cliffFormation.CourseViable cliffEarlyProbeCourse ∧
    (∀ t : Nat, cliffFormation.floor ≤ cliffFormation.orbit cliffEarlyProbeCourse t)
  unprobedDrainsBelowFloor :
    ¬ cliffFormation.CourseViable cliffUnprobedCourse ∧
    cliffFormation.orbit cliffUnprobedCourse 6 < cliffFormation.floor
  lateDiscoveryCollapsesPastCliff :
    ¬ cliffFormation.CourseViable cliffLateDiscoveryCourse ∧
    cliffFormation.orbit cliffLateDiscoveryCourse 4 < cliffFormation.floor
  earlyHeadroomAdequate :
    PassThroughDiscovery.UniformHistoryWin cliffEarlyConfig
      PassThroughDiscovery.endogenousDiscoveryPolicy
  lateHeadroomCliffWall :
    ∀ pol : PassThroughDiscovery.HistoryPolicy,
      ¬ PassThroughDiscovery.UniformHistoryWin cliffLateConfig pol

/-- **Theorem 4 (`probe_draw_paradox_and_late_widening_collapse`, `0` axioms):**
Accounting for `(probeDraw = 3, switchDraw = 1, stepDraw = 2)` inside the single reserve law
`cliffFormation`:
- early within-headroom probing widens `ObservedEndoScope` (`ScopeLt`) and keeps
  `cliffEarlyProbeCourse` eternally `CourseViable` (`7 → 3 → 3 → ... ≥ 2`);
- running unprobed drains `cliffUnprobedCourse` below `floor = 2` at `t = 6`;
- late discovery at `r = 4` (`t = 3`) widens `ObservedEndoScope` too late and crashes
  `cliffLateDiscoveryCourse` to `0 < 2` at `t = 4`, matching
  `PassThroughDiscovery.discovery_headroom_cliff`. -/
theorem probe_draw_paradox_and_late_widening_collapse :
    ProbeDrawCliffWitness := by
  have hPreApp : ApparentZeroReturn cliffPreFormation .feeder :=
    apparentZeroReturn_of_obs_invariant cliffPreFormation (fun _ _ => rfl)
  have hPreDrop : ¬ ObservedEndoScope cliffPreFormation 1 .feeder :=
    apparentZeroReturn_drops_from_observedScope cliffPreFormation hPreApp 1
  have hWidFeeder : ObservedEndoScope cliffWidenedFormation 1 .feeder :=
    ⟨cliffUnprobedCourse, rfl, by decide⟩
  have hScopeLt : EvaluativeIndependence.ScopeLt
      (observedScopePred cliffPreFormation 1)
      (observedScopePred cliffWidenedFormation 1) := by
    refine ⟨fun _ _ x ⟨hxMem, hxPre⟩ => ⟨hxMem, ?_⟩,
      ⟨(), 0, .feeder, ⟨.tail _ (.head _), hWidFeeder⟩, fun ⟨_, hBad⟩ => hPreDrop hBad⟩⟩
    cases x with
    | center => exact ⟨fun _ => false, rfl, by decide⟩
    | feeder => exact False.elim (hPreDrop hxPre)
    | earlyProbe =>
      have hEPApp : ApparentZeroReturn cliffPreFormation .earlyProbe :=
        apparentZeroReturn_of_obs_invariant cliffPreFormation (fun _ _ => rfl)
      exact False.elim (apparentZeroReturn_drops_from_observedScope cliffPreFormation hEPApp 1 hxPre)
    | lateProbe =>
      have hLPApp : ApparentZeroReturn cliffPreFormation .lateProbe :=
        apparentZeroReturn_of_obs_invariant cliffPreFormation (fun _ _ => rfl)
      exact False.elim (apparentZeroReturn_drops_from_observedScope cliffPreFormation hLPApp 1 hxPre)
  have hEarlyViab : cliffFormation.CourseViable cliffEarlyProbeCourse := by
    have hCert : Viability.Certificate (cliffFormation.proc cliffEarlyProbeCourse)
        cliffFormation.guard (fun r => r = 7 ∨ r = 3) := by
      refine ⟨fun r hr => ?_, fun r _ r' hStep hr => ?_⟩
      · cases hr with
        | inl h7 => rw [h7]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
        | inr h3 => rw [h3]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      · subst hStep
        cases hr with
        | inl h7 => rw [h7]; exact Or.inr rfl
        | inr h3 => rw [h3]; exact Or.inr rfl
    exact hCert.kernel (Or.inl rfl)
  have hEarlyOrbit : ∀ t : Nat, cliffFormation.floor ≤ cliffFormation.orbit cliffEarlyProbeCourse t :=
    (cliffFormation.courseViable_iff_all_orbit cliffEarlyProbeCourse).mp hEarlyViab
  have hUnprobedFail : ¬ cliffFormation.CourseViable cliffUnprobedCourse := by
    intro hKer
    have hAt6 : 2 ≤ cliffFormation.orbit cliffUnprobedCourse 6 :=
      (cliffFormation.courseViable_iff_all_orbit cliffUnprobedCourse).mp hKer 6
    exact Nat.not_succ_le_self 1 hAt6
  have hLateFail : ¬ cliffFormation.CourseViable cliffLateDiscoveryCourse := by
    intro hKer
    have hAt4 : 2 ≤ cliffFormation.orbit cliffLateDiscoveryCourse 4 :=
      (cliffFormation.courseViable_iff_all_orbit cliffLateDiscoveryCourse).mp hKer 4
    exact absurd hAt4 (by decide)
  have hEarlyAd : PassThroughDiscovery.HeadroomAdequate cliffEarlyConfig :=
    ⟨by decide, by decide, by decide⟩
  exact {
    preProbeTruncatesFeeder := ⟨hPreApp, hPreDrop⟩
    probingWidensScopeStrictly := hScopeLt
    earlyProbeStaysViableForever := ⟨hEarlyViab, hEarlyOrbit⟩
    unprobedDrainsBelowFloor := ⟨hUnprobedFail, by decide⟩
    lateDiscoveryCollapsesPastCliff := ⟨hLateFail, by decide⟩
    earlyHeadroomAdequate := PassThroughDiscovery.endogenous_discovery_wins cliffEarlyConfig hEarlyAd
    lateHeadroomCliffWall := PassThroughDiscovery.discovery_headroom_cliff cliffLateConfig (by decide)
  }

/-! ## Section 5: Two-Sided Squeeze — Blind Expansion Drain -/

theorem floored_step_strictly_decreases {a ren drw : Nat}
    (hPos : 1 ≤ a) (hEx : ren + 1 ≤ drw) :
    (a + ren) - drw + 1 ≤ a := by
  cases a with
  | zero => exact False.elim (Nat.not_succ_le_self 0 hPos)
  | succ k =>
    have h1 : k + 1 + ren = k + (ren + 1) :=
      (Nat.add_assoc k 1 ren).trans (congrArg (k + ·) (Nat.add_comm 1 ren))
    have h2 : k + 1 + ren ≤ drw + k :=
      Nat.le_trans (Nat.le_of_eq h1)
        (Nat.le_trans (Nat.add_le_add_left hEx k) (Nat.le_of_eq (Nat.add_comm k drw)))
    exact Nat.succ_le_succ (Naturals.sub_le_of_le_add h2)

/-- **General Reserve Drain Theorem (`floored_excess_draw_drains_viability`, `0` axioms):**
For ANY `ReserveFormation X` governed by `flooredReserveStep floor renew draw` with positive floor
(`1 ≤ floor`), whenever a course's draw strictly exceeds its renewal (`renew c + 1 ≤ draw c`),
its reserve trajectory necessarily drops below `floor` and fails `CourseViable`. -/
theorem floored_excess_draw_drains_viability {X : Type} (floor : Nat)
    (renew draw : (X → Bool) → Nat) (F : ReserveFormation X)
    (hStep : ∀ c r, F.step c r = flooredReserveStep floor renew draw c r)
    (hFloor : F.floor = floor) (hPos : 1 ≤ floor)
    {c : X → Bool} (hExcess : renew c + 1 ≤ draw c) :
    ¬ F.CourseViable c := by
  intro hKer
  have hAll : ∀ t : Nat, F.floor ≤ F.orbit c t :=
    (F.courseViable_iff_all_orbit c).mp hKer
  have hBound : ∀ t : Nat, F.orbit c t + t ≤ F.initRes := by
    intro t
    induction t with
    | zero => exact Nat.le_refl F.initRes
    | succ k ih =>
      have hGeFloor : floor ≤ F.orbit c k := hFloor ▸ hAll k
      have hGeOne : 1 ≤ F.orbit c k := Nat.le_trans hPos hGeFloor
      have hBle : Nat.ble floor (F.orbit c k) = true :=
        (Becoming.CoreHelpers.natBle_true_iff floor (F.orbit c k)).mpr hGeFloor
      have hNextEq : F.orbit c (k + 1) = (F.orbit c k + renew c) - draw c := by
        show F.step c (F.orbit c k) = (F.orbit c k + renew c) - draw c
        rw [hStep c (F.orbit c k)]
        unfold flooredReserveStep
        rw [hBle]
      have hDec : F.orbit c (k + 1) + 1 ≤ F.orbit c k := by
        rw [hNextEq]
        exact floored_step_strictly_decreases hGeOne hExcess
      have hAssoc : F.orbit c (k + 1) + (k + 1) = (F.orbit c (k + 1) + 1) + k := by
        rw [Nat.add_comm k 1, ← Nat.add_assoc]
      rw [hAssoc]
      exact Nat.le_trans (Nat.add_le_add_right hDec k) ih
  have hContra : F.orbit c (F.initRes + 1) + (F.initRes + 1) ≤ F.initRes :=
    hBound (F.initRes + 1)
  exact Nat.not_succ_le_self F.initRes
    (Nat.le_trans (Nat.le_add_left (F.initRes + 1) (F.orbit c (F.initRes + 1))) hContra)

/-- Four-item ecosystem exhibiting the two-sided viability squeeze between scope truncation (dropping
`.feeder`) and indiscriminate probe/maintenance expansion across uncoupled nuisance channels
(`.nuisA`, `.nuisB`). -/
inductive SqueezeItem where
  | center
  | feeder
  | nuisA
  | nuisB

def squeezeItems : List SqueezeItem := [.center, .feeder, .nuisA, .nuisB]

def squeezeEq : SqueezeItem → SqueezeItem → Bool
  | .center, .center => true
  | .center, .feeder => false
  | .center, .nuisA => false
  | .center, .nuisB => false
  | .feeder, .center => false
  | .feeder, .feeder => true
  | .feeder, .nuisA => false
  | .feeder, .nuisB => false
  | .nuisA, .center => false
  | .nuisA, .feeder => false
  | .nuisA, .nuisA => true
  | .nuisA, .nuisB => false
  | .nuisB, .center => false
  | .nuisB, .feeder => false
  | .nuisB, .nuisA => false
  | .nuisB, .nuisB => true

theorem squeezeEq_true_iff : ∀ x y : SqueezeItem, squeezeEq x y = true ↔ x = y
  | .center, .center => ⟨fun _ => rfl, fun _ => rfl⟩
  | .feeder, .feeder => ⟨fun _ => rfl, fun _ => rfl⟩
  | .nuisA, .nuisA => ⟨fun _ => rfl, fun _ => rfl⟩
  | .nuisB, .nuisB => ⟨fun _ => rfl, fun _ => rfl⟩
  | .center, .feeder => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩
  | .center, .nuisA => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩
  | .center, .nuisB => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩
  | .feeder, .center => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩
  | .feeder, .nuisA => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩
  | .feeder, .nuisB => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩
  | .nuisA, .center => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩
  | .nuisA, .feeder => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩
  | .nuisA, .nuisB => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩
  | .nuisB, .center => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩
  | .nuisB, .feeder => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩
  | .nuisB, .nuisA => ⟨fun h => Bool.noConfusion h, fun h => SqueezeItem.noConfusion h⟩

/-- Synergistic renewal depending solely on `{.center, .feeder}` (`0, 1, 1, 4`); `.nuisA` and
`.nuisB` contribute zero renewal. -/
def squeezeRenew (c : SqueezeItem → Bool) : Nat :=
  match c .center, c .feeder with
  | false, false => 0
  | true,  false => 1
  | false, true  => 1
  | true,  true  => 4

def squeezeProbeDraw (c : SqueezeItem → Bool) : Nat :=
  cond (c .nuisA) 1 0 + cond (c .nuisB) 1 0

def squeezeMaintDraw (c : SqueezeItem → Bool) : Nat :=
  cond (c .nuisA) 1 0 + cond (c .nuisB) 1 0

/-- Total metabolic draw: base step draw `2` plus `probeDraw + maintDraw` for each admitted
uncoupled nuisance channel (`2` per nuisance channel). -/
def squeezeDraw (c : SqueezeItem → Bool) : Nat :=
  2 + squeezeProbeDraw c + squeezeMaintDraw c

def squeezeFormation : ReserveFormation SqueezeItem where
  items := squeezeItems
  eqX := squeezeEq
  eqX_true := squeezeEq_true_iff
  floor := 2
  initRes := 6
  step := flooredReserveStep 2 squeezeRenew squeezeDraw

def squeezeTruncated : SqueezeItem → Bool
  | .center => true
  | .feeder => false
  | .nuisA => false
  | .nuisB => false

def squeezeDisciplined : SqueezeItem → Bool
  | .center => true
  | .feeder => true
  | .nuisA => false
  | .nuisB => false

def squeezeOverExpanded : SqueezeItem → Bool
  | .center => true
  | .feeder => true
  | .nuisA => true
  | .nuisB => true

/-- Named witness structure capturing the two-sided squeeze: truncation on the narrow side and
unbudgeted nuisance expansion (`probeDraw + maintDraw` exceeding renewal) on the wide side, with
disciplined reciprocal scope surviving between them. -/
structure TwoSidedSqueezeWitness : Prop where
  nuisanceChannelsZeroReturnInRenew :
    (∀ c : SqueezeItem → Bool, squeezeRenew (admitOne squeezeEq c .nuisA) = squeezeRenew c) ∧
    (∀ c : SqueezeItem → Bool, squeezeRenew (admitOne squeezeEq c .nuisB) = squeezeRenew c)
  disciplinedScopeSurvives :
    squeezeFormation.CourseViable squeezeDisciplined ∧
    (∀ t : Nat, squeezeFormation.initRes ≤ squeezeFormation.orbit squeezeDisciplined t)
  narrowTruncationDrains :
    squeezeRenew squeezeTruncated + 1 ≤ squeezeDraw squeezeTruncated ∧
    ¬ squeezeFormation.CourseViable squeezeTruncated
  overExpansionDrawExceedsRenewal :
    squeezeRenew squeezeOverExpanded + 1 ≤
      2 + squeezeProbeDraw squeezeOverExpanded + squeezeMaintDraw squeezeOverExpanded
  overExpansionDrainsBelowFloor :
    ¬ squeezeFormation.CourseViable squeezeOverExpanded ∧
    squeezeFormation.orbit squeezeOverExpanded 3 < squeezeFormation.floor

/-- **Theorem 5 (`indiscriminate_scope_expansion_drains_viability`, `0` axioms):**
Complementing Theorem 1 (too narrow), unbudgeted probe and maintenance expansion across uncoupled
nuisance channels (`probeDraw + maintDraw` pushing total draw `6 > 4 = renew`) drains
`squeezeFormation` below `floor = 2` (`¬ CourseViable squeezeOverExpanded`), while the disciplined
reciprocal closure `squeezeDisciplined` stays eternally `CourseViable`. -/
theorem indiscriminate_scope_expansion_drains_viability :
    TwoSidedSqueezeWitness := by
  have hSust := floored_sustainable_viable 2 squeezeRenew squeezeDraw squeezeFormation
    (c := squeezeDisciplined) (fun _ _ => rfl) rfl (by decide) (by decide)
  have hNarrowDrain : ¬ squeezeFormation.CourseViable squeezeTruncated :=
    floored_excess_draw_drains_viability 2 squeezeRenew squeezeDraw squeezeFormation
      (c := squeezeTruncated) (fun _ _ => rfl) rfl (by decide) (by decide)
  have hWideDrain : ¬ squeezeFormation.CourseViable squeezeOverExpanded :=
    floored_excess_draw_drains_viability 2 squeezeRenew squeezeDraw squeezeFormation
      (c := squeezeOverExpanded) (fun _ _ => rfl) rfl (by decide) (by decide)
  exact {
    nuisanceChannelsZeroReturnInRenew := ⟨fun _ => rfl, fun _ => rfl⟩
    disciplinedScopeSurvives := ⟨hSust.2, hSust.1⟩
    narrowTruncationDrains := ⟨by decide, hNarrowDrain⟩
    overExpansionDrawExceedsRenewal := by decide
    overExpansionDrainsBelowFloor := ⟨hWideDrain, by decide⟩
  }

end EpistemicConcernUnification.ObservedScopeTruncation
