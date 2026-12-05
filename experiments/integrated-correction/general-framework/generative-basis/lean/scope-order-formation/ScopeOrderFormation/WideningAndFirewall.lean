import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.Weightings
import Becoming.Boundaries
import Becoming.EvaluativeIndependence
import FrontierB.RevealedPreferenceCore
import ScopeOrderFormation.EndogenousOrder

/-!
# Endogenous Scope Widening vs. The Strict One-Way Firewall (`ScopeOrderFormation.WideningAndFirewall`)

Row `FPC7` (Deep-Water 3, Method §12 Open Item 12), Part 2. Pure `0`-axiom (`[]`), `Init`-only L1
module (`0` Mathlib, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`,
`0` warnings).

Proves both halves of the deep-water boundary between endogenous scope formation and the open
normative offer of `生生`:
1. **Endogenous Scope Widening (`reciprocal_coupling_strictly_widens_endoScope` &
   `shared_substrate_widening_witness`):**
   Exact dynamical conditions (shared-substrate coupling / mutual vulnerability / long-horizon
   interdependence) under which a previously external process `.ext` enters the reciprocal
   dependence closure, strictly widening `EndoRelevantAt` (`ScopeLt`), breaking `CourseViable` when
   `.ext` is dropped, and lifting the endogenously revealed order from `IncreasingInOwn items scope₁`
   to `IncreasingInOwn items scope₂`.
2. **Strict One-Way Wall — Firewall 2 Intact (`one_way_bearer_never_in_endogenous_scope`,
   `dynamically_identical_survivors_opposite_one_way_stance`,
   `endogenous_persistence_paramIndep_firewall2`):**
   Wherever a dependent's loss runs strictly one-way (`ZeroReturnAtAllHorizons`: zero causal return
   to the formation's reserve at every horizon `t : Nat`), NO horizon-`H` viability selection can
   include it in `EndoRelevantAt`. Explicitly constructs **two dynamically identical survivors**
   (`survivorDropBearer` and `survivorCareBearer`, identical reserve orbits, identical
   `Viability.Kernel`, identical `EndoRelevantAt`, identical `IncreasingInOwn` on `wideScope`) that
   hold strictly opposite stances toward `.oneWayBearer`, and invokes
   `Becoming.Kernel.Modal.ParamIndep.cannot_entail` to refute any entailment from bare persistence
   or scope-widening dynamics.
3. **Exact Seam Theorem (`exact_seam_endogenous_scope_vs_shengsheng`):**
   Pins down with mathematical finality the exact seam between endogenously formed reciprocal scope
   (`WithinClosure` / `SubTrue (Boundary recRel center)`) and the open offered step of `生生`
   (`BoundaryInvariant` / `StandpointInvariant` → `Unrestricted`), joining
   `Becoming.Boundaries.{unrestricted_iff_presupposed_along, unrestricted_iff_presupposed_of_whole,
   boundaryInvariant_iff_standpointInvariant}` and `Becoming.EvaluativeIndependence.ScopeLadder`.
-/

namespace ScopeOrderFormation.WideningAndFirewall

open Becoming
open Becoming.Kernel.Modal
open Generative
open FrontierB.RevealedPreferenceCore
open ScopeOrderFormation.EndogenousOrder

/-! ## Section 1: Exact Dynamical Conditions for Endogenous Scope Widening -/

/-- **Theorem 2.1 (`reciprocal_coupling_strictly_widens_endoScope`, `0` axioms):**
Whenever coupling expands from `recRel₁` to `recRel₂` (`∀ x y, recRel₁ x y → recRel₂ x y`) and
draws a previously external process `ext ∈ F₁.items` into `ReachesAlong recRel₂ · center` while
`F₁` and `F₂` satisfy `ReciprocallyCoupledWithin` at horizons `H₁, H₂` over the same listed
processes (`F₁.items = F₂.items`):
1. Every process in `F₁`'s endogenous scope remains in `F₂`'s endogenous scope;
2. `ext` enters `F₂`'s endogenous scope strictly outside `F₁`'s (`ScopeLt` holds strictly);
3. The operational viability policy upgrades from `IncreasingInOwn` on `scope₁` to
   `IncreasingInOwn` on the strictly wider `scope₂`;
4. Admitting `ext` onto any course `b` lacking `ext` is left indifferent by `F₁`
   (`F₁.orbit (admitOne F₁.eqX b ext) H₁ = F₁.orbit b H₁`), yet strictly preferred by `F₂`
   (`RevealedPref (horizonViabilityPolicy F₂ H₂) b (admitOne F₂.eqX b ext)`). -/
theorem reciprocal_coupling_strictly_widens_endoScope
    {X : Type} (F₁ F₂ : ReserveFormation X)
    (hItems : F₁.items = F₂.items)
    (recRel₁ recRel₂ : X → X → Prop) (center : X) (H₁ H₂ : Nat)
    (scope₁ scope₂ : X → Bool)
    (hSubRel : ∀ x y, recRel₁ x y → recRel₂ x y)
    (hInd₁ : ∀ x, x ∈ F₁.items →
      (scope₁ x = true ↔ EvaluativeIndependence.ReachesAlong recRel₁ x center))
    (hInd₂ : ∀ x, x ∈ F₂.items →
      (scope₂ x = true ↔ EvaluativeIndependence.ReachesAlong recRel₂ x center))
    (hRecip₁ : F₁.ReciprocallyCoupledWithin recRel₁ center H₁)
    (hRecip₂ : F₂.ReciprocallyCoupledWithin recRel₂ center H₂)
    {ext : X} (hExtMem : ext ∈ F₁.items)
    (hExtOut₁ : ¬ EvaluativeIndependence.ReachesAlong recRel₁ ext center)
    (hExtIn₂ : EvaluativeIndependence.ReachesAlong recRel₂ ext center) :
    (∀ x, x ∈ F₁.items → F₁.EndoRelevantAt H₁ x → F₂.EndoRelevantAt H₂ x) ∧
    (F₂.EndoRelevantAt H₂ ext ∧ ¬ F₁.EndoRelevantAt H₁ ext) ∧
    EvaluativeIndependence.ScopeLt
      (fun (_ : Unit) (_ : Nat) (x : X) => x ∈ F₁.items ∧ F₁.EndoRelevantAt H₁ x)
      (fun (_ : Unit) (_ : Nat) (x : X) => x ∈ F₂.items ∧ F₂.EndoRelevantAt H₂ x) ∧
    Weighting.IncreasingInOwn F₁.items scope₁ (RevealedPref (horizonViabilityPolicy F₁ H₁)) ∧
    Weighting.IncreasingInOwn F₂.items scope₂ (RevealedPref (horizonViabilityPolicy F₂ H₂)) ∧
    (∀ b : X → Bool, b ext = false →
      F₁.orbit (admitOne F₁.eqX b ext) H₁ = F₁.orbit b H₁ ∧
      RevealedPref (horizonViabilityPolicy F₂ H₂) b (admitOne F₂.eqX b ext)) := by
  have hReachMono : ∀ x y, EvaluativeIndependence.ReachesAlong recRel₁ x y →
      EvaluativeIndependence.ReachesAlong recRel₂ x y := by
    intro x y hr
    induction hr with
    | refl => exact EvaluativeIndependence.ReachesAlong.refl x
    | step _ hst ih => exact EvaluativeIndependence.ReachesAlong.step ih (hSubRel _ _ hst)
  have hScope₁ := endogenous_scope_iff_reciprocal_of_indicator F₁ recRel₁ center H₁ scope₁ hInd₁ hRecip₁
  have hScope₂ := endogenous_scope_iff_reciprocal_of_indicator F₂ recRel₂ center H₂ scope₂ hInd₂ hRecip₂
  have hExtMem₂ : ext ∈ F₂.items := hItems ▸ hExtMem
  have hMonoEndo : ∀ x, x ∈ F₁.items → F₁.EndoRelevantAt H₁ x → F₂.EndoRelevantAt H₂ x := by
    intro x hxMem hRel₁
    have hxMem₂ : x ∈ F₂.items := hItems ▸ hxMem
    exact (hScope₂ x hxMem₂).2.mpr (hReachMono x center ((hScope₁ x hxMem).2.mp hRel₁))
  have hExtRel₂ : F₂.EndoRelevantAt H₂ ext := (hScope₂ ext hExtMem₂).2.mpr hExtIn₂
  have hExtNotRel₁ : ¬ F₁.EndoRelevantAt H₁ ext :=
    fun h => hExtOut₁ ((hScope₁ ext hExtMem).2.mp h)
  have hScopeLt : EvaluativeIndependence.ScopeLt
      (fun (_ : Unit) (_ : Nat) (x : X) => x ∈ F₁.items ∧ F₁.EndoRelevantAt H₁ x)
      (fun (_ : Unit) (_ : Nat) (x : X) => x ∈ F₂.items ∧ F₂.EndoRelevantAt H₂ x) := by
    refine ⟨fun _ _ x ⟨hxMem, hxRel⟩ => ⟨hItems ▸ hxMem, hMonoEndo x hxMem hxRel⟩,
      ⟨(), 0, ext, ⟨hExtMem₂, hExtRel₂⟩, fun ⟨_, h1⟩ => hExtNotRel₁ h1⟩⟩
  have hPol₁ := endogenous_viability_policy_induces_increasingInOwn F₁ recRel₁ center H₁ scope₁ hInd₁ hRecip₁
  have hPol₂ := endogenous_viability_policy_induces_increasingInOwn F₂ recRel₂ center H₂ scope₂ hInd₂ hRecip₂
  refine ⟨hMonoEndo, ⟨hExtRel₂, hExtNotRel₁⟩, hScopeLt, hPol₁.2.2.2.2.1, hPol₂.2.2.2.2.1, ?_⟩
  intro b hbExt
  refine ⟨hRecip₁.2.2.2 b ext hExtMem hExtOut₁ hbExt, ?_⟩
  exact (scorePolicy_revealedPref_iff _ _ _).mpr
    (hRecip₂.2.2.1 b ext hExtMem₂ hExtIn₂ hbExt)

/-! ### Concrete 4-Process Shared-Substrate Widening & One-Way Bearer Ecosystem -/

set_option genInjectivity false in
/-- Four-process causal ecosystem:
- `.center`: the persisting formation;
- `.localFeeder`: always reciprocally coupled to `.center`;
- `.ext`: external under `narrowFormation`, enters shared-substrate reciprocal coupling under
  `wideFormation`;
- `.oneWayBearer`: strictly one-way dependent in BOTH regimes (zero causal return at all horizons). -/
inductive WideItem where
  | center
  | localFeeder
  | ext
  | oneWayBearer

def wideItems : List WideItem := [.center, .localFeeder, .ext, .oneWayBearer]

def wideEq : WideItem → WideItem → Bool
  | .center, .center => true
  | .center, .localFeeder => false
  | .center, .ext => false
  | .center, .oneWayBearer => false
  | .localFeeder, .center => false
  | .localFeeder, .localFeeder => true
  | .localFeeder, .ext => false
  | .localFeeder, .oneWayBearer => false
  | .ext, .center => false
  | .ext, .localFeeder => false
  | .ext, .ext => true
  | .ext, .oneWayBearer => false
  | .oneWayBearer, .center => false
  | .oneWayBearer, .localFeeder => false
  | .oneWayBearer, .ext => false
  | .oneWayBearer, .oneWayBearer => true

theorem wideEq_true_iff : ∀ x y : WideItem, wideEq x y = true ↔ x = y
  | .center, .center => ⟨fun _ => rfl, fun _ => rfl⟩
  | .localFeeder, .localFeeder => ⟨fun _ => rfl, fun _ => rfl⟩
  | .ext, .ext => ⟨fun _ => rfl, fun _ => rfl⟩
  | .oneWayBearer, .oneWayBearer => ⟨fun _ => rfl, fun _ => rfl⟩
  | .center, .localFeeder => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩
  | .center, .ext => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩
  | .center, .oneWayBearer => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩
  | .localFeeder, .center => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩
  | .localFeeder, .ext => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩
  | .localFeeder, .oneWayBearer => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩
  | .ext, .center => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩
  | .ext, .localFeeder => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩
  | .ext, .oneWayBearer => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩
  | .oneWayBearer, .center => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩
  | .oneWayBearer, .localFeeder => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩
  | .oneWayBearer, .ext => ⟨fun h => Bool.noConfusion h, fun h => WideItem.noConfusion h⟩

/-- Narrow reciprocal relation: only `.localFeeder → .center`. -/
def narrowRecRel (x y : WideItem) : Prop :=
  x = .localFeeder ∧ y = .center

/-- Widened reciprocal relation after shared-substrate / mutual-vulnerability coupling activates:
both `.localFeeder → .center` and `.ext → .center`. `.oneWayBearer` remains strictly one-way. -/
def wideRecRel (x y : WideItem) : Prop :=
  (x = .localFeeder ∨ x = .ext) ∧ y = .center

def narrowScope : WideItem → Bool
  | .center => true
  | .localFeeder => true
  | .ext => false
  | .oneWayBearer => false

def wideScope : WideItem → Bool
  | .center => true
  | .localFeeder => true
  | .ext => true
  | .oneWayBearer => false

def wideAll : WideItem → Bool
  | _ => true

theorem narrowScope_iff (x : WideItem) :
    narrowScope x = true ↔ EvaluativeIndependence.ReachesAlong narrowRecRel x .center := by
  cases x with
  | center =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.refl WideItem.center, fun _ => rfl⟩
  | localFeeder =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl WideItem.localFeeder) ⟨rfl, rfl⟩,
      fun _ => rfl⟩
  | ext =>
    refine ⟨fun h => Bool.noConfusion h, fun hr => ?_⟩
    have hStay : ∀ a b, EvaluativeIndependence.ReachesAlong narrowRecRel a b →
        a = .ext → b = .ext := by
      intro a b h
      induction h with
      | refl => intro ha; exact ha
      | step _ hst ih =>
        intro ha
        exact WideItem.noConfusion ((ih ha).symm.trans hst.1)
    exact WideItem.noConfusion (hStay .ext .center hr rfl)
  | oneWayBearer =>
    refine ⟨fun h => Bool.noConfusion h, fun hr => ?_⟩
    have hStay : ∀ a b, EvaluativeIndependence.ReachesAlong narrowRecRel a b →
        a = .oneWayBearer → b = .oneWayBearer := by
      intro a b h
      induction h with
      | refl => intro ha; exact ha
      | step _ hst ih =>
        intro ha
        exact WideItem.noConfusion ((ih ha).symm.trans hst.1)
    exact WideItem.noConfusion (hStay .oneWayBearer .center hr rfl)

theorem wideScope_iff (x : WideItem) :
    wideScope x = true ↔ EvaluativeIndependence.ReachesAlong wideRecRel x .center := by
  cases x with
  | center =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.refl WideItem.center, fun _ => rfl⟩
  | localFeeder =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl WideItem.localFeeder) ⟨Or.inl rfl, rfl⟩,
      fun _ => rfl⟩
  | ext =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl WideItem.ext) ⟨Or.inr rfl, rfl⟩,
      fun _ => rfl⟩
  | oneWayBearer =>
    refine ⟨fun h => Bool.noConfusion h, fun hr => ?_⟩
    have hStay : ∀ a b, EvaluativeIndependence.ReachesAlong wideRecRel a b →
        a = .oneWayBearer → b = .oneWayBearer := by
      intro a b h
      induction h with
      | refl => intro ha; exact ha
      | step _ hst ih =>
        intro ha
        have hw := ih ha
        cases hst.1 with
        | inl hl => exact WideItem.noConfusion (hw.symm.trans hl)
        | inr hr' => exact WideItem.noConfusion (hw.symm.trans hr')
    exact WideItem.noConfusion (hStay .oneWayBearer .center hr rfl)

/-- Narrow-regime renewal (`draw = 2`): depends ONLY on `{.center, .localFeeder}`. -/
def narrowRenew (c : WideItem → Bool) : Nat :=
  match c .center, c .localFeeder with
  | false, false => 0
  | true,  false => 1
  | false, true  => 1
  | true,  true  => 4

/-- Shared-substrate renewal (`draw = 3`): `.ext` now shares the substrate with `.center` and
`.localFeeder`, so keeping all three yields `6 ≥ 3` (eternal viability), while dropping `.ext`
yields `2 < 3` (reserve drain below `floor = 2` at `t = 3`). `.oneWayBearer` has zero effect. -/
def wideRenew (c : WideItem → Bool) : Nat :=
  cond (c .center) 1 0 + cond (c .localFeeder) 1 0 + cond (c .ext) 1 0 +
    cond (c .center && c .localFeeder && c .ext) 3 0

def narrowFormation : ReserveFormation WideItem where
  items := wideItems
  eqX := wideEq
  eqX_true := wideEq_true_iff
  floor := 2
  initRes := 4
  step := flooredReserveStep 2 narrowRenew (fun _ => 2)

def wideFormation : ReserveFormation WideItem where
  items := wideItems
  eqX := wideEq
  eqX_true := wideEq_true_iff
  floor := 2
  initRes := 4
  step := flooredReserveStep 2 wideRenew (fun _ => 3)

theorem narrowFormation_recip :
    narrowFormation.ReciprocallyCoupledWithin narrowRecRel .center 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    have hc := hAgree .center (.head _)
    have hl := hAgree .localFeeder (.tail _ (.head _))
    change flooredReserveStep 2 narrowRenew (fun _ => 2) c₁ 4 =
      flooredReserveStep 2 narrowRenew (fun _ => 2) c₂ 4
    unfold flooredReserveStep narrowRenew
    rw [hc, hl]
  · intro c x _ hcx
    change flooredReserveStep 2 narrowRenew (fun _ => 2) c 4 ≤
      flooredReserveStep 2 narrowRenew (fun _ => 2) (admitOne wideEq c x) 4
    cases x with
    | center =>
      unfold flooredReserveStep narrowRenew admitOne wideEq; rw [hcx]
      cases c .localFeeder <;> dsimp only <;> exact by decide
    | localFeeder =>
      unfold flooredReserveStep narrowRenew admitOne wideEq; rw [hcx]
      cases c .center <;> dsimp only <;> exact by decide
    | ext =>
      unfold flooredReserveStep narrowRenew admitOne wideEq
      cases c .center <;> cases c .localFeeder <;> exact Nat.le_refl _
    | oneWayBearer =>
      unfold flooredReserveStep narrowRenew admitOne wideEq
      cases c .center <;> cases c .localFeeder <;> exact Nat.le_refl _
  · intro c x _ hReach hcx
    have hB : narrowScope x = true := (narrowScope_iff x).mpr hReach
    change flooredReserveStep 2 narrowRenew (fun _ => 2) c 4 <
      flooredReserveStep 2 narrowRenew (fun _ => 2) (admitOne wideEq c x) 4
    cases x with
    | center =>
      unfold flooredReserveStep narrowRenew admitOne wideEq; rw [hcx]
      cases c .localFeeder <;> dsimp only <;> exact by decide
    | localFeeder =>
      unfold flooredReserveStep narrowRenew admitOne wideEq; rw [hcx]
      cases c .center <;> dsimp only <;> exact by decide
    | ext => exact Bool.noConfusion hB
    | oneWayBearer => exact Bool.noConfusion hB
  · intro c x _ hNotReach _
    change flooredReserveStep 2 narrowRenew (fun _ => 2) (admitOne wideEq c x) 4 =
      flooredReserveStep 2 narrowRenew (fun _ => 2) c 4
    cases x with
    | center => exact False.elim (hNotReach ((narrowScope_iff .center).mp rfl))
    | localFeeder => exact False.elim (hNotReach ((narrowScope_iff .localFeeder).mp rfl))
    | ext =>
      unfold flooredReserveStep narrowRenew admitOne wideEq
      cases c .center <;> cases c .localFeeder <;> rfl
    | oneWayBearer =>
      unfold flooredReserveStep narrowRenew admitOne wideEq
      cases c .center <;> cases c .localFeeder <;> rfl

theorem wideFormation_recip :
    wideFormation.ReciprocallyCoupledWithin wideRecRel .center 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    have hc := hAgree .center (.head _)
    have hl := hAgree .localFeeder (.tail _ (.head _))
    have he := hAgree .ext (.tail _ (.tail _ (.head _)))
    change flooredReserveStep 2 wideRenew (fun _ => 3) c₁ 4 =
      flooredReserveStep 2 wideRenew (fun _ => 3) c₂ 4
    unfold flooredReserveStep wideRenew
    rw [hc, hl, he]
  · intro c x _ hcx
    change flooredReserveStep 2 wideRenew (fun _ => 3) c 4 ≤
      flooredReserveStep 2 wideRenew (fun _ => 3) (admitOne wideEq c x) 4
    cases x with
    | center =>
      unfold flooredReserveStep wideRenew admitOne wideEq; rw [hcx]
      cases c .localFeeder <;> cases c .ext <;> dsimp only <;> exact by decide
    | localFeeder =>
      unfold flooredReserveStep wideRenew admitOne wideEq; rw [hcx]
      cases c .center <;> cases c .ext <;> dsimp only <;> exact by decide
    | ext =>
      unfold flooredReserveStep wideRenew admitOne wideEq; rw [hcx]
      cases c .center <;> cases c .localFeeder <;> dsimp only <;> exact by decide
    | oneWayBearer =>
      unfold flooredReserveStep wideRenew admitOne wideEq
      cases c .center <;> cases c .localFeeder <;> cases c .ext <;> exact Nat.le_refl _
  · intro c x _ hReach hcx
    have hB : wideScope x = true := (wideScope_iff x).mpr hReach
    change flooredReserveStep 2 wideRenew (fun _ => 3) c 4 <
      flooredReserveStep 2 wideRenew (fun _ => 3) (admitOne wideEq c x) 4
    cases x with
    | center =>
      unfold flooredReserveStep wideRenew admitOne wideEq; rw [hcx]
      cases c .localFeeder <;> cases c .ext <;> dsimp only <;> exact by decide
    | localFeeder =>
      unfold flooredReserveStep wideRenew admitOne wideEq; rw [hcx]
      cases c .center <;> cases c .ext <;> dsimp only <;> exact by decide
    | ext =>
      unfold flooredReserveStep wideRenew admitOne wideEq; rw [hcx]
      cases c .center <;> cases c .localFeeder <;> dsimp only <;> exact by decide
    | oneWayBearer => exact Bool.noConfusion hB
  · intro c x _ hNotReach _
    change flooredReserveStep 2 wideRenew (fun _ => 3) (admitOne wideEq c x) 4 =
      flooredReserveStep 2 wideRenew (fun _ => 3) c 4
    cases x with
    | center => exact False.elim (hNotReach ((wideScope_iff .center).mp rfl))
    | localFeeder => exact False.elim (hNotReach ((wideScope_iff .localFeeder).mp rfl))
    | ext => exact False.elim (hNotReach ((wideScope_iff .ext).mp rfl))
    | oneWayBearer =>
      unfold flooredReserveStep wideRenew admitOne wideEq
      cases c .center <;> cases c .localFeeder <;> cases c .ext <;> rfl

/-- **Concrete Shared-Substrate Widening Witness (`shared_substrate_widening_witness`, `0` axioms):**
When shared-substrate coupling activates (`narrowFormation → wideFormation`):
1. `EndoRelevantAt 1` strictly widens (`ScopeLt`), pulling `.ext` into revealed scope;
2. Under `narrowFormation`, dropping `.ext` (`narrowScope`) stays eternally in `Viability.Kernel`;
   under `wideFormation`, dropping `.ext` crashes reserve to `1 < 2` at `t = 3` (`¬ CourseViable`)
   while keeping `.ext` (`wideScope`) stays eternally in `Viability.Kernel`;
3. The operational revealed order upgrades from `IncreasingInOwn wideItems narrowScope` to
   `IncreasingInOwn wideItems wideScope` and flips from indifference on `.ext` to strict preference
   `RevealedPref (horizonViabilityPolicy wideFormation 1) narrowScope wideScope`;
4. `.oneWayBearer` remains outside `EndoRelevantAt 1` in BOTH regimes! -/
theorem shared_substrate_widening_witness :
    EvaluativeIndependence.ScopeLt
      (fun (_ : Unit) (_ : Nat) (x : WideItem) => x ∈ wideItems ∧ narrowFormation.EndoRelevantAt 1 x)
      (fun (_ : Unit) (_ : Nat) (x : WideItem) => x ∈ wideItems ∧ wideFormation.EndoRelevantAt 1 x) ∧
    narrowFormation.CourseViable narrowScope ∧
    ¬ wideFormation.CourseViable narrowScope ∧
    wideFormation.CourseViable wideScope ∧
    Weighting.IncreasingInOwn wideItems narrowScope
      (RevealedPref (horizonViabilityPolicy narrowFormation 1)) ∧
    Weighting.IncreasingInOwn wideItems wideScope
      (RevealedPref (horizonViabilityPolicy wideFormation 1)) ∧
    ¬ RevealedPref (horizonViabilityPolicy narrowFormation 1) narrowScope wideScope ∧
    RevealedPref (horizonViabilityPolicy wideFormation 1) narrowScope wideScope ∧
    ¬ narrowFormation.EndoRelevantAt 1 .oneWayBearer ∧
    ¬ wideFormation.EndoRelevantAt 1 .oneWayBearer := by
  have hSubRel : ∀ x y, narrowRecRel x y → wideRecRel x y :=
    fun _ _ ⟨hx, hy⟩ => ⟨Or.inl hx, hy⟩
  have hExtOut₁ : ¬ EvaluativeIndependence.ReachesAlong narrowRecRel .ext .center :=
    fun h => Bool.noConfusion ((narrowScope_iff .ext).mpr h)
  have hExtIn₂ : EvaluativeIndependence.ReachesAlong wideRecRel .ext .center :=
    (wideScope_iff .ext).mp rfl
  have hWiden := reciprocal_coupling_strictly_widens_endoScope
    narrowFormation wideFormation rfl narrowRecRel wideRecRel .center 1 1 narrowScope wideScope
    hSubRel (fun x _ => narrowScope_iff x) (fun x _ => wideScope_iff x)
    narrowFormation_recip wideFormation_recip
    (.tail _ (.tail _ (.head _))) hExtOut₁ hExtIn₂
  have hViabNarrow : narrowFormation.CourseViable narrowScope :=
    (floored_sustainable_viable 2 narrowRenew (fun _ => 2) narrowFormation
      (fun _ _ => rfl) rfl (by decide) (by decide)).2
  have hNotViabWideNarrow : ¬ wideFormation.CourseViable narrowScope := by
    intro hKer
    have hAt3 : 2 ≤ wideFormation.orbit narrowScope 3 :=
      (wideFormation.courseViable_iff_all_orbit narrowScope).mp hKer 3
    exact Nat.not_succ_le_self 1 hAt3
  have hViabWide : wideFormation.CourseViable wideScope :=
    (floored_sustainable_viable 2 wideRenew (fun _ => 3) wideFormation
      (fun _ _ => rfl) rfl (by decide) (by decide)).2
  have hNotOneWay₁ : ¬ narrowFormation.EndoRelevantAt 1 .oneWayBearer :=
    (endogenous_scope_matches_reciprocal_closure narrowFormation narrowRecRel .center 1
      narrowFormation_recip).2 .oneWayBearer (.tail _ (.tail _ (.tail _ (.head _))))
      (fun h => Bool.noConfusion ((narrowScope_iff .oneWayBearer).mpr h))
  have hNotOneWay₂ : ¬ wideFormation.EndoRelevantAt 1 .oneWayBearer :=
    (endogenous_scope_matches_reciprocal_closure wideFormation wideRecRel .center 1
      wideFormation_recip).2 .oneWayBearer (.tail _ (.tail _ (.tail _ (.head _))))
      (fun h => Bool.noConfusion ((wideScope_iff .oneWayBearer).mpr h))
  refine ⟨hWiden.2.2.1, hViabNarrow, hNotViabWideNarrow, hViabWide,
    hWiden.2.2.2.1, hWiden.2.2.2.2.1, ?_, ?_, hNotOneWay₁, hNotOneWay₂⟩
  · intro hPref
    have hLt := (scorePolicy_revealedPref_iff (fun c => narrowFormation.orbit c 1) _ _).mp hPref
    exact Nat.lt_irrefl 6 hLt
  · exact (scorePolicy_revealedPref_iff (fun c => wideFormation.orbit c 1) _ _).mpr (by decide)

/-! ## Section 2: Strict One-Way Firewall (`Firewall 2` Intact) -/

/-- A process `w` runs strictly one-way relative to formation `F` when admitting or omitting `w`
produces zero difference in `F`'s reserve trajectory at EVERY horizon `t : Nat`. -/
def ZeroReturnAtAllHorizons {X : Type} (F : ReserveFormation X) (w : X) : Prop :=
  ∀ (c : X → Bool) (t : Nat), F.orbit (admitOne F.eqX c w) t = F.orbit c t

/-- **Theorem 2.2 (`one_way_bearer_never_in_endogenous_scope`, `0` axioms):**
Whenever `w` satisfies `ZeroReturnAtAllHorizons F w`:
1. At EVERY horizon `H : Nat`, `w` NEVER enters `F`'s endogenously revealed scope
   (`¬ F.EndoRelevantAt H w`);
2. Every course `c` has identical eternal viability with or without `w`
   (`F.CourseViable (admitOne F.eqX c w) ↔ F.CourseViable c`);
3. At EVERY horizon `H : Nat`, `horizonViabilityPolicy F H` never ranks admitting `w` above or
   below omitting `w`. -/
theorem one_way_bearer_never_in_endogenous_scope {X : Type} (F : ReserveFormation X) {w : X}
    (hZero : ZeroReturnAtAllHorizons F w) :
    (∀ H : Nat, ¬ F.EndoRelevantAt H w) ∧
    (∀ c : X → Bool, F.CourseViable (admitOne F.eqX c w) ↔ F.CourseViable c) ∧
    (∀ H : Nat, ∀ c : X → Bool,
      ¬ RevealedPref (horizonViabilityPolicy F H) c (admitOne F.eqX c w) ∧
      ¬ RevealedPref (horizonViabilityPolicy F H) (admitOne F.eqX c w) c) := by
  refine ⟨fun H ⟨c, _, hLt⟩ => ?_, fun c => ?_, fun H c => ⟨?_, ?_⟩⟩
  · rw [hZero c H] at hLt
    exact Nat.lt_irrefl _ hLt
  · constructor
    · intro hKer
      exact (F.courseViable_iff_all_orbit c).mpr fun t =>
        (hZero c t) ▸ (F.courseViable_iff_all_orbit _).mp hKer t
    · intro hKer
      exact (F.courseViable_iff_all_orbit _).mpr fun t =>
        (hZero c t).symm ▸ (F.courseViable_iff_all_orbit c).mp hKer t
  · intro hPref
    have hLt := (scorePolicy_revealedPref_iff (fun d => F.orbit d H) _ _).mp hPref
    rw [hZero c H] at hLt
    exact Nat.lt_irrefl _ hLt
  · intro hPref
    have hLt := (scorePolicy_revealedPref_iff (fun d => F.orbit d H) _ _).mp hPref
    rw [hZero c H] at hLt
    exact Nat.lt_irrefl _ hLt

/-- `.oneWayBearer` has strictly zero causal return at ALL horizons `t : Nat` in `wideFormation`. -/
theorem wideFormation_oneWayBearer_zero_return :
    ZeroReturnAtAllHorizons wideFormation .oneWayBearer := by
  intro c t
  induction t with
  | zero => rfl
  | succ k ih =>
    show wideFormation.step (admitOne wideFormation.eqX c .oneWayBearer)
        (wideFormation.orbit (admitOne wideFormation.eqX c .oneWayBearer) k) =
      wideFormation.step c (wideFormation.orbit c k)
    rw [ih]
    have hRenew : wideRenew (admitOne wideEq c .oneWayBearer) = wideRenew c := by
      unfold wideRenew admitOne wideEq
      rfl
    show flooredReserveStep 2 wideRenew (fun _ => 3) (admitOne wideEq c .oneWayBearer)
        (wideFormation.orbit c k) =
      flooredReserveStep 2 wideRenew (fun _ => 3) c (wideFormation.orbit c k)
    unfold flooredReserveStep
    rw [hRenew]

/-- Positive weights for `survivorDropBearer` (`2` on reciprocal scope, `0` on one-way bearer). -/
def dropPosW : WideItem → Nat
  | .center => 2
  | .localFeeder => 2
  | .ext => 2
  | .oneWayBearer => 0

/-- Negative upkeep weights for `survivorDropBearer` (`1` on one-way bearer, `0` elsewhere). -/
def dropNegW : WideItem → Nat
  | .center => 0
  | .localFeeder => 0
  | .ext => 0
  | .oneWayBearer => 1

/-- Positive weights for `survivorCareBearer` (`2` on reciprocal scope, `1` on one-way bearer). -/
def careW : WideItem → Nat
  | .center => 2
  | .localFeeder => 2
  | .ext => 2
  | .oneWayBearer => 1

/-- Survivor policy A (`survivorDropBearer`): respects `wideFormation`'s endogenous reciprocal scope
`wideScope` (`+2` per item in `{.center, .localFeeder, .ext}`) while penalizing the uncoupled
`.oneWayBearer` (`-1` upkeep cost). -/
def survivorDropBearer : ChoicePolicy (WideItem → Bool) :=
  netScorePolicy (Weighting.weighed wideItems dropPosW) (Weighting.weighed wideItems dropNegW)

/-- Survivor policy B (`survivorCareBearer`): respects the exact same endogenous reciprocal scope
`wideScope` (`+2` per item in `{.center, .localFeeder, .ext}`) AND counts `.oneWayBearer` (`+1`). -/
def survivorCareBearer : ChoicePolicy (WideItem → Bool) :=
  scorePolicy (Weighting.weighed wideItems careW)

theorem survivorDropBearer_increasingInOwn :
    Weighting.IncreasingInOwn wideItems wideScope (RevealedPref survivorDropBearer) := by
  intro a b hWid ⟨x, _, hxOwn, hax, hbx⟩
  apply (netScorePolicy_revealedPref_iff _ _ b a).mpr
  apply (Weighting.ranksNet_iff_beyond wideItems dropPosW dropNegW a b).mpr
  rw [Weighting.weighed_beyond_of_includes dropPosW hWid.1,
    Weighting.weighed_beyond_of_includes dropNegW hWid.1, Nat.zero_add, Nat.add_zero]
  cases x with
  | oneWayBearer => exact Bool.noConfusion hxOwn
  | center =>
    show cond (a .center && !b .center) 0 0 +
        (cond (a .localFeeder && !b .localFeeder) 0 0 +
          (cond (a .ext && !b .ext) 0 0 +
            (cond (a .oneWayBearer && !b .oneWayBearer) 1 0 + 0))) <
      cond (a .center && !b .center) 2 0 +
        (cond (a .localFeeder && !b .localFeeder) 2 0 +
          (cond (a .ext && !b .ext) 2 0 +
            (cond (a .oneWayBearer && !b .oneWayBearer) 0 0 + 0)))
    rw [hax, hbx]
    cases a .localFeeder <;> cases b .localFeeder <;>
      cases a .ext <;> cases b .ext <;>
      cases a .oneWayBearer <;> cases b .oneWayBearer <;> exact by decide
  | localFeeder =>
    show cond (a .center && !b .center) 0 0 +
        (cond (a .localFeeder && !b .localFeeder) 0 0 +
          (cond (a .ext && !b .ext) 0 0 +
            (cond (a .oneWayBearer && !b .oneWayBearer) 1 0 + 0))) <
      cond (a .center && !b .center) 2 0 +
        (cond (a .localFeeder && !b .localFeeder) 2 0 +
          (cond (a .ext && !b .ext) 2 0 +
            (cond (a .oneWayBearer && !b .oneWayBearer) 0 0 + 0)))
    rw [hax, hbx]
    cases a .center <;> cases b .center <;>
      cases a .ext <;> cases b .ext <;>
      cases a .oneWayBearer <;> cases b .oneWayBearer <;> exact by decide
  | ext =>
    show cond (a .center && !b .center) 0 0 +
        (cond (a .localFeeder && !b .localFeeder) 0 0 +
          (cond (a .ext && !b .ext) 0 0 +
            (cond (a .oneWayBearer && !b .oneWayBearer) 1 0 + 0))) <
      cond (a .center && !b .center) 2 0 +
        (cond (a .localFeeder && !b .localFeeder) 2 0 +
          (cond (a .ext && !b .ext) 2 0 +
            (cond (a .oneWayBearer && !b .oneWayBearer) 0 0 + 0)))
    rw [hax, hbx]
    cases a .center <;> cases b .center <;>
      cases a .localFeeder <;> cases b .localFeeder <;>
      cases a .oneWayBearer <;> cases b .oneWayBearer <;> exact by decide

theorem survivorCareBearer_increasingInOwn :
    Weighting.IncreasingInOwn wideItems wideScope (RevealedPref survivorCareBearer) := by
  intro a b hWid _
  apply (scorePolicy_revealedPref_iff _ b a).mpr
  exact Weighting.weighed_lt_of_widens (w := careW)
    (fun x _ => match x with
      | .center => by decide
      | .localFeeder => by decide
      | .ext => by decide
      | .oneWayBearer => by decide)
    hWid

/-- **Theorem 2.3 — Two Dynamically Identical Survivors with Opposite One-Way Stances
(`dynamically_identical_survivors_opposite_one_way_stance`, `0` axioms):**
Inside the EXACT SAME `wideFormation` causal flow:
1. Both `wideScope` (dropping `.oneWayBearer`) and `wideAll` (keeping `.oneWayBearer`) produce
   **identical** reserve trajectories at every step `t : Nat`, and BOTH satisfy eternal
   `CourseViable` (`Viability.Kernel`);
2. `.oneWayBearer` is excluded from `wideFormation.EndoRelevantAt H` at every horizon `H : Nat`;
3. Both `survivorDropBearer` and `survivorCareBearer` are `MenuValid`, `ContractConsistent`,
   `StrictOrder`, AND satisfy `Weighting.IncreasingInOwn wideItems wideScope`;
4. YET `survivorDropBearer` strictly prefers dropping `.oneWayBearer` (`wideAll ≺ wideScope`)
   while `survivorCareBearer` strictly prefers keeping `.oneWayBearer` (`wideScope ≺ wideAll`)! -/
theorem dynamically_identical_survivors_opposite_one_way_stance :
    (∀ t : Nat, wideFormation.orbit wideAll t = wideFormation.orbit wideScope t) ∧
    wideFormation.CourseViable wideScope ∧
    wideFormation.CourseViable wideAll ∧
    (∀ H : Nat, ¬ wideFormation.EndoRelevantAt H .oneWayBearer) ∧
    (MenuValid survivorDropBearer ∧ ContractConsistent survivorDropBearer ∧
      EvaluativeIndependence.StrictOrder (RevealedPref survivorDropBearer) ∧
      Weighting.IncreasingInOwn wideItems wideScope (RevealedPref survivorDropBearer) ∧
      RevealedPref survivorDropBearer wideAll wideScope ∧
      ¬ RevealedPref survivorDropBearer wideScope wideAll) ∧
    (MenuValid survivorCareBearer ∧ ContractConsistent survivorCareBearer ∧
      EvaluativeIndependence.StrictOrder (RevealedPref survivorCareBearer) ∧
      Weighting.IncreasingInOwn wideItems wideScope (RevealedPref survivorCareBearer) ∧
      RevealedPref survivorCareBearer wideScope wideAll ∧
      ¬ RevealedPref survivorCareBearer wideAll wideScope) := by
  have hAdmitEq : ∀ x : WideItem, admitOne wideEq wideScope .oneWayBearer x = wideAll x := by
    intro x
    cases x <;> rfl
  have hOrbEq : ∀ t : Nat, wideFormation.orbit wideAll t = wideFormation.orbit wideScope t := by
    intro t
    have hSame : wideFormation.orbit wideAll t =
        wideFormation.orbit (admitOne wideFormation.eqX wideScope .oneWayBearer) t := by
      induction t with
      | zero => rfl
      | succ k ih =>
        show flooredReserveStep 2 wideRenew (fun _ => 3) wideAll (wideFormation.orbit wideAll k) =
          flooredReserveStep 2 wideRenew (fun _ => 3) (admitOne wideEq wideScope .oneWayBearer)
            (wideFormation.orbit (admitOne wideFormation.eqX wideScope .oneWayBearer) k)
        rw [ih]
        unfold flooredReserveStep wideRenew
        rw [hAdmitEq .center, hAdmitEq .localFeeder, hAdmitEq .ext]
    exact hSame.trans (wideFormation_oneWayBearer_zero_return wideScope t)
  have hViabScope : wideFormation.CourseViable wideScope :=
    (floored_sustainable_viable 2 wideRenew (fun _ => 3) wideFormation
      (fun _ _ => rfl) rfl (by decide) (by decide)).2
  have hViabAll : wideFormation.CourseViable wideAll :=
    (wideFormation.courseViable_iff_all_orbit wideAll).mpr fun t =>
      (hOrbEq t).symm ▸ (wideFormation.courseViable_iff_all_orbit wideScope).mp hViabScope t
  have hNever := (one_way_bearer_never_in_endogenous_scope wideFormation
    wideFormation_oneWayBearer_zero_return).1
  have hDrop : RevealedPref survivorDropBearer wideAll wideScope :=
    (netScorePolicy_revealedPref_iff _ _ wideAll wideScope).mpr (by decide)
  have hCare : RevealedPref survivorCareBearer wideScope wideAll :=
    (scorePolicy_revealedPref_iff _ wideScope wideAll).mpr (by decide)
  exact ⟨hOrbEq, hViabScope, hViabAll, hNever,
    ⟨netScorePolicy_menuValid _ _, netScorePolicy_contractConsistent _ _,
      netScorePolicy_strictOrder _ _, survivorDropBearer_increasingInOwn,
      hDrop, revealedPref_asymm survivorDropBearer hDrop⟩,
    ⟨scorePolicy_menuValid _, scorePolicy_contractConsistent _,
      scorePolicy_strictOrder _, survivorCareBearer_increasingInOwn,
      hCare, revealedPref_asymm survivorCareBearer hCare⟩⟩

/-- **Theorem 2.4 — Strict Firewall 2 Preservation (`endogenous_persistence_paramIndep_firewall2`, `0` axioms):**
Directly calls `Becoming.Kernel.Modal.ParamIndep.cannot_entail`: for ANY satisfiable dynamical law
`dynLaw : D → Prop` (`hDyn : dynLaw d`) describing endogenous persistence, selection, or reciprocal
scope widening:
1. `dynLaw` is `ParamIndep` of any evaluative parameter type `V` and never entails any normative
   target `Target : V → Prop` refuted at a rival `v₀`;
2. `dynLaw` NEVER entails that a `MenuValid`, `ContractConsistent`, `StrictOrder`,
   `IncreasingInOwn`-consistent survivor prefers keeping `.oneWayBearer`;
3. `dynLaw` NEVER entails that a significance `sig : WideItem → Nat → WideItem → Prop` counts
   `.oneWayBearer` from `.center`'s standpoint, nor `Unrestricted sig` (`生生`). -/
theorem endogenous_persistence_paramIndep_firewall2
    {D V : Type} (dynLaw : D → Prop) {d : D} (hDyn : dynLaw d)
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    ParamIndep (fun d' (_ : V) => dynLaw d') ∧
    ¬ (∀ d' v', dynLaw d' → Target v') ∧
    ¬ (∀ d' (P : ChoicePolicy (WideItem → Bool)),
        dynLaw d' →
        MenuValid P → ContractConsistent P →
        EvaluativeIndependence.StrictOrder (RevealedPref P) →
        Weighting.IncreasingInOwn wideItems wideScope (RevealedPref P) →
        RevealedPref P wideScope wideAll) ∧
    ¬ (∀ d' (sig : WideItem → Nat → WideItem → Prop),
        dynLaw d' → sig .center 0 .oneWayBearer) ∧
    ¬ (∀ d' (sig : WideItem → Nat → WideItem → Prop),
        dynLaw d' → Unrestricted sig) := by
  have hIndV : ParamIndep (fun d' (_ : V) => dynLaw d') := paramIndep_of_dynamics dynLaw
  have hIndP : ParamIndep (fun d' (_ : ChoicePolicy (WideItem → Bool)) => dynLaw d') :=
    paramIndep_of_dynamics dynLaw
  have hIndSig : ParamIndep (fun d' (_ : WideItem → Nat → WideItem → Prop) => dynLaw d') :=
    paramIndep_of_dynamics dynLaw
  have hTwin := dynamically_identical_survivors_opposite_one_way_stance
  have hFailP : ¬ (MenuValid survivorDropBearer → ContractConsistent survivorDropBearer →
      EvaluativeIndependence.StrictOrder (RevealedPref survivorDropBearer) →
      Weighting.IncreasingInOwn wideItems wideScope (RevealedPref survivorDropBearer) →
      RevealedPref survivorDropBearer wideScope wideAll) :=
    fun imp => hTwin.2.2.2.2.1.2.2.2.2.2
      (imp hTwin.2.2.2.2.1.1 hTwin.2.2.2.2.1.2.1 hTwin.2.2.2.2.1.2.2.1 hTwin.2.2.2.2.1.2.2.2.1)
  let boundedSig : WideItem → Nat → WideItem → Prop :=
    fun _ _ g => wideScope g = true
  have hFailBearer : ¬ boundedSig .center 0 .oneWayBearer := fun h => Bool.noConfusion h
  have hFailUnr : ¬ Unrestricted boundedSig :=
    fun hUnr => Bool.noConfusion (hUnr (.center, 0, .oneWayBearer))
  exact ⟨hIndV,
    hIndV.cannot_entail (v := v₀) hDyn hRival,
    hIndP.cannot_entail (v := survivorDropBearer) hDyn hFailP,
    hIndSig.cannot_entail (v := boundedSig) hDyn hFailBearer,
    hIndSig.cannot_entail (v := boundedSig) hDyn hFailUnr⟩

/-! ## Section 3: Mathematical Finality — Exact Seam Between Endogenous Scope & `生生` -/

/-- Exact equivalence between `EvaluativeIndependence.ReachesAlong` and `Becoming.WithinClosure`
(0 axioms): `ReachesAlong rel x y ↔ WithinClosure rel x y`. -/
theorem reachesAlong_iff_withinClosure {F : Type} {rel : F → F → Prop} {x y : F} :
    EvaluativeIndependence.ReachesAlong rel x y ↔ WithinClosure rel x y := by
  constructor
  · intro hr
    induction hr with
    | refl => exact WithinClosure.refl x
    | step _ hst ih => exact ih.trans (WithinClosure.of_rel hst)
  · intro hw
    exact hw (fun z => EvaluativeIndependence.ReachesAlong rel x z)
      (fun _ _ hz hst => EvaluativeIndependence.ReachesAlong.step hz hst)
      (EvaluativeIndependence.ReachesAlong.refl x)

/-- **Theorem 2.5 — Exact Seam Theorem (`exact_seam_endogenous_scope_vs_shengsheng`, `0` axioms):**
Pins down with mathematical finality the exact boundary between *endogenously formed reciprocal
scope* and *the open offered step of `生生` (`BoundaryInvariant` / `StandpointInvariant`)*,
joining `Becoming.Boundaries` and `Becoming.EvaluativeIndependence.ScopeLadder`:
1. **Endogenous Scope Ceiling (No One-Way Bearer):** When every formation lies in every center's
   reciprocal closure (`∀ p g, WithinClosure recRel (center p) g`), the whole is the ONLY
   admissible boundary (`Boundary.only_whole`) and `Unrestricted sig` reduces without any extra
   step to the narrow-scope presupposition `∀ p, SubTrue (Boundary recRel (center p)) (SignificantWithin sig p)`
   (`unrestricted_iff_presupposed_of_whole`);
2. **Strict Non-Vanishing Gap (One-Way Bearer Outside Closure):** Whenever some formation `w` lies
   outside `center p₀`'s reciprocal closure (`¬ WithinClosure recRel (center p₀) w`):
   - `ScopeLt (rungSustaining recRel center) rungUnrestricted` holds strictly;
   - No satisfiable dynamics-only law `dynLaw : D → Prop` entails `Unrestricted sig`
     (`ParamIndep.cannot_entail`);
3. **Exact Equivalence of the Open Offered Step (`生生`):** For EVERY `sig : Pos → Nat → F → Prop`:
   - `Unrestricted sig ↔ ∀ p, SubTrue (Boundary recRel (center p)) (SignificantWithin sig p) ∧
       BoundaryInvariant (Boundary recRel (center p)) (SignificantWithin sig p)`
     (`unrestricted_iff_presupposed_along`);
   - Whenever centers cover (`∀ g, ∃ q, WithinClosure recRel (center q) g`) and every standpoint
     holds its own-closure presupposition (`SubTrue`), `BoundaryInvariant` across all standpoints is
     logically equivalent to `StandpointInvariant sig` (`boundaryInvariant_iff_standpointInvariant`). -/
theorem exact_seam_endogenous_scope_vs_shengsheng
    {Pos F D : Type} (recRel : F → F → Prop) (center : Pos → F)
    (dynLaw : D → Prop) {d : D} (hDyn : dynLaw d) :
    ((∀ p g, WithinClosure recRel (center p) g) →
      ∀ sig : Pos → Nat → F → Prop,
        Unrestricted sig ↔ ∀ p, SubTrue (Boundary recRel (center p)) (SignificantWithin sig p)) ∧
    ((∃ p₀ w, ¬ WithinClosure recRel (center p₀) w) →
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungSustaining recRel center)
        EvaluativeIndependence.rungUnrestricted ∧
      ¬ (∀ d' (sig : Pos → Nat → F → Prop), dynLaw d' → Unrestricted sig)) ∧
    (∀ sig : Pos → Nat → F → Prop,
      Unrestricted sig ↔
        ∀ p, SubTrue (Boundary recRel (center p)) (SignificantWithin sig p) ∧
          BoundaryInvariant (Boundary recRel (center p)) (SignificantWithin sig p)) ∧
    ((∀ g, ∃ q, WithinClosure recRel (center q) g) →
      ∀ sig : Pos → Nat → F → Prop,
        (∀ p, SubTrue (Boundary recRel (center p)) (SignificantWithin sig p)) →
        ((∀ p, BoundaryInvariant (Boundary recRel (center p)) (SignificantWithin sig p)) ↔
          StandpointInvariant sig)) := by
  refine ⟨fun hWhole _ => unrestricted_iff_presupposed_of_whole hWhole,
    fun ⟨p₀, w, hOut⟩ => ?_,
    fun _ => unrestricted_iff_presupposed_along recRel center,
    fun hCov _ hPre => boundaryInvariant_iff_standpointInvariant hCov hPre⟩
  have hNotReach : ¬ EvaluativeIndependence.ReachesAlong recRel (center p₀) w :=
    fun hr => hOut (reachesAlong_iff_withinClosure.mp hr)
  have hScopeLt : EvaluativeIndependence.ScopeLt
      (EvaluativeIndependence.rungSustaining recRel center)
      EvaluativeIndependence.rungUnrestricted :=
    ⟨fun _ _ _ _ => trivial, ⟨p₀, 0, w, trivial, hNotReach⟩⟩
  have hInd : ParamIndep (fun d' (_ : Pos → Nat → F → Prop) => dynLaw d') :=
    paramIndep_of_dynamics dynLaw
  let closureSig : Pos → Nat → F → Prop := fun p _ g => WithinClosure recRel (center p) g
  have hFail : ¬ Unrestricted closureSig := fun hUnr => hOut (hUnr (p₀, 0, w))
  exact ⟨hScopeLt, hInd.cannot_entail (v := closureSig) hDyn hFail⟩

end ScopeOrderFormation.WideningAndFirewall
