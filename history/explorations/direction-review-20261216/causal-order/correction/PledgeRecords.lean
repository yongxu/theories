import PledgeAwake

/-!
# PledgeRecords: Historical Receipt Criterion for Demand-Triggered Pledges

Extracts the exact history-group criterion for serving `awake H C pay` after the first historical
`.past` event arrives, reducing counted quiet-prefix fibers in `model H C` to counted historical
observations `Observed H route ls n` in `H`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System Intrinsic.Repair.Receipt.Intervention

universe u

variable {S I M : Type u} {D : System S} {A B : Type}

/-- Counted historical receipt fiber of `H` along the `.past` restriction of `route`. -/
def Observed (H : Presentation D I) (route : Node I A → Option M) (ls : List M) (n : Nat) (x : S) :
    Prop :=
  Counted H (fun _ _ => True) (fun i => route (.past i)) x ls n

/-- A group of states satisfies `FitsGroup` when, if any state in the group has begun, one pledge
`a` fits every state in the group (including forcing every state in the group to have begun). -/
def FitsGroup (H : Presentation D I) (C : A → I → Prop) (pay : Bool) (P : S → Prop) : Prop :=
  (∃ x, P x ∧ Begun H x) → ∃ a, ∀ x, P x → FitsAt H C pay x a

variable {H : Presentation D I} {route : Node I A → Option M}

/-- Any counted historical observation in `H` lifts to a counted quiet-prefix run on waiting cuts. -/
theorem Observed.waiting {x : S} {ls : List M} {n : Nat}
    (h : Observed H route ls n x) (C : A → I → Prop) :
    Counted (model H C) (quiet IsClaim) route (waiting H C x) ls n := by
  induction h with
  | start =>
    rw [← root_waiting H C]
    exact Counted.start
  | silent _ hadd _ hrd ih =>
    exact Counted.silent ih (lift_wait C hadd) (fun hc => hc) hrd
  | old _ hadd _ hrd hmem ih =>
    exact Counted.old ih (lift_wait C hadd) (fun hc => hc) hrd hmem
  | fresh _ hadd _ hrd hnot ih =>
    exact Counted.fresh ih (lift_wait C hadd) (fun hc => hc) hrd hnot
  | raise _ ih =>
    exact Counted.raise ih

variable {C : A → I → Prop} {pay : Bool}

/-- Any quiet step from a waiting cut is a `.past` step reflecting a single-event step of `H`. -/
private theorem quiet_wait {x : S} {z : Cut H C} {d : Node I A}
    (hadd : AddsOne (model H C) d (waiting H C x) z) (hq : quiet IsClaim (waiting H C x) d) :
    ∃ i y, d = .past i ∧ AddsOne H i x y ∧ z = waiting H C y := by
  cases d with
  | past i =>
    rcases past_wait hadd with ⟨y, hxy, rfl⟩
    exact ⟨i, y, rfl, hxy, rfl⟩
  | claim _ => exact False.elim (hq trivial)
  | deliver _ => exact False.elim (deliver_requires hadd)

/-- Every counted quiet-prefix state of `model H C` is a waiting cut of a matching `Observed` state. -/
theorem lift_observed {z : Cut H C} {ls : List M} {n : Nat}
    (h : Counted (model H C) (quiet IsClaim) route z ls n) :
    ∃ x, z = waiting H C x ∧ Observed H route ls n x := by
  induction h with
  | start =>
    exact ⟨D.root, root_waiting H C, Counted.start⟩
  | silent _ hadd hq hrd ih =>
    rcases ih with ⟨x, rfl, hx⟩
    rcases quiet_wait hadd hq with ⟨i, y, rfl, hxy, rfl⟩
    exact ⟨y, rfl, Counted.silent hx hxy trivial hrd⟩
  | old _ hadd hq hrd hmem ih =>
    rcases ih with ⟨x, rfl, hx⟩
    rcases quiet_wait hadd hq with ⟨i, y, rfl, hxy, rfl⟩
    exact ⟨y, rfl, Counted.old hx hxy trivial hrd hmem⟩
  | fresh _ hadd hq hrd hnot ih =>
    rcases ih with ⟨x, rfl, hx⟩
    rcases quiet_wait hadd hq with ⟨i, y, rfl, hxy, rfl⟩
    exact ⟨y, rfl, Counted.fresh hx hxy trivial hrd hnot⟩
  | raise _ ih =>
    rcases ih with ⟨x, rfl, hx⟩
    exact ⟨x, rfl, Counted.raise hx⟩

/-- Any fixed-menu controller passing non-claim events that serves `awake H C pay` induces
`FitsGroup` on every counted historical observation fiber. -/
theorem groups_of_service {menu : B → Node I A → Prop} (pass : Pass IsClaim menu)
    (h : CanServe (model H C) (awake H C pay) menu route) :
    ∀ ls n, FitsGroup H C pay (Observed H route ls n) := by
  intro ls n
  rintro ⟨x₀, hx₀, hbeg⟩
  rcases ((single_awake H C pay).criterion pass).mp h ls n with ⟨b, hb⟩
  rcases ((works_waiting (pass b)).mp (hb (waiting H C x₀) (hx₀.waiting C))).2 hbeg with ⟨a, hma⟩
  refine ⟨a, fun x hx => ?_⟩
  exact ((works_waiting (pass b)).mp (hb (waiting H C x) (hx.waiting C))).1 a hma

/-- Exact historical-group characterization of serving `awake H C pay` with the `offer` menus. -/
theorem awake_iff :
    CanServe (model H C) (awake H C pay) offer route ↔
      ∀ ls n, FitsGroup H C pay (Observed H route ls n) := by
  constructor
  · exact groups_of_service pass_offer
  · intro h
    refine ((single_awake H C pay).criterion pass_offer).mpr fun ls n => ?_
    by_cases hbeg : ∃ x, Observed H route ls n x ∧ Begun H x
    · rcases h ls n hbeg with ⟨a, ha⟩
      refine ⟨some a, fun z hz => ?_⟩
      rcases lift_observed hz with ⟨x, rfl, hx⟩
      refine (works_waiting (pass_offer (some a))).mpr ⟨?_, fun _ => ⟨a, rfl⟩⟩
      intro a' hmem
      cases Option.some.inj (hmem : some a = some a')
      exact ha x hx
    · refine ⟨none, fun z hz => ?_⟩
      rcases lift_observed hz with ⟨x, rfl, hx⟩
      refine (works_waiting (pass_offer none)).mpr ⟨?_, ?_⟩
      · intro a hmem
        change (none : Option A) = some a at hmem
        cases hmem
      · intro hx_beg
        exact False.elim (hbeg ⟨x, hx, hx_beg⟩)

end Intrinsic.Repair.Receipt.Pledge
