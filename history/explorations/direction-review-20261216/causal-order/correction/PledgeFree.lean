import PledgeRecords

/-!
# PledgeFree: True Necessity of the Historical Receipt Criterion without `Pass`

Removes the `Pass IsClaim menu` restriction from the demand-triggered pledge criterion:
any fixed-menu controller over arbitrary menu catalog `B` that serves `awake H C pay` must
still pass available free `.past` events by `ok.free`, forcing every counted historical
observation fiber `Observed H route ls n` to satisfy `FitsGroup H C pay`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I M V : Type u} {D : System S} {A B : Type}

/-- Existence of a fixed-menu live serving controller for `awake H C pay` over some menu
catalog `B`, without assuming `Pass IsClaim menu`. -/
def CanWake (H : Presentation D I) (C : A → I → Prop) (pay : Bool)
    (route : Node I A → Option M) : Prop :=
  ∃ (B : Type) (menu : B → Node I A → Prop), CanServe (model H C) (awake H C pay) menu route

variable {H : Presentation D I} {C : A → I → Prop} {pay : Bool}
  {route : Node I A → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {menu : B → Node I A → Prop}

/-- Any reachable committed cut extends along `D.Reach` via free `.past` arrivals without `Pass`. -/
private theorem committed_reach
    (ok : Serves (model H C) (awake H C pay) (fixedMenus menu) route step init pick)
    {x y : S} {a : A} {v : V}
    (r : Running (model H C) menu route step init pick (committed H C x a) v)
    (hxy : D.Reach x y) :
    ∃ w, Running (model H C) menu route step init pick (committed H C y a) w := by
  induction hxy with
  | refl =>
    exact ⟨v, r⟩
  | tail _ hstep ih =>
    rcases ih with ⟨w, hw⟩
    rcases (H.step_iff _ _).mp hstep with ⟨g, hnot, hseen⟩
    have haddH : AddsOne H g _ _ := ⟨hstep, hnot, (hseen g).mpr (Or.inr rfl)⟩
    have hadd := lift_committed C a haddH
    have hsup := ok.free (_, w) hw (.past g) ⟨_, hadd⟩ trivial
    exact ⟨pushAt route step (.past g) w, Reach.tail hw (Or.inl ⟨.past g, hadd, hsup, rfl⟩)⟩

/-- Under `pay = true`, any reachable started committed cut must already be covered by its claim. -/
private theorem committed_covers
    (ok : Serves (model H C) (awake H C true) (fixedMenus menu) route step init pick)
    {y : S} {a : A} {w : V}
    (r : Running (model H C) menu route step init pick (committed H C y a) w)
    (hbeg : Begun H y) :
    Covers H C a y := by
  cases ok.progress (committed H C y a, w) r with
  | hit hnot =>
    exact False.elim (hnot ⟨hbeg,
      Eq.mpr (if_pos (Eq.refl true)) (show Undone (committed H C y a) from fun _ h => h)⟩)
  | more hstep _ =>
    rcases hstep with ⟨t, d, hadd, _, hno, _⟩
    cases d with
    | past _ =>
      exact False.elim (hno trivial)
    | claim _ =>
      exact False.elim (claim_requires hadd a rfl)
    | deliver b =>
      have hba : b = a := deliver_requires hadd
      cases hba
      exact delivery_iff.mp ⟨t.1, hadd⟩

/-- Without assuming `Pass`, at any reachable waiting cut `(waiting H C x, v)`, every claim
offered by `menu (pick v)` satisfies `FitsAt H C pay x a`, and once `Begun H x` holds some
claim must be offered. -/
theorem wake_test
    (ok : Serves (model H C) (awake H C pay) (fixedMenus menu) route step init pick)
    {x : S} {v : V}
    (r : Running (model H C) menu route step init pick (waiting H C x) v) :
    (∀ a, menu (pick v) (.claim a) → FitsAt H C pay x a) ∧
      (Begun H x → ∃ a, menu (pick v) (.claim a)) := by
  constructor
  · intro a hma
    have hallow := ok.safe (waiting H C x, v) r (.claim a) (committed H C x a)
      (claim_step H C x a) hma
    refine ⟨hallow.1, fun y hxy hcond => ?_⟩
    cases pay with
    | false =>
      rcases hcond with hfalse | rfl
      · cases hfalse
      · exact delivery_iff.mp (hallow.2 rfl)
    | true =>
      have hcomm : Running (model H C) menu route step init pick
          (committed H C x a) (pushAt route step (.claim a) v) :=
        Reach.tail r (Or.inl ⟨.claim a, claim_step H C x a, hma, rfl⟩)
      rcases committed_reach ok hcomm hxy with ⟨w, hw⟩
      rcases hallow.1 with ⟨i, hi⟩
      exact committed_covers ok hw ⟨i, (H.reach_iff x y).mp hxy i hi⟩
  · intro hbeg
    cases ok.progress (waiting H C x, v) r with
    | hit hnot =>
      cases pay with
      | false =>
        exact False.elim (hnot ⟨hbeg,
          Eq.mpr (if_neg (fun h : false = true => nomatch h))
            (show Pending (waiting H C x) from fun _ h => h)⟩)
      | true =>
        exact False.elim (hnot ⟨hbeg,
          Eq.mpr (if_pos (Eq.refl true))
            (show Undone (waiting H C x) from fun _ h => h)⟩)
    | more hstep _ =>
      rcases hstep with ⟨_, d, hadd, hmd, hno, _⟩
      cases d with
      | past _ => exact False.elim (hno trivial)
      | claim a => exact ⟨a, hmd⟩
      | deliver _ => exact False.elim (deliver_requires hadd)

/-- Every counted historical observation `Observed H route ls n x` is reachable as a waiting cut
at the single padded summary `pad step init n ls`, without assuming `Pass`. -/
theorem wake_padded
    (ok : Serves (model H C) (awake H C pay) (fixedMenus menu) route step init pick)
    {x : S} {ls : List M} {n : Nat} (h : Observed H route ls n x) :
    Running (model H C) menu route step init pick (waiting H C x) (pad step init n ls) := by
  let fits : S → V → Prop := fun y v =>
    Running (model H C) menu route step init pick (waiting H C y) v
  have hroot : fits D.root init := by
    change Running (model H C) menu route step init pick (waiting H C D.root) init
    rw [← root_waiting H C]
    exact Reach.refl ((world H C).root, init)
  have ho : Observer H (fun _ _ => True) (fun i => route (.past i)) step fits := by
    refine ⟨⟨init, hroot⟩, ?_⟩
    intro u v hv i y hadd _
    have hstep := lift_wait C hadd
    have hsup := ok.free (waiting H C u, v) hv (.past i) ⟨waiting H C y, hstep⟩ trivial
    exact Reach.tail hv (Or.inl ⟨.past i, hstep, hsup, rfl⟩)
  have hrep : Repeats H (pushAt (fun i => route (.past i)) step) fits := by
    intro _ _ hv i hseen
    exact Reach.tail hv (Or.inr ⟨.past i, hseen, rfl, rfl⟩)
  exact Counted.pad_fits h ho hrep hroot

/-- Exact unconstrained characterization: serving `awake H C pay` over some menu family (without
assuming `Pass`) holds iff every counted historical observation fiber satisfies `FitsGroup`. -/
theorem canWake_iff :
    CanWake H C pay route ↔ ∀ ls n, FitsGroup H C pay (Observed H route ls n) := by
  constructor
  · rintro ⟨_, _, _, _, _, _, ok⟩ ls n ⟨_, hx₀, hbeg⟩
    have hr₀ := wake_padded ok hx₀
    rcases (wake_test ok hr₀).2 hbeg with ⟨a, hma⟩
    exact ⟨a, fun _ hx => (wake_test ok (wake_padded ok hx)).1 a hma⟩
  · intro h
    exact ⟨Option A, offer, awake_iff.mpr h⟩

end Intrinsic.Repair.Receipt.Pledge
