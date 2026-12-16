import RequestForcing

/-!
# RequestFilter: One-Step Simulation of a Filtered Physical Subhistory

Tracks a live execution state `i` against a target physical state `X` via a projected subhistory
`y` below both `X` and `i.1`:
- `Projects`: invariant recording `y ≤ X`, `y ≤ i.1`, live reachability of `(y, i.2)`, `Before`
  message knowledge from `i.1` at `y`, and that every event common to `i.1` and `X` is already seen
  at `y`.
- `Projects.keep`: when a permitted step adds `d ∈ X`, `d` is causally ready at `y` and physically
  realizable within `X`, advancing `y` by `d` and replaying the same burst at the new subhistory.
- `Projects.skip`: when a step adds `d ∉ X` whose receipt is already `Known` at `i.1`, the memory
  update and replay burst execute at `y` without advancing the physical subhistory.
- `Projects.finish`: once every `Work H q k` event in `X` has occurred at `i.1`, all remaining
  steps from `y` to `X` are free for `due H q k` and reachable via `ok.free`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {B : Type}

/-- Projected subhistory `y` simulating a live execution state `i` inside a target state `X`. -/
structure Projects (H : Presentation D E) (menu : B → E → Prop) (route : E → Option M)
    (step : M → V → V) (init : V) (pick : V → B) (X : S) (i : S × V) (y : S) : Prop where
  within : D.Reach y X
  past : D.Reach y i.1
  here : Running H menu route step init pick y i.2
  known : Before H route y i.1
  both : ∀ d, H.seen i.1 d → H.seen X d → H.seen y d

variable {H : Presentation D E} {q k d : E} {menu : B → E → Prop} {route : E → Option M}
  {step : M → V → V} {init : V} {pick : V → B} {X y : S} {i j : S × V}

/-- If a permitted step adds an event `d` present in `X`, `y` physically advances by `d` within `X`
and replays the same trailing burst. -/
theorem Projects.keep (h : Projects H menu route step init pick X i y)
    (a : AddsOne H d i.1 j.1) (permit : menu (pick i.2) d)
    (b : Burst H route step j.1 (pushAt route step d i.2) j.2) (keep : H.seen X d) :
    ∃ w, Projects H menu route step init pick X j w := by
  have hready : Ready H.net (H.seen y) d :=
    ⟨fun hyd => a.2.1 ((H.reach_iff y i.1).mp h.past d hyd),
     fun p hpd => h.both p (a.ready.2 p hpd) (H.down X hpd keep)⟩
  have hex : ∃ w, AddsOne H d y w := (H.next_iff y d).mpr ⟨hready, X, h.within, keep⟩
  rcases hex with ⟨w, hw⟩
  have hknown : Before H route w j.1 := by
    intro e hje m hre
    rcases (a.seen e).mp hje with hie | rfl
    · rcases h.known e hie m hre with ⟨f, hyf, hrf⟩
      exact ⟨f, (hw.seen f).mpr (Or.inl hyf), hrf⟩
    · exact ⟨_, hw.2.2, hre⟩
  have hmid : Running H menu route step init pick w (pushAt route step d i.2) :=
    Reach.tail h.here (Or.inl ⟨d, hw, permit, rfl⟩)
  exact ⟨w,
    { within := (H.reach_iff w X).mpr fun e hwe => by
        rcases (hw.seen e).mp hwe with hye | rfl
        · exact (H.reach_iff y X).mp h.within e hye
        · exact keep
      past := (H.reach_iff w j.1).mpr fun e hwe => by
        rcases (hw.seen e).mp hwe with hye | rfl
        · exact (a.seen e).mpr (Or.inl ((H.reach_iff y i.1).mp h.past e hye))
        · exact a.2.2
      here := (hknown.burst b).reach hmid
      known := hknown
      both := fun e hje hXe => by
        rcases (a.seen e).mp hje with hie | rfl
        · exact (hw.seen e).mpr (Or.inl (h.both e hie hXe))
        · exact hw.2.2 }⟩

/-- If a step adds an event `d` absent from `X` whose receipt is already `Known` at `i.1`, the
memory update and replay burst execute at `y` without advancing the physical subhistory. -/
theorem Projects.skip (h : Projects H menu route step init pick X i y)
    (a : AddsOne H d i.1 j.1) (b : Burst H route step j.1 (pushAt route step d i.2) j.2)
    (absent : ¬H.seen X d) (old : Known H route i.1 d) :
    Projects H menu route step init pick X j y := by
  have hd : Known H route y d := fun m hrd => by
    rcases old m hrd with ⟨e, hie, hre⟩
    exact h.known e hie m hre
  have hknown : Before H route y j.1 := by
    intro e hje
    rcases (a.seen e).mp hje with hie | rfl
    · exact h.known e hie
    · exact hd
  exact
    { within := h.within
      past := Reach.tail h.past a.1
      here := (hknown.burst b).reach (hd.push h.here)
      known := hknown
      both := fun e hje hXe => by
        rcases (a.seen e).mp hje with hie | rfl
        · exact h.both e hie hXe
        · exact False.elim (absent hXe) }

private theorem finish_aux
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    {x z : S} (r : D.Reach x z)
    {v : V} (hv : Running H menu route step init pick x v)
    (cover : ∀ e, Work H q k e → H.seen z e → H.seen x e) :
    ∃ w, Running H menu route step init pick z w := by
  revert cover
  induction r with
  | refl =>
    intro _
    exact ⟨v, hv⟩
  | @tail a b hab hstep ih =>
    intro hcov
    have hcov_a : ∀ e, Work H q k e → H.seen a e → H.seen x e :=
      fun e he hae => hcov e he ((H.reach_iff a b).mp (Reach.ofStep hstep) e hae)
    rcases ih hcov_a with ⟨u, hu⟩
    rcases (H.step_iff a b).mp hstep with ⟨e, hnae, hbe⟩
    have hadd : AddsOne H e a b := ⟨hstep, hnae, (hbe e).mpr (Or.inr rfl)⟩
    have hfree : ¬Work H q k e := fun hwe =>
      hnae ((H.reach_iff x a).mp hab e (hcov e hwe hadd.2.2))
    have hsup : fixedMenus menu (pick u) a e :=
      ok.free (a, u) hu e ⟨b, hadd⟩ hfree
    exact ⟨pushAt route step e u, Reach.tail hu (Or.inl ⟨e, hadd, hsup, rfl⟩)⟩

/-- Once every `Work H q k` event in `X` has occurred at `i.1`, all remaining steps from `y` to `X`
are free under `due H q k`, so `X` is reachable under live service. -/
theorem Projects.finish (h : Projects H menu route step init pick X i y)
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    (done : ∀ e, Work H q k e → H.seen X e → H.seen i.1 e) :
    ∃ v, Running H menu route step init pick X v :=
  finish_aux ok h.within h.here fun e he hXe => h.both e (done e he hXe) hXe

end Intrinsic.Repair.Receipt.Request
