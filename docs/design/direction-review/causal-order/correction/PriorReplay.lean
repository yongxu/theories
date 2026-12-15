import LiveService

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {supply : B → S → E → Prop} {route : E → Option M} {step : M → V → V}
  {init : V} {pick : V → B} {x y : S} {v w : V} {q : E}

/-- Any message routed from event `d` was already routed by some event seen at `x`. -/
def Known (H : Presentation D E) (route : E → Option M) (x : S) (d : E) : Prop :=
  ∀ m, route d = some m → ∃ e, H.seen x e ∧ route e = some m

/-- Every event seen at `y` only emits messages already known at `x`. -/
def Before (H : Presentation D E) (route : E → Option M) (x y : S) : Prop :=
  ∀ d, H.seen y d → Known H route x d

/-- Reachability of `(x, v)` in the joint `driven` execution from `(D.root, init)`. -/
abbrev AtCut (H : Presentation D E) (supply : B → S → E → Prop) (route : E → Option M)
    (step : M → V → V) (init : V) (pick : V → B) (x : S) (v : V) : Prop :=
  (driven H supply route step init pick).Reach (D.root, init) (x, v)

/-- If a causal step adds an event `q` whose message is already known at `x`, then every event
seen at `y` is already known at `x`. -/
theorem Known.before (old : Known H route x q) (a : AddsOne H q x y) :
    Before H route x y := by
  intro d hd
  rcases (a.seen d).mp hd with hxd | rfl
  · intro m hm
    exact ⟨d, hxd, hm⟩
  · exact old

/-- Pushing an event whose message is already known at `x` preserves reachability at `x` via
replay without advancing the physical state. -/
theorem Known.push (old : Known H route x q)
    (hx : AtCut H supply route step init pick x v) :
    AtCut H supply route step init pick x (pushAt route step q v) := by
  cases hrq : route q with
  | none =>
    simp only [pushAt, hrq]
    exact hx
  | some m =>
    simp only [pushAt, hrq]
    rcases old m hrq with ⟨e, he, hre⟩
    exact Reach.tail hx (Or.inr ⟨e, he, rfl, by simp only [pushAt, hre]⟩)

/-- Any replay burst at `y` can be replayed with the same message list at `x` whenever all events
seen at `y` are already known at `x`. -/
theorem Before.burst (sub : Before H route x y) (b : Burst H route step y v w) :
    Burst H route step x v w := by
  rcases b with ⟨ls, hseen, hech⟩
  refine ⟨ls, ?_, hech⟩
  intro m hm
  rcases hseen m hm with ⟨d, hd, hrd⟩
  exact sub d hd m hrd

/-- Memory reached after an old-receipt step `q` and a subsequent replay burst at `y` is already
reachable at `x`. -/
theorem Known.shadow (old : Known H route x q) (a : AddsOne H q x y)
    (hx : AtCut H supply route step init pick x v)
    (b : Burst H route step y (pushAt route step q v) w) :
    AtCut H supply route step init pick x w :=
  ((old.before a).burst b).reach (old.push hx)

private theorem atCut_of_eq {u : S × V}
    (hu : (driven H supply route step init pick).Reach (D.root, init) u)
    (hx : u.1 = x) : AtCut H supply route step init pick x u.2 := by
  cases u
  cases hx
  exact hu

/-- If `y` is non-root, has `x` as its unique causal predecessor, and every event seen at `y` is
already known at `x`, then any memory reachable at `y` is already reachable at `x`. -/
theorem Before.retreat (sub : Before H route x y) (ny : y ≠ D.root)
    (only : ∀ z d, AddsOne H d z y → z = x)
    (hy : AtCut H supply route step init pick y w) :
    AtCut H supply route step init pick x w := by
  have hret : ∀ u, (driven H supply route step init pick).Reach (D.root, init) u →
      u.1 = y → AtCut H supply route step init pick x u.2 := by
    intro u hr
    induction hr with
    | refl =>
      intro hu
      exact False.elim (ny hu.symm)
    | tail hpre hstep ih =>
      intro hu
      rcases hstep with ⟨d, hadd, _, hpush⟩ | ⟨d, hseen, hfst, hpush⟩
      · rw [hu] at hadd
        have hpx := atCut_of_eq hpre (only _ d hadd)
        rw [hpush]
        exact (sub d hadd.2.2).push hpx
      · have hy1 := hfst.symm.trans hu
        have hpx := ih hy1
        rw [hy1] at hseen
        rw [hpush]
        exact (sub d hseen).push hpx
  exact hret (y, w) hy rfl

end Intrinsic.Repair.Receipt
