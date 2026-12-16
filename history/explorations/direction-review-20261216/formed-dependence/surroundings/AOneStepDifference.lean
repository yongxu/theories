import WhereTwoStepsCanLead

/-! A deadline separates the tests even though they preserve
exactly the same *immediate* fresh products. All constructive
witnesses are real births. -/
namespace Composite.Ties.Return.Interval
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] {s t : Scene H} {i : Bool} {g : Call H}

def chosen (i : Bool) (s : Scene H) (g : Call H) :=
  fromBoth i (view (asScene (net s)) (pair g)) g ∧ child g ∉ s.here
instance (i : Bool) (s : Scene H) (g : Call H) : Decidable (chosen i s g) := by
  unfold chosen;infer_instance

theorem chosen.both (a : Made s) (h : chosen i s g) :
    (growOn i).step (net s) g (net (born s g)) ∧ Planted s [g] (born s g) := by
  have p := proposed_here.mpr h.1
  have w := (can_try a p).1
  exact ⟨⟨p,(what_the_pair_does a p).1.symm⟩,⟨w,h.2,trivial⟩,by
    rw [sceneAfter,sceneAfter,act,if_pos w,if_neg h.2]⟩

theorem Planted.made (a : Made s) (u : Planted s [g] t) : Made t := u.2 ▸ a.after g

theorem needs_time {b t : Net H} {x : H} {l : Script H} {d : Nat}
    (r : Trace (growOn i) b l t) (m : l.length ≤ d) (k : x ∈ t.1) :
    (x ∉ oneLimit b → 2 ≤ d) ∧ (x ∉ twoLimit i b → 3 ≤ d) := by
  constructor
  · intro n;by_contra p;exact n (inside_one r (by omega) k)
  · intro n;by_contra p;exact n (inside_two r (by omega) k)

end Composite.Ties.Return.Interval

namespace Composite.Ties.Return.Delay
open Finset Equiv Generative Interval Composite.Possibility.Four

def a : G := swap 1 2 * swap 2 3
def b : G := swap 0 1 * swap 1 2
def c := a*b
def d := a*c
def z := d*a
def w := c*a
def m := w*a
def sought := z*a

def seed : State G := {a,b}
def first := bare (insert c seed) {(a,b)}
def together := bare (insert d first.here) (insert (a,c) first.parents)

theorem constructed : Planted (Ties.start seed) [(a,b),(a,c)] together := by
  have p : Planted (Ties.start seed) [(a,b)] first :=
    add_one (e := (a,b)) (p := ∅) (by decide) rfl (by decide)
  have q : Planted first [(a,c)] together :=
    add_one (e := (a,c)) (p := first.parents) (by decide) rfl (by decide)
  exact p.more q

theorem made : Made together := constructed.2 ▸ from_empty ..

theorem how_to_get_z :
    z = c*b ∧ chosen false together (d,a) ∧ ¬chosen true together (d,a) ∧
    chosen true together (c,b) ∧ freshProducts together true = freshProducts together false := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  rw [← constructed.2];exact at_every_history ..

def quickest := born together (d,a)
def finishNow := born quickest (z,a)
def later₁ := born together (c,a)
def later₂ := born later₁ (w,a)
def finishLater := born later₂ (m,w)

theorem two_contacts :
    Trace (growOn false) (net together) [(d,a),(z,a)] (net finishNow) ∧
    Planted together [(d,a),(z,a)] finishNow ∧ sought ∈ finishNow.here := by
  obtain ⟨t,p⟩ := how_to_get_z.2.1.both made
  have q : chosen false quickest (z,a) := by decide
  obtain ⟨u,v⟩ := q.both (Interval.Planted.made made p)
  exact ⟨.cons t (.cons u (.nil _)),p.more v,by decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem three_contacts :
    Trace (growOn true) (net together) [(c,a),(w,a),(m,w)] (net finishLater) ∧
    Planted together [(c,a),(w,a),(m,w)] finishLater ∧ sought ∈ finishLater.here := by
  have h : chosen true together (c,a) := by decide
  have j : chosen true later₁ (w,a) := by decide
  have k : chosen true later₂ (m,w) := by decide
  obtain ⟨u,p⟩ := h.both made
  obtain ⟨v,q⟩ := j.both (Interval.Planted.made made p)
  obtain ⟨r,y⟩ := k.both (Interval.Planted.made (Interval.Planted.made made p) q)
  exact ⟨.cons u (.cons v (.cons r (.nil _))),(p.more q).more y,by decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cannot_do_sooner :
    sought ∉ oneLimit (net together) ∧ sought ∉ twoLimit true (net together) := by
  exact ⟨by decide,by decide⟩

theorem deadline (i : Bool) (d : Nat) :
    (∃ l t, Trace (growOn i) (net together) l t ∧ l.length ≤ d ∧ sought ∈ t.1) ↔
      (if i then 3 else 2) ≤ d := by
  constructor
  · rintro ⟨l,t,h,m,k⟩
    cases i
    · exact (needs_time h m k).1 cannot_do_sooner.1
    · exact (needs_time h m k).2 cannot_do_sooner.2
  · cases i
    · exact fun h => ⟨_,_,two_contacts.1,h,two_contacts.2.2⟩
    · exact fun h => ⟨_,_,three_contacts.1,h,three_contacts.2.2⟩

end Composite.Ties.Return.Delay
