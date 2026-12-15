import WhatEachBirthOffers

/-! A strict descent comes from the current births themselves. Each
new value can be assigned one more than the higher of its parents.
The two parents need not be comparable; no event clock enters the
local tests. A withdrawal deletes edges. A return need not inherit
the previous bearer's height. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

def Feeds (s : Scene H) (x y : H) :=
  ∃ g ∈ s.parents, touches x g ∧ child g = y

abbrev Leads (s : Scene H) := Relation.TransGen (Feeds s)
def OrderedBy (s : Scene H) (r : H → Nat) :=
  ∀ g ∈ s.parents, r g.1 < r (child g) ∧ r g.2 < r (child g)
def Ranked (s : Scene H) := ∃ r, OrderedBy s r

def placeChild (r : H → Nat) (g : Call H) (p : H) :=
  if p = child g then max (r g.1) (r g.2) + 1 else r p

variable {s : Scene H} {x y : H} {f g : Call H} {r : H → Nat}

omit [DecidableEq H] in
theorem OrderedBy.up (a : OrderedBy s r) (q : Feeds s x y) : r x < r y := by
  obtain ⟨g,k,h,rfl⟩ := q
  rcases h with rfl|rfl
  · exact (a g k).1
  · exact (a g k).2

omit [DecidableEq H] in
theorem OrderedBy.higher (a : OrderedBy s r) (q : Leads s x y) : r x < r y := by
  induction q with
  | single h => exact a.up h
  | tail _ e ih => exact Nat.lt_trans ih (a.up e)

omit [DecidableEq H] in
theorem Ranked.no_cycle (a : Ranked s) (x : H) : ¬ Leads s x x := by
  obtain ⟨r,t⟩ := a
  exact fun q => (Nat.lt_irrefl _) (t.higher q)

theorem OrderedBy.new_height (b : Sound s) (a : OrderedBy s r)
    (u : enabled s.here g.1 g.2) (v : child g ∉ s.here) :
    OrderedBy (born s g) (placeChild r g) := by
  have m (x : H) (p : x ∈ s.here) : placeChild r g x = r x :=
    if_neg (fun d : x = child g => v (d ▸ p))
  intro f q
  rcases mem_insert.mp q with d|n
  · change f = g at d;subst f
    rw [m _ u.1,m _ u.2.1,placeChild,if_pos rfl]
    exact ⟨Nat.lt_succ_of_le (le_max_left ..),Nat.lt_succ_of_le (le_max_right ..)⟩
  · obtain ⟨⟨e,t⟩,y⟩ := b.1 f n
    rw [m _ e,m _ t,m _ y];exact a _ n

theorem Ranked.after (b : Sound s) (a : Ranked s) (g : Call H) : Ranked (act s g) := by
  rw [act]
  split
  next u =>
    obtain ⟨r,t⟩ := a
    split
    · exact ⟨r,fun f p => t f (mem_filter.mp p).1⟩
    next v => exact ⟨_,t.new_height b u v⟩
  · exact a

theorem Ranked.through (b : Sound s) (a : Ranked s) (l : Script H) :
    Ranked (sceneAfter s l) := by
  induction l generalizing s with
  | nil => exact a
  | cons g l ih => exact ih (live_act b g) (a.after b g)

theorem ordered_from_scratch (m : State H) (l : Script H) :
    Ranked (sceneAfter (Ties.start m) l) :=
  Ranked.through (empty_links _) ⟨fun _ => 0,fun _ q => (notMem_empty _ q).elim⟩ l

end Composite.Ties.Return.Interval
