import TheOrderOfLiveBirths

/-! The local competition test can change the route. For every
reachable scene it preserves the full set of presently proposed
fresh product names. The ranking is used in the proof only. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s : Scene H} {g f : Call H} {x : H} {r : H → Nat}

def suggestions (s : Scene H) :=
  s.parents.biUnion fromBirth

def freshProducts (s : Scene H) (i : Bool) :=
  ((proposals i (net s)).image child) \ s.here

theorem lower_than (a : OrderedBy s r) (m : g ∈ s.parents) (h : earlierWay
    (view (asScene (net s)) (pair f)) g f) :
    ∃ u ∈ s.parents, r (child u) < r (child g) ∧
      ∃ j ∈ fromBirth u, child j = child f := by
  obtain ⟨u,b,d,q⟩ := h
  exact ⟨u,(mem_filter.mp b).1,a.up ⟨g,m,d,rfl⟩,q⟩

theorem descent (b : Made s) (a : OrderedBy s r) (v : x ∉ s.here) (d : Nat)
    (m : g ∈ s.parents) (z : r (child g) < d) (k : f ∈ fromBirth g) (y : child f = x) :
    ∃ j ∈ proposals true (net s), child j = x := by
  induction d generalizing g f with
  | zero => exact (Nat.not_lt_zero _ z).elim
  | succ d ih =>
    by_cases n : earlierWay (view (asScene (net s)) (pair f)) g f
    · obtain ⟨u,t,q,j,e,w⟩ := lower_than a m n
      exact ih t (lt_of_lt_of_le q (Nat.le_of_lt_succ z)) e (w.trans y)
    have h : child f ∉ one (asScene (net s)) f :=
      fun p => v (y ▸ (show child f ∈ s.here from inside b.plain _ p))
    exact ⟨f,mem_biUnion.mpr ⟨g,m,mem_filter.mpr ⟨k,h,fun _ => n⟩⟩,y⟩

theorem no_fresh_loss (b : Made s) (a : Ranked s) (i : Bool) :
    freshProducts s i = ((suggestions s).image child) \ s.here := by
  obtain ⟨r,w⟩ := a
  ext x
  rw [freshProducts,mem_sdiff,mem_sdiff]
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨f,t,y⟩ := mem_image.mp u
    obtain ⟨g,m,h⟩ := mem_biUnion.mp t
    exact ⟨mem_image.mpr ⟨f,mem_biUnion.mpr ⟨g,m,(mem_filter.mp h).1⟩,y⟩,v⟩
  · rintro ⟨u,v⟩
    obtain ⟨f,t,y⟩ := mem_image.mp u
    obtain ⟨g,m,k⟩ := mem_biUnion.mp t
    obtain ⟨j,c,z⟩ := descent b w v _ m (Nat.lt_succ_self _) k y
    obtain ⟨o,d,h⟩ := mem_biUnion.mp c
    obtain ⟨p,q,n⟩ := mem_filter.mp h
    exact ⟨mem_image.mpr ⟨j,mem_biUnion.mpr
      ⟨o,d,mem_filter.mpr ⟨p,q,fun _ => n rfl⟩⟩,z⟩,v⟩

theorem at_every_history (u : State H) (l : Script H) :
    let s := sceneAfter (Ties.start u) l
    freshProducts s true = freshProducts s false := by
  dsimp only
  have m := from_empty u l
  have r := ordered_from_scratch u l
  rw [no_fresh_loss m r,no_fresh_loss m r]

end Composite.Ties.Return.Interval
