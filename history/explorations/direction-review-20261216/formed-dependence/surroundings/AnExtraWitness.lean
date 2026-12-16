import KnowingWhomToAskIsNotEnough

/-! A proposed local rule. A parent may act with its own output in
either order. Skip an order whose product already has a direct
witness. This is not a proof that all unseen products are absent. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

def tryWithChild (k : H) (v : Scene H) :=
  ((v.parents.filter (touches k)).biUnion fun g => ({(k,child g),(child g,k)} : Marks H)).filter
    (fun f => child f ∉ names v)

def offeredHere (s : Scene H) (k : H) :=
  tryWithChild k (view (asScene (net s)) {k})

variable {s : Scene H} {g f : Call H} {k : H}

theorem earlier_child (u : f ∈ offeredHere s k) :
    ∃ g ∈ s.parents, touches k g ∧ (f = (k,child g) ∨ f = (child g,k)) := by
  obtain ⟨g,m,h⟩ := mem_biUnion.mp (mem_filter.mp u).1
  simp only [mem_insert,mem_singleton] at h
  exact ⟨_,(mem_filter.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2,h⟩

theorem parent_can_act (b : Made s) (u : f ∈ offeredHere s k) :
    enabled s.here f.1 f.2 := by
  obtain ⟨g,m,q,w⟩ := earlier_child u
  obtain ⟨⟨l,r⟩,c⟩ := b.1.1 g m
  have d := switches (b.2 g m)
  rcases q with rfl|rfl <;> rcases w with rfl|rfl
  · exact ⟨l,c,d.2⟩
  · exact ⟨c,l,Ne.symm d.2⟩
  · exact ⟨r,c,Ne.symm d.1⟩
  · exact ⟨c,r,d.1⟩

/-- An active witness attached to k makes a simultaneous
withdrawal of the other endpoint readable in k's own view. -/
theorem report_correct {p : H} (b : Made s) (t : g ∈ s.parents)
    (kIn : touches k g) (pIn : touches p g) (different : k ≠ p)
    (e : Call H) (n : k ≠ child e) (y : child g ≠ child e) :
    p ∈ (act s e).here ↔ g ∈ (view (asScene (net (act s e))) {k}).parents := by
  have m : p ∈ s.here := pIn.elim (fun d => d ▸ (b.1.1 g t).1.1)
    (fun d => d ▸ (b.1.1 g t).1.2)
  have r : (g.1 = k ∨ g.2 = k ∨ child g = k) := kIn.imp_right Or.inl
  have w : touches (child e) g ↔ p = child e := by
    unfold touches at kIn pIn ⊢; grind
  simp only [view,asScene,bare,net,mem_filter,mem_singleton,r,and_true]
  rw [act]
  split
  · split
    · simp only [cut,remove,mem_erase,m,t,mem_filter,w,and_true,true_and]
      exact (and_iff_left y).symm
    next u =>
      have d : p ≠ child e := fun h => u (h ▸ m)
      simp [born,m,t,d]
  · exact iff_of_true m t

end Composite.Ties.Return.Interval
