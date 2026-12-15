import WhoCanStillAct

/-! No appeal to a later simulation. A name outside the current reports cannot occur in any old incidence of a reporting end. New links via that name connect only non-reporting ends. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {m : State H} {f : Call H}

/-- A statement about the old incidence graph, including waiting ends. -/
structure Outside (s : Scene H) (m : State H) (x : H) : Prop where
  self : x ∉ m
  birth : ∀ a ∈ s.parents, touches x a ∨ child a = x →
    a.1 ∉ m ∧ a.2 ∉ m ∧ child a ∉ m
  loss : ∀ a ∈ s.cuts, touches x a → a.1 ∉ m ∧ a.2 ∉ m
  call : ∀ a ∈ s.calls, touches x a → a.1 ∉ m ∧ a.2 ∉ m
  wait : ∀ a ∈ s.later, a.1 = x ∨ a.2.2 = x → a.1 ∉ m ∧ a.2.2 ∉ m

theorem outsideOf (live : x ∈ s.here) (far : x ∉ near s m) : Outside s m x := by
  simp only [near,names,view,mem_union,mem_inter,mem_biUnion,mem_filter,
    family,pair,ends,mem_insert,mem_singleton,not_or] at far
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,r⟩ := far
  refine ⟨fun p => a ⟨p,live⟩,?_,?_,?_,?_⟩
  · intro f v h
    have no : ¬(f.1 ∈ m ∨ f.2 ∈ m ∨ child f ∈ m) := by
      intro i
      exact b ⟨f,⟨v,i⟩,by unfold touches at h; grind⟩
    simpa only [not_or] using no
  · intro f v h
    have no : ¬(f.1 ∈ m ∨ f.2 ∈ m) :=
      fun i => c ⟨f,⟨v,i⟩,h.imp Eq.symm Eq.symm⟩
    exact not_or.mp no
  · intro f v h
    have no : ¬(f.1 ∈ m ∨ f.2 ∈ m) :=
      fun i => d ⟨f,⟨v,i⟩,h.imp Eq.symm Eq.symm⟩
    exact not_or.mp no
  intro t v h
  have no : ¬(t.1 ∈ m ∨ t.2.2 ∈ m) :=
    fun i => r ⟨t,⟨v,i⟩,h.imp Eq.symm Eq.symm⟩
  exact not_or.mp no

theorem Outside.noJoinsHere (k : Outside s m (child f)) {j : Fork H}
    (h : j ∈ joins s f) :
    (now (child f) j).1 ∉ m ∧ (now (child f) j).2 ∉ m ∧
    (next f j).1 ∉ m ∧ (next f j).2.2 ∉ m := by
  obtain ⟨a,b⟩ := mem_product.mp h
  obtain ⟨i,r,_⟩ := mem_filter.mp a
  obtain ⟨v,l⟩ := mem_filter.mp b
  obtain ⟨p,q,w⟩ := k.birth _ i (.inl r)
  obtain ⟨u,y⟩ := k.loss _ v l
  have a' : otherEnd (child f) j.1 ∉ m := by unfold otherEnd; split <;> assumption
  have b' : otherEnd (child f) j.2 ∉ m := by unfold otherEnd; split <;> assumption
  have g : (now (child f) j).1 ∉ m ∧ (now (child f) j).2 ∉ m := by
    unfold now place
    split
    · exact ⟨w,b'⟩
    exact ⟨b',w⟩
  refine ⟨g.1,g.2,?_⟩
  unfold next
  dsimp only
  split
  · exact ⟨w,b'⟩
  exact ⟨w,a'⟩

end Composite.Ties.Returns
