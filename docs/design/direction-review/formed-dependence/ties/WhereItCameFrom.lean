import EachEnd

/-! A necessary and sufficient test for a new invitation at each kind
of event. Only live links with the indicated joint incidence can act. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e r : Call H}

theorem through (s : Scene H) (e : Call H) (f : Fork H) :
    f ∈ joins s e ↔
    (f.1 ∈ s.parents ∧ touches (child e) f.1 ∧ touches (otherEnd (child e) f.1) e) ∧
    f.2 ∈ s.cuts ∧ touches (child e) f.2 := by
  simp only [joins,mem_product,mem_filter]

theorem new_contact (a : Sound s) (b : enabled s.here e.1 e.2)
    (n : child e ∉ s.here) (endpt : touches (child e) r) :
    Ready (act s e) r ↔ r.1*r.2 ≠ r.2*r.1 ∧
      ∃ t ∈ s.later, touches t.1 e ∧ release (child e) t = r := by
  have k : r ∉ s.calls := fun h => n (participant (a.2.2.1 _ h) endpt)
  rw [already_there (live_act a e),act,if_pos b,if_neg n]
  simp only [born,mem_union,mem_erase,mem_image,mem_filter,k,and_false,false_or]
  exact ⟨fun ⟨⟨t,⟨h,l⟩,p⟩,d⟩ => ⟨d,t,h,l,p⟩,
    fun ⟨d,t,h,l,p⟩ => ⟨⟨t,⟨h,l⟩,p⟩,d⟩⟩

theorem from_loss (a : Sound s) (b : enabled s.here e.1 e.2)
    (m : child e ∈ s.here) (n : ¬Ready s r) :
    Ready (act s e) r ↔
      r.1*r.2 ≠ r.2*r.1 ∧ ¬touches (child e) r ∧
      ∃ f ∈ joins s e, ¬touches (child f.1) e ∧ now (child e) f = r := by
  rw [already_there (live_act a e),act,if_pos b,if_pos m]
  simp only [cut,remove,mem_filter,mem_union,mem_image]
  constructor
  · rintro ⟨⟨h,l⟩,d⟩
    rcases h with h|⟨f,⟨g,c⟩,p⟩
    · exact (n ((already_there a).mpr ⟨h,d⟩)).elim
    · exact ⟨d,l,f,g,c,p⟩
  · rintro ⟨d,l,f,g,c,p⟩
    exact ⟨⟨.inr ⟨f,⟨g,c⟩,p⟩,l⟩,d⟩

/-- Outside both kinds of contact there is no endogenous initiation. -/
theorem must_have_a_source (a : Sound s) (n : ¬Ready s r) (m : Ready (act s e) r) :
    enabled s.here e.1 e.2 ∧
    ((child e ∈ s.here ∧ ∃ f ∈ joins s e, ¬touches (child f.1) e ∧ now (child e) f = r) ∨
     (child e ∉ s.here ∧ ∃ t ∈ s.later, touches t.1 e ∧ release (child e) t = r)) := by
  by_cases b : enabled s.here e.1 e.2
  · refine ⟨b,?_⟩
    by_cases q : child e ∈ s.here
    · exact .inl ⟨q,((from_loss a b q n).mp m).2.2⟩
    rw [already_there (live_act a e),act,if_pos b,if_neg q] at m
    rcases mem_union.mp m.1 with k|k
    · exact (n ((already_there a).mpr ⟨(mem_erase.mp k).2,m.2⟩)).elim
    obtain ⟨t,u,p⟩ := mem_image.mp k
    exact .inr ⟨q,t,(mem_filter.mp u).1,(mem_filter.mp u).2,p⟩
  · rw [act,if_neg b] at m
    exact (n m).elim

theorem no_old_address (a : Sound s) (b : enabled s.here e.1 e.2)
    (lost : child e ∉ s.here) (u : touches (child e) r)
    (none : ∀ t ∈ s.later, ¬touches t.1 e) : ¬Ready (act s e) r := by
  intro h
  obtain ⟨_,t,k,w,_⟩ := (new_contact a b lost u).mp h
  exact none t k w

end Composite.Ties
