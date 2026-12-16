import AtBothEnds

/-! Exact equivalence at every actual contact, without requiring a
particular number of candidates or a unique lost birth. A single
switch of the material state is essential to this argument. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s : Scene H} {e f g : Call H} {c k p : H}

theorem both_survivors (a : touches p g) (b : touches k g) (n : k ≠ p) :
    otherEnd p g = k ∧ address k g = (child g,substitute p g) := by
  rcases g with ⟨l,r⟩
  simp only [touches] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    simp_all [otherEnd,address,substitute,Ne.symm n]

theorem survivor_info (a : enabled s.here e.1 e.2) (b : child e ∈ s.here)
    (m : k ∈ (act s e).here) :
    k ≠ child e ∧ k ∈ s.here := by
  rw [act,if_pos a,if_pos b] at m; exact mem_erase.mp m

theorem witness_lost (a : enabled s.here e.1 e.2) (b : child e ∈ s.here)
    (t : touches (child e) g) : g ∉ (act s e).parents := by
  rw [act,if_pos a,if_pos b]
  exact fun u => (mem_filter.mp u).2.1 t

theorem no_wrong_addressee
    (u : (c,f) ∈ sends s (act s e) (participated e) k)
    (m : c ∈ (act s e).here) :
    gets s (act s e) c ∧ k ∈ s.here ∧
    ∃ g ∈ s.parents, touches (child e) g ∧ otherEnd (child e) g = k ∧
      eligible false s k e ∧ substitute (child e) g = f := by
  obtain ⟨h,v,j,g,b,l,z,d⟩ := (sends_iff _).mp u
  obtain ⟨a,q,w⟩ := losing_a_birth b l
  have y : child g = c := congrArg Prod.fst d
  have t := w.resolve_right (fun r => (survivor_info a q m).1 (y.symm.trans r))
  obtain ⟨n,p⟩ := survivor_info a q h
  obtain ⟨r,same⟩ := both_survivors t z n
  refine ⟨gets_iff.mpr ⟨m,_,b,l,y⟩,p,_,b,t,r,⟨?_,?_⟩,congrArg Prod.snd (same.symm.trans d)⟩
  · exact of_decide_eq_false v
  · rw [act,if_pos a,if_pos q] at j; exact j

theorem Made.reported (a : Made s) (h : enabled s.here e.1 e.2)
    (b : child e ∈ s.here) (m : g ∈ s.parents) (t : touches (child e) g)
    (u : eligible false s (otherEnd (child e) g) e) :
    let k := otherEnd (child e) g
    let c := child g
    k ∈ s.here ∧
    (c,substitute (child e) g) ∈ sends s (act s e) (participated e) k ∧
      gets s (act s e) c := by
  have n := a.2 g m
  have d : g.1 ≠ g.2 := fun z => n (by rw [z])
  have l : child g ≠ child e := fun z => misses_actors n (z.symm ▸ t)
  have j : touches (otherEnd (child e) g) g ∧ otherEnd (child e) g ≠ child e := by
    rcases t with z|z <;> rw [← z] <;> simp [otherEnd,touches,d,Ne.symm d]
  have y := (a.1.1 g m)
  have r : otherEnd (child e) g ∈ s.here := participant y.1 j.1
  have f := witness_lost h b t
  refine ⟨r,(sends_iff _).mpr ⟨?_,decide_eq_false u.1,?_,g,m,f,j.1,(both_survivors t j.1 j.2).2⟩,
    gets_iff.mpr ⟨?_,g,m,f,rfl⟩⟩
  · rw [act,if_pos h,if_pos b]; exact mem_erase.mpr ⟨j.2,r⟩
  · rw [act,if_pos h,if_pos b]; exact u.2
  · rw [act,if_pos h,if_pos b]; exact mem_erase.mpr ⟨l,y.2⟩

theorem Made.no_named_loss (a : Made s) (e : Call H) :
    deliveries s (act s e) (participated e) = departing false s e := by
  ext f
  rw [delivery_iff]
  constructor
  · rintro ⟨k,_,c,h,g⟩
    obtain ⟨_,_,z,m,t,r,y,d⟩ := (no_wrong_addressee h (gets_iff.mp g).1)
    obtain ⟨_,_,_,v,b,l,_⟩ := (sends_iff _).mp h
    obtain ⟨u,q,_⟩ := losing_a_birth b l
    rw [a.bare_offer false u q]
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨m,t,by rw [r];exact y⟩,d⟩
  · intro g
    obtain ⟨h,b,_,r,m,t,u,rfl⟩ := (only_at_the_break false ..).mp g
    obtain ⟨x,y,z⟩ := a.reported h b m t u
    exact ⟨_,x,_,y,z⟩

end Composite.Ties.Return
