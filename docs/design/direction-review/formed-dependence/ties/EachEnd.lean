import LiveEnds

/-! The carrier of a connection can disappear. Even an otherwise
identical newborn cannot be contacted by the old endpoint. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e r : Call H} {p : H}

def Has (m : State H) (e : Call H) := e.1 ∈ m ∧ e.2 ∈ m

def Sound (s : Scene H) :=
  (∀ f ∈ s.parents, Has s.here f ∧ child f ∈ s.here) ∧
  (∀ f ∈ s.cuts, Has s.here f) ∧
  (∀ f ∈ s.calls, Has s.here f) ∧
  ∀ t ∈ s.later, t.1 ∈ s.here ∧ t.2.2 ∈ s.here

omit [DecidableEq H] in
theorem empty_links (m : State H) : Sound (start m) := by simp [Sound,start]

omit [Group H] [DecidableEq H] in
theorem participant {m : State H} (a : Has m e) (b : touches p e) : p ∈ m := by
  rcases b with f|f
  · rw [← f]; exact a.1
  · rw [← f]; exact a.2

omit [Group H] in
theorem remains {m : State H} (a : Has m e) (n : ¬touches p e) : Has (m.erase p) e :=
  ⟨mem_erase.mpr ⟨fun f => n (.inl f),a.1⟩,mem_erase.mpr ⟨fun f => n (.inr f),a.2⟩⟩

omit [Group H] in
theorem insert_both {m : State H} (a : Has m e) : Has (insert p m) e :=
  ⟨mem_insert_of_mem a.1,mem_insert_of_mem a.2⟩

omit [Group H] in
theorem other_present {m : State H} (p : H) (a : Has m e) : otherEnd p e ∈ m := by
  unfold otherEnd
  split
  · exact a.2
  · exact a.1

omit [Group H] [DecidableEq H] in
theorem ordered {m : State H} (d : Bool) {i j : H} (a : i ∈ m) (b : j ∈ m) :
    Has m (place d i j) := by
  cases d
  · exact ⟨b,a⟩
  · exact ⟨a,b⟩

theorem erase_live (a : Sound s) (p : H) : Sound (remove s p) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro f h
    obtain ⟨b,n,d⟩ := mem_filter.mp h
    obtain ⟨m,y⟩ := a.1 f b
    exact ⟨remains m n,mem_erase.mpr ⟨d,y⟩⟩
  · intro f h
    obtain ⟨m,n⟩ := mem_filter.mp h
    exact remains (a.2.1 _ m) n
  · intro f h
    obtain ⟨m,n⟩ := mem_filter.mp h
    exact remains (a.2.2.1 _ m) n
  · intro f h
    obtain ⟨m,n,d⟩ := mem_filter.mp h
    obtain ⟨x,y⟩ := a.2.2.2 _ m
    exact ⟨mem_erase.mpr ⟨n,x⟩,mem_erase.mpr ⟨d,y⟩⟩

theorem born_live (a : Sound s) (m : Has s.here e) : Sound (born s e) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro f h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨insert_both m,mem_insert_self ..⟩
    have b := a.1 _ h
    exact ⟨insert_both b.1,mem_insert_of_mem b.2⟩
  · exact fun _ h => insert_both (a.2.1 _ (mem_erase.mp h).2)
  · intro f h
    rcases mem_union.mp h with n|n
    · exact insert_both (a.2.2.1 _ (mem_erase.mp n).2)
    obtain ⟨t,k,rfl⟩ := mem_image.mp n
    exact ordered _ (mem_insert_self ..) (mem_insert_of_mem
      (a.2.2.2 _ (mem_filter.mp k).1).2)
  · intro f h
    obtain ⟨x,y⟩ := a.2.2.2 _ (mem_filter.mp h).1
    exact ⟨mem_insert_of_mem x,mem_insert_of_mem y⟩

theorem endpoints (a : Sound s) {f : Fork H} (m : f ∈ joins s e) :
    child f.1 ∈ s.here ∧ otherEnd (child e) f.2 ∈ s.here ∧
      otherEnd (child e) f.1 ∈ s.here := by
  obtain ⟨b,c⟩ := mem_product.mp m
  have l := a.1 _ (mem_filter.mp b).1
  have k := a.2.1 _ (mem_filter.mp c).1
  exact ⟨l.2,other_present _ k,other_present _ l.1⟩

theorem cut_live (a : Sound s) (m : Has s.here e) : Sound (cut s e) := by
  apply erase_live
  refine ⟨a.1,?_,?_,?_⟩
  · intro f h
    rcases mem_insert.mp h with rfl|u
    · exact m
    · exact a.2.1 _ u
  · intro f h
    rcases mem_union.mp h with u|u
    · exact a.2.2.1 _ u
    obtain ⟨g,k,rfl⟩ := mem_image.mp u
    obtain ⟨b,c,_⟩ := endpoints a (mem_filter.mp k).1
    exact ordered _ b c
  · intro f h
    rcases mem_union.mp h with u|u
    · exact a.2.2.2 _ u
    obtain ⟨g,k,rfl⟩ := mem_image.mp u
    obtain ⟨b,c,d⟩ := endpoints a k
    simp only [next]
    split
    · exact ⟨b,c⟩
    · exact ⟨b,d⟩

theorem live_act (h : Sound s) (e : Call H) : Sound (act s e) := by
  unfold act
  split
  next f =>
    have m : Has s.here e := ⟨f.1,f.2.1⟩
    split
    · exact cut_live h m
    · exact born_live h m
  · exact h

theorem live_path (h : Sound s) (l : Script H) : Sound (sceneAfter s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons e l ih => exact ih (live_act h e)

theorem lost_end (s : Scene H) (p : H) (r : Call H) :
    Ready (remove s p) r ↔ Ready s r ∧ ¬touches p r := by
  constructor
  · rintro ⟨c,u,v,m⟩
    obtain ⟨b,n⟩ := mem_filter.mp c
    exact ⟨⟨b,(mem_erase.mp u).2,(mem_erase.mp v).2,m⟩,n⟩
  · rintro ⟨⟨c,u,v,m⟩,n⟩
    have h := remains (e := r) ⟨u,v⟩ n
    exact ⟨mem_filter.mpr ⟨c,n⟩,h.1,h.2,m⟩

omit [DecidableEq H] in
/-- On every reachable state both participants are already at the ends
of the new connection. A lookup by a material type adds nothing. -/
theorem already_there (h : Sound s) :
    Ready s r ↔ r ∈ s.calls ∧ r.1*r.2 ≠ r.2*r.1 := by
  constructor
  · exact fun k => ⟨k.1,k.2.2.2⟩
  · intro k
    have a := h.2.2.1 _ k.1
    exact ⟨k.1,a.1,a.2,k.2⟩

end Composite.Ties
