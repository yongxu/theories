import NoMoreJoins

/-! Finite contact orders need no fairness convention here.
At a settling scene they all have the same maximal length and the
same terminal *inventory*. We do not equate histories or incidences. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
  {l : Script H} {p : H}

theorem Settling.along (a : Settling s) (h : Local s l) :
    Settling (sceneAfter s l) ∧ harvest (sceneAfter s l) = harvest s ∧
      weight (sceneAfter s l) + l.length = weight s := by
  induction l generalizing s with
  | nil => exact ⟨a,rfl,rfl⟩
  | cons f l ih =>
    obtain ⟨b,c⟩ := a.step_law h.1
    obtain ⟨k,t,r⟩ := ih (a.remains h.1) h.2
    rw [sceneAfter,List.length_cons]
    exact ⟨k,t.trans b,by omega⟩

theorem Settling.stop (a : Settling s) : ∃ l, Complete s l := by
  suffices ∀ n : Nat, ∀ t : Scene H, Settling t → weight t ≤ n → ∃ l, Complete t l from
    this _ s a le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t b c
    by_cases m : Quiet t
    · exact ⟨[],trivial,m⟩
    obtain ⟨f,g⟩ := nonempty_iff_ne_empty.mpr m
    have h := ready_iff.mpr g
    have k := (b.step_law h).2
    obtain ⟨l,o,q⟩ := ih (weight (act t f)) (by omega) _ (b.remains h) le_rfl
    exact ⟨f::l,⟨h,o⟩,q⟩

theorem Settling.outcome (a : Settling s) (h : Complete s l) :
    (sceneAfter s l).here = harvest s ∧ l.length + (harvest s).card = weight s := by
  obtain ⟨_,u,v⟩ := a.along h.1
  have q : options (sceneAfter s l) = ∅ := h.2
  have k : (sceneAfter s l).here = harvest s := by simpa [harvest,q] using u
  refine ⟨k,?_⟩
  simp only [weight,q,card_empty,mul_zero,add_zero] at v
  rw [← k,add_comm]
  exact v

theorem Settling.reachable (a : Settling s) :
    (∃ l, Local s l ∧ p ∈ (sceneAfter s l).here) ↔ p ∈ harvest s := by
  constructor
  · rintro ⟨l,h,q⟩
    rw [← (a.along h).2.1]
    exact mem_union_left _ q
  · intro h
    obtain ⟨l,c⟩ := a.stop
    exact ⟨l,c.1,by rw [(a.outcome c).1]; exact h⟩

theorem Settling.extend (a : Settling s) (h : Local s l) :
    ∃ r, Complete s (l ++ r) := by
  induction l generalizing s with
  | nil => simpa using a.stop
  | cons f l ih =>
    obtain ⟨r,t,v⟩ := ih (a.remains h.1) h.2
    exact ⟨r,⟨h.1,t⟩,v⟩

theorem Settling.limit (a : Settling s) (h : Local s l) :
    l.length + (harvest s).card ≤ weight s ∧
      (l.length + (harvest s).card = weight s ↔ Quiet (sceneAfter s l)) := by
  obtain ⟨r,c⟩ := a.extend h
  have k := (a.outcome c).2
  rw [List.length_append] at k
  refine ⟨by omega,?_,fun q => (a.outcome ⟨h,q⟩).2⟩
  intro t
  have v : r = [] := List.length_eq_zero_iff.mp (by omega)
  rw [v,List.append_nil] at c
  exact c.2

/-- With every call marked, no mark restricts an order even with
the structural trigger. -/
theorem kin_all (h : Ready s e) : respond s s.calls e = (act s e).calls := by
  rw [respond,dispatch,act,if_pos h.2,if_pos h.2]
  simp only [if_pos h.1]
  split
  · simp only [cut,remove,kinLoss]
    rw [union_eq_left.mpr]
    exact (filter_subset _ _).trans subset_union_left
  · rfl

def Responding (s : Scene H) (b : Marks H) : Script H → Prop
  | [] => True
  | f::r => Lit s b f ∧ Responding (act s f) (respond s b f) r

theorem every_response (s : Scene H) (l : Script H) :
    Responding s s.calls l ↔ Local s l ∧ kinAfter s s.calls l = (sceneAfter s l).calls := by
  induction l generalizing s with
  | nil => exact iff_of_true trivial ⟨trivial,rfl⟩
  | cons f l ih =>
    rw [Responding,Local,kinAfter,sceneAfter]
    constructor
    · rintro ⟨⟨b,_⟩,t⟩
      rw [kin_all b] at t ⊢
      obtain ⟨m,k⟩ := (ih _).mp t
      exact ⟨⟨b,m⟩,k⟩
    · rintro ⟨⟨b,t⟩,m⟩
      rw [kin_all b] at m ⊢
      exact ⟨⟨b,b.1⟩,(ih _).mpr ⟨t,m⟩⟩

theorem all_respond (h : Local s l) : Responding s s.calls l := by
  induction l generalizing s with
  | nil => trivial
  | cons f l ih =>
    rw [Responding,kin_all h.1]
    exact ⟨⟨h.1,h.1.1⟩,ih h.2⟩

end Composite.Ties
