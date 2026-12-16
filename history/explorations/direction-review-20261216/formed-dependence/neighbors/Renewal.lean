import Rigidity

open Finset Intrinsic
namespace Alternatives.Family
variable {α : Type*} [DecidableEq α] (F : Family α)

/-- Both alternatives are available, but taking a excludes b. -/
def Conflict (s : Finset α) (a b : α) :=
  F.Allows s a ∧ F.Allows s b ∧ ¬F.ok (insert b (insert a s))

def AddsFrom (s : Finset α) (a : α) (u : F.State) := a ∉ s ∧ u.val = insert a s

theorem intrinsic (s : Finset α) (a b : α) :
    F.Conflict s a b ↔ ∃ u v, F.AddsFrom s a u ∧ F.AddsFrom s b v ∧ F.system.Neighbor u v := by
  constructor
  · rintro ⟨⟨na,p⟩,⟨nb,q⟩,n⟩
    exact ⟨⟨_,p⟩,⟨_,q⟩,⟨na,rfl⟩,⟨nb,rfl⟩,F.replace na nb p q n⟩
  · rintro ⟨u,v,⟨na,e⟩,⟨nb,f⟩,edge⟩
    refine ⟨⟨na,e ▸ u.property⟩,⟨nb,f ▸ v.property⟩,?_⟩
    obtain ⟨_,_,_,_,_,_,_,bad⟩ := (F.edge u v).mp edge
    rwa [show u.val ∪ v.val = insert b (insert a s) by
      rw [e,f]; ext; simp only [mem_union,mem_insert]; grind] at bad

theorem extend {s t : F.State} (h : F.system.Neighbor s t) {c : α}
    (p : F.Allows s.val c) (q : F.Allows t.val c) :
    F.system.Neighbor ⟨_,p.2⟩ ⟨_,q.2⟩ := by
  obtain ⟨k,a,b,na,nb,g,f,n⟩ := (F.edge _ _).mp h
  have m := p.1
  have l := q.1
  rw [g,mem_insert] at m
  rw [f,mem_insert] at l
  apply (F.edge _ _).mpr
  refine ⟨insert c k,a,b,?_,?_,?_,?_,?_⟩
  · rw [mem_insert]; grind
  · rw [mem_insert]; grind
  · change insert c s.val = _
    rw [g,insert_comm]
  · change insert c t.val = _
    rw [f,insert_comm]
  · exact fun z => n (F.down (union_subset_union (subset_insert _ _) (subset_insert _ _)) z)

/-- Stability of one-step permissions already decides preservation of
all finite continuations. The list contains only future experiments. -/
def Can (s : Finset α) : List α → Prop
  | [] => True
  | a :: more => F.Allows s a ∧ Can (insert a s) more

theorem all_tests : F.Augments ↔ ∀ s t, F.system.Neighbor s t →
    ∀ xs, (F.Can s.val xs ↔ F.Can t.val xs) := by
  rw [← F.criterion]
  constructor
  · intro st s t e xs
    induction xs generalizing s t with
    | nil => exact Iff.rfl
    | cons a xs ih =>
      rw [Can,Can]
      have z := st e a
      constructor
      · rintro ⟨p,k⟩
        exact ⟨z.mp p,(ih _ _ (F.extend e p (z.mp p))).mp k⟩
      · rintro ⟨p,k⟩
        exact ⟨z.mpr p,(ih _ _ (F.extend e (z.mpr p) p)).mpr k⟩
  · intro all s t e a
    simpa only [Can,and_true] using all s t e [a]

theorem separates {s t : F.State} (edge : F.system.Neighbor s t) {a b : α}
    (p : F.Conflict s.val a b) (q : F.Can t.val [a,b]) : ¬F.Augments := by
  intro aug
  exact p.2.2 (((F.all_tests.mp aug s t edge [a,b]).mpr q).2.1.2)

theorem no_path {s t : F.State} (ne : s ≠ t)
    (room : ∀ y, F.ok (insert y s.val)) : ¬∃ n, Walk F.system s t n := by
  rintro ⟨_,path⟩
  cases path with
  | stop => exact ne rfl
  | next h _ =>
    obtain ⟨k,a,b,_,_,g,f,bad⟩ := (F.edge _ _).mp h
    apply bad
    apply F.down _ (room b)
    rw [f,g]
    exact union_subset (subset_insert _ _) (insert_subset (mem_insert_self _ _) (subset_insert _ _ |>.trans (subset_insert _ _)))

end Alternatives.Family

namespace Alternatives
variable {α : Type*} [DecidableEq α] (w : α → Nat) (B : Nat) (cost : ∀ i, w i ≤ B)

/-- One global bound. No pair-dependent parameters. -/
def budget (w : α → Nat) (B : Nat) (cost : ∀ i, w i ≤ B) : Family α where
  ok s := (∑ i ∈ s, w i) ≤ B
  empty := by simp
  single i := by simpa using cost i
  down sub h := (sum_le_sum_of_subset sub).trans h

theorem squeeze (s : Finset α) {a b : α} (na : a ∉ s) (nb : b ∉ s) (ab : a ≠ b) :
    let m := ∑ i ∈ s, w i
    (budget w B cost).Conflict s a b ↔
      w a + m ≤ B ∧ w b + m ≤ B ∧ B < w b + (w a + m) := by
  have n : b ∉ insert a s := by simp [nb,ab.symm]
  simp only [Family.Conflict,Family.Allows,budget,na,nb,not_false_eq_true,true_and,
    sum_insert na,sum_insert nb,sum_insert n,not_le]

end Alternatives
