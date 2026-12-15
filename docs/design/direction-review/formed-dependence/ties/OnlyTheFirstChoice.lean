import CanWait

/-! No scheduler is supplied. Every finite prefix extends, no prefix
outlives the bound, and every terminal continuation has the same
inventory. A statement about not reaching a given participant even
temporarily needs the subset assertion as well. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H} {t : Later H}
  {m : State H} {l : Script H} {n : Nat}

def Finishes (s : Scene H) (n : Nat) (m : State H) :=
  ∀ l, Local s l → (sceneAfter s l).here ⊆ m ∧
    ∃ r, Complete s (l ++ r) ∧ (l ++ r).length = n ∧ (sceneAfter s (l ++ r)).here = m

theorem Finishes.maximal (a : Finishes s n m) (h : Complete s l) :
    l.length = n ∧ (sceneAfter s l).here = m := by
  obtain ⟨sub,r,k,y,t⟩ := a l h.1
  have go : ∀ z w : Script H, Local s (z ++ w) → Local (sceneAfter s z) w := by
    clear a h k y t sub
    intro z
    induction z generalizing s with
    | nil => exact fun _ b => b
    | cons f z ih => exact fun w b => ih (s := act s f) w b.2
  cases r with
  | nil => simpa using And.intro y t
  | cons f r =>
    have b := ready_iff.mp (go _ _ k.1).1
    rw [show options (sceneAfter s l) = ∅ from h.2] at b
    exact (notMem_empty _ b).elim

theorem Finishes.bound (a : Finishes s n m) (h : Local s l) :
    l.length ≤ n ∧ (Quiet (sceneAfter s l) ↔ l.length = n) := by
  obtain ⟨_,r,k,y,_⟩ := a l h
  rw [List.length_append] at y
  refine ⟨by omega,fun q => (a.maximal ⟨h,q⟩).1,?_⟩
  intro b
  have g : r = [] := List.length_eq_zero_iff.mp (by omega)
  rw [g,List.append_nil] at k
  exact k.2

theorem Finishes.reachable (a : Finishes s n m) (p : H) :
    (∃ l, Local s l ∧ p ∈ (sceneAfter s l).here) ↔ p ∈ m := by
  constructor
  · rintro ⟨l,h,g⟩
    exact (a l h).1 g
  · intro b
    obtain ⟨_,r,k,_,t⟩ := a [] trivial
    exact ⟨_ ,k.1,t.symm ▸ b⟩

theorem Settling.finishes (a : Settling s) (w : n + (harvest s).card = weight s) :
    Finishes s n (harvest s) := by
  intro l h
  obtain ⟨r,c⟩ := a.extend h
  obtain ⟨b,t⟩ := a.outcome c
  refine ⟨?_,r,c,by omega,b⟩
  rw [← (a.along h).2.1]
  exact subset_union_left

/-- A different branch may have fired first. No upper bound
on the delay is assumed here. -/
theorem Pending.finishes (a : Pending s e t)
    (w : n + (harvest (born s e)).card = weight (born s e)) :
    Finishes s (n+1) (harvest (born s e)) := by
  intro l
  induction l generalizing s n with
  | nil =>
    intro _
    obtain ⟨_,r,c,q,v⟩ := a.2.2.2.2.2.finishes w [] trivial
    refine ⟨?_,e::r,⟨⟨a.1,?_⟩,?_⟩,?_,?_⟩
    · exact (subset_insert _ _).trans subset_union_left
    · rw [a.early]; exact c.1
    · change Quiet (sceneAfter (act s e) r)
      rw [a.early]; exact c.2
    · exact congrArg Nat.succ q
    · change (sceneAfter (act s e) r).here = _
      rw [a.early]; exact v
  | cons f l ih =>
    intro h
    by_cases p : f = e
    · subst f
      have u : Local (born s e) l := a.early ▸ h.2
      obtain ⟨b,r,c,q,v⟩ := a.2.2.2.2.2.finishes w l u
      refine ⟨?_,r,⟨⟨h.1,?_⟩,?_⟩,congrArg Nat.succ q,?_⟩
      · rw [sceneAfter,a.early]; exact b
      · rw [a.early]; exact c.1
      · rw [List.cons_append,sceneAfter,a.early]; exact c.2
      · rw [List.cons_append,sceneAfter,a.early]; exact v
    have d := a.pass h.1 p
    have k := a.2.2.2.2.2
    have j := (a.after h.1 p).1
    obtain ⟨b,q⟩ := k.step_law j
    have y : harvest (born (act s f) e) = harvest (born s e) := by rw [a.commute h.1 p,b]
    have z : weight (born (act s f) e) = weight (act (born s e) f) := by rw [a.commute h.1 p]
    obtain ⟨_,r,_,hq,_⟩ := k.finishes w [f] ⟨j,trivial⟩
    have pos : n ≥ 1 := by rw [List.length_append,List.length_singleton] at hq; omega
    have w' : n-1 + (harvest (born (act s f) e)).card = weight (born (act s f) e) := by
      rw [z,y]; omega
    obtain ⟨sub,x,c,t₁,t₂⟩ := ih d w' h.2
    rw [y] at sub t₂
    exact ⟨sub,x,⟨⟨h.1,c.1⟩,c.2⟩,by rw [List.cons_append,List.length_cons]; omega,t₂⟩

end Composite.Ties
