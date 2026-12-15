import WhatCompleteRemovalCosts

/-! There is a single preparation. Retaining any prefix allows us
to undo the rest in just one attempt per discarded product. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

theorem adding.parts (g : adding s (L ++ K)) :
    adding s L ∧ adding (run s L) K := by
  induction L generalizing s with
  | nil => exact ⟨trivial,g⟩
  | cons c L ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨on,fresh,tail⟩ := g
    obtain ⟨first,last⟩ := ih tail
    rw [run,inserted on fresh]
    exact ⟨⟨on,fresh,first⟩,last⟩

theorem endsAt.before (sub : P ⊆ s) (first : adding s L) (time : L.length ≤ n)
    (done : endsAt P (run s L) t (n-L.length) p) :
    endsAt P s t n (after L p) := by
  rw [endsAt,finish,afterPath _ _ _ time,Composite.append]
  exact ⟨(first.protect sub).app done.1,done.2⟩

def canLeave (P s : State G) (z : G) (n : ℕ) (t : State G) :=
  ∃ p, endsAt P s (insert z t) n p ∧ endsAt P (insert z s) (insert z t) n p

theorem retainLeft (sub : P ⊆ s) (first : adding s L) (out : z ∉ run s L)
    (time : L.length ≤ n) (done : cleanArrival P (run s L) z (n-L.length)) :
    canLeave P s z n (run s L) := by
  obtain ⟨p,l,r⟩ := done
  refine ⟨after L p,l.before sub first time,?_⟩
  apply endsAt.before (sub.trans (subset_insert ..)) (stillAdding first out) time
  rw [unchanged first out]
  exact r

theorem anyPrefix (sub : P ⊆ s) (grow : adding s L) (out : z ∉ run s L)
    (able : canMake (run s L) z) (fresh : ¬blockedBy P (run s L) z)
    (time : L.length + 2 ≤ n) (m : ℕ) (enough : 2*L.length+2 ≤ n+m) :
    adding s (L.take m) ∧ z ∉ run s (L.take m) ∧
      canLeave P s z n (run s (L.take m)) := by
  have split := adding.parts (L := L.take m) (K := L.drop m)
    (by rw [List.take_append_drop];exact grow : adding s (L.take m ++ L.drop m))
  have eq : run (run s (L.take m)) (L.drop m) = run s L := by
    rw [← Composite.append,List.take_append_drop]
  have avoid : z ∉ run s (L.take m) := fun h =>
    out (eq ▸ (sizeOf split.2).2 h)
  refine ⟨split.1,avoid,retainLeft sub split.1 avoid (by rw [List.length_take];omega) ?_⟩
  exact clearAfter (sub.trans (sizeOf split.1).2) split.2 (by rw [eq];exact out)
    (by rw [eq];exact fresh) (by rw [eq];exact able)
    (by rw [List.length_drop,List.length_take];omega)

end JointDecision.Attempts.Futures
