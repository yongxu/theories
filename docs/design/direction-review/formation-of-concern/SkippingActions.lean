import Mathlib.Data.Finset.Basic

/-! When may the same subsequence replace a plan under an entire
family of alternative laws? No groups, inverses, finiteness of the
state space or decidability of the comparison are used in the criterion. -/
set_option autoImplicit false
namespace Concern.Arrangements
universe u v w r
variable {S : Type u} {T : Type v} {A : Type w} {I : Type r}

def follow (F : S → A → S) (s : S) : List A → S
  | [] => s
  | a :: l => follow F (F s a) l

/-- The retained actions have to work unchanged under every rival law.
The laws also have to agree on the resulting state. This is a guarantee
from *every related pair*, not a necessity from just one starting point. -/
theorem sublist_iff (R : S → T → Prop) (F : S → A → S) (G : I → T → A → T) :
    (∀ s t, R s t → ∀ l : List A, ∃ k : List A, k.Sublist l ∧
      ∃ z, R (follow F s l) z ∧ ∀ i, follow (G i) t k = z) ↔
    (∀ s t, R s t → ∀ a, R (F s a) t ∨
      ∃ z, R (F s a) z ∧ ∀ i, G i t a = z) := by
  constructor
  · intro sim s t st a
    obtain ⟨k, sub, z, sz, all⟩ := sim s t st [a]
    cases sub with
    | cons _ h =>
      cases h
      by_cases e : Nonempty I
      · obtain ⟨i⟩ := e
        have atT : t = z := all i
        exact Or.inl (atT.symm ▸ (show R (F s a) z from sz))
      · exact Or.inr ⟨z, sz, fun i => (e ⟨i⟩).elim⟩
    | cons_cons _ h =>
      cases h
      exact Or.inr ⟨z, sz, all⟩
  · intro step s t st l
    induction l generalizing s t with
    | nil => exact ⟨[], .slnil, t, st, fun _ => rfl⟩
    | cons a l ih =>
      rcases step s t st a with skip | ⟨y, next, agree⟩
      · obtain ⟨k, sub, z, sz, all⟩ := ih (F s a) t skip
        exact ⟨k, .cons _ sub, z, sz, all⟩
      · obtain ⟨k, sub, z, sz, all⟩ := ih (F s a) y next
        exact ⟨a :: k, .cons_cons _ sub, z, sz, fun i => by rw [follow, agree i, all i]⟩

open Finset
variable {X : Type u} [DecidableEq X]

/-- The only possible new item is the product of an enabled action.
On a first production all current items remain. A duplicate is allowed
to remove arbitrarily many items, including the inputs. -/
structure Production (can : Finset X → A → Prop) (out : A → X)
    (F : Finset X → A → Finset X) : Prop where
  source : ∀ s a x, x ∈ F s a → x ∉ s → can s a ∧ x = out a
  fresh : ∀ s a, can s a → out a ∉ s → F s a = insert (out a) s

/-- All the alternatives admit a common sublist that covers the
original result; they even agree on its final stock. -/
theorem commonBirths {can : Finset X → A → Prop} {out : A → X}
    {F : Finset X → A → Finset X} (hF : Production can out F)
    (more : ∀ s t : Finset X, s ⊆ t → ∀ a, can s a → can t a)
    {G : I → Finset X → A → Finset X} (hG : ∀ i, Production can out (G i))
    {s t : Finset X} (st : s ⊆ t) (l : List A) :
    ∃ k : List A, k.Sublist l ∧ ∃ z, follow F s l ⊆ z ∧ ∀ i, follow (G i) t k = z := by
  refine (sublist_iff (fun x y : Finset X => x ⊆ y) F G).mpr ?_ s t st l
  intro p q sub a
  by_cases h : F p a ⊆ q
  · exact Or.inl h
  obtain ⟨x, here, absent⟩ := not_subset.mp h
  obtain ⟨enabled, rfl⟩ := hF.source _ _ _ here (fun m => absent (sub m))
  refine Or.inr ⟨insert (out a) q, ?_, fun i =>
    (hG i).fresh _ _ (more p q sub a enabled) absent⟩
  rw [hF.fresh _ _ enabled (fun m => absent (sub m))]
  exact insert_subset_insert _ sub

/-- Upward objectives at a deadline, known initial material, no obligation
to execute discarded actions. One common script works for all the rivals. -/
theorem sameBudget {can : Finset X → A → Prop} {out : A → X}
    {F : Finset X → A → Finset X} (hF : Production can out F)
    (more : ∀ s t : Finset X, s ⊆ t → ∀ a, can s a → can t a)
    {G : I → Finset X → A → Finset X} (hG : ∀ i, Production can out (G i))
    (goal : Finset X → Prop) (up : ∀ s t, s ⊆ t → goal s → goal t)
    (s : Finset X) (n : ℕ) (ok : ∃ l, l.length ≤ n ∧ goal (follow F s l)) :
    ∃ k : List A, k.length ≤ n ∧ ∀ i, goal (follow (G i) s k) := by
  obtain ⟨l,hl,h⟩ := ok
  obtain ⟨k,sub,z,cover,all⟩ := commonBirths hF more hG (Subset.refl s) l
  refine ⟨k,sub.length_le.trans hl,fun i => ?_⟩
  rw [all i]
  exact up _ _ cover h

end Concern.Arrangements
