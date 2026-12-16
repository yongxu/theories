import Fate

namespace Contact.Square.Six
open Three Expense

/-- Only the exact exchange z counts towards depletion. Other incident
permutations can change, but they cannot become z by passing z. -/
def keepZ (v : Op) : Op := if v = z then z else 1
def different (v : Op) := v ≠ 1 ∧ v ≠ z

def select (w : Net Op) : Net Op := ⟨w.h, fun i j => keepZ (w.v i j)⟩

theorem filtered_cell (a b : Op) (ha : a = 1 ∨ a = z) (hb : weight b ≤ 2) :
    let p := step a b
    (p.1 = 1 ∨ p.1 = z) ∧ weight p.2 ≤ 2 ∧
    (p.1,keepZ p.2) = step a (keepZ b) ∧ (different p.2 ↔ different b) := by
  rcases ha with rfl|rfl
  · simp only [step, next_h_empty]
    exact ⟨.inl trivial,hb,trivial,trivial⟩
  by_cases e : b = z
  · subst b
    have h : keepZ z = z := if_pos rfl
    have g : keepZ 1 = 1 := if_neg z_ne.symm
    have empty : weight (1 : Op) ≤ 2 := by simp [weight]
    simp [h, on_z, g, empty, different]
  · have wz : weight z = 2 := Equiv.Perm.card_support_swap (by decide : (3 : M) ≠ 4)
    have ne : carry z b ≠ z := by
      intro eq
      have k := congrArg (carry z⁻¹) eq
      rw [undo, (fixed _ _).mpr (Commute.refl _).inv_left] at k
      exact e k
    have hz := horizontal (Ne.symm e) (hb.trans wz.ge)
    rw [hz]
    refine ⟨.inr rfl, by change weight (carry z b) ≤ 2; rw [weight_invariant]; exact hb, ?_, ?_⟩
    · simp [keepZ, e, ne, step, next_v_empty]
    · simp [different, e, ne, vacuum]

variable {s t : Nat → Op} {w : Net Op}

theorem mixed (p : Region w s t) (hs : Common z s) (ht : ∀ j, weight (t j) ≤ 2) :
    select w = matched s (keepZ ∘ t) ∧ ∀ i j, different (w.v i j) ↔ different (t j) := by
  have labels := p.closed (P := fun x => x = 1 ∨ x = z) (Q := fun x => weight x ≤ 2)
    hs ht (fun a b ha hb => ⟨(filtered_cell a b ha hb).1, (filtered_cell a b ha hb).2.1⟩)
  have step_eq (i j : Nat) :
      out (select w) i j = step (w.h i j) (keepZ (w.v i j)) ∧
      (different (w.v (i+1) j) ↔ different (w.v i j)) := by
    have e := (filtered_cell _ _ (labels i j).1 (labels i j).2).2.2
    rw [← p.law] at e
    exact e
  have reg : Region (select w) s (keepZ ∘ t) :=
    ⟨p.south, fun j => congrArg keepZ (p.west j), fun i j => (step_eq i j).1⟩
  have common : Common z (keepZ ∘ t) := by
    intro j
    simp only [Function.comp_apply, keepZ]
    split <;> simp
  refine ⟨(matched_iff (by decide) (by decide) z_ne hs common).mp
    (bridge reg hs common), fun i j => ?_⟩
  induction i with
  | zero => rw [p.west]
  | succ i ih => exact (step_eq i j).2.trans ih

/-- Arbitrary later mixtures of the identity and *all* two-mode exchanges.
A foreign exchange sees exactly the columns that have not yet been exhausted. -/
theorem mixed_meet (p : Region w s t) (hs : Common z s) (ht : ∀ j, weight (t j) ≤ 2)
    (i j : Nat) :
    Meet w i j ↔ s i ≠ 1 ∧ t j ≠ 1 ∧ before (keepZ ∘ t) j ≤ before s i ∧
      (t j = z → before s i ≤ before (keepZ ∘ t) j) := by
  obtain ⟨f, d⟩ := mixed p hs ht
  have h := congrArg (fun u : Net Op => u.h i j) f
  have g := congrArg (fun u : Net Op => u.v i j) f
  change w.h i j = survivor s (keepZ ∘ t) i j at h
  change keepZ (w.v i j) = survivor (keepZ ∘ t) s j i at g
  have c := d i j
  rw [Meet, h]
  simp only [survivor, Function.comp_apply, keepZ, different] at g c ⊢
  have := z_ne
  split_ifs at g ⊢ <;> grind

end Contact.Square.Six
