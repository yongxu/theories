import Linked

/-!
A price bound without assuming periodic inputs or even eventual coverage.
After the first four visits each region has seen two different alternatives.
There is room for at most one further expansion of each of the first two
regions and two expansions of the third. Includes every finite prefix.
-/
namespace Changing

open Linked

inductive Bills : Nat → Nat → Nat → Nat → List Bill → Prop where
  | nil : Bills a b c r []
  | hitA : p ≤ 17 → Bills a b c 1 xs → Bills a b c 0 ((p,8) :: xs)
  | hitB : p ≤ 17 → Bills a b c 2 xs → Bills a b c 1 ((p,8) :: xs)
  | hitC : p ≤ 18 → Bills a b c 0 xs → Bills a b c 2 ((p,8) :: xs)
  | missA : Bills a b c 1 xs → Bills (a+1) b c 0 ((29,8) :: xs)
  | missB : Bills a b c 2 xs → Bills a (b+1) c 1 ((28,8) :: xs)
  | missC : Bills a b c 0 xs → Bills a b (c+1) 2 ((27,8) :: xs)

/-- The first two phases each save at least one on a hit. We can
    count these savings before the final unseen alternative of C. -/
def reserve (a b c r : Nat) :=
  18 + 12*a + 11*b + 7*c + (if c = 0 then 0 else r)

theorem bound (h : Bills a b c r xs) : need 26 18 xs ≤ reserve a b c r := by
  induction h <;> simp only [need, reserve] at * <;> split <;> (try simp_all) <;> omega

def opening : List Bill := [(50,5), (28,6), (27,7), (26,8)]

/-- Actual receipts are too late for the initial payments. -/
theorem enough (h : Bills 1 1 2 0 xs) :
    ∃ z, Run 26 (opening ++ xs) 108 z ∧ 18 ≤ z := by
  apply (needIff _ _ _ _).mpr
  have t : need 26 18 xs ≤ 55 := bound h
  simp only [opening, List.cons_append, List.nil_append, need]
  omega

def early : List Bill := [(29,8), (28,8), (27,8), (17,8), (17,8), (27,8)]

theorem sharp :
    Bills 1 1 2 0 early ∧ need 26 0 (opening ++ early) = 108 :=
  ⟨.missA (.missB (.missC (.hitA (Nat.le_refl _) (.hitB (Nat.le_refl _)
    (.missC .nil))))), rfl⟩

#print axioms bound
#print axioms enough
#print axioms sharp

end Changing
