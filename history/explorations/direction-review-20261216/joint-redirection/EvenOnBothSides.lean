import ARecordSharedByTwo

/-! On the middle law, disjoint offers must visit each pair an even number of times if the other two laws both return the stock. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

namespace Necessity

def separate (r : Trio) : List Slot → Prop
  | [] => True
  | s::p => ¬(s.first r ∧ s.other r) ∧ separate (act hold r (choose s r)) p

def number (m : Move) (r : Trio) : List Slot → ℕ
  | [] => 0
  | s::p => number m (act hold r (choose s r)) p + if choose s r = m then 1 else 0

theorem atMost (r : Trio) (p : List Slot) :
    number .first r p + number .other r p ≤ p.length := by
  induction p generalizing r with
  | nil => exact Nat.le_refl _
  | cons s p ih =>
    have v := ih (act hold r (choose s r))
    rw [number,number,List.length_cons]
    have delta : (if choose s r = .first then 1 else 0) +
        (if choose s r = .other then 1 else 0) ≤ 1 := by
      cases choose s r <;> decide
    omega

theorem equalPriority {s : Slot} {r : Trio} (h : ¬(s.first r ∧ s.other r)) :
    pick false s r = choose s r := by
  rw [priority,select]
  cases h₁ : s.first r <;> cases h₂ : s.other r <;>
    simp_all

theorem fromD {l r : Trio} (h : Face l r) (p : List Slot)
    (back : (finalView toggleU l (withFirst p)).far.isSome) :
    (number .first r p) % 2 = if l.far.isSome then 0 else 1 := by
  induction p generalizing l r with
  | nil =>
    change l.far.isSome = true at back
    rw [number,back];rfl
  | cons s p ih =>
    obtain ⟨same,eq⟩ := firstPair h s
    have recStep := ih same back
    rw [number]
    rw [eq] at recStep
    by_cases h₁ : choose s r = .first <;> cases h₂ : l.far.isSome <;>
      simp only [h₁,h₂,↓reduceIte,Bool.not_false,Bool.not_true,Bool.false_eq_true] at recStep ⊢ <;>
      omega

theorem fromU {l r : Trio} (h : Face l.other r.other) (p : List Slot)
    (ok : separate r p)
    (back : (finalView toggleD l (withOther p)).near.isSome) :
    (number .other r p) % 2 = if l.near.isSome then 0 else 1 := by
  induction p generalizing l r with
  | nil =>
    change l.near.isSome = true at back
    rw [number,back];rfl
  | cons s p ih =>
    obtain ⟨same,eq⟩ := otherPair h s
    rw [equalPriority ok.1] at same eq
    have recStep := ih same ok.2 back
    rw [number]
    rw [eq] at recStep
    by_cases h₁ : choose s r = .other <;> cases h₂ : l.near.isSome <;>
      simp only [h₁,h₂,↓reduceIte,Bool.not_false,Bool.not_true,Bool.false_eq_true] at recStep ⊢ <;>
      omega

end Necessity

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
