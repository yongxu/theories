import Changing
import Price

/-! Use PC1's exact capped-reserve semantics. The initial endowment is
separate from the capacity of the device passed to the next reader. -/
namespace Battery

open Linked PaidConcepts

/-- Positive prepayment. Also require enough to pay the handoff, even
    when the requested horizon ends on that step. There is no PC1 toll. -/
def encode (y : Nat) (x : Linked.Bill) : PaidConcepts.Bill where
  floor := max 1 ((x.1 : Int) + max 0 ((x.2 : Int) - y))
  positive := by omega
  flow := (y : Int) - x.1 - x.2
  delivery := false
  review := false

/-- The peak of *proper* suffix requirements. -/
def capacity (y : Nat) : List Linked.Bill → Nat
  | [] => 0
  | _ :: xs => max (need y 0 xs) (capacity y xs)

theorem bridge (y cap : Nat) (xs : List Linked.Bill) (pos : ∀ x ∈ xs, 0 < x.1) :
    required cap 0 (xs.map (encode y)) =
      if capacity y xs ≤ cap then some (↑(need y 0 xs)) else none := by
  induction xs with
  | nil => simp [required, capacity, need]
  | cons x xs ih =>
    obtain ⟨p,f⟩ := x
    have hp : 0 < p := pos (p,f) (by simp)
    have h := ih fun x hx => pos x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, required, h, capacity, need]
    by_cases hc : capacity y xs ≤ cap
    · rw [if_pos hc]
      by_cases ok : need y 0 xs ≤ cap
      · rw [if_pos (Nat.max_le.mpr ⟨ok, hc⟩)]
        simp [encode, PaidConcepts.Bill.toll, Nat.not_lt.mpr ok]
        split <;> omega
      · rw [if_neg (fun le => ok (Nat.max_le.mp le).1)]
        simp [Nat.lt_of_not_ge ok]
    · rw [if_neg hc, if_neg (fun le => hc (Nat.max_le.mp le).2)]

theorem paid (y cap b : Nat) (xs : List Linked.Bill) (pos : ∀ x ∈ xs, 0 < x.1) :
    survives cap 0 (xs.map (encode y)) b ↔
    need y 0 xs ≤ b ∧ capacity y xs ≤ cap := by
  rw [PaidConcepts.exact cap 0 _ _ (by omega), bridge y cap xs pos]
  by_cases h : capacity y xs ≤ cap <;> simp [h]

theorem localThreshold (cap b : Nat) :
    survives cap 0 ((Linked.prefix ++ [(17,8)]).map (encode 26)) b ↔
    96 ≤ b ∧ 67 ≤ cap :=
  paid 26 cap b _ (by simp [Linked.prefix])

theorem movingThreshold (cap b : Nat) :
    survives cap 0 ((Changing.opening ++ Changing.early).map (encode 26)) b ↔
    108 ≤ b ∧ 79 ≤ cap :=
  paid 26 cap b _ (by simp [Changing.opening, Changing.early])

#print axioms bridge
#print axioms paid
#print axioms localThreshold
#print axioms movingThreshold

end Battery
