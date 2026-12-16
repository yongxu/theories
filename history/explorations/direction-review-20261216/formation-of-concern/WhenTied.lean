import WhatWouldBeLost

/- Remove uniqueness. Just these two feasible edits can still force a
    precise *indifference* without excluding every fixed valuation. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates
open Inquiry

variable {W X : Type} [DecidableEq X] {p q : Plan X} {x : X} {t : Test W X}
  {s : W} {used : List X} {d : Nat → Nat} {u : Option X → Nat}

def amongBest (d : Nat → Nat) (u : Option X → Nat)
    (t : Test W X) (s : W) (used : List X) (p : Plan X) :=
  ∀ q : Plan X, q.length = p.length → legal t s used q → total d u q ≤ total d u p

private theorem swap_strict {a b t v : Nat} (ab : a < b) (tv : t < v) :
    a*v + b*t < a*t + b*v := by
  have lt : a*(v-t) < b*(v-t) :=
    Nat.mul_lt_mul_of_pos_right ab (Nat.sub_pos_of_lt tv)
  rw [Nat.mul_sub,Nat.mul_sub] at lt
  have at' := Nat.mul_le_mul_left a (Nat.le_of_lt tv)
  have bt := Nat.mul_le_mul_left b (Nat.le_of_lt tv)
  omega

theorem boundsByEdits (early : earlierBetter d) (ok : legal t s used (none::p))
    (edit : deleteAt x p q) (best : amongBest d u t s used (none::p)) :
    (legal t s used (none::q) → u none ≤ u (some x)) ∧
    (legal t s used (some x::q) → u (some x) ≤ u none) := by
  have tail := (legal_cons.mp ok).2
  obtain ⟨r,i,e,fit,pos,le,_,_,cost⟩ := omitOne u d tail edit.present
  obtain rfl := e.determined edit (lawful tail)
  have len := (length_eq fit).trans (length_eq tail).symm
  have later' : d i < d (p.length + 1) := Nat.lt_of_le_of_lt (later early le) (early _)
  constructor
  · intro can
    have hi := best (none::r) (by simp [len]) can
    rw [total,total,len] at hi
    apply Nat.le_of_not_gt
    intro smaller
    have positive : 0 < d i :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) (early 0)) (later early pos)
    have := Nat.mul_lt_mul_of_pos_left smaller positive
    omega
  · intro can
    have hi := best (some x::r) (by simp [len]) can
    rw [total,total,len] at hi
    apply Nat.le_of_not_gt
    intro bigger
    have := swap_strict later' bigger
    omega

theorem tied (early : earlierBetter d) (ok : legal t s used (none::p))
    (edit : deleteAt x p q) (best : amongBest d u t s used (none::p))
    (drop : legal t s used (none::q)) (move : legal t s used (some x::q)) :
    u (some x) = u none := by
  obtain ⟨lo,hi⟩ := boundsByEdits early ok edit best
  exact Nat.le_antisymm (hi move) (lo drop)

/-- The weak-optimality class itself can never be rejected without extra
    restrictions on values. This works across all environments and logs. -/
theorem constantBest (d : Nat → Nat) (t : Test W X) (s : W)
    (used : List X) (p : Plan X) : amongBest d (fun _ => 0) t s used p := by
  have zero (q : Plan X) : total d (fun _ => 0) q = 0 := by
    induction q <;> simp_all [total]
  intro q _ _
  rw [zero,zero]; exact Nat.zero_le _

#print axioms boundsByEdits
#print axioms tied
#print axioms constantBest
end OrbitAudit.Stock.Dates
