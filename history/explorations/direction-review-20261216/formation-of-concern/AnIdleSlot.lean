import TakingEarlier

/- No supplier, inventory or distinctness assumption in this module.
   Compare date-weighted sums with always waiting. A plan might include
   costly actions. Only its *suffixes as a whole* must beat staying idle. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Clock

variable {X : Type} {p q : Plan X} {d : Nat → Nat} {u : Option X → Nat}

def gain (d : Nat → Nat) (u : Option X → Nat) : Plan X → Int
  | [] => 0
  | a::p => (d (p.length + 1) : Int) * ((u a : Int) - u none) + gain d u p

def viable (d : Nat → Nat) (u : Option X → Nat) : Plan X → Prop
  | [] => True
  | a::p => 0 ≤ gain d u (a::p) ∧ viable d u p

def bill (d : Nat → Nat) (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => d (n+1)*w + bill d w n

theorem accounting (d : Nat → Nat) (u : Option X → Nat) (p : Plan X) :
    gain d u p = (total d u p : Int) - (bill d (u none) p.length : Int) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [gain,ih,total,List.length_cons,bill]
    simp only [Int.natCast_add,Int.natCast_mul,Int.mul_sub]
    omega

theorem better_iff (d : Nat → Nat) (u : Option X → Nat) (len : p.length = q.length) :
    total d u p < total d u q ↔ gain d u p < gain d u q := by
  rw [accounting,accounting,len]; omega

theorem zero (d : Nat → Nat) (u : Option X → Nat) (n : Nat) :
    gain d u (List.replicate n none) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,gain]; simp [ih]

def sooner (d : Nat → Nat) (n : Nat) := d (n+1)

theorem shift (d : Nat → Nat) (u : Option X → Nat) (p : Plan X) :
    gain d u (p ++ [none]) = gain (sooner d) u p := by
  induction p with
  | nil => simp [gain]
  | cons a p ih =>
    simp only [List.cons_append,gain,List.length_append,List.length_cons,List.length_nil,ih,sooner]

/-- Log-concavity uses only the positive horizons; index zero never
    earns a payoff. -/
def through (d : Nat → Nat) (n : Nat) :=
  ∀ k, 0 < k → k+2 ≤ n → d (k+2)*d k ≤ d (k+1)*d (k+1)

def logConcave (d : Nat → Nat) :=
  ∀ k, 0 < k → d (k+2)*d k ≤ d (k+1)*d (k+1)

theorem positive (early : earlierBetter d) {n : Nat} (p : 0 < n) : 0 < d n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) (early 0)) (later early p)

private theorem propagate {a b c : Nat} {v z : Int}
    (pos : 0 < c) (shape : a*c ≤ b*b)
    (nonneg : 0 ≤ v) (ih : (b : Int)*v ≤ (c : Int)*z) :
    (a : Int)*v ≤ (b : Int)*z := by
  have curve : (a : Int)*c ≤ (b : Int)*b := by
    rw [← Int.natCast_mul,← Int.natCast_mul]
    exact Int.ofNat_le.mpr shape
  have left := Int.mul_le_mul_of_nonneg_right curve nonneg
  have right := Int.mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg b)
  rw [Int.mul_comm (a : Int) c, Int.mul_assoc,Int.mul_assoc] at left
  rw [← Int.mul_assoc (b : Int) (c : Int),Int.mul_comm (b : Int) c,Int.mul_assoc] at right
  exact Int.le_of_mul_le_mul_left (Int.le_trans left right) (by omega)

/-- Moving all actions one place earlier improves the gain by at least
    the first pair's ratio. A single nonnegative *total* is insufficient:
    a large negative tail could otherwise reverse the comparison. -/
theorem shiftBound (early : earlierBetter d) (h : viable d u p)
    (curve : through d (p.length + 1)) :
    (d (p.length+1) : Int) * gain d u p ≤ (d p.length : Int) * gain (sooner d) u p := by
  induction p with
  | nil => simp [gain]
  | cons a p ih =>
    rw [viable] at h
    have tail : (d (p.length+2) : Int) * gain d u p ≤
        (d (p.length+1) : Int) * gain (sooner d) u p := by
      by_cases empty : p = []
      · subst p; simp [gain]
      have pos : 0 < p.length := List.length_pos_iff.mpr empty
      have ok : 0 ≤ gain d u p := by
        cases p with
        | nil => exact Int.le_refl _
        | cons => exact h.2.1
      apply propagate (positive early pos) (curve _ pos (Nat.le_refl _)) ok
      exact ih h.2 (fun n hn le => curve n hn (Nat.le_succ_of_le le))
    rw [List.length_cons,gain,gain,sooner,Int.mul_add,Int.mul_add]
    rw [← Int.mul_assoc,← Int.mul_assoc,Int.mul_comm (d (p.length+1+1) : Int) (d (p.length+1))]
    exact Int.add_le_add_left tail _

theorem advanceGains (early : earlierBetter d) (h : viable d u p)
    (curve : through d (p.length + 1)) (good : 0 < gain d u p) :
    gain d u (none::p) < gain d u (p ++ [none]) := by
  rw [shift,gain,Int.sub_self,Int.mul_zero,Int.zero_add]
  have hi : (d p.length : Int) < (d (p.length+1) : Int) := Int.ofNat_lt.mpr (early _)
  have lt := Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right hi good) (shiftBound early h curve)
  exact Int.lt_of_mul_lt_mul_left lt (Int.natCast_nonneg _)

#print axioms shiftBound
#print axioms advanceGains
end OrbitAudit.Stock.Dates.Clock
