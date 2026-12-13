import Std

/-!
For a fixed tape of positive running floors and signed flows, with sufficient
materials, compute the exact initial reserve needed. Tolls precede the floor.
This file makes no claim about the floating point generator or the world.
-/
namespace PaidConcepts

structure Bill where
  floor : Int
  positive : 0 < floor
  flow : Int
  delivery : Bool
  review : Bool

def Bill.toll (b : Bill) (fee : Nat) : Int :=
  (if b.delivery then (fee : Int) else 0) + (if b.review then 36000 else 0)

def survives (cap fee : Nat) : List Bill → Int → Prop
  | [], _ => True
  | b :: tail, r =>
    b.toll fee + b.floor ≤ r ∧
    survives cap fee tail (min (cap : Int) (max 0 (r - b.toll fee + b.flow)))

def required (cap fee : Nat) : List Bill → Option Int
  | [] => some 0
  | b :: tail =>
    match required cap fee tail with
    | none => none
    | some n =>
      if (cap : Int) < n then none
      else some (b.toll fee + max b.floor (if n > 0 then n - b.flow else 0))

theorem exact (cap fee : Nat) (bills : List Bill) (r : Int) (hr : 0 ≤ r) :
    survives cap fee bills r ↔ ∃ m, required cap fee bills = some m ∧ m ≤ r := by
  induction bills generalizing r with
  | nil => simp [survives, required, hr]
  | cons b tail ih =>
    have hf := b.positive
    rw [survives, ih _ (by omega), required]
    cases h : required cap fee tail with
    | none => simp
    | some n =>
      by_cases hcap : (cap : Int) < n
      · simp [hcap]
        omega
      · simp [hcap]
        split <;> omega

theorem cheaper (cap lo hi : Nat) (price : lo ≤ hi) (bills : List Bill) (r s : Int)
    (funds : r ≤ s) (ok : survives cap hi bills r) : survives cap lo bills s := by
  induction bills generalizing r s with
  | nil => trivial
  | cons b tail ih =>
    have ht : b.toll lo ≤ b.toll hi := by
      unfold Bill.toll
      split <;> omega
    rw [survives] at ok ⊢
    exact ⟨by omega, ih _ _ (by omega) ok.2⟩

/-- Two neighboring prices suffice, even if the gate closes before either transfer. -/
theorem boundary (cap k : Nat) (bills : List Bill) (r : Int)
    (yes : survives cap k bills r) (no : ¬survives cap (k+1) bills r) (p : Nat) :
    survives cap p bills r ↔ p ≤ k := by
  constructor
  · intro h
    by_cases hp : p ≤ k
    · exact hp
    · exact False.elim (no (cheaper cap (k+1) p (by omega) bills r r (by omega) h))
  · intro h
    exact cheaper cap p k h bills r r (by omega) yes

theorem impossible (cap : Nat) (bills : List Bill) (r : Int)
    (no : ¬survives cap 0 bills r) (p : Nat) : ¬survives cap p bills r := by
  intro hp
  exact no (cheaper cap 0 p (Nat.zero_le _) bills r r (by omega) hp)

end PaidConcepts
