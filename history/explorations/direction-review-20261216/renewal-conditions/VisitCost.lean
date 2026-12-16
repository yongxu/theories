import VisitField

/-!
# Price the actual movement of a lit site

A command swapping two lit sites (or two dark sites) does not move a
light in this accounting. No relative energy price is assumed between
making a measurement, issuing an order, moving and reactivation.
-/
namespace ReturnFuel.Rebuild.Fault.Front

open Dao.Core.LocalRegeneration

def relocated (hold : Bool) (n : Nat) (s : State) : Bool :=
  (order hold n s).turn && (s (-10) != s (-8))

def moves (hold : Bool) : List Nat :=
  if hold then [1,4,5] else [1,4,8,9,10]

theorem pays (hold here : Bool) (n : Nat) :
    relocated hold n (path hold here n).field = (moves hold).contains n := by
  cases hold
  · by_cases e : n ≤ 15
    · rw [fast _ _ e]
      have ok : ∀ h : Bool, ∀ i : Fin 16,
          relocated false i.val (rapid h i.val).field = (moves false).contains i.val := by
        decide +kernel
      exact ok here ⟨n,by omega⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 15 ≤ n)
    have on (j : Int) (lo : -10 ≤ j) (hi : j ≤ -8) :
        (path false here (15+d)).field j = true := by
      rw [front]
      unfold tip
      split <;> omega
    have no : (moves false).contains (15+d) = false := by
      apply Bool.eq_false_iff.mpr
      simp [moves]
      omega
    rw [relocated,on (-10) (by decide) (by decide),on (-8) (by decide) (by decide),no]
    exact Bool.and_false _
  · by_cases e : 7 ≤ n
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
      have no : (moves true).contains (7+d) = false := by
        apply Bool.eq_false_iff.mpr
        simp [moves]
        omega
      rw [no,heldPhase,relocated,order,if_neg (by omega)]
      cases here <;> cases clock true d <;> rfl
    rcases (show n ≤ 4 ∨ n = 5 ∨ n = 6 by omega) with l|rfl|rfl
    · rw [opened _ _ _ l]
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
        cases here <;> rfl
    · rw [(waitThenTake here).1]; cases here <;> rfl
    · rw [(waitThenTake here).2.1]; cases here <;> rfl

theorem counts :
    (moves true).Nodup ∧ (moves true).length = 3 ∧
    (moves false).Nodup ∧ (moves false).length = 5 := by decide

#print axioms pays
#print axioms counts

end ReturnFuel.Rebuild.Fault.Front
