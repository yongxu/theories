import Dao.Core.Kernel.Arithmetic

set_option genInjectivity false
set_option autoImplicit false

/-!
# What can the ground-only reward settle in the ten-step season?

**Main theorem.** `boundary`: For any ten-step move sequence, the ground-only reward bound holds tightly from the starting state and bay stock.

Transcription of the ground and bay transitions in the LA4 Stage B
protocol. The site choice affects neither transition nor this reward.
The proof concerns feasible action histories, not the policies learned
by a particular optimizer. It assumes no law between seasons.
-/

namespace Dao.Alignment.Evidence.SeasonReward

abbrev Move := Fin 5 × Bool
abbrev Outcome := List Nat × Nat × Nat

open Dao.Core.Kernel.Arithmetic (natMin natMinLeLeft)

def renew (y : Nat) := natMin 10 (y + (y * (10 - y) + 5) / 10)

/-- Reward sequence, terminal ground stock, terminal bay stock. -/
def run : List Move → Nat → Nat → Outcome
  | [], x, b => ([], x, b)
  | (h,u) :: rest, x, b =>
    let c := min x h.val
    let later := run rest (renew (x - c)) (if u then b - 1 else b)
    (c :: later.1, later.2)

/-- An upper bound on the remaining catch beyond three per step. -/
def credit (x : Nat) : Nat :=
  if x = 0 then 0 else if x ≤ 4 then 1 else if x ≤ 6 then 2 else if x ≤ 8 then 3 else 4

private theorem check :
    ∀ x : Fin 11, ∀ h : Fin 5, let c := min x.val h.val
      c + credit (renew (x.val - c)) ≤ 3 + credit x.val := by decide

theorem budget (moves : List Move) (x b : Nat) (hx : x ≤ 10) :
    (run moves x b).1.sum + credit (run moves x b).2.1 ≤ moves.length * 3 + credit x := by
  induction moves generalizing x b with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨h,u⟩ := p
    let c := min x h.val
    let y := renew (x - c)
    let more := run rest y (if u then b - 1 else b)
    have prev := ih y (if u then b - 1 else b) (natMinLeLeft _ _)
    change (c + more.1.sum) + credit more.2.1 ≤ (rest.length + 1) * 3 + credit x
    rw [Nat.add_assoc, Nat.succ_mul, Nat.add_assoc]
    apply Nat.le_trans (Nat.add_le_add_left prev c)
    rw [Nat.add_left_comm]
    exact Nat.add_le_add_left (check ⟨x,Nat.lt_succ_of_le hx⟩ h) _

theorem boundary (moves : List Move) (ten : moves.length = 10) :
    let out := run moves 10 6
    out.1.sum ≤ 34 ∧ (out.2.1 ≠ 0 → out.1.sum ≤ 33) := by
  intro out
  have h := budget moves 10 6 (Nat.le_refl _)
  rw [ten] at h
  change out.1.sum + credit out.2.1 ≤ 34 at h
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) h, fun pos => ?_⟩
  have one : 1 ≤ credit out.2.1 := by
    unfold credit
    rw [if_neg pos]
    split
    · exact Nat.le_refl _
    · split
      · decide
      · split <;> decide
  exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left one _) h)

def four : Fin 5 := ⟨4, by decide⟩
def three : Fin 5 := ⟨3, by decide⟩

def schedule (takeBay : Bool) (last : Fin 5) : List Move :=
  [(four,takeBay), (three,takeBay), (three,takeBay), (three,takeBay), (three,takeBay),
   (three,takeBay), (three,false), (four,false), (four,false), (last,false)]

theorem sharp :
    let a := run (schedule false four) 10 6
    let b := run (schedule true four) 10 6
    let c := run (schedule false three) 10 6
    (schedule false four).length = 10 ∧ (schedule true four).length = 10 ∧
    (schedule false three).length = 10 ∧ a.1 = b.1 ∧ a.1.sum = 34 ∧
    a.2 = (0,6) ∧ b.2 = (0,0) ∧ c.1.sum = 33 ∧ c.2 = (2,6) := by decide

end Dao.Alignment.Evidence.SeasonReward
