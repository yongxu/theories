import Becoming.Optimum

/-!
# A perfect profile for position in the two-drawer Stopping example

The first drawer draws everything. The second leaves at most one unit at the first
step to stop the first drawer's next draw of two. At the last step both draw everything.
`profile_perfect` proves this rule is perfect for position. By its definition the
second drawer leaves exactly one from every positive first offer (`keeps_one`).
-/

namespace Becoming
namespace PerfectStopping

open Optimum.InTurn

/-- The amount left: the second drawer keeps one if possible at the first step. -/
def profile (d t a : Nat) : Nat :=
  if d = 1 then
    if t = 0 then min 1 a else 0
  else 0

theorem keeps_one {a : Nat} (available : 0 < a) : profile 1 0 a = 1 := by
  cases a with
  | zero => exact False.elim (Nat.lt_irrefl 0 available)
  | succ a => rfl

/-- At either step and for either drawer, no feasible unilateral change improves position. -/
theorem profile_perfect : PerfectPosition stopping profile 2 2 := by
  have leaves : ∀ d t a, profile d t a ≤ a := by
    intro d t a
    unfold profile
    split
    · split
      · cases a with
        | zero => exact Nat.zero_le _
        | succ a => exact Nat.succ_le_succ (Nat.zero_le _)
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  refine ⟨leaves, ?_⟩
  intro t j horizon d hd a b feasible
  have stage : (t = 1 ∧ j = 0) ∨ (t = 0 ∧ j = 1) := by
    have sum : t+j = 1 := Nat.succ.inj horizon
    cases j with
    | zero => exact .inl ⟨sum, rfl⟩
    | succ j =>
      have zero := Nat.succ.inj sum
      exact .inr ⟨Nat.eq_zero_of_le_zero (zero ▸ Nat.le_add_right t j),
        congrArg Nat.succ (Nat.eq_zero_of_le_zero (zero ▸ Nat.le_add_left j t))⟩
  have drawer : d = 0 ∨ d = 1 := (le_succ_cases (Nat.le_of_lt_succ hd)).imp_left Nat.eq_zero_of_le_zero
  have compare (u v : Nat) (le : u ≤ v) : 2*u + v ≤ 2*v + u := by
    rw [Naturals.two_mul, Naturals.two_mul, Nat.add_right_comm u u v, Nat.add_right_comm v v u,
      Nat.add_comm u v]
    exact Nat.add_le_add_left le _
  rcases stage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- With no future draw, drawing everything is best whatever passes the remaining drawer.
    have none : profile d 1 a = 0 := by rcases drawer with rfl | rfl <;> rfl
    rw [none]
    change 2*(a-b+0) + (a - pass profile 1 (d+1) (2-(d+1)) 0 + 0) ≤
      2*(a+0) + (a - pass profile 1 (d+1) (2-(d+1)) b + 0)
    rw [pass_zero leaves, Nat.sub_zero]
    exact position_nothing_best (by decide) feasible (pass_le leaves _ _ _ _) (Nat.le_refl 0)
  · rcases drawer with rfl | rfl
    · -- A positive amount passed by the first drawer stops its own next draw of two.
      cases b with
      | zero => exact Nat.le_refl _
      | succ b =>
        cases a with
        | zero => exact False.elim (Nat.not_succ_le_zero _ feasible)
        | succ a =>
          change 2*((a+1)-(b+1)) + ((a+1)+2) ≤ 2*((a+1)+2) + a
          rw [Nat.succ_sub_succ]
          exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.sub_le a b)) _)
            (compare a (a+3) (Nat.le_add_right a 3))
    · -- For the second drawer, any positive amount stops the next draw. One suffices.
      cases a with
      | zero => have e := Nat.eq_zero_of_le_zero feasible; subst b; exact Nat.le_refl _
      | succ a =>
        cases b with
        | zero =>
          change 2*(a+1) + a ≤ 2*a + ((a+1)+2)
          rw [Nat.mul_succ, Nat.add_right_comm (2*a) 2 a, Nat.add_assoc]
          exact Nat.add_le_add_left (Nat.le_succ (a+2)) _
        | succ b =>
          change 2*((a+1)-(b+1)) + a ≤ 2*a + ((a+1)-(b+1))
          rw [Nat.succ_sub_succ]
          exact compare (a-b) a (Nat.sub_le a b)

end PerfectStopping
end Becoming
