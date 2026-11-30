import Becoming.RunTurns

/-!
# Strict reversal, a turn after a fall, and a perfect stopping profile

On the finite band from zero through hi, a strict reversal has no room to skip a level:
the images of the x steps below x and the hi − x steps above it must fit in the same band.
The general turn theorem also applies to the opposite order. In the two-drawer stopping
example, a single unit left by the second drawer prevents a later draw of two by the first.
-/

namespace Becoming
namespace TurnsBothWays

namespace StrictReversal

variable {g : Nat → Nat} {hi : Nat}
    (reverse : ∀ a b, a < b → b ≤ hi → g b < g a) (keeps : ∀ x, x ≤ hi → g x ≤ hi)

include reverse

include keeps in
/-- Each pair of reflected levels sums to the band maximum. -/
theorem reflection {x : Nat} (within : x ≤ hi) : g x + x = hi := by
  have distance (a : Nat) : ∀ k, a+k ≤ hi → g (a+k) + k ≤ g a := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.le_refl _
    | succ k ih =>
      intro top
      have drop := reverse (a+k) (a+k+1) (Nat.lt_succ_self _) top
      exact Nat.le_trans ((Nat.add_right_comm (g (a+k+1)) k 1) ▸ Nat.add_le_add_right drop k)
        (ih (Nat.le_trans (Nat.le_succ _) top))
  have upper := distance 0 x ((Nat.zero_add x).symm ▸ within)
  rw [Nat.zero_add] at upper
  obtain ⟨k, top⟩ := le_dest within
  have lower := distance x k (Nat.le_of_eq top.symm)
  have enough : k ≤ g x := Nat.le_trans (Nat.le_add_left _ _) lower
  exact Nat.le_antisymm (Nat.le_trans upper (keeps 0 (Nat.zero_le _)))
    (top ▸ Nat.le_trans (Nat.le_of_eq (Nat.add_comm x k)) (Nat.add_le_add_right enough x))

include keeps in
theorem involution {x : Nat} (within : x ≤ hi) : g (g x) = x :=
  add_right_cancel (g x) ((reflection reverse keeps (keeps x within)).trans
    ((reflection reverse keeps within).symm.trans (Nat.add_comm _ _)))

/-- Uniqueness needs only the strict order reversal. -/
theorem fixed_unique {a b : Nat} (ha : a ≤ hi) (hb : b ≤ hi)
    (fa : g a = a) (fb : g b = b) : a = b := by
  rcases Nat.lt_trichotomy a b with smaller | same | larger
  · have opposite := reverse a b smaller hb
    rw [fa, fb] at opposite
    exact False.elim (Nat.lt_asymm smaller opposite)
  · exact same
  · have opposite := reverse b a larger ha
    rw [fa, fb] at opposite
    exact False.elim (Nat.lt_asymm larger opposite)

/-- Whenever a fixed point exists, a distinct level and its image straddle it. -/
theorem crosses_fixed {x f : Nat} (hx : x ≤ hi) (hf : f ≤ hi)
    (fixed : g f = f) (apart : x ≠ f) :
    (x < f ∧ f < g x) ∨ (g x < f ∧ f < x) := by
  rcases Nat.lt_trichotomy x f with lt | eq | gt
  · exact .inl ⟨lt, fixed ▸ reverse x f lt hf⟩
  · exact False.elim (apart eq)
  · exact .inr ⟨fixed ▸ reverse f x gt hx, gt⟩

include keeps in
/-- Off a fixed point, every step moves and every second step returns, from time zero. -/
theorem alternates {x : Nat} (hx : x ≤ hi) (moves : g x ≠ x) (n : Nat) :
    Law.orbit g x (n+1) ≠ Law.orbit g x n ∧ Law.orbit g x (n+2) = Law.orbit g x n := by
  induction n with
  | zero => exact ⟨moves, involution reverse keeps hx⟩
  | succ n ih => exact ⟨fun same => ih.1 (same.symm.trans ih.2), congrArg g ih.2⟩

omit reverse in
/-- Reflection on 0,1,2 fixes 1 and alternates between 0 and 2 at every even/odd pair. -/
theorem three_levels :
    let g := fun x : Nat => 2-x
    (∀ a b, a < b → b ≤ 2 → g b < g a) ∧ (∀ x, x ≤ 2 → g x ≤ 2) ∧
    g 1 = 1 ∧ ∀ k, Law.orbit g 0 (2*k) = 0 ∧ Law.orbit g 0 (2*k+1) = 2 := by
  intro g
  refine ⟨fun _ _ => CoreHelpers.sub_lt_sub_of_lt, fun x _ => Nat.sub_le _ x, rfl, fun k => ?_⟩
  have even := Law.orbit_mul (next := g) (s := 0) (p := 2) rfl k
  exact ⟨even, congrArg g even⟩

end StrictReversal

namespace FallThenRise

theorem names_levels {g : Nat → Nat} {x n : Nat} (start : g x ≤ x)
    (rises : Law.orbit g x n < Law.orbit g x (n+1)) :
    ∃ k, k < n ∧ Law.orbit g x (k+1) < Law.orbit g x k ∧
      g (Law.orbit g x k) < g (Law.orbit g x (k+1)) := by
  obtain ⟨k, before, down, broken⟩ := RunTurns.turns_where_order_breaks
    (rel := fun a b : Nat => b ≤ a) (g := g) (fun a b => Nat.decLe b a)
    start (Nat.not_le_of_gt rises)
  have back := Nat.lt_of_not_le broken
  exact ⟨k, before, Nat.lt_of_le_of_ne down (fun eq => Nat.ne_of_lt back (congrArg g eq.symm)), back⟩

theorem regime_overcompensates {g : Nat → Nat} {H x n : Nat}
    (start : RegimeMargin.step g H x ≤ x)
    (rises : Law.orbit (RegimeMargin.step g H) x n < Law.orbit (RegimeMargin.step g H) x (n+1)) :
    let run := Law.orbit (RegimeMargin.step g H) x
    ∃ k, k < n ∧ run (k+1) < run k ∧ run (k+1)-H < run k-H ∧
      g (run k-H) < g (run (k+1)-H) := by
  intro run
  obtain ⟨k, before, down, back⟩ := names_levels start rises
  have left : run (k+1)-H ≤ run k-H := Nat.sub_le_sub_right (Nat.le_of_lt down) H
  have more : g (run k-H) < g (run (k+1)-H) :=
    Nat.lt_of_not_le fun le => Nat.not_le_of_gt back (Nat.add_le_add left le)
  exact ⟨k, before, down, Nat.lt_of_le_of_ne left (fun eq => Nat.ne_of_lt more (congrArg g eq.symm)), more⟩

end FallThenRise

namespace Stopping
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

end Stopping
end TurnsBothWays
end Becoming
