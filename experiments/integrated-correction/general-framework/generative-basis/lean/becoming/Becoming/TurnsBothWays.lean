import Becoming.RunTurns

/-!
# Strict reversal and a turn after a fall

On the finite band from zero through hi, a strict reversal has no room to skip a level:
the images of the x steps below x and the hi − x steps above it must fit in the same band.
Each band level and its image therefore sum to hi (`StrictReversal.reflection`).
Two steps return to the start (`involution`), and `orbit_even_odd` gives the value at
each parity. From a nonfixed band level the run moves every step (`alternates`). The
band has at most one fixed level (`fixed_unique`), which each moving pair straddles
if it exists (`crosses_fixed`).
`three_levels` gives the example on 0, 1 and 2.

Applying the general turn theorem to the opposite order identifies the falling pair
(`FallThenRise.names_levels`) and, under a standing draw, the smaller remainder that
receives more (`FallThenRise.regime_overcompensates`).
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

include keeps in
/-- From any band start, even times give the start and odd times its image. -/
theorem orbit_even_odd {x : Nat} (hx : x ≤ hi) (k : Nat) :
    Law.orbit g x (2*k) = x ∧ Law.orbit g x (2*k+1) = g x := by
  have even := Law.orbit_mul (next := g) (s := x) (p := 2) (involution reverse keeps hx) k
  exact ⟨even, congrArg g even⟩

omit reverse in
/-- Reflection on 0,1,2 fixes 1 and alternates between 0 and 2 at every even/odd pair. -/
theorem three_levels :
    let g := fun x : Nat => 2-x
    (∀ a b, a < b → b ≤ 2 → g b < g a) ∧ (∀ x, x ≤ 2 → g x ≤ 2) ∧
    g 1 = 1 ∧ ∀ k, Law.orbit g 0 (2*k) = 0 ∧ Law.orbit g 0 (2*k+1) = 2 := by
  intro g
  have rev (a b : Nat) (lt : a < b) (top : b ≤ 2) : g b < g a :=
    CoreHelpers.sub_lt_sub_of_lt lt top
  have band (x : Nat) (_ : x ≤ 2) : g x ≤ 2 := Nat.sub_le _ x
  exact ⟨rev, band, rfl, orbit_even_odd rev band (Nat.zero_le 2)⟩

end StrictReversal

namespace FallThenRise

/-- If the first step is nonincreasing and step n rises, some earlier consecutive
levels fall strictly and their images rise strictly. -/
theorem names_levels {g : Nat → Nat} {x n : Nat} (start : g x ≤ x)
    (rises : Law.orbit g x n < Law.orbit g x (n+1)) :
    ∃ k, k < n ∧ Law.orbit g x (k+1) < Law.orbit g x k ∧
      g (Law.orbit g x k) < g (Law.orbit g x (k+1)) := by
  obtain ⟨k, before, down, broken⟩ := RunTurns.turns_where_order_breaks
    (rel := fun a b : Nat => b ≤ a) (g := g) (fun a b => Nat.decLe b a)
    start (Nat.not_le_of_gt rises)
  have back := Nat.lt_of_not_le broken
  exact ⟨k, before, Nat.lt_of_le_of_ne down (fun eq => Nat.ne_of_lt back (congrArg g eq.symm)), back⟩

/-- Under a standing draw, a rise after a nonincreasing first step identifies an
earlier falling pair at which the smaller remainder receives strictly more. -/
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

end TurnsBothWays
end Becoming
