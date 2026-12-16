import UnfinishedPulse
import Mathlib.Algebra.Group.Int.Units

namespace Division.Return
variable {I K : Type} [Fintype K] {x y : Row K} {s : Stock I K} {i j : I}

theorem from_thin (h : Thin x y) (g : gain x y = 1) : Compatible x y := by
  intro k
  by_cases z : x k * y k = 0
  · rcases mul_eq_zero.mp z with e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  have e : ∑ r, x r * y r = x k * y k := by
    exact Finset.sum_eq_single k (fun l _ ne => by
      by_contra bad; exact ne (h.unique l k bad z)) (by simp)
  rw [gain,e] at g
  have a := Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp (show x k * y k = -1 by omega)
  omega

theorem inherited (h : Grown s) (ne : i ≠ j) (g : gain (s i) (s j) = 1) :
    Compatible (s i) (s j) := from_thin (h.thin ne) g

theorem components (h : Compatible x y) (k : K) :
    back x y k * forth x y k = x k * y k ∧
    back x y k * back x y k = -(x k * y k) ∧
    back x y k * total x y k = 0 := by
  rw [(compute x y k).2,(compute x y k).1]
  simp only [total,shift,one_mul]
  split
  · next e =>
    rw [show y k = -x k by omega]
    simp
  · next e =>
    have z : x k * y k = 0 := by
      rcases h k with p|p|p
      · simp [p]
      · simp [p]
      · contradiction
    simp [z]

theorem paid_back (h : Compatible x y) :
    gain (back x y) (forth x y) = gain x y ∧
    size (back x y) = gain x y ∧ gain (back x y) (total x y) = 0 := by
  simp only [gain,size,(components h _).1,(components h _).2.1,(components h _).2.2]
  simp

theorem preserved (h : Compatible x y) :
    size (back x y) + size (forth x y) = size x + size y := by
  have e : total x y = total (back x y) (forth x y) := by
    funext k
    rw [total,total,shift,shift,(compute x y k).2]; ring
  have p := defect _ _ e
  rw [(paid_back h).1] at p; omega

/-- A surviving third party cannot have held any part of a cancelled
component in a grown stock. -/
theorem untouched_mode (h : Grown s) {a : I} (ai : a ≠ i) (aj : a ≠ j) :
    gain (s a) (back (s i) (s j)) = 0 := by
  unfold gain
  rw [Finset.sum_eq_zero,neg_zero]
  intro k _
  rw [(compute _ _ k).1]
  split
  · next e =>
    have p := (h.thin ai).sign k
    have q := (h.thin aj).sign k
    rw [show s j k = -s i k by omega,mul_neg] at q
    omega
  · exact mul_zero _

theorem to_receiver (u : Row K) (off : gain u (back x y) = 0) :
    gain u (forth x y) = gain u x + gain u y := by
  have e : forth x y = shift (total x y) (-1) (back x y) := by
    funext k; rw [(compute x y k).2,total,shift,shift]; ring
  rw [e,swap,shift_gain,swap (back _ _) u,off,total,shift_gain,swap x u,swap y u]; ring

theorem transferred (h : Grown s) {a : I} (ai : a ≠ i) (aj : a ≠ j) :
    gain (s a) (forth (s i) (s j)) = gain (s a) (s i) + gain (s a) (s j) :=
  to_receiver _ (untouched_mode h ai aj)

end Division.Return
