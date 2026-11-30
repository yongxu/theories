import Becoming.TreeThreshold

/-!
# The first-moment rate below the binary-tree threshold

Give each kept link natural weight `p` and each dropped link weight `q`. When
`p < q` and `c + p = q`, the share joined to depth `n` lies between
`(2q+p)c/(2q²)` and `1` times `(2p/(p+q))^n`. All inequalities below use
cross-products. The induction keeps the finite geometric remainder.

Reading: for a lineage with two independently kept continuers of the same
kept share `p/(p+q)`, where `p < q`, survival to depth `n` falls at the
geometric rate given by its mean number of continuers per level.
-/

namespace Becoming
namespace TreeSubcritical

open TreeThreshold

/-- The two coefficients in the depth-zero bound sum to its denominator
whenever `c + p = q`. -/
theorem coefficients_add {c p q : Nat} (gap : c + p = q) :
    (2 * q + p) * c + p * (p + q) = 2 * q ^ 2 := by
  rw [add_mul_split, Nat.mul_add p p q, Nat.add_assoc (2 * q * c),
    ← Nat.add_assoc (p * c), ← Nat.mul_add p c p, gap, ← Nat.two_mul,
    ← mul_assoc_nat 2 p q, Naturals.mul_right_comm 2 p q, ← Nat.mul_add, gap,
    show q ^ 2 = q * q from congrArg (· * q) (Nat.one_mul q), mul_assoc_nat]

/-- In one step let `t = 2p+c`, and suppose the factor `f` in the next
joined weight satisfies `f+pS = 2tW` and `dW ≤ f`. Then the displayed
weighted sum of the next masses is bounded by the old sum times `tf`. -/
theorem weighted_step {t p c d W S f : Nat} (split : 2 * p + c = t)
    (balance : f + p * S = 2 * (t * W)) (floor : d * W ≤ f) :
    2 * (d * c * ((t * W) * (t * W)) + p * t * (f * (p * S))) ≤
      (d * c * W + p * t * S) * (t * f) := by
  let K := d * c
  let H := p * t
  have whole_term : 2 * (K * ((t * W) * (t * W))) =
      K * W * (t * (f + p * S)) := by
    rw [balance, mul_turn t 2, mul_turn (K * W) 2]
    rw [← mul_assoc_nat K (t * W), ← mul_assoc_nat K t W, Naturals.mul_right_comm K t W,
      mul_assoc_nat (K * W) t]
  have joined_term : 2 * (H * (f * (p * S))) = H * S * (2 * p * f) := by
    rw [mul_turn f p, Nat.mul_comm f S, mul_turn p S, ← mul_assoc_nat H S,
      mul_turn 2 (H * S), mul_assoc_nat 2 p f]
  have transfer : K * W * (t * (p * S)) = H * S * c * (d * W) := by
    change d * c * W * (t * (p * S)) = p * t * S * c * (d * W)
    rw [mul_turn t p, ← mul_assoc_nat p t S, Nat.mul_comm (d * c * W),
      mul_assoc_nat (p * t * S) c, Naturals.mul_right_comm d c W, Nat.mul_comm (d * W) c]
  change 2 * (K * ((t * W) * (t * W)) + H * (f * (p * S))) ≤
    (K * W + H * S) * (t * f)
  rw [Nat.mul_add 2, whole_term, joined_term, Nat.mul_add t, Nat.mul_add (K * W),
    transfer, add_mul_split (K * W), Nat.add_assoc]
  apply Nat.add_le_add_left
  calc H * S * c * (d * W) + H * S * (2 * p * f)
      ≤ H * S * c * f + H * S * (2 * p * f) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ floor) _
    _ = H * S * (t * f) := by
        rw [mul_assoc_nat (H * S) c, ← Nat.mul_add, ← add_mul_split, Nat.add_comm c, split]

/-- At every depth, if `c + p = q`, the lower bound still holds with the
additional term `(2p)^n · p(p+q) · reached` on its left. -/
theorem lower_with_remainder {p q c : Nat} (gap : c + p = q) (n : Nat) :
    (2 * p) ^ n * ((2 * q + p) * c * whole p q n + p * (p + q) * reached p q n) ≤
      2 * q ^ 2 * (p + q) ^ n * reached p q n := by
  induction n with
  | zero =>
    rw [whole_zero, reached_zero, Nat.pow_zero, Nat.pow_zero, Nat.one_mul]
    repeat rw [Nat.mul_one]
    exact Nat.le_of_eq (coefficients_add gap)
  | succ n ih =>
    let t := p + q
    let W := whole p q n
    let S := reached p q n
    let C := cut p q n
    let f := t * W + (p * C + q * W)
    let K := (2 * q + p) * c
    let H := p * t
    let B := (2 * p) ^ n
    let A := 2 * q ^ 2 * t ^ n
    have split : 2 * p + c = t := by
      rw [Nat.two_mul, Nat.add_assoc, Nat.add_comm p c, gap]
    have balance : f + p * S = 2 * (t * W) := by
      change t * W + (p * C + q * W) + p * S = 2 * (t * W)
      rw [Nat.add_assoc, Nat.add_comm (p * C + q * W), ← branch_split p q n, Nat.two_mul]
    have floor : (2 * q + p) * W ≤ f := by
      have e : 2 * q + p = t + q := by rw [Nat.two_mul, Nat.add_comm (q + q), Nat.add_assoc]
      rw [e, add_mul_split]
      exact Nat.add_le_add_left (Nat.le_add_left _ _) _
    have step := weighted_step split balance floor
    rw [whole_succ, reached_succ_eq, Nat.pow_succ (2 * p) n, Nat.pow_succ (p + q) n]
    change B * (2 * p) * (K * ((t * W) * (t * W)) + H * (f * (p * S))) ≤
      2 * q ^ 2 * (t ^ n * t) * (f * (p * S))
    let nextMass := K * ((t * W) * (t * W)) + H * (f * (p * S))
    let prev := K * W + H * S
    calc B * (2 * p) * nextMass = B * p * (2 * nextMass) := by
          rw [Nat.mul_comm 2 p, ← mul_assoc_nat B p 2, mul_assoc_nat (B * p)]
      _ ≤ B * p * (prev * (t * f)) := Nat.mul_le_mul_left _ step
      _ = (B * prev) * (p * (t * f)) := by
          rw [← mul_assoc_nat (B * p) prev, Naturals.mul_right_comm B p prev, mul_assoc_nat]
      _ ≤ (A * S) * (p * (t * f)) := Nat.mul_le_mul_right _ ih
      _ = 2 * q ^ 2 * (t ^ n * t) * (f * (p * S)) := by
          change A * S * (p * (t * f)) = 2 * q ^ 2 * (t ^ n * t) * (f * (p * S))
          rw [← mul_assoc_nat (2 * q ^ 2) (t ^ n) t]
          change A * S * (p * (t * f)) = A * t * (f * (p * S))
          rw [mul_assoc_nat A S, mul_assoc_nat A t, mul_turn p t, mul_turn S t,
            Nat.mul_comm p f, mul_turn S f, Nat.mul_comm S p]

/-- For natural weights with `c + p = q`, the cross-multiplied lower bound
holds at every depth. That its prefactor is positive when `p < q` is part of `subcritical_rate`. -/
theorem first_moment_lower {p q c : Nat} (gap : c + p = q) (n : Nat) :
    (2 * q + p) * c * (2 * p) ^ n * whole p q n ≤
      2 * q ^ 2 * reached p q n * (p + q) ^ n := by
  rw [Naturals.mul_right_comm ((2 * q + p) * c) ((2 * p) ^ n),
    Nat.mul_comm (_ * whole p q n) ((2 * p) ^ n),
    Naturals.mul_right_comm (2 * q ^ 2) (reached p q n)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (lower_with_remainder gap n)

/-- When `p < q` and `c + p = q`, the lower prefactor has positive numerator
and denominator, and both first-moment bounds hold at every depth. -/
theorem subcritical_rate {p q c : Nat} (below : p < q) (gap : c + p = q) (n : Nat) :
    0 < (2 * q + p) * c ∧ 0 < 2 * q ^ 2 ∧
    (2 * q + p) * c * (2 * p) ^ n * whole p q n ≤
      2 * q ^ 2 * reached p q n * (p + q) ^ n ∧
    reached p q n * (p + q) ^ n ≤ (2 * p) ^ n * whole p q n := by
  have hq := Nat.lt_of_le_of_lt (Nat.zero_le p) below
  have hc : 0 < c := by
    cases c with
    | zero => rw [Nat.zero_add] at gap; exact False.elim ((Nat.ne_of_lt below) gap)
    | succ k => exact Nat.succ_pos k
  have hnum := Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) hq)
    (Nat.le_add_right (2 * q) p)) hc
  have hden : 0 < 2 * q ^ 2 := by
    exact Nat.mul_pos (Nat.succ_pos 1) (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 0) hq) hq)
  exact ⟨hnum, hden, first_moment_lower gap n, share_le_first_moment p q n⟩

namespace Witness

/-- The two inequalities at weights `(1,2)` read directly from the ensemble. -/
theorem bounds_one_two :
    let bounds := fun n => 5 * 2 ^ n * whole 1 2 n ≤ 8 * reached 1 2 n * 3 ^ n ∧
      reached 1 2 n * 3 ^ n ≤ 2 ^ n * whole 1 2 n
    bounds 0 ∧ bounds 1 ∧ bounds 2 := by decide

/-- The two inequalities at weights `(1,3)` read directly from the ensemble. -/
theorem bounds_one_three :
    let bounds := fun n => 14 * 2 ^ n * whole 1 3 n ≤ 18 * reached 1 3 n * 4 ^ n ∧
      reached 1 3 n * 4 ^ n ≤ 2 ^ n * whole 1 3 n
    bounds 0 ∧ bounds 1 ∧ bounds 2 := by decide

end Witness
end TreeSubcritical
end Becoming
