import Becoming.Propagation
import Becoming.CoreHelpers
import Becoming.Substitution
import Becoming.Resolution

/-!
# How much of a fresh reading keeps a margin

On a natural-valued course moving by at most `d` per step, an update retaining `r` shares of
its estimate and mixing in `f` shares of the new level preserves the error margin `M` from
every start within it exactly when `r*d ≤ f*M`. The gap triangle inequality bounds the error
after each update. Positive denominators and weight sums give the scaled bounds their meaning
as bounds on a rational estimate.

With one fresh share and `p` retained shares, an initial error at most `p*d + C` falls within
`p*d + C*(p/(p+1))^n` after `n` steps. A rising ramp attains the bound. The stock power
inequality `bernoulli_powers` gives a sufficient waiting time for the excess to reach one unit.

For varying shares, `ceasing_step` locates a crossing where the weight of the new reading
was too small to preserve the margin. Errors exceeding every bound arbitrarily late require
arbitrarily small fresh shares on every tail. Positive drift and eventually vanishing fresh
shares force escape when each update retains at least its share of the accumulated lag. An
exactly mixed ramp also escapes with fresh shares of at least one half arbitrarily late.
-/

namespace Becoming.FixedShareReading

/-- After n updates from time S, the numerator and denominator of the mixed
reading. At the first update the new reading is x(S+1). -/
def after (x r f : Nat → Nat) (S : Nat) (initial : Nat × Nat) : Nat → Nat × Nat
  | 0 => initial
  | i + 1 =>
    let old := after x r f S initial i
    let t := S + i
    (r t * old.1 + f t * (old.2 * x (t + 1)), (r t + f t) * old.2)

/-- With old reading a/s and target moving from x to y, mixing in y leaves a
scaled error at most r times the old scaled error plus r·s times the target movement. -/
theorem mixed_gap_le (r f a s x y : Nat) :
    gap (r*a + f*(s*y)) (((r+f)*s)*y) ≤ r*(gap a (s*x) + s*gap x y) := by
  rw [mul_assoc_nat (r+f), add_mul_split r f]
  have sum := gap_add (r*a) (f*(s*y)) (r*(s*y)) (f*(s*y))
  rw [gap_self, Nat.add_zero] at sum
  exact Nat.le_trans sum (Nat.le_trans (gap_mul_le r a (s*y)) (Nat.mul_le_mul_left r
    (Nat.le_trans (gap_triangle a (s*x) (s*y)) (Nat.add_le_add_left (gap_mul_le s x y) _))))

/-- Mixing r old shares and f new shares preserves an error margin M on every
move of size at most d exactly when r·d ≤ f·M. At initial error M, a move of
size d directly away from the estimate tests the boundary. -/
theorem mix_keeps_margin_iff (r f d M : Nat) :
    (∀ a s x y : Nat, gap a (s*x) ≤ s*M → gap x y ≤ d →
      gap (r*a + f*(s*y)) (((r+f)*s)*y) ≤ ((r+f)*s)*M) ↔ r*d ≤ f*M := by
  constructor
  · intro every
    have start : gap 0 (1*M) ≤ 1*M := by
      rw [gap_comm, gap_zero]
      exact Nat.le_refl _
    have move : gap M (M+d) ≤ d := Nat.le_of_eq ((gap_comm _ _).trans (gap_add_self _ _))
    have out := every 0 1 M (M+d) start move
    rw [Nat.mul_zero, Nat.zero_add, Nat.one_mul, Nat.mul_one,
      add_mul_split r f (M+d), Nat.add_comm (r*(M+d)), gap_comm, gap_add_self,
      Nat.mul_add, add_mul_split] at out
    exact Naturals.le_of_add_le_add_left out
  · intro keeps a s x y start move
    calc
      _ ≤ r*(gap a (s*x) + s*gap x y) := mixed_gap_le r f a s x y
      _ ≤ r*(s*M + s*d) := Nat.mul_le_mul_left r (Nat.add_le_add start (Nat.mul_le_mul_left s move))
      _ = s*(r*M + r*d) := by rw [← Nat.mul_add, mul_turn r s, Nat.mul_add r]
      _ ≤ s*(r*M + f*M) := Nat.mul_le_mul_left s (Nat.add_le_add_left keeps _)
      _ = _ := by rw [← add_mul_split, mul_turn, ← mul_assoc_nat]

/-- Starting with positive denominator and error within M, the mixed reading
remains within M after n updates if every intervening target move is at most d,
the weights sum to a positive number, and the fresh share satisfies r·d ≤ f·M. -/
theorem after_within_margin (x r f : Nat → Nat) (S : Nat) (initial : Nat × Nat)
    (d M : Nat) (den : 0 < initial.2) (near : gap initial.1 (initial.2 * x S) ≤ initial.2*M) :
    ∀ n, (∀ i, i < n → 0 < r (S+i) + f (S+i) ∧
      gap (x (S+i)) (x (S+i+1)) ≤ d ∧ r (S+i)*d ≤ f (S+i)*M) →
      let e := after x r f S initial n
      0 < e.2 ∧ gap e.1 (e.2 * x (S+n)) ≤ e.2*M
  | 0, _ => ⟨den, near⟩
  | n+1, steps =>
    have old := after_within_margin x r f S initial d M den near n
      fun i hi => steps i (Nat.lt_succ_of_lt hi)
    have step := steps n (Nat.lt_succ_self n)
    ⟨Nat.mul_pos step.1 old.1,
     (mix_keeps_margin_iff _ _ _ _).mpr step.2.2 _ _ _ _ old.2 step.2.1⟩

/-- If the recursively mixed reading is within the margin at offset T and outside it
at n, and the intervening moves are at most d, some crossing step in [T,n) had
fresh weight too small to preserve that margin. Offsets are measured from S. -/
theorem leaving_margin_needs_small_share (x r f : Nat → Nat) (S : Nat)
    (initial : Nat × Nat) (d M T n : Nat) (order : T ≤ n)
    (moves : ∀ i, T ≤ i → i < n → gap (x (S + i)) (x (S + i + 1)) ≤ d) :
    let e := after x r f S initial
    let within := fun i => gap (e i).1 ((e i).2 * x (S + i)) ≤ (e i).2 * M
    within T → ¬ within n →
      ∃ i, T ≤ i ∧ i < n ∧ within i ∧ ¬ within (i + 1) ∧ f (S + i) * M < r (S + i) * d := by
  intro e within start outside
  letI : DecidablePred within := fun i => Nat.decLe _ _
  obtain ⟨i, later, before, near, far⟩ := ceasing_step (p := within) order start outside
  refine ⟨i, later, before, near, far, ?_⟩
  cases Nat.lt_or_ge (f (S + i) * M) (r (S + i) * d) with
  | inl small => exact small
  | inr safe =>
    exact False.elim (far ((mix_keeps_margin_iff _ _ _ _).2 safe
      (e i).1 (e i).2 (x (S + i)) (x (S + i + 1)) near (moves i later before)))

/-- For exact mixing on a course of bounded step size, errors above every margin
arbitrarily late force arbitrarily small fresh shares on every tail. Specifically,
for each j and tail some step there has retained weight greater than j fresh weights.
Positive initial denominator and positive weight sums keep all errors comparable. -/
theorem unbounded_error_needs_small_shares (x r f : Nat → Nat) (S : Nat) (initial : Nat × Nat)
    (d : Nat) (positive : 0 < initial.2)
    (steps : ∀ i, 0 < r (S+i) + f (S+i) ∧ gap (x (S+i)) (x (S+i+1)) ≤ d) :
    let e := after x r f S initial
    (∀ T M, ∃ n, T ≤ n ∧ (e n).2 * M < gap (e n).1 ((e n).2 * x (S+n))) →
      ∀ T j, ∃ i, T ≤ i ∧ j * f (S+i) < r (S+i) := by
  intro e unbounded T j
  have den (i : Nat) : 0 < (e i).2 := by
    induction i with
    | zero => exact positive
    | succ i ih => exact Nat.mul_pos (steps i).1 ih
  let M := CoreHelpers.natMax (gap (e T).1 ((e T).2 * x (S+T))) (j*d)
  have near : gap (e T).1 ((e T).2 * x (S+T)) ≤ (e T).2 * M :=
    Nat.le_trans (CoreHelpers.le_natMax_left _ _) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul M).symm)
      (Nat.mul_le_mul_right M (den T)))
  obtain ⟨n, order, far⟩ := unbounded T M
  obtain ⟨i, later, _, _, _, small⟩ := leaving_margin_needs_small_share x r f S initial d M T n order
    (fun t _ _ => (steps t).2) near (Nat.not_le_of_gt far)
  refine ⟨i, later, Naturals.lt_of_mul_lt_mul_right (v := d) ?_⟩
  calc
    _ = f (S+i) * (j*d) := (mul_assoc_nat _ _ _).trans (mul_turn _ _ _)
    _ ≤ f (S+i) * M := Nat.mul_le_mul_left _ (CoreHelpers.le_natMax_right _ _)
    _ < _ := small

/-- Mix one new reading with p shares of the previous estimate. Suppose the initial
error is at most p·d + C and the course moves by at most d across the n steps
from S. The excess over p·d is bounded by C·(p/(p+1))^n. For a one-unit
allowance one can test C·p^n ≤ (p+1)^n directly, or use the sufficient
waiting time n > 0 and p·C ≤ p+n. All comparisons use scaled naturals. -/
theorem fixed_share_settles (x : Nat → Nat) (p d C S n a s : Nat)
    (start : gap a (s * x S) ≤ (p * d + C) * s)
    (moves : ∀ j, j < n → gap (x (S + j)) (x (S + j + 1)) ≤ d) :
    let e := after x (fun _ => p) (fun _ => 1) S (a, s) n
    e.2 = powers (p + 1) n * s ∧
      gap e.1 (e.2 * x (S + n)) ≤ (p * d) * e.2 + powers p n * (C * s) ∧
      (powers p n * C ≤ powers (p + 1) n ∨ (0 < n ∧ p * C ≤ p + n) →
        gap e.1 (e.2 * x (S + n)) ≤ (p * d + 1) * e.2) := by
  let e := after x (fun _ => p) (fun _ => 1) S (a, s)
  let error (j : Nat) := gap (e j).1 ((e j).2 * x (S + j))
  have den (j : Nat) : (e j).2 = powers (p + 1) j * s := by
    induction j with
    | zero => exact (Nat.one_mul s).symm
    | succ j ih =>
      change (p + 1) * (e j).2 = ((p + 1) * powers (p + 1) j) * s
      rw [ih, mul_assoc_nat]
  have bound (j : Nat) (within : j ≤ n) :
      error j ≤ p * d * (e j).2 + powers p j * (C * s) := by
    induction j with
    | zero =>
      change gap a (s * x S) ≤ p * d * s + 1 * (C * s)
      rw [Nat.one_mul, ← add_mul_split]
      exact start
    | succ j ih =>
      let size := (e j).2
      have step : error (j + 1) ≤ p * (error j + size * d) :=
        Nat.le_trans (mixed_gap_le p 1 (e j).1 size (x (S + j)) (x (S + j + 1)))
          (Nat.mul_le_mul_left p (Nat.add_le_add_left (Nat.mul_le_mul_left size (moves j within)) _))
      have steady : p * (p * d * size + size * d) = (p * d) * ((p + 1) * size) := calc
        _ = p * ((p + 1) * (d * size)) := by
          rw [Nat.succ_mul, mul_assoc_nat p d size, Nat.mul_comm size d]
        _ = _ := by rw [mul_turn (p + 1) d size, mul_assoc_nat p d]
      calc
        _ ≤ p * (error j + size * d) := step
        _ ≤ p * ((p * d * size + powers p j * (C * s)) + size * d) :=
          Nat.mul_le_mul_left p (Nat.add_le_add_right (ih (Nat.le_of_succ_le within)) _)
        _ = (p * d) * ((p + 1) * size) + (p * powers p j) * (C * s) := by
          rw [Nat.add_right_comm (p * d * size), Nat.mul_add, steady,
            mul_assoc_nat p (powers p j)]
        _ = _ := rfl
  refine ⟨den n, bound n (Nat.le_refl n), ?_⟩
  have powerTest (positive : 0 < n) (late : p * C ≤ p + n) :
      powers p n * C ≤ powers (p + 1) n := by
    cases p with
    | zero =>
      cases n with
      | zero => exact absurd positive (Nat.lt_irrefl 0)
      | succ j =>
        change (0 * powers 0 j) * C ≤ _
        rw [Nat.zero_mul, Nat.zero_mul]
        exact Nat.zero_le _
    | succ b =>
      apply Nat.le_of_mul_le_mul_left (c := b + 1) _ (Nat.succ_pos b)
      calc
        _ = ((b + 1) * C) * powers (b + 1) n := by
          rw [Nat.mul_comm (powers (b + 1) n) C, mul_assoc_nat]
        _ ≤ ((b + 1) + n) * powers (b + 1) n := Nat.mul_le_mul_right _ late
        _ ≤ _ := bernoulli_powers (b + 1) n
  intro test
  have small := test.elim id fun h => powerTest h.1 h.2
  have remainder : powers p n * (C * s) ≤ (e n).2 := by
    rw [← mul_assoc_nat, den]
    exact Nat.mul_le_mul_right s small
  exact Nat.le_trans (bound n (Nat.le_refl n))
    (Nat.le_trans (Nat.add_le_add_left remainder _) (Nat.le_of_eq (Nat.succ_mul _ _).symm))

/-- Starting at estimate zero on the ramp from `p*d+C` with slope `d` attains
the geometric settling bound at every step. The error is within `p*d+1`
exactly when `p^n*C ≤ (p+1)^n`. -/
theorem fixed_share_ramp_attains (p d C n : Nat) :
    let x := fun j => p*d + (C + d*j)
    let e := after x (fun _ => p) (fun _ => 1) 0 (0, 1) n
    let error := gap e.1 (e.2 * x n)
    error = p*d*e.2 + powers p n*C ∧
      (error ≤ (p*d + 1)*e.2 ↔ powers p n*C ≤ powers (p+1) n) := by
  let y := fun j => C + d*j
  let x := fun j => p*d + y j
  let e := after x (fun _ => p) (fun _ => 1) 0 (0, 1)
  have advance (j : Nat) : y (j+1) = y j + d := (Nat.add_assoc C (d*j) d).symm
  have den : (e n).2 = powers (p+1) n := by
    apply Eq.trans (fixed_share_settles x p d C 0 n 0 1 ?_ ?_).1 (Nat.mul_one _)
    · rw [Nat.one_mul, Nat.mul_one, gap_comm, gap_zero]
      exact Nat.le_refl _
    · intro j _
      have rise : x (j+1) = x j + d :=
        (congrArg (p*d + ·) (advance j)).trans (Nat.add_assoc _ _ _).symm
      rw [Nat.zero_add, rise, gap_comm, gap_add_self]
      exact Nat.le_refl _
  have step (j : Nat) : p*y j + x (j+1) = (p+1)*y (j+1) := by
    change p*y j + (p*d + y (j+1)) = _
    rw [← Nat.add_assoc, ← Nat.mul_add, ← advance, Nat.succ_mul]
  have balance (j : Nat) : (e j).1 + powers p j*C = (e j).2*y j := by
    induction j with
    | zero => exact (Nat.zero_add _).trans ((Nat.one_mul _).trans (Nat.one_mul _).symm)
    | succ j ih =>
      let s := (e j).2
      change (p*(e j).1 + 1*(s*x (0+j+1))) + (p*powers p j)*C = ((p+1)*s)*y (j+1)
      rw [Nat.zero_add, Nat.one_mul, Nat.add_right_comm, mul_assoc_nat p,
        ← Nat.mul_add, ih, mul_turn p s, ← Nat.mul_add, step, mul_turn s, ← mul_assoc_nat]
  have target : (e n).2*x n = (e n).1 + (p*d*(e n).2 + powers p n*C) := by
    change (e n).2*(p*d + y n) = _
    rw [Nat.mul_add, ← balance n, Nat.mul_comm (e n).2 (p*d), Nat.add_left_comm]
  change gap (e n).1 ((e n).2*x n) = _ ∧ (gap (e n).1 ((e n).2*x n) ≤ _ ↔ _)
  rw [← den]
  rw [target, gap_comm, gap_add_self, Nat.succ_mul]
  exact ⟨rfl, Naturals.le_of_add_le_add_left, fun h => Nat.add_le_add_left h _⟩

end Becoming.FixedShareReading

namespace Becoming.FadingReading

/-- For a positive natural drift, a nonnegative rational lag eventually stays above
every bound if each update leaves at least the proportionally retained gap, the
weights have positive sum, and the fresh share eventually falls below every
positive threshold. All fractions are compared by their positive denominators. -/
theorem lag_escapes_of_fading_new_share
    {d : Nat} {lag scale kept fresh : Nat → Nat} (drift : 0 < d)
    (den : ∀ n, 0 < scale n) (weights : ∀ n, 0 < kept n + fresh n)
    (step : ∀ n, kept n * ((lag n + d * scale n) * scale (n + 1)) ≤
      (kept n + fresh n) * (lag (n + 1) * scale n))
    (fades : ∀ k, ∃ t, ∀ n, t ≤ n → k * fresh n ≤ kept n)
    (bound : Nat) : ∃ t, ∀ n, t ≤ n → bound * scale n < lag n := by
  let length := 2 * bound + 1
  obtain ⟨t, small⟩ := fades length
  -- Across any late stretch of at most this length, gain at least half a unit
  -- per elapsed step relative to the zero lower bound at the stretch's start.
  have stretch (s : Nat) (late : t ≤ s) :
      ∀ j, j ≤ length → j * scale (s + j) ≤ 2 * lag (s + j) := by
    intro j
    induction j with
    | zero => intro _; exact (Nat.zero_mul _).symm ▸ Nat.zero_le _
    | succ j ih =>
      intro hj
      let n := s + j
      have share := Nat.le_trans (Nat.mul_le_mul_right (fresh n) hj)
        (small n (Nat.le_trans late (Nat.le_add_right s j)))
      have ratio : (j + 1) * (kept n + fresh n) ≤ (j + 2) * kept n := calc
        _ = (j + 1) * kept n + (j + 1) * fresh n := Nat.mul_add _ _ _
        _ ≤ (j + 1) * kept n + kept n := Nat.add_le_add_left share _
        _ = (j + 2) * kept n := (Nat.succ_mul _ _).symm
      have moves : scale n ≤ d * scale n := calc
        _ = 1 * scale n := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ drift
      have gain : (j + 2) * scale n ≤ 2 * (lag n + d * scale n) := calc
        _ = j * scale n + 2 * scale n := add_mul_split _ _ _
        _ ≤ 2 * lag n + 2 * (d * scale n) := Nat.add_le_add
          (ih (Nat.le_trans (Nat.le_succ j) hj)) (Nat.mul_le_mul_left 2 moves)
        _ = 2 * (lag n + d * scale n) := (Nat.mul_add _ _ _).symm
      change (j + 1) * scale (n + 1) ≤ 2 * lag (n + 1)
      apply Nat.le_of_mul_le_mul_left (c := (kept n + fresh n) * scale n) _
        (Nat.mul_pos (weights n) (den n))
      calc
        _ = ((j + 1) * (kept n + fresh n) * scale n) * scale (n + 1) := by
          rw [mul_turn ((kept n + fresh n) * scale n) (j + 1),
            ← mul_assoc_nat (j + 1) ((kept n + fresh n) * scale n),
            ← mul_assoc_nat (j + 1) (kept n + fresh n)]
        _ ≤ ((j + 2) * kept n * scale n) * scale (n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ratio)
        _ = kept n * ((j + 2) * scale n) * scale (n + 1) := by
          rw [Nat.mul_comm (j + 2) (kept n), mul_assoc_nat (kept n)]
        _ ≤ kept n * (2 * (lag n + d * scale n)) * scale (n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ gain)
        _ = 2 * (kept n * ((lag n + d * scale n) * scale (n + 1))) := by
          rw [mul_turn (kept n) 2, mul_assoc_nat 2, mul_assoc_nat (kept n)]
        _ ≤ 2 * ((kept n + fresh n) * (lag (n + 1) * scale n)) :=
          Nat.mul_le_mul_left 2 (step n)
        _ = _ := by
          rw [Nat.mul_comm (lag (n + 1)) (scale n),
            ← mul_assoc_nat (kept n + fresh n) (scale n),
            mul_turn 2 ((kept n + fresh n) * scale n)]
  refine ⟨t + length, ?_⟩
  intro n hn
  obtain ⟨extra, split⟩ := exists_add_of_le hn
  have enough := stretch (extra + t) (Nat.le_add_left _ _) length (Nat.le_refl _)
  rw [Nat.add_assoc, ← split] at enough
  have gt := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (2 * bound)) (den n)) enough
  rw [mul_assoc_nat 2 bound] at gt
  exact Naturals.lt_of_mul_lt_mul_left gt

/-- Excess above the elapsed-time lag in the witness below. It grows by two
until it reaches the time, when the next reading removes the excess. -/
private def excess : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let a := excess n
    if n ≤ a then 0 else a + 2

/-- On a course rising by four at each step there is an exactly initialized recursive
mean with positive old and new weights whose lag is at least the elapsed time, even
though the new reading receives at least half the weight at arbitrarily late steps.
The witness gives its estimate and verifies the mixing equation at every step. -/
theorem escaping_with_recurring_half_share :
    ∃ x e kept fresh : Nat → Nat, x 0 = e 0 ∧
      (∀ n, x (n + 1) = x n + 4 ∧ 0 < kept n ∧ 0 < fresh n ∧
        (kept n + fresh n) * e (n + 1) = kept n * e n + fresh n * x (n + 1)) ∧
      (∀ n, e n + n ≤ x n) ∧ (∀ T, ∃ n, T ≤ n ∧ kept n ≤ fresh n) := by
  let lag (n : Nat) := n + excess n
  let kept (n : Nat) := lag (n + 1)
  let fresh (n : Nat) : Nat := if n ≤ excess n then excess n + 3 else 1
  let e : Nat → Nat := Nat.rec (motive := fun _ => Nat) 0 fun n a => a + fresh n
  let x (n : Nat) := e n + lag n
  have half (n : Nat) (cut : n ≤ excess n) : kept n ≤ fresh n := by
    change (n + 1) + (if n ≤ excess n then 0 else excess n + 2) ≤ _
    rw [if_pos cut]
    change n + 1 ≤ (if n ≤ excess n then excess n + 3 else 1)
    rw [if_pos cut]
    exact Nat.le_trans (Nat.succ_le_succ cut) (Nat.le_add_right (excess n + 1) 2)
  refine ⟨x, e, kept, fresh, rfl, ?_, ?_, ?_⟩
  · intro n
    have room : fresh n + kept n = lag n + 4 := by
      change (if n ≤ excess n then excess n + 3 else 1) +
        ((n + 1) + (if n ≤ excess n then 0 else excess n + 2)) = (n + excess n) + 4
      cases Nat.decLe n (excess n) with
      | isTrue cut =>
        rw [if_pos cut, if_pos cut, Nat.add_zero, Nat.add_comm (excess n + 3),
          Nat.add_right_comm n 1]
        exact congrArg (· + 1) (Nat.add_assoc n (excess n) 3).symm
      | isFalse below =>
        rw [if_neg below, if_neg below, Nat.add_comm 1, Nat.add_right_comm n 1]
        exact congrArg (· + 2) (Nat.add_assoc n (excess n) 2).symm
    have freshPos : 0 < fresh n := by
      unfold fresh
      cases Nat.decLe n (excess n) with
      | isTrue cut => rw [if_pos cut]; exact Nat.succ_pos _
      | isFalse below => rw [if_neg below]; exact Nat.zero_lt_one
    refine ⟨?_, Nat.lt_of_lt_of_le (Nat.succ_pos n) (Nat.le_add_right _ _), freshPos, ?_⟩
    · change (e n + fresh n) + kept n = (e n + lag n) + 4
      exact (Nat.add_assoc _ _ _).trans ((congrArg (e n + ·) room).trans
        (Nat.add_assoc _ _ _).symm)
    · change (kept n + fresh n) * (e n + fresh n) =
        kept n * e n + fresh n * ((e n + fresh n) + kept n)
      rw [add_mul_split, Nat.mul_add (kept n), Nat.mul_add (fresh n) (e n + fresh n),
        Nat.mul_comm (kept n) (fresh n), Nat.add_assoc, Nat.add_comm (fresh n * kept n)]
  · intro n
    exact Nat.add_le_add_left (Nat.le_add_right n (excess n)) (e n)
  · intro T
    have scan (j : Nat) : (∃ n, T ≤ n ∧ kept n ≤ fresh n) ∨ j + j ≤ excess (T + j) := by
      induction j with
      | zero => exact .inr (Nat.zero_le _)
      | succ j ih =>
        cases ih with
        | inl found => exact .inl found
        | inr carried =>
          cases Nat.decLe (T + j) (excess (T + j)) with
          | isTrue cut => exact .inl ⟨T+j, Nat.le_add_right _ _, half _ cut⟩
          | isFalse below =>
            apply Or.inr
            change (j + 1) + (j + 1) ≤ (if T+j ≤ excess (T+j) then 0 else excess (T+j) + 2)
            rw [if_neg below, Nat.succ_add]
            exact Nat.succ_le_succ (Nat.succ_le_succ carried)
    exact (scan T).elim id fun cut => ⟨T+T, Nat.le_add_right _ _, half _ cut⟩

end Becoming.FadingReading
