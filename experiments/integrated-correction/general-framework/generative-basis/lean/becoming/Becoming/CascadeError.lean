import Becoming.JudgingTogether
import Becoming.ReachedCascade
import Becoming.LegacyPrelude

/-!
# Verdicts heard in turn leave the majority a floor of error (从众之误)

Members act in turn on one binary question. Each has a private reading, wrong with natural weight
`q` and right with weight `p`, the readings independent: a course of readings weighs the product, as
in `Typicality.courses` and `JudgingTogether`. Readings and acts are error bits (`true` is wrong).
A member hears the earlier *acts*, not the earlier readings: where one side leads the acts so far by
two or more, it acts with that side; otherwise it acts on its own reading (`hear`). Where the lead
is under two, including a lead of one (where the Bayesian member is indifferent), it acts on its own
reading; this is the rule the theorems are about. That it is the Bayesian rule of
Bikhchandani, Hirshleifer and Welch (1992) at a symmetric prior is a reading, not a premise.

* **(a) A cascade from a member that depends on the world.** As `Becoming.Turns` (`hearing`), the
  rule reads the member's own reading at some history from every member on
  (`hearing_reads_own`), so `Turns.cascade_through` never applies; and where the worlds give every
  sequence of readings (`W = Nat → Bool`, `r n w = w n`), for no fixed member does
  `ReachedCascade`'s premise at the histories reached hold at every world (`no_fixed_member`), so
  `Turns.cascade_through_along` does not apply there (with every reading wrong whatever the world
  it does: `scripted_fixed_member`). At each world whose lead reaches two, it holds from that
  member on: every later member acts with the lead whatever its reading
  (`Turns.ReadsOnlyActsAlong k w`), and every world alike in the readings before that member gives
  the same acts (`locked_wrong`, `locked_right`, through `Turns.acts_alike_along`); before it, each
  act is the member's own reading (`own_before_lead`). This gives, for the hearing rule, a case of
  the world-dependent position `ReachedCascade` lists as not derived: the premise holds from the
  member at which `w`'s lead reaches two. Some worlds never reach it. Where the cascade starts
  depends on the world, and a wrong cascade can carry all acts against a majority of right
  readings (`start_depends_on_world`).
* **(b) Exact masses.** Every weighing of the standings after `2*m` members sits on the level and
  the two cascade standings alone (`expect_pairs`): the wrong cascade weighs `wrongMass`, the
  right one `rightMass`, the level acts `(2pq)^m` (`cascade_masses`), with
  `(p²+q²)·W_m + q²·(2pq)^m = q²·(p+q)^(2m)` (`wrong_closed`; `right_closed` with `p²`), the
  cascades in ratio `p²·W_m = q²·R_m` (`cascade_ratio`).
* **(c) The majority heard in turn.** On the courses of `2*m+1` readings the majority of acts
  errs with weight `heardError p q m` (`heard_share`; on the `Turns` acts, `heard_share_turns`), and
  `(p²+q²)·E_m + p·q²·(2pq)^m = q²·(p+q)^(2m+1) + p²·q·(2pq)^m` (`heard_closed`): the share is
  `L + r^m·(q/(p+q) − L)` with `L = q²/(p²+q²)` and `r = 2pq/(p+q)²`.
* **(d) The floor.** For `0 < q < p` the share is strictly above `L` at every size
  (`heard_floor`), tends to `L` (`heard_tends`), and from three members is strictly below one
  judge's (`heard_below_one`). At equal weights the floor is reached (`heard_fair`, `floor_walls`).
* **(e) Counting readings instead.** On the same courses the majority of the members' own readings
  errs with `JudgingTogether.errorMass` (`jury_share`), which falls below `L` from some size on while
  heard in turn stays above it (`heard_vs_counted`, by `jury_vanishes`). Hearing in turn is never
  better: `errorMass p q m ≤ heardError p q m` for `q ≤ p` at every size (`heard_ge_counted`),
  comparing `heard_step` with `JudgingTogether.jury_step` through `2^m ≤ binom(2m+1, m)`. The
  premise `q ≤ p` does work: where one reading is worse than chance, at weights (1,2) and five
  members, hearing in turn errs less, 188 against 192 (`ge_counted_wall`).

The proofs weigh the five standings of the acts (`Lead`): one more member pulls a weighing back
one step (`expect_succ`), and two steps from level or a cascade return to level or a cascade
(`expect_pairs`), so no parity bookkeeping is needed.

**Readings** (the AI's; correspondences, not theorems). 兼聽則明，偏信則暗: counting each one's own
reading against following the chain of earlier verdicts; the floor `L` against vanishing error. The
first to state a case seems right until the other is examined (Proverbs 18:17): the first lead of
two acts fixes the course until a reading is heard as a reason. Dissent, acting on one's own
reading against the lead, is what the hearing rule removes once the lead is two. **Where it
holds:** members who read only earlier acts, with readings of equal reliability, independent given
the answer, and this rule at a lead of one. **Where it fails:** members whose own readings are
counted rather than their acts heard in turn (that is (e)); unequal reliabilities; a coin where
the lead is one; members who can stop and ask. That an actual hearing meets the rule is a
recognition, not a theorem.

Every declaration has an empty axiom report. No ethical predicate or normative premise is
introduced.
-/

namespace Becoming
namespace CascadeError

open Typicality

/-! ## The hearing rule and where the acts stand -/

/-- A lead of wrong acts over right acts of at least two. Acts are error bits: `true` is wrong. -/
def cascadeWrong (acts : List Bool) : Bool := decide (zeros acts + 2 ≤ ones acts)

/-- A lead of right acts over wrong acts of at least two. -/
def cascadeRight (acts : List Bool) : Bool := decide (ones acts + 2 ≤ zeros acts)

/-- Follow a lead of two either way, else one's own reading. -/
def follow : Bool → Bool → Bool → Bool
  | true, _, _ => true
  | false, true, _ => false
  | false, false, own => own

/-- **The hearing rule.** A member hears the earlier acts, not the earlier readings: where one side
leads by two or more it acts with that side, and otherwise on its own reading. -/
def hear (own : Bool) (before : List Bool) : Bool :=
  follow (cascadeWrong before) (cascadeRight before) own

/-- The acts of a course of readings, read latest reading first as `Typicality.courses` lists
them: each member hears the acts of the members before it. -/
def actsOf : List Bool → List Bool
  | [] => []
  | b :: w => actsOf w ++ [hear b (actsOf w)]

/-- Where the acts stand: level, one ahead either way, or two ahead either way (a cascade). -/
inductive Lead where
  | even | wrongByOne | rightByOne | wrongCascade | rightCascade

/-- One more act. -/
def step : Lead → Bool → Lead
  | .even, true => .wrongByOne
  | .even, false => .rightByOne
  | .wrongByOne, true => .wrongCascade
  | .wrongByOne, false => .even
  | .rightByOne, true => .even
  | .rightByOne, false => .rightCascade
  | .wrongCascade, _ => .wrongCascade
  | .rightCascade, _ => .rightCascade

/-- Where the acts of a course stand. -/
def leadOf : List Bool → Lead
  | [] => .even
  | b :: w => step (leadOf w) b

/-- What each standing says of the counts of the acts. -/
def Fits : Lead → List Bool → Prop
  | .even, a => ones a = zeros a
  | .wrongByOne, a => ones a = zeros a + 1
  | .rightByOne, a => zeros a = ones a + 1
  | .wrongCascade, a => zeros a + 2 ≤ ones a
  | .rightCascade, a => ones a + 2 ≤ zeros a

def isWrongCascade : Lead → Bool
  | .even => false
  | .wrongByOne => false
  | .rightByOne => false
  | .wrongCascade => true
  | .rightCascade => false

def isRightCascade : Lead → Bool
  | .even => false
  | .wrongByOne => false
  | .rightByOne => false
  | .wrongCascade => false
  | .rightCascade => true

/-- The standings at which more acts are wrong than right. -/
def wrongAhead : Lead → Bool
  | .even => false
  | .wrongByOne => true
  | .rightByOne => false
  | .wrongCascade => true
  | .rightCascade => false

theorem ones_snoc_true : ∀ a : List Bool, ones (a ++ [true]) = ones a + 1
  | [] => rfl
  | true :: a => congrArg (· + 1) (ones_snoc_true a)
  | false :: a => ones_snoc_true a

theorem ones_snoc_false : ∀ a : List Bool, ones (a ++ [false]) = ones a
  | [] => rfl
  | true :: a => congrArg (· + 1) (ones_snoc_false a)
  | false :: a => ones_snoc_false a

theorem zeros_snoc_true : ∀ a : List Bool, zeros (a ++ [true]) = zeros a
  | [] => rfl
  | true :: a => zeros_snoc_true a
  | false :: a => congrArg (· + 1) (zeros_snoc_true a)

theorem zeros_snoc_false : ∀ a : List Bool, zeros (a ++ [false]) = zeros a + 1
  | [] => rfl
  | true :: a => zeros_snoc_false a
  | false :: a => congrArg (· + 1) (zeros_snoc_false a)

theorem apart (x c : Nat) (pos : 0 < c) : ¬ x + c ≤ x :=
  fun le => Nat.lt_irrefl x (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) le)

theorem not_two_le_one (x : Nat) : ¬ x + 2 ≤ x + 1 :=
  fun le => Nat.not_succ_le_self x (Nat.le_of_succ_le_succ le)

/-- Each standing fixes whether either side leads by two. -/
theorem led_of_fits : ∀ (s : Lead) (a : List Bool), Fits s a →
    cascadeWrong a = isWrongCascade s ∧ cascadeRight a = isRightCascade s
  | .even, a, h => ⟨decide_eq_false (by rw [h]; exact apart _ 2 (by decide)),
      decide_eq_false (by rw [h]; exact apart _ 2 (by decide))⟩
  | .wrongByOne, a, h => ⟨decide_eq_false (by rw [h]; exact not_two_le_one _),
      decide_eq_false (by rw [h, Nat.add_assoc]; exact apart _ _ (by decide))⟩
  | .rightByOne, a, h => ⟨decide_eq_false (by rw [h, Nat.add_assoc]; exact apart _ _ (by decide)),
      decide_eq_false (by rw [h]; exact not_two_le_one _)⟩
  | .wrongCascade, a, h => ⟨decide_eq_true h, decide_eq_false (fun e =>
      apart (zeros a) (2 + 2) (by decide)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right h 2) e))⟩
  | .rightCascade, a, h => ⟨decide_eq_false (fun e =>
      apart (ones a) (2 + 2) (by decide)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right h 2) e)),
      decide_eq_true h⟩

theorem hear_eq {a : List Bool} {x y : Bool} (hx : cascadeWrong a = x) (hy : cascadeRight a = y)
    (b : Bool) : hear b a = follow x y b := by
  show follow (cascadeWrong a) (cascadeRight a) b = follow x y b
  rw [hx, hy]

theorem hear_of_wrong {a : List Bool} (h : cascadeWrong a = true) (b : Bool) : hear b a = true :=
  (congrArg (fun x => follow x (cascadeRight a) b) h).trans rfl

theorem hear_of_right {a : List Bool} (h : cascadeRight a = true) (b : Bool) : hear b a = false :=
  match hw : cascadeWrong a with
  | true => absurd (led_of_fits .wrongCascade a (of_decide_eq_true (p := zeros a + 2 ≤ ones a) hw)).2
      (fun e => Bool.noConfusion (e.symm.trans h))
  | false => (hear_eq hw h b).trans rfl

/-- **The standing is carried along the acts.** -/
theorem fits_step : ∀ (s : Lead) (b : Bool) (a : List Bool), Fits s a →
    Fits (step s b) (a ++ [hear b a])
  | .even, b, a, h => by
    rw [hear_eq (led_of_fits .even a h).1 (led_of_fits .even a h).2]
    cases b
    · show zeros (a ++ [false]) = ones (a ++ [false]) + 1
      rw [zeros_snoc_false, ones_snoc_false, h]
    · show ones (a ++ [true]) = zeros (a ++ [true]) + 1
      rw [ones_snoc_true, zeros_snoc_true, h]
  | .wrongByOne, b, a, h => by
    rw [hear_eq (led_of_fits .wrongByOne a h).1 (led_of_fits .wrongByOne a h).2]
    cases b
    · show ones (a ++ [false]) = zeros (a ++ [false])
      rw [ones_snoc_false, zeros_snoc_false, h]
    · show zeros (a ++ [true]) + 2 ≤ ones (a ++ [true])
      rw [ones_snoc_true, zeros_snoc_true, h]
      exact Nat.le_refl _
  | .rightByOne, b, a, h => by
    rw [hear_eq (led_of_fits .rightByOne a h).1 (led_of_fits .rightByOne a h).2]
    cases b
    · show ones (a ++ [false]) + 2 ≤ zeros (a ++ [false])
      rw [ones_snoc_false, zeros_snoc_false, h]
      exact Nat.le_refl _
    · show ones (a ++ [true]) = zeros (a ++ [true])
      rw [ones_snoc_true, zeros_snoc_true, h]
  | .wrongCascade, b, a, h => by
    rw [hear_of_wrong (led_of_fits .wrongCascade a h).1]
    show zeros (a ++ [true]) + 2 ≤ ones (a ++ [true])
    rw [ones_snoc_true, zeros_snoc_true]
    exact Nat.le_succ_of_le h
  | .rightCascade, b, a, h => by
    rw [hear_of_right (led_of_fits .rightCascade a h).2]
    show ones (a ++ [false]) + 2 ≤ zeros (a ++ [false])
    rw [ones_snoc_false, zeros_snoc_false]
    exact Nat.le_succ_of_le h

theorem fits_actsOf : ∀ w : List Bool, Fits (leadOf w) (actsOf w)
  | [] => rfl
  | b :: w => fits_step (leadOf w) b (actsOf w) (fits_actsOf w)

/-- The majority of the acts is wrong exactly at the standings with more wrong acts. -/
theorem maj_of_fits : ∀ (s : Lead) (a : List Bool), Fits s a → JudgingTogether.maj a = wrongAhead s
  | .even, a, h => by
    show decide (a.length < 2 * ones a) = false
    rw [← ones_add_zeros a, h, Naturals.two_mul]
    exact decide_eq_false (Nat.lt_irrefl _)
  | .wrongByOne, a, h => by
    show decide (a.length < 2 * ones a) = true
    rw [← ones_add_zeros a, h, Naturals.two_mul]
    exact decide_eq_true (Nat.lt_succ_self _)
  | .rightByOne, a, h => by
    show decide (a.length < 2 * ones a) = false
    rw [← ones_add_zeros a, h, Naturals.two_mul]
    exact decide_eq_false (Nat.not_lt_of_ge (Nat.add_le_add_left (Nat.le_succ _) _))
  | .wrongCascade, a, h => by
    show decide (a.length < 2 * ones a) = true
    rw [← ones_add_zeros a, Naturals.two_mul]
    exact decide_eq_true (Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h) _)
  | .rightCascade, a, h => by
    show decide (a.length < 2 * ones a) = false
    rw [← ones_add_zeros a, Naturals.two_mul]
    exact decide_eq_false (Nat.not_lt_of_ge (Nat.add_le_add_left
      (Nat.le_trans (Nat.le_add_right _ 2) h) _))

/-! ## Weighing the standings: one more member pulls back one step -/

/-- One more member, pulled back: a wrong reading weighs `q` and a right one `p`. -/
def pull (p q : Nat) (g : Lead → Nat) (s : Lead) : Nat :=
  q * g (step s true) + p * g (step s false)

/-- The weighted sum of `g` at the standing of each course of `n` readings. -/
def expect (p q n : Nat) (g : Lead → Nat) : Nat :=
  total (Typicality.courses n) (fun w => g (leadOf w) * weight q p w)

theorem expect_succ (p q n : Nat) (g : Lead → Nat) :
    expect p q (n + 1) g = expect p q n (pull p q g) := by
  unfold expect
  change total (extend (Typicality.courses n)) _ = _
  rw [total_extend]
  apply total_congr
  intro w
  change g (step (leadOf w) true) * (q * weight q p w) +
      g (step (leadOf w) false) * (p * weight q p w) =
    (q * g (step (leadOf w) true) + p * g (step (leadOf w) false)) * weight q p w
  rw [add_mul_split, mul_assoc_nat, mul_assoc_nat, mul_turn, mul_turn (g _)]

/-- The weighted courses on which an event of the acts holds are those of its standings. -/
theorem total_by_lead (p q n : Nat) (f : List Bool → Bool) (g : Lead → Nat)
    (agree : ∀ s a, Fits s a → (if f a = true then 1 else 0) = g s) :
    total (Typicality.courses n) (fun w => if f (actsOf w) = true then weight q p w else 0) =
      expect p q n g := by
  unfold expect
  apply total_congr
  intro w
  rw [← agree _ _ (fits_actsOf w)]
  generalize f (actsOf w) = b
  cases b
  · exact (Nat.zero_mul _).symm
  · exact (Nat.one_mul _).symm

/-- The weight of a wrong cascade after `2*m` members. -/
def wrongMass (p q : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => (p + q) * (p + q) * wrongMass p q m + q * q * (2 * p * q) ^ m

/-- The weight of a right cascade after `2*m` members. -/
def rightMass (p q : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => (p + q) * (p + q) * rightMass p q m + p * p * (2 * p * q) ^ m

/-- **After each pair of members the weighing sits on level or cascade standings.** Every
weighing of the standings after `2*m` members is the wrong-cascade mass, the right-cascade mass,
and the level mass `(2*p*q)^m`. -/
theorem expect_pairs (p q : Nat) (g : Lead → Nat) : ∀ m,
    expect p q (2 * m) g = wrongMass p q m * g .wrongCascade + rightMass p q m * g .rightCascade +
      (2 * p * q) ^ m * g .even
  | 0 => by
    change g .even * 1 + 0 = 0 * g .wrongCascade + 0 * g .rightCascade + 1 * g .even
    rw [Nat.mul_one, Nat.add_zero, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  | m + 1 => by
    change expect p q (2 * m + 1 + 1) g = _
    rw [expect_succ, expect_succ, expect_pairs p q _ m]
    change wrongMass p q m * (q * (q * g .wrongCascade + p * g .wrongCascade) +
          p * (q * g .wrongCascade + p * g .wrongCascade)) +
        rightMass p q m * (q * (q * g .rightCascade + p * g .rightCascade) +
          p * (q * g .rightCascade + p * g .rightCascade)) +
        (2 * p * q) ^ m * (q * (q * g .wrongCascade + p * g .even) +
          p * (q * g .even + p * g .rightCascade)) =
      ((p + q) * (p + q) * wrongMass p q m + q * q * (2 * p * q) ^ m) * g .wrongCascade +
        ((p + q) * (p + q) * rightMass p q m + p * p * (2 * p * q) ^ m) * g .rightCascade +
        (2 * p * q) ^ m * (2 * p * q) * g .even
    generalize wrongMass p q m = W
    generalize rightMass p q m = R
    generalize (2 * p * q) ^ m = N
    generalize g .wrongCascade = a
    generalize g .rightCascade = b
    generalize g .even = e
    simp only [-eq_self, Naturals.two_mul, Nat.mul_add, add_mul_split]
    simp only [-eq_self, Nat.mul_comm, mul_turn, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm]
    rfl

/-! ## Exact masses -/

theorem square_split (p q : Nat) : (p + q) * (p + q) = p * p + q * q + 2 * p * q := by
  simp only [-eq_self, Naturals.two_mul, Nat.mul_add, add_mul_split]
  simp only [-eq_self, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rfl

/-- **The wrong-cascade mass, in closed form.** `(p²+q²)·W_m = q²·((p+q)^(2m) − (2pq)^m)`,
written without subtraction. -/
theorem wrong_closed (p q : Nat) : ∀ m,
    (p * p + q * q) * wrongMass p q m + q * q * (2 * p * q) ^ m = q * q * (p + q) ^ (2 * m)
  | 0 => by
    change (p * p + q * q) * 0 + q * q * 1 = q * q * 1
    rw [Nat.mul_zero, Nat.zero_add]
  | m + 1 => by
    have ih := wrong_closed p q m
    change (p * p + q * q) * ((p + q) * (p + q) * wrongMass p q m + q * q * (2 * p * q) ^ m) +
        q * q * ((2 * p * q) ^ m * (2 * p * q)) = q * q * ((p + q) ^ (2 * m) * (p + q) * (p + q))
    have lift : (p * p + q * q) * ((p + q) * (p + q) * wrongMass p q m + q * q * (2 * p * q) ^ m) +
        q * q * ((2 * p * q) ^ m * (2 * p * q)) =
        (p + q) * (p + q) * ((p * p + q * q) * wrongMass p q m + q * q * (2 * p * q) ^ m) := by
      rw [square_split]
      generalize p * p + q * q = c
      generalize 2 * p * q = d
      generalize q * q = Q
      generalize wrongMass p q m = W
      generalize d ^ m = N
      simp only [-eq_self, Nat.mul_add, add_mul_split]
      simp only [-eq_self, Nat.mul_comm, mul_turn, Nat.add_assoc]
      rfl
    rw [lift, ih]
    generalize (p + q) ^ (2 * m) = T
    simp only [-eq_self, Nat.mul_comm, mul_turn]
    rfl

/-- **The right-cascade mass, in closed form.** `(p²+q²)·R_m = p²·((p+q)^(2m) − (2pq)^m)`. -/
theorem right_closed (p q : Nat) : ∀ m,
    (p * p + q * q) * rightMass p q m + p * p * (2 * p * q) ^ m = p * p * (p + q) ^ (2 * m)
  | 0 => by
    change (p * p + q * q) * 0 + p * p * 1 = p * p * 1
    rw [Nat.mul_zero, Nat.zero_add]
  | m + 1 => by
    have ih := right_closed p q m
    change (p * p + q * q) * ((p + q) * (p + q) * rightMass p q m + p * p * (2 * p * q) ^ m) +
        p * p * ((2 * p * q) ^ m * (2 * p * q)) = p * p * ((p + q) ^ (2 * m) * (p + q) * (p + q))
    have lift : (p * p + q * q) * ((p + q) * (p + q) * rightMass p q m + p * p * (2 * p * q) ^ m) +
        p * p * ((2 * p * q) ^ m * (2 * p * q)) =
        (p + q) * (p + q) * ((p * p + q * q) * rightMass p q m + p * p * (2 * p * q) ^ m) := by
      rw [square_split]
      generalize p * p + q * q = c
      generalize 2 * p * q = d
      generalize p * p = P
      generalize rightMass p q m = R
      generalize d ^ m = N
      simp only [-eq_self, Nat.mul_add, add_mul_split]
      simp only [-eq_self, Nat.mul_comm, mul_turn, Nat.add_assoc]
      rfl
    rw [lift, ih]
    generalize (p + q) ^ (2 * m) = T
    simp only [-eq_self, Nat.mul_comm, mul_turn]
    rfl

/-- The two cascades in the ratio of the squared weights: `p²·W_m = q²·R_m`. -/
theorem cascade_ratio (p q : Nat) : ∀ m, p * p * wrongMass p q m = q * q * rightMass p q m
  | 0 => rfl
  | m + 1 => by
    show p * p * ((p + q) * (p + q) * wrongMass p q m + q * q * (2 * p * q) ^ m) =
      q * q * ((p + q) * (p + q) * rightMass p q m + p * p * (2 * p * q) ^ m)
    rw [Nat.mul_add (p * p), Nat.mul_add (q * q), mul_turn (p * p) ((p + q) * (p + q)),
      mul_turn (q * q) ((p + q) * (p + q)), cascade_ratio p q m, mul_turn (p * p) (q * q)]

/-- The three masses after `2*m` members make up the whole. -/
theorem masses_whole (p q m : Nat) :
    wrongMass p q m + rightMass p q m + (2 * p * q) ^ m = (p + q) ^ (2 * m) := by
  have e := expect_pairs p q (fun _ => 1) m
  have whole : expect p q (2 * m) (fun _ => 1) = (q + p) ^ (2 * m) :=
    (total_congr (fun w => Nat.one_mul (weight q p w)) _).trans (total_weight q p (2 * m))
  rw [whole, Nat.mul_one, Nat.mul_one, Nat.mul_one] at e
  exact e.symm.trans (congrArg (· ^ (2 * m)) (Nat.add_comm q p))

/-- Neither side leads by two. -/
def undecided (acts : List Bool) : Bool := !cascadeWrong acts && !cascadeRight acts

/-- **(b) Exact cascade masses.** Over the courses of `2*m` readings, a wrong reading weighing `q`
and a right one `p`, the acts heard in turn lead by two wrong with weight `wrongMass p q m`, by two
right with weight `rightMass p q m`, and are level with weight `(2*p*q)^m`. -/
theorem cascade_masses (p q m : Nat) :
    ConditionalWeights.share (Typicality.courses (2 * m)) (weight q p)
        (fun w => cascadeWrong (actsOf w)) = ⟨wrongMass p q m, (p + q) ^ (2 * m)⟩ ∧
      ConditionalWeights.share (Typicality.courses (2 * m)) (weight q p)
        (fun w => cascadeRight (actsOf w)) = ⟨rightMass p q m, (p + q) ^ (2 * m)⟩ ∧
      ConditionalWeights.share (Typicality.courses (2 * m)) (weight q p)
        (fun w => undecided (actsOf w)) =
          ⟨(2 * p * q) ^ m, (p + q) ^ (2 * m)⟩ := by
  unfold ConditionalWeights.share
  rw [ConditionalWeights.whole_typical, Nat.add_comm q p, ConditionalWeights.mass_eq_total,
    ConditionalWeights.mass_eq_total, ConditionalWeights.mass_eq_total]
  refine ⟨congrArg (fun x => ConditionalWeights.Share.mk x _) ?_,
    congrArg (fun x => ConditionalWeights.Share.mk x _) ?_,
    congrArg (fun x => ConditionalWeights.Share.mk x _) ?_⟩
  · rw [total_by_lead p q _ cascadeWrong (fun s => if isWrongCascade s = true then 1 else 0)
      (fun s a h => by rw [(led_of_fits s a h).1]), expect_pairs]
    change wrongMass p q m * 1 + rightMass p q m * 0 + (2 * p * q) ^ m * 0 = _
    rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
  · rw [total_by_lead p q _ cascadeRight (fun s => if isRightCascade s = true then 1 else 0)
      (fun s a h => by rw [(led_of_fits s a h).2]), expect_pairs]
    change wrongMass p q m * 0 + rightMass p q m * 1 + (2 * p * q) ^ m * 0 = _
    rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  · rw [total_by_lead p q _ undecided
      (fun s => if (!isWrongCascade s && !isRightCascade s) = true then 1 else 0)
      (fun s a h => by
        show (if (!cascadeWrong a && !cascadeRight a) = true then 1 else 0) = _
        rw [(led_of_fits s a h).1, (led_of_fits s a h).2]), expect_pairs]
    change wrongMass p q m * 0 + rightMass p q m * 0 + (2 * p * q) ^ m * 1 = _
    rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.zero_add]

/-! ## The majority of acts heard in turn -/

/-- The error mass of the majority of `2*m+1` acts heard in turn: a wrong cascade after `2*m`
members, whatever the last reading, or level acts and a wrong last reading. -/
def heardError (p q m : Nat) : Nat := (p + q) * wrongMass p q m + q * (2 * p * q) ^ m

/-- **The majority of `2*m+1` acts heard in turn errs with weight `heardError p q m`**, on the same
courses and weights as `JudgingTogether.jury_share`, where each member's own reading is counted. -/
theorem heard_share (p q m : Nat) :
    ConditionalWeights.share (Typicality.courses (2 * m + 1)) (weight q p)
        (fun w => JudgingTogether.maj (actsOf w)) = ⟨heardError p q m, (p + q) ^ (2 * m + 1)⟩ := by
  unfold ConditionalWeights.share
  rw [ConditionalWeights.whole_typical, Nat.add_comm q p, ConditionalWeights.mass_eq_total]
  apply congrArg (fun x => ConditionalWeights.Share.mk x _)
  rw [total_by_lead p q _ JudgingTogether.maj (fun s => if wrongAhead s = true then 1 else 0)
    (fun s a h => by rw [maj_of_fits s a h]), expect_succ, expect_pairs]
  change wrongMass p q m * (q * 1 + p * 1) + rightMass p q m * (q * 0 + p * 0) +
      (2 * p * q) ^ m * (q * 1 + p * 0) = (p + q) * wrongMass p q m + q * (2 * p * q) ^ m
  generalize wrongMass p q m = W
  generalize rightMass p q m = R
  generalize (2 * p * q) ^ m = N
  simp only [-eq_self, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  rw [Nat.mul_comm W, Nat.add_comm q p, Nat.mul_comm N]

/-- **(c) The majority error heard in turn, in closed form.**
`(p²+q²)·E_m + p·q²·(2pq)^m = q²·(p+q)^(2m+1) + p²·q·(2pq)^m`, for all weights. Read as shares with
`L = q²/(p²+q²)` and `r = 2pq/(p+q)²`: the error share is `L + r^m·(q/(p+q) − L)`. -/
theorem heard_closed (p q m : Nat) :
    (p * p + q * q) * heardError p q m + p * q * q * (2 * p * q) ^ m =
      q * q * (p + q) ^ (2 * m + 1) + p * p * q * (2 * p * q) ^ m := by
  have key := wrong_closed p q m
  change (p * p + q * q) * ((p + q) * wrongMass p q m + q * (2 * p * q) ^ m) +
      p * q * q * (2 * p * q) ^ m = q * q * ((p + q) ^ (2 * m) * (p + q)) + p * p * q * (2 * p * q) ^ m
  generalize wrongMass p q m = W at key ⊢
  generalize (2 * p * q) ^ m = N at key ⊢
  generalize (p + q) ^ (2 * m) = T at key ⊢
  have lift : (p * p + q * q) * ((p + q) * W + q * N) + p * q * q * N =
      (p + q) * ((p * p + q * q) * W + q * q * N) + p * p * q * N := by
    simp only [-eq_self, Nat.mul_add, add_mul_split]
    simp only [-eq_self, Nat.mul_comm, mul_turn, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]
    rfl
  rw [lift, key]
  simp only [-eq_self, Nat.mul_comm, mul_turn]
  rfl

/-- **The excess over the floor.** For `q ≤ p`,
`(p²+q²)·E_m = q²·(p+q)^(2m+1) + p·q·(p−q)·(2pq)^m`. -/
theorem heard_excess (p q m : Nat) (h : q ≤ p) :
    (p * p + q * q) * heardError p q m =
      q * q * (p + q) ^ (2 * m + 1) + p * q * (p - q) * (2 * p * q) ^ m := by
  apply add_right_cancel (p * q * q * (2 * p * q) ^ m)
  rw [heard_closed, Nat.add_assoc]
  apply congrArg (q * q * (p + q) ^ (2 * m + 1) + ·)
  generalize (2 * p * q) ^ m = N
  rw [← add_mul_split, ← Nat.mul_add, Naturals.sub_add_cancel h]
  simp only [-eq_self, Nat.mul_comm, mul_turn]
  rfl

/-- **(d) The floor.** For `0 < q < p` and every number `2*m+1` of members heard in turn, the
majority's error share stays strictly above `L = q²/(p²+q²)`:
`q²·(p+q)^(2m+1) < (p²+q²)·E_m`. -/
theorem heard_floor (p q m : Nat) (hq : 0 < q) (h : q < p) :
    q * q * (p + q) ^ (2 * m + 1) < (p * p + q * q) * heardError p q m := by
  rw [heard_excess p q m (Nat.le_of_lt h)]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.lt_trans hq h) hq)
    (SupportGated.sub_pos_of_lt h)) (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.lt_trans hq h)) hq)))

/-- At equal weights the floor is reached: the share is one half at every odd size. -/
theorem heard_fair (p m : Nat) :
    (p * p + p * p) * heardError p p m = p * p * (p + p) ^ (2 * m + 1) := by
  rw [heard_excess p p m (Nat.le_refl p), Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]

/-- **(d) The share tends to the floor.** For `q < p` and every `M`, from some size on the error
share exceeds `L` by less than `1/M`: `M·((p²+q²)·E_m − q²·(p+q)^(2m+1)) < (p²+q²)·(p+q)^(2m+1)`. -/
theorem heard_tends (p q M : Nat) (h : q < p) :
    ∃ K, ∀ m ≥ K, M * ((p * p + q * q) * heardError p q m - q * q * (p + q) ^ (2 * m + 1)) <
      (p * p + q * q) * (p + q) ^ (2 * m + 1) := by
  have pPos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le q) h
  have square : 2 * p * q < (p + q) ^ 2 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, square_split,
      Nat.add_comm (p * p + q * q)]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos pPos pPos) (Nat.le_add_right _ _))
  obtain ⟨K, first⟩ := powers_outgrow (2 * p * q) (M * (p * q * (p - q)))
  rw [ReadInTime.powers_eq_pow, ReadInTime.powers_eq_pow] at first
  have start := Nat.lt_of_lt_of_le first (Nat.pow_le_pow_left (Nat.succ_le_of_lt square) K)
  have basePos : 0 < (p + q) ^ 2 := Nat.lt_of_le_of_lt (Nat.zero_le _) square
  refine ⟨K, fun m hm => ?_⟩
  have grow : M * (p * q * (p - q)) * (2 * p * q) ^ m < ((p + q) ^ 2) ^ m := by
    induction hm with
    | refl => exact start
    | step hm ih =>
      rw [Nat.pow_succ, Nat.pow_succ ((p + q) ^ 2), ← mul_assoc_nat]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt square))
        (Nat.mul_lt_mul_of_pos_right ih basePos)
  rw [Loops.pow_mul_nat] at grow
  rw [heard_excess p q m (Nat.le_of_lt h), Naturals.add_sub_cancel_left, ← mul_assoc_nat]
  have sPos : 0 < p + q := Nat.lt_of_lt_of_le pPos (Nat.le_add_right p q)
  have cPos : 0 < p * p + q * q := Nat.lt_of_lt_of_le (Nat.mul_pos pPos pPos) (Nat.le_add_right _ _)
  exact Nat.lt_of_lt_of_le grow (Nat.le_trans (Nat.le_mul_of_pos_right _ sPos)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ cPos) (Nat.le_of_eq (Nat.mul_comm _ _))))

/-- **(d) Below one judge.** For `0 < q < p` and at least three members heard in turn, the
majority's error share is strictly below one judge's share `q/(p+q)`. -/
theorem heard_below_one (p q m : Nat) (hq : 0 < q) (h : q < p) :
    heardError p q (m + 1) * (p + q) < q * (p + q) ^ (2 * (m + 1) + 1) := by
  have whole := masses_whole p q (m + 1)
  have ratio := cascade_ratio p q (m + 1)
  have pPos : 0 < p := Nat.lt_trans hq h
  have wPos : 0 < wrongMass p q (m + 1) :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos hq hq)
      (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) pPos) hq))) (Nat.le_add_left _ _)
  change ((p + q) * wrongMass p q (m + 1) + q * (2 * p * q) ^ (m + 1)) * (p + q) <
    q * ((p + q) ^ (2 * (m + 1)) * (p + q))
  rw [← whole]
  generalize wrongMass p q (m + 1) = W at wPos ratio ⊢
  generalize rightMass p q (m + 1) = R at ratio ⊢
  generalize (2 * p * q) ^ (m + 1) = N
  have key : p * W < q * R := by
    cases Nat.lt_or_ge (p * W) (q * R) with
    | inl lt => exact lt
    | inr ge =>
      have up : q * (q * R) ≤ q * (p * W) := Nat.mul_le_mul_left q ge
      have strict : q * (p * W) < p * (p * W) :=
        Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos pPos wPos)
      rw [← mul_assoc_nat p p W, ratio] at strict
      rw [← mul_assoc_nat q q R] at up
      exact absurd (Nat.lt_of_le_of_lt up strict) (Nat.lt_irrefl _)
  have lhs : ((p + q) * W + q * N) * (p + q) =
      (q * (p + q) * W + q * (p + q) * N) + (p + q) * (p * W) := by
    simp only [-eq_self, Nat.mul_add, add_mul_split]
    simp only [-eq_self, Nat.mul_comm, mul_turn, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]
    rfl
  have rhs : q * ((W + R + N) * (p + q)) =
      (q * (p + q) * W + q * (p + q) * N) + (p + q) * (q * R) := by
    simp only [-eq_self, Nat.mul_add, add_mul_split]
    simp only [-eq_self, Nat.mul_comm, mul_turn, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]
    rfl
  rw [lhs, rhs]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left key
    (Nat.lt_of_lt_of_le pPos (Nat.le_add_right p q))) _

/-- **(e) The contrast, on the same readings.** For `0 < q < p`, from some size on, the majority
of the members' own readings counted (`JudgingTogether.errorMass`, its share by `jury_share`) errs
with a share below `L = q²/(p²+q²)`, while the majority of acts heard in turn stays above `L` at
every size (`heard_floor`). The first part is `JudgingTogether.jury_vanishes` at `M = p²+q²`. -/
theorem heard_vs_counted (p q : Nat) (hq : 0 < q) (h : q < p) :
    ∃ K, ∀ m ≥ K, (p * p + q * q) * JudgingTogether.errorMass p q m <
        q * q * (p + q) ^ (2 * m + 1) ∧
      q * q * (p + q) ^ (2 * m + 1) < (p * p + q * q) * heardError p q m := by
  obtain ⟨K, below⟩ := JudgingTogether.jury_vanishes p q (p * p + q * q) h
  exact ⟨K, fun m hm => ⟨Nat.lt_of_lt_of_le (below m hm)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hq hq)), heard_floor p q m hq h⟩⟩

/-- One more pair of members heard in turn, without subtraction. -/
theorem heard_step_split (p q m : Nat) :
    heardError p q (m + 1) + p * p * q * (2 * p * q) ^ m =
      (p + q) * (p + q) * heardError p q m + p * q * q * (2 * p * q) ^ m := by
  change (p + q) * ((p + q) * (p + q) * wrongMass p q m + q * q * (2 * p * q) ^ m) +
      q * ((2 * p * q) ^ m * (2 * p * q)) + p * p * q * (2 * p * q) ^ m =
    (p + q) * (p + q) * ((p + q) * wrongMass p q m + q * (2 * p * q) ^ m) +
      p * q * q * (2 * p * q) ^ m
  rw [Nat.mul_add (p + q), mul_turn (p + q) ((p + q) * (p + q)), Nat.mul_add ((p + q) * (p + q))]
  generalize (p + q) * (p + q) * ((p + q) * wrongMass p q m) = A
  generalize (2 * p * q) ^ m = N
  simp only [-eq_self, Naturals.two_mul, Nat.mul_add, add_mul_split]
  simp only [-eq_self, Nat.mul_comm, mul_turn, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rfl

/-- **One more pair of members heard in turn.** For `q ≤ p`,
`E_(m+1) + p·q·(p−q)·(2pq)^m = (p+q)²·E_m`: the exact counterpart of `JudgingTogether.jury_step`,
whose middle term `binom(2m+1, m)·(pq)^(m+1)·(p−q)` stands where `2^m·(pq)^(m+1)·(p−q)` stands
here. -/
theorem heard_step (p q m : Nat) (h : q ≤ p) :
    heardError p q (m + 1) + p * q * (p - q) * (2 * p * q) ^ m =
      (p + q) * (p + q) * heardError p q m := by
  apply add_right_cancel (p * q * q * (2 * p * q) ^ m)
  rw [← heard_step_split, Nat.add_assoc]
  apply congrArg (heardError p q (m + 1) + ·)
  generalize (2 * p * q) ^ m = N
  rw [← add_mul_split, ← Nat.mul_add, Naturals.sub_add_cancel h]
  simp only [-eq_self, Nat.mul_comm, mul_turn]
  rfl

theorem binom_mono : ∀ n k, Loops.binom n k ≤ Loops.binom (n + 1) k
  | n, 0 => Nat.le_of_eq ((Loops.binom_zero n).trans (Loops.binom_zero (n + 1)).symm)
  | n, k + 1 => show Loops.binom n (k + 1) ≤ Loops.binom n k + Loops.binom n (k + 1) from
      Nat.le_add_left _ _

/-- The middle of the odd Pascal row is at least a power of two: `2^m ≤ binom(2m+1, m)`. -/
theorem binom_middle : ∀ m, 2 ^ m ≤ Loops.binom (2 * m + 1) m
  | 0 => by decide
  | m + 1 => by
    have a : Loops.binom (2 * m + 1) m ≤ Loops.binom (2 * m + 2) m := binom_mono _ _
    have b : Loops.binom (2 * m + 1) m ≤ Loops.binom (2 * m + 2) (m + 1) :=
      show Loops.binom (2 * m + 1) m ≤ Loops.binom (2 * m + 1) m + Loops.binom (2 * m + 1) (m + 1)
        from Nat.le_add_right _ _
    calc 2 ^ (m + 1) = 2 ^ m * 2 := rfl
      _ ≤ Loops.binom (2 * m + 1) m * 2 := Nat.mul_le_mul_right 2 (binom_middle m)
      _ = Loops.binom (2 * m + 1) m + Loops.binom (2 * m + 1) m := by
        rw [Nat.mul_comm, Naturals.two_mul]
      _ ≤ Loops.binom (2 * m + 2) m + Loops.binom (2 * m + 2) (m + 1) := Nat.add_le_add a b
      _ = Loops.binom (2 * (m + 1) + 1) (m + 1) := rfl

/-- **Hearing in turn is never better than counting readings.** For `q ≤ p` and every odd number
`2*m+1` of members, on the same courses and weights, the majority of acts heard in turn errs at
least as much as the majority of the members' own readings counted:
`JudgingTogether.errorMass p q m ≤ heardError p q m`. By induction on pairs, comparing
`heard_step` with `JudgingTogether.jury_step` through `2^m ≤ binom(2m+1, m)`. Without `q ≤ p` it
can fail (`ge_counted_wall`). -/
theorem heard_ge_counted (p q : Nat) (h : q ≤ p) : ∀ m,
    JudgingTogether.errorMass p q m ≤ heardError p q m
  | 0 => by
    show q * 1 + (0 + 0) ≤ 0 + q * 1
    exact Nat.le_of_eq ((Nat.add_zero _).trans (Nat.zero_add _).symm)
  | m + 1 => by
    have js := JudgingTogether.jury_step p q m h
    have sq : (p + q) ^ 2 = (p + q) * (p + q) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [sq] at js
    have hs := heard_step p q m h
    have ih := heard_ge_counted p q h m
    have split : (2 * p * q) ^ m = 2 ^ m * (p * q) ^ m := by
      rw [mul_assoc_nat 2 p q, Naturals.mul_pow_eq]
    have yEq : p * q * (p - q) * (2 * p * q) ^ m = 2 ^ m * ((p * q) ^ m * (p * q) * (p - q)) := by
      rw [split]
      generalize p - q = d
      generalize (p * q) ^ m = P
      generalize 2 ^ m = t
      simp only [-eq_self, Nat.mul_comm, mul_turn]
      rfl
    have xEq : Loops.binom (2 * m + 1) m * (p * q) ^ (m + 1) * (p - q) =
        Loops.binom (2 * m + 1) m * ((p * q) ^ m * (p * q) * (p - q)) := by
      rw [Nat.pow_succ]
      exact mul_assoc_nat _ _ _
    have small : p * q * (p - q) * (2 * p * q) ^ m ≤
        Loops.binom (2 * m + 1) m * (p * q) ^ (m + 1) * (p - q) := by
      rw [yEq, xEq]
      exact Nat.mul_le_mul_right _ (binom_middle m)
    apply le_of_add_le_add_right (Loops.binom (2 * m + 1) m * (p * q) ^ (m + 1) * (p - q))
    calc JudgingTogether.errorMass p q (m + 1) +
          Loops.binom (2 * m + 1) m * (p * q) ^ (m + 1) * (p - q)
        = (p + q) * (p + q) * JudgingTogether.errorMass p q m := js
      _ ≤ (p + q) * (p + q) * heardError p q m := Nat.mul_le_mul_left _ ih
      _ = heardError p q (m + 1) + p * q * (p - q) * (2 * p * q) ^ m := hs.symm
      _ ≤ _ := Nat.add_le_add_left small _

/-- **Walls of the floor.** Without `q < p` the floor is reached, not exceeded: at weights (1,1)
and five members the share is one half exactly (`heard_fair`). Without `0 < q` nothing errs. With
one member (`m = 0`) the share is one judge's, so `heard_below_one` needs three or more. -/
theorem floor_walls :
    (1 * 1 + 1 * 1) * heardError 1 1 2 = 1 * 1 * (1 + 1) ^ (2 * 2 + 1) ∧ heardError 2 0 3 = 0 ∧
      heardError 2 1 0 * (2 + 1) = 1 * (2 + 1) ^ (2 * 0 + 1) := by decide

/-- **Wall of `heard_ge_counted`.** Without `q ≤ p` the comparison turns: where one reading is
worse than chance, at weights (1,2) and five members, the majority heard in turn errs with 188 and
the majority of readings counted with 192 (of 243). At three members the two coincide at every
weight, so a wall needs five. -/
theorem ge_counted_wall : heardError 1 2 2 = 188 ∧ JudgingTogether.errorMass 1 2 2 = 192 := by
  decide

/-- At three members hearing in turn and counting readings err alike; at five, heard in turn errs
more. At weights (2,1), eleven members heard in turn err on 35839 of 177147. -/
theorem three_five_eleven :
    heardError 2 1 1 = JudgingTogether.errorMass 2 1 1 ∧ heardError 2 1 2 = 55 ∧
      JudgingTogether.errorMass 2 1 2 = 51 ∧ heardError 2 1 5 = 35839 := by decide

/-! ## (a) The acts in turn: a cascade from a member that depends on the world -/

universe u

variable {W : Type u}

/-- Members acting in turn by the hearing rule, each on its own reading of the world
(`Becoming.Turns`, with readings and acts as error bits). -/
def hearing (r : Nat → W → Bool) : Turns W Bool Bool where
  coupling := r
  law := fun _ own before => hear own before

/-- **The hearing rule reads the member's own reading at some history, from every member on.**
So `Turns.cascade_through`, whose premise is reading only acts at every history, never applies;
the cascade is along the histories reached (`locked_wrong`). -/
theorem hearing_reads_own (r : Nat → W → Bool) (k : Nat) : ¬ (hearing r).ReadsOnlyActsFrom k :=
  fun only => absurd (show hear true [] = hear false [] from only k (Nat.le_refl k) true false [])
    (by decide)

theorem cascadeWrong_snoc {a : List Bool} (h : cascadeWrong a = true) :
    cascadeWrong (a ++ [true]) = true := by
  show decide (zeros (a ++ [true]) + 2 ≤ ones (a ++ [true])) = true
  rw [zeros_snoc_true, ones_snoc_true]
  exact decide_eq_true (Nat.le_succ_of_le (of_decide_eq_true (p := zeros a + 2 ≤ ones a) h))

theorem cascadeRight_snoc {a : List Bool} (h : cascadeRight a = true) :
    cascadeRight (a ++ [false]) = true := by
  show decide (ones (a ++ [false]) + 2 ≤ zeros (a ++ [false])) = true
  rw [ones_snoc_false, zeros_snoc_false]
  exact decide_eq_true (Nat.le_succ_of_le (of_decide_eq_true (p := ones a + 2 ≤ zeros a) h))

theorem wrong_lead_holds (r : Nat → W → Bool) (w : W) (k : Nat)
    (lead : cascadeWrong ((hearing r).acts w k) = true) :
    ∀ d, cascadeWrong ((hearing r).acts w (k + d)) = true
  | 0 => lead
  | d + 1 => by
    have ih := wrong_lead_holds r w k lead d
    show cascadeWrong ((hearing r).acts w (k + d) ++
      [hear (r (k + d) w) ((hearing r).acts w (k + d))]) = true
    rw [hear_of_wrong ih]
    exact cascadeWrong_snoc ih

theorem right_lead_holds (r : Nat → W → Bool) (w : W) (k : Nat)
    (lead : cascadeRight ((hearing r).acts w k) = true) :
    ∀ d, cascadeRight ((hearing r).acts w (k + d)) = true
  | 0 => lead
  | d + 1 => by
    have ih := right_lead_holds r w k lead d
    show cascadeRight ((hearing r).acts w (k + d) ++
      [hear (r (k + d) w) ((hearing r).acts w (k + d))]) = true
    rw [hear_of_right ih]
    exact cascadeRight_snoc ih

/-- **(a) A wrong cascade from the member at which the lead reaches two.** In a world where the
acts before member `k` lead by two wrong, every member from `k` on acts wrong whatever its reading:
the premise of `ReachedCascade` at this world's run (`Turns.ReadsOnlyActsAlong k w`); so every world
alike with this one in the readings before `k` gives the same acts to every number of members (by
`Turns.acts_alike_along`). Where `k` is depends on the world (`start_depends_on_world`), and on the
worlds of all reading sequences no fixed `k` serves every world (`no_fixed_member`). -/
theorem locked_wrong (r : Nat → W → Bool) (w : W) (k : Nat)
    (lead : cascadeWrong ((hearing r).acts w k) = true) :
    (∀ n, k ≤ n → (hearing r).act w n = true) ∧ (hearing r).ReadsOnlyActsAlong k w ∧
      ∀ w', (hearing r).AlikeBefore k w w' → ∀ n, (hearing r).acts w n = (hearing r).acts w' n := by
  have held : ∀ n, k ≤ n → cascadeWrong ((hearing r).acts w n) = true := by
    intro n hn
    obtain ⟨d, e⟩ := le_dest hn
    rw [e]
    exact wrong_lead_holds r w k lead d
  have along : (hearing r).ReadsOnlyActsAlong k w := fun n hn o o' =>
    (hear_of_wrong (held n hn) o).trans (hear_of_wrong (held n hn) o').symm
  exact ⟨fun n hn => hear_of_wrong (held n hn) _, along,
    fun w' alike => Turns.acts_alike_along (Turns.lawAlikeAlong_of_along along w') alike⟩

/-- **(a) The same for a right cascade.** -/
theorem locked_right (r : Nat → W → Bool) (w : W) (k : Nat)
    (lead : cascadeRight ((hearing r).acts w k) = true) :
    (∀ n, k ≤ n → (hearing r).act w n = false) ∧ (hearing r).ReadsOnlyActsAlong k w ∧
      ∀ w', (hearing r).AlikeBefore k w w' → ∀ n, (hearing r).acts w n = (hearing r).acts w' n := by
  have held : ∀ n, k ≤ n → cascadeRight ((hearing r).acts w n) = true := by
    intro n hn
    obtain ⟨d, e⟩ := le_dest hn
    rw [e]
    exact right_lead_holds r w k lead d
  have along : (hearing r).ReadsOnlyActsAlong k w := fun n hn o o' =>
    (hear_of_right (held n hn) o).trans (hear_of_right (held n hn) o').symm
  exact ⟨fun n hn => hear_of_right (held n hn) _, along,
    fun w' alike => Turns.acts_alike_along (Turns.lawAlikeAlong_of_along along w') alike⟩

/-- Where the acts of a run stand after `n` members. -/
def leadIn (r : Nat → W → Bool) (w : W) : Nat → Lead
  | 0 => .even
  | n + 1 => step (leadIn r w n) (r n w)

theorem fits_turns (r : Nat → W → Bool) (w : W) : ∀ n, Fits (leadIn r w n) ((hearing r).acts w n)
  | 0 => rfl
  | n + 1 => fits_step _ (r n w) _ (fits_turns r w n)

/-- Readings alternating wrong, right, wrong, right, … -/
def alternate : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => alternate n

theorem alternate_succ : ∀ n, alternate (n + 1) = !alternate n
  | 0 => rfl
  | n + 1 => by
    show alternate n = !alternate (n + 1)
    rw [alternate_succ n]
    generalize alternate n = b
    cases b <;> rfl

theorem alternate_level : ∀ n,
    (leadIn (fun n (w : Nat → Bool) => w n) alternate n = .even ∧ alternate n = true) ∨
      (leadIn (fun n (w : Nat → Bool) => w n) alternate n = .wrongByOne ∧ alternate n = false)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | n + 1 => match alternate_level n with
    | Or.inl ⟨e, a⟩ => Or.inr ⟨(congr (congrArg step e) a).trans rfl,
        (alternate_succ n).trans (congrArg (!·) a)⟩
    | Or.inr ⟨e, a⟩ => Or.inl ⟨(congr (congrArg step e) a).trans rfl,
        (alternate_succ n).trans (congrArg (!·) a)⟩

/-- **No fixed member from which every world reads only acts, on the worlds of all reading
sequences** (`W = Nat → Bool`, `r n w = w n`). With readings alternating, the acts never lead by
two, so every member acts on its own reading: for no `k` does `Turns.ReadsOnlyActsAlong k` hold at
every world, so there `Turns.cascade_through_along` does not apply to the hearing rule. On other
couplings it can: with every reading wrong, the premise holds from member `2` at every world
(`scripted_fixed_member`). The cascade's start is a member that depends on the world
(`locked_wrong`). -/
theorem no_fixed_member (k : Nat) :
    ¬ ∀ w, (hearing (fun n (w : Nat → Bool) => w n)).ReadsOnlyActsAlong k w := fun all =>
  have h := all alternate k (Nat.le_refl k) true false
  have fits := fits_turns (fun n (w : Nat → Bool) => w n) alternate k
  match alternate_level k with
  | Or.inl ⟨e, _⟩ => by
    rw [e] at fits
    have led := led_of_fits .even _ fits
    exact absurd ((hear_eq led.1 led.2 true).symm.trans (h.trans (hear_eq led.1 led.2 false)))
      (by decide)
  | Or.inr ⟨e, _⟩ => by
    rw [e] at fits
    have led := led_of_fits .wrongByOne _ fits
    exact absurd ((hear_eq led.1 led.2 true).symm.trans (h.trans (hear_eq led.1 led.2 false)))
      (by decide)

/-- **Wall of `no_fixed_member`: a scripted prefix.** Where every reading is wrong whatever the
world, the acts lead by two wrong at member `2` at every world, so `Turns.ReadsOnlyActsAlong 2`
holds at every world, the premise of `Turns.cascade_through_along`: `no_fixed_member` needs
worlds that give every sequence of readings. -/
theorem scripted_fixed_member : ∀ w : W, (hearing (fun _ _ => true)).ReadsOnlyActsAlong 2 w :=
  fun w => (locked_wrong (fun _ _ => true) w 2 rfl).2.1

/-- **(a) Before the lead reaches two, each act is the member's own reading.** -/
theorem own_before_lead (r : Nat → W → Bool) (w : W) (n : Nat)
    (hw : cascadeWrong ((hearing r).acts w n) = false)
    (hr : cascadeRight ((hearing r).acts w n) = false) : (hearing r).act w n = r n w :=
  (hear_eq hw hr _).trans rfl

/-- **Where the cascade begins depends on the world**, and a wrong cascade can carry the majority
of acts against the majority of readings. Readings listed first member first. With readings wrong,
wrong, the lead reaches two at member `2`; with wrong, right, wrong, wrong only at member `4`. With
readings wrong, wrong, right, right, right, three of five readings are right and all five acts are
wrong. -/
theorem start_depends_on_world :
    let T := hearing (fun n (w : List Bool) => Law.memberAt false w n)
    cascadeWrong (T.acts [true, true] 1) = false ∧ cascadeWrong (T.acts [true, true] 2) = true ∧
      cascadeWrong (T.acts [true, false, true, true] 3) = false ∧
      cascadeWrong (T.acts [true, false, true, true] 4) = true ∧
      T.acts [true, true, false, false, false] 5 = [true, true, true, true, true] ∧
      JudgingTogether.maj [true, true, false, false, false] = false := by decide

/-- Member `n`'s reading in a course listed latest reading first, as `Typicality.courses` lists. -/
def readingOf (n : Nat) : List Bool → Bool
  | [] => false
  | b :: w => if n = w.length then b else readingOf n w

theorem acts_cons (b : Bool) (w : List Bool) : ∀ n, n ≤ w.length →
    (hearing readingOf).acts (b :: w) n = (hearing readingOf).acts w n
  | 0, _ => rfl
  | n + 1, h => by
    have lt : n < w.length := h
    have same : readingOf n (b :: w) = readingOf n w := if_neg (Naturals.ne_of_lt lt)
    show (hearing readingOf).acts (b :: w) n ++
        [hear (readingOf n (b :: w)) ((hearing readingOf).acts (b :: w) n)] =
      (hearing readingOf).acts w n ++ [hear (readingOf n w) ((hearing readingOf).acts w n)]
    rw [acts_cons b w n (Nat.le_of_lt lt), same]

/-- **The counted acts are the acts in turn.** On a course of readings, `actsOf` is the list of
acts of `Turns.acts` for members reading the course in order. -/
theorem actsOf_turns : ∀ w : List Bool, actsOf w = (hearing readingOf).acts w w.length
  | [] => rfl
  | b :: w => by
    have own : readingOf w.length (b :: w) = b := if_pos rfl
    show actsOf w ++ [hear b (actsOf w)] = (hearing readingOf).acts (b :: w) w.length ++
      [hear (readingOf w.length (b :: w)) ((hearing readingOf).acts (b :: w) w.length)]
    rw [acts_cons b w w.length (Nat.le_refl _), ← actsOf_turns w, own]

/-- **`heard_share` read on the acts in turn** (`Becoming.Turns.acts` of `hearing`). -/
theorem heard_share_turns (p q m : Nat) :
    ConditionalWeights.share (Typicality.courses (2 * m + 1)) (weight q p)
        (fun w => JudgingTogether.maj ((hearing readingOf).acts w w.length)) =
      ⟨heardError p q m, (p + q) ^ (2 * m + 1)⟩ := by
  rw [← heard_share p q m]
  unfold ConditionalWeights.share
  apply congrArg (fun x => ConditionalWeights.Share.mk x _)
  apply ConditionalWeights.mass_congr
  intro w
  rw [actsOf_turns]

end CascadeError
end Becoming
