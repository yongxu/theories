import Becoming.FreeEnergyCounting
import Becoming.Typicality
import Becoming.Loops
import Becoming.ReadInTime
import Becoming.LegacyPrelude

/-!
# Mean wealth and growth on a shared course

Two environments have natural weights p and q. They draw afresh each step. Each type
starts with one unit and multiplies it by its own factor for the environment drawn.
The arithmetic step gives the exact mean. The larger geometric block wins on a share
tending to one, even against a type with greater mean offspring. At even money a stake
a out of c has factors (c+a)/c and (c-a)/c for c positive. With 0 < q < p, staking
everything uniquely maximizes mean wealth at every positive horizon. Only the all-win
courses survive, of weight p^n out of (p+q)^n. Any smaller stake survives every finite
course. On the grid c = p+q the Kelly stake p-q keeps 2q out of c in reserve and beats
each other fixed stake on a share of courses tending to one. At any positive grid size c,
the benchmark wealth ratio on a length-n course is weight (2p) (2q) / (p+q)^n when
p+q > 0. At each fixed horizon a capped adaptive stake reaches r times that wealth on
at most 1/r of the weight for r > 0. Fair all-in betting attains the bound. This is the
Markov form of the fixed-horizon numeraire property (its expectation form is the adaptive
total); Breiman's almost-sure optimality is a separate claim. The benchmark is the
proportional (Kelly) allocation p/S, q/S at every p, q; for q <= p it is the up stake (p-q)/S.
A geometric block below holding takes wealth below every fixed positive fraction of
its start on a share tending to one, even when the arithmetic mean grows.
If both factors reach the holding factor, every course keeps up (`above_holding`).
Repeated down moves have product dⁿ (`all_down_weight`), giving a supported loss at
every positive horizon when d < c and q > 0 (`all_down_below`). For ordered factors
and positive down weight this decides the every-course bound (`all_above_holding_iff`).

The mean calls the product and total laws of Typicality. The course comparison calls its
frequency bound and the outgrowth of powers. Kelly calls the two-part allocation bound.
Read with counts as outcome weights and stakes as bets, FreeEnergyCounting.bound is the
fully invested horse-race Kelly law at any fixed positive odds (the odds factor out),
with kelly its two-part case through two_parts. This is a recognition.
The adaptive total pairs the two extensions of each history. Summing the threshold
inequality gives the numeraire bound by Markov's argument. The fraction law calls
bet_hedging after Bernoulli's inequality supplies a scaled holding factor one unit lower.
The n-step mean comparison uses the one-step comparison. The Kelly course comparison
uses the equality condition in the allocation bound and the geometric-block comparison.
kelly_ahead's local facts became a call of kelly_factors, a small union by proof; the
f = 1 case of below_every_fraction is bet_hedging at (c, c), a recognition.
This is a leaf because compounded stakes specialize those counting results. Bet-hedging
reads the two products as offspring on the same environmental course. The all-win event
is recognized in ConditionalWeights.mass_meetsEach and PL's unlanded SurvivingDraws.mass_all.
EV17's unlanded SelectionHorizon is cited without an import for its comparison at group ending.

The strict growth gap matters: identical types tie on every course. Copying one draw
changes the all-in survival share. A loss can erase the entire stake, and positive
wealth at every finite time allows arbitrarily small fractions of the starting wealth.
Even under a strict gap the above-start share can rise between consecutive horizons.
At a zero grid the one-step numeraire test counts every course. An uncapped stake can
violate the bound at one step: in the Lean natural subtraction truncates its loss, and in
ordinary arithmetic the loss would make wealth negative, where Markov's argument fails.
At equal weights holding everything back ties the all-in mean. When losses have greater
weight, natural subtraction makes the Kelly equality test admit a stake below the bound.
-/

namespace Becoming
namespace RuinAndTime

open Typicality

/-- Product accumulated in one block of p up environments and q down environments. -/
def G (p q u d : Nat) := u ^ p * d ^ q

/-- Weight of a Boolean event among all n-step courses. -/
def mass (p q n : Nat) (event : List Bool → Bool) : Nat :=
  Becoming.mass (Typicality.courses n) (weight p q) event

/-- The weighted sum of endpoints, before division by the total course weight. -/
theorem mean (p q u d n : Nat) :
    total (Typicality.courses n) (fun w => weight p q w * weight u d w) = (p*u + q*d)^n :=
  (total_congr (weight_mul p q u d) _).trans (total_weight _ _ _)

/-- Wealth numerator with the most recent outcome at the head, as in `courses`.
The stake for that outcome sees only the earlier course in the tail. -/
def stakeWealth (c : Nat) (a : List Bool → Nat) : List Bool → Nat
  | [] => 1
  | true :: w => (c + a w) * stakeWealth c a w
  | false :: w => (c - a w) * stakeWealth c a w

theorem stakeWealth_const (c a : Nat) : ∀ w,
    stakeWealth c (fun _ => a) w = weight (c+a) (c-a) w
  | [] => rfl
  | true :: w => congrArg ((c+a) * ·) (stakeWealth_const c a w)
  | false :: w => congrArg ((c-a) * ·) (stakeWealth_const c a w)

-- The unweighted constant-stake sum specializes total_weight. For unequal draw
-- weights, mean first multiplies the draw weight and the return at each step.
example (c a n : Nat) : total (Typicality.courses n) (stakeWealth c (fun _ => a)) =
    ((c+a)+(c-a))^n :=
  (total_congr (stakeWealth_const c a) _).trans (total_weight _ _ _)

/-- Both extensions together have 2c times their parent's wealth, for every capped stake. -/
theorem adaptive_total (c : Nat) (a : List Bool → Nat) (cap : ∀ w, a w ≤ c) :
    ∀ n, total (Typicality.courses n) (stakeWealth c a) = (2*c)^n
  | 0 => rfl
  | n+1 => by
    have pair (w : List Bool) : stakeWealth c a (true :: w) + stakeWealth c a (false :: w) =
        (2*c) * stakeWealth c a w := by
      change (c+a w) * _ + (c-a w) * _ = _
      rw [← add_mul_split, Nat.add_assoc, add_sub_of_le (cap w), Nat.two_mul]
    rw [Typicality.courses, total_extend, total_congr pair, total_mul, adaptive_total c a cap n,
      Nat.pow_succ, Nat.mul_comm]

theorem kelly_factors (p q : Nat) (edge : q ≤ p) :
    (p+q)+(p-q) = 2*p ∧ (p+q)-(p-q) = 2*q := by
  constructor
  · rw [Nat.add_assoc, add_sub_of_le edge, Nat.two_mul]
  · apply add_right_cancel (p-q)
    have feasible := Nat.le_trans (Nat.sub_le p q) (Nat.le_add_right p q)
    rw [Naturals.sub_add_cancel feasible, Nat.two_mul, Nat.add_assoc, add_sub_of_le edge, Nat.add_comm q p]

theorem kelly_wealth (p q : Nat) (edge : q ≤ p) (w : List Bool) :
    stakeWealth (p+q) (fun _ => p-q) w = weight (2*p) (2*q) w := by
  obtain ⟨up, down⟩ := kelly_factors p q edge
  rw [stakeWealth_const, up, down]

theorem holding_weight (c : Nat) (w : List Bool) : weight c c w = c^w.length := by
  rw [weight_pow, ← Naturals.pow_add, ones_add_zeros]

/-- Each factor can be compared directly with the factor for holding still. -/
theorem above_holding {c u d : Nat} (up : c ≤ u) (down : c ≤ d) (w : List Bool) :
    c ^ w.length ≤ weight u d w := by
  rw [← holding_weight, weight_pow, weight_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left up _) (Nat.pow_le_pow_left down _)

theorem all_down_weight (u d : Nat) : ∀ n, weight u d (List.replicate n false) = d ^ n
  | 0 => rfl
  | n+1 => (congrArg (d * ·) (all_down_weight u d n)).trans (Nat.mul_comm _ _)

/-- The all-down course witnesses a loss at every positive horizon. -/
theorem all_down_below (p q u d c n : Nat) (loss : d < c) (down : 0 < q) (time : 0 < n) :
    let w := List.replicate n false
    w ∈ Typicality.courses n ∧ weight p q w = q ^ n ∧ 0 < q ^ n ∧
      weight u d w = d ^ n ∧ d ^ n < c ^ n := by
  refine ⟨mem_courses_iff.mpr (GrammarLaws.length_replicate false n),
    all_down_weight p q n, Nat.pow_pos down, all_down_weight u d n, ?_⟩
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 time)
  | succ n =>
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.pow_le_pow_left (Nat.le_of_lt loss) n))
      (Nat.mul_lt_mul_of_pos_left loss (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le d) loss)))

/-- With an ordered pair of factors and positive down weight, the down factor alone
decides whether every supported course keeps up with holding at this horizon. -/
theorem all_above_holding_iff (p q u d c n : Nat) (ordered : d ≤ u) (down : 0 < q)
    (time : 0 < n) :
    (∀ w ∈ Typicality.courses n, 0 < weight p q w → c ^ n ≤ weight u d w) ↔ c ≤ d := by
  constructor
  · intro every
    apply Nat.ge_of_not_lt
    intro loss
    obtain ⟨inside, pw, pos, wealth, less⟩ := all_down_below p q u d c n loss down time
    exact Nat.not_le_of_gt less (wealth ▸ every _ inside (pw ▸ pos))
  · intro holds w inside _
    rw [← mem_courses_iff.mp inside]
    exact above_holding (Nat.le_trans holds ordered) holds w

theorem scaled_weight (s u d : Nat) (w : List Bool) :
    weight (s*u) (s*d) w = s^w.length * weight u d w := by
  rw [← weight_mul, holding_weight]

/-- At a fixed horizon, r times the mass reaching r times Kelly wealth is at most the
whole mass: the Markov form of the fixed-horizon numeraire property, in counts, not
Breiman's almost-sure optimality. It needs no divisibility or up advantage; Kelly here is
the proportional allocation p/S, q/S, which for q <= p is the up stake (p-q)/S. -/
theorem kelly_numeraire (p q c r n : Nat) (a : List Bool → Nat)
    (cap : ∀ w, a w ≤ c) (pos : 0 < c) :
    r * mass p q n (fun w => decide (r * weight (2*p) (2*q) w * c^n ≤
      stakeWealth c a w * (p+q)^n)) ≤ (p+q)^n := by
  let event := fun w => decide (r * weight (2*p) (2*q) w * c^n ≤ stakeWealth c a w * (p+q)^n)
  let D := (2*c)^n
  change r * mass p q n event ≤ _
  apply Nat.le_of_mul_le_mul_left (c := D) _ (Nat.pow_pos (Nat.mul_pos (by decide : 0 < 2) pos))
  calc
    D * (r * mass p q n event) = total (Typicality.courses n)
        (fun w => (D*r) * (if event w then weight p q w else 0)) := by
          rw [total_mul, mul_assoc_nat, mass, ConditionalWeights.mass_eq_total]
    _ ≤ total (Typicality.courses n) (fun w => stakeWealth c a w * (p+q)^n) := by
      apply total_le_mem
      intro w mem
      change (D*r) * (if event w then weight p q w else 0) ≤ stakeWealth c a w * (p+q)^n
      by_cases hit : event w = true
      · have threshold : r * weight (2*p) (2*q) w * c^n ≤ stakeWealth c a w * (p+q)^n :=
          of_decide_eq_true hit
        rw [if_pos hit]
        calc
          D*r * weight p q w = (r * weight p q w) * D :=
            (mul_assoc_nat _ _ _).trans (Nat.mul_comm _ _)
          _ = r * weight (2*p) (2*q) w * c^n := by
            dsimp only [D]
            rw [scaled_weight, mem_courses_iff.mp mem, Naturals.mul_pow_eq,
              ← mul_assoc_nat (r * weight p q w), mul_assoc_nat r, Nat.mul_comm (weight p q w)]
          _ ≤ _ := threshold
      · rw [if_neg hit, Nat.mul_zero]
        exact Nat.zero_le _
    _ = D * (p+q)^n := by rw [total_mul_right, adaptive_total c a cap]

theorem allIn_indicator (p q : Nat) : ∀ w : List Bool,
    (if decide (0 < weight 2 0 w) then weight p q w else 0) = weight p 0 w
  | [] => rfl
  | false :: w => by
    have no : ¬0 < weight 2 0 (false :: w) := by
      show ¬0 < 0 * weight 2 0 w
      rw [Nat.zero_mul]
      exact Nat.lt_irrefl _
    exact (if_neg (show ¬decide (0 < weight 2 0 (false :: w)) = true from
      fun b => no (of_decide_eq_true b))).trans (Nat.zero_mul _).symm
  | true :: w => by
    change (if decide (0 < 2 * weight 2 0 w) then p * weight p q w else 0) = p * weight p 0 w
    rw [← allIn_indicator p q w]
    by_cases h : 0 < weight 2 0 w
    · rw [if_pos (decide_eq_true h), if_pos (decide_eq_true (Nat.mul_pos (by decide) h))]
    · have z : weight 2 0 w = 0 := Nat.eq_zero_of_not_pos h
      have no : ¬0 < 2 * weight 2 0 w := by rw [z, Nat.mul_zero]; exact Nat.lt_irrefl _
      rw [if_neg (fun b => no (of_decide_eq_true b)), if_neg (fun b => h (of_decide_eq_true b)), Nat.mul_zero]

/-- Only the all-win courses keep an all-in stake alive. -/
theorem allIn (p q n : Nat) : mass p q n (fun w => decide (0 < weight 2 0 w)) = p^n :=
  (ConditionalWeights.mass_eq_total _ _ _).trans
    ((total_congr (allIn_indicator p q) _).trans (total_weight p 0 n))

/-- With an up advantage the all-in stake is the unique maximizer of the one-step mean. -/
theorem mean_max (p q c a : Nat) (edge : q < p) (stake : a ≤ c) :
    p*(c+a) + q*(c-a) ≤ 2*p*c ∧ (p*(c+a) + q*(c-a) = 2*p*c ↔ a = c) := by
  have split : p*(c+a) + p*(c-a) = 2*p*c := by
    rw [← Nat.mul_add, Nat.add_assoc, add_sub_of_le stake, Nat.two_mul, add_mul_split, Nat.mul_add]
  have weak := Nat.mul_le_mul_right (c-a) (Nat.le_of_lt edge)
  constructor
  · exact Nat.le_trans (Nat.add_le_add_left weak _) (Nat.le_of_eq split)
  · constructor
    · intro eq
      by_cases full : a = c
      · exact full
      · have strict := Nat.mul_lt_mul_of_pos_right edge (SupportGated.sub_pos_of_lt (Nat.lt_of_le_of_ne stake full))
        exact absurd eq (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left strict _)
          (Nat.le_of_eq split)))
    · intro full
      subst a
      rw [sub_eq_zero_of_le (Nat.le_refl c), Nat.mul_zero, Nat.add_zero] at split ⊢
      exact split

/-- At every positive horizon the all-in stake alone attains the largest weighted endpoint sum. -/
theorem mean_max_n (p q c a n : Nat) (edge : q < p) (stake : a ≤ c) :
    let endpoints := total (Typicality.courses (n+1)) (fun w => weight p q w * weight (c+a) (c-a) w)
    endpoints ≤ (2*p*c)^(n+1) ∧ (endpoints = (2*p*c)^(n+1) ↔ a = c) := by
  dsimp only
  rw [mean]
  obtain ⟨bound, attains⟩ := mean_max p q c a edge stake
  refine ⟨Nat.pow_le_pow_left bound _, ⟨?_, ?_⟩⟩
  · intro eq
    by_cases full : a = c
    · exact full
    · have strict := Nat.lt_of_le_of_ne bound (fun h => full (attains.mp h))
      exact absurd eq (Nat.ne_of_lt (FreeEnergyCounting.pow_succ_lt_pow_succ strict n))
  · exact fun full => congrArg (fun b : Nat => b^(n+1)) (attains.mpr full)

/-- A reserve leaves both factors positive on every finite course. -/
theorem survives (c a : Nat) (reserve : a < c) : ∀ w, 0 < weight (c+a) (c-a) w
  | [] => Nat.zero_lt_one
  | true :: w => Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) reserve)
      (Nat.le_add_right _ _)) (survives c a reserve w)
  | false :: w => Nat.mul_pos (SupportGated.sub_pos_of_lt reserve) (survives c a reserve w)

theorem scale_block (s p q u d : Nat) :
    s^(p+q) * G p q u d = G p q (s*u) (s*d) := by
  unfold G
  rw [Naturals.pow_add, Naturals.mul_pow_eq, Naturals.mul_pow_eq, Naturals.mul_mul_mul_comm]

/-- The Kelly fraction for even-money stakes, including its exact equality condition. -/
theorem kelly (p q c a : Nat) (edge : q ≤ p) (stake : a ≤ c) :
    (p+q)^(p+q) * G p q (c+a) (c-a) ≤ c^(p+q) * G p q (2*p) (2*q) ∧
    ((p+q)^(p+q) * G p q (c+a) (c-a) = c^(p+q) * G p q (2*p) (2*q) ↔
      (p+q)*a = c*(p-q)) := by
  have sum : (c+a) + (c-a) = c*2 := by rw [Nat.mul_two, Nat.add_assoc, add_sub_of_le stake]
  have rhs : (c*2)^(p+q) * G p q p q = c^(p+q) * G p q (2*p) (2*q) := by
    rw [Naturals.mul_pow_eq, mul_assoc_nat, scale_block]
  have raw := FreeEnergyCounting.two_parts (c+a) (c-a) p q
  change _ ≤ ((c+a)+(c-a))^(p+q) * G p q p q at raw
  rw [sum, rhs] at raw
  refine ⟨raw, ?_⟩
  have leftover := congrArg (p * ·) (Naturals.sub_add_cancel stake)
  have diff := congrArg (· * c) (Naturals.sub_add_cancel edge)
  dsimp only at leftover diff
  rw [Nat.mul_add] at leftover
  rw [add_mul_split, Nat.mul_comm (p-q) c] at diff
  constructor
  · intro eq
    rw [← rhs, ← sum] at eq
    have prop := FreeEnergyCounting.proportional_of_two_parts_eq (c+a) (c-a) p q eq
    rw [add_mul_split, Nat.mul_comm c q, Nat.mul_comm a q] at prop
    rw [add_mul_split]
    apply add_right_cancel (q*c)
    calc
      p*a + q*a + q*c = (q*c + q*a) + p*a := by
        rw [Nat.add_comm (p*a + q*a) (q*c), Nat.add_comm (p*a) (q*a), Nat.add_assoc]
      _ = p*c := by rw [← prop, leftover]
      _ = c*(p-q) + q*c := diff.symm
  · intro prop
    rw [scale_block, scale_block]
    have s : (p+q)*(c+a) = c*(2*p) := by
      rw [Nat.mul_add, prop, add_mul_split, Nat.two_mul, Nat.mul_add, Nat.mul_comm c p]
      rw [Nat.add_assoc, Nat.add_comm (q*c), diff]
    have t : (p+q)*(c-a) = c*(2*q) := by
      have both := congrArg ((p+q) * ·) (Naturals.sub_add_cancel stake)
      dsimp only at both
      rw [Nat.mul_add, prop, add_mul_split p q c] at both
      rw [Nat.two_mul, Nat.mul_add, Nat.mul_comm c q]
      apply add_right_cancel (c*(p-q))
      rw [both, Nat.add_assoc, Nat.add_comm (q*c) (c*(p-q)), diff, Nat.add_comm]
    rw [s, t]

/-! ## The frequency deviation required for a reversed endpoint -/

/-- With q*x = p*y + t, raising the endpoint to p+q exposes t excess up factors. -/
theorem shifted_product (p q x y t u d : Nat) (gap : q*x = p*y + t) :
    (G x y u d)^(p+q) * d^t = (G p q u d)^(x+y) * u^t := by
  have hx : x*(p+q) = p*(x+y) + t := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm x p, Nat.mul_comm x q, gap, Nat.add_assoc]
  have hy : y*(p+q) + t = q*(x+y) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm y p, Nat.mul_comm y q, gap]
    exact Nat.add_right_comm _ _ _
  simp only [G, Naturals.mul_pow_eq, Loops.pow_mul_nat]
  rw [mul_assoc_nat, ← Naturals.pow_add, hx, hy, Naturals.pow_add, Naturals.mul_right_comm]

/-- A strict gap over K steps pays for one excess factor M. More than K*t steps
then give a strict gap even after t such factors. -/
theorem beyond_gap {a b m k n t : Nat} (gap : a < b) (block : m*a^k ≤ b^k)
    (enough : k*t < n) : m^t * a^n < b^n := by
  obtain ⟨r, hr⟩ := le_dest enough
  have cut : n = k*t + (r+1) := hr.trans (Nat.succ_add _ _)
  rw [cut, Naturals.pow_add a (k*t), Naturals.pow_add b (k*t), ← Loops.pow_mul_nat, ← mul_assoc_nat,
    ← Naturals.mul_pow_eq, ← Loops.pow_mul_nat]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left block t))
    (Nat.mul_lt_mul_of_pos_left (FreeEnergyCounting.pow_succ_lt_pow_succ gap _)
      (Nat.pow_pos (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le a) gap))))

theorem base_pos {a n : Nat} (used : 0 < n) (pos : 0 < a^n) : 0 < a := by
  cases n with
  | zero => exact absurd used (Nat.lt_irrefl _)
  | succ n => exact (Propagation.pos_of_mul_pos (show 0 < a^n*a from pos)).2

/-- The oriented endpoint implication on supported courses. Swapping the two environments
gives the other orientation, including draws of weight zero. -/
theorem reversed_gap {p q u d v z x y k t : Nat} (gap : G p q u d < G p q v z)
    (block : (u*z)*(G p q u d)^k ≤ (G p q v z)^k) (kp : 0 < k)
    (orient : q*x = p*y+t) (support : 0 < G x y p q) (rev : G x y v z ≤ G x y u d) :
    x+y ≤ k*t := by
  apply Nat.le_of_not_gt
  intro near
  have absorb := beyond_gap gap block near
  have denom : 0 < (d*v)^t := by
    cases t with
    | zero => exact Nat.zero_lt_one
    | succ t =>
      have qx : 0 < q*x := Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_of_eq orient.symm)
      have xp := (Propagation.pos_of_mul_pos qx).2
      have qp := (Propagation.pos_of_mul_pos qx).1
      have pp := base_pos xp ((Propagation.pos_of_mul_pos support).1)
      have win := Nat.lt_of_le_of_lt (Nat.zero_le _) gap
      have vp := base_pos pp ((Propagation.pos_of_mul_pos win).1)
      have zp := base_pos qp ((Propagation.pos_of_mul_pos win).2)
      have alive := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (n := x) vp)
        (Nat.pow_pos (n := y) zp)) rev
      have yp : 0 < y := by
        cases y with
        | succ y => exact Nat.succ_pos _
        | zero =>
          rw [Nat.mul_zero, Nat.zero_add] at orient
          have small := Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left x qp) (Nat.le_of_eq orient))
            (Nat.le_mul_of_pos_left (t+1) kp)
          exact absurd near (Nat.not_lt_of_le small)
      exact Nat.pow_pos (Nat.mul_pos (base_pos yp ((Propagation.pos_of_mul_pos alive).2)) vp)
  have shift (i j : Nat) := shifted_product p q x y t i j orient
  have bound : (G p q v z)^(x+y) * (d*v)^t ≤ (G p q u d)^(x+y) * (u*z)^t := by
    simp only [Naturals.mul_pow_eq]
    rw [Nat.mul_comm (d^t), ← mul_assoc_nat, ← shift, Naturals.mul_right_comm,
      ← mul_assoc_nat, ← shift]
    rw [mul_assoc_nat, mul_assoc_nat]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left rev _)
  have enlarged := Nat.le_mul_of_pos_right ((G p q v z)^(x+y)) denom
  rw [Nat.mul_comm ((u*z)^t)] at absorb
  exact Nat.not_lt_of_le (Nat.le_trans enlarged bound) absorb

/-- Bracket n between two consecutive multiples of a positive K. -/
theorem bracket (k : Nat) (kp : 0 < k) : ∀ n, ∃ j, k*j ≤ n ∧ n < k*(j+1)
  | 0 => ⟨0, Nat.le_refl _, (Nat.mul_one k).symm ▸ kp⟩
  | n+1 => by
    obtain ⟨j, lo, hi⟩ := bracket k kp n
    by_cases stays : n+1 < k*(j+1)
    · exact ⟨j, Nat.le_succ_of_le lo, stays⟩
    · refine ⟨j+1, Nat.ge_of_not_lt stays, ?_⟩
      rw [Nat.mul_succ k (j+1)]
      exact Nat.lt_of_le_of_lt hi (Nat.lt_add_of_pos_right kp)

/-- With strictly ordered geometric blocks, the mass of ties and reversals is at most
C/n of the whole for n positive. All factors and environmental weights may be zero. -/
theorem typical_order (p q u d v z : Nat) (gap : G p q u d < G p q v z) :
    ∃ C, ∀ n, n * mass p q n (fun w => decide (weight v z w ≤ weight u d w)) ≤ C*(p+q)^n := by
  let a := G p q u d
  let b := G p q v z
  let m := max (u*z) (d*v) + 1
  obtain ⟨k, hk⟩ := powers_outgrow a m
  rw [ReadInTime.powers_eq_pow, ReadInTime.powers_eq_pow] at hk
  have strong : m*a^k < b^k := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_left gap _)
  have kp : 0 < k := by
    cases k with
    | zero =>
      change m*1 < 1 at strong
      rw [Nat.mul_one] at strong
      exact absurd strong (Nat.not_lt_of_le (Nat.succ_pos _))
    | succ k => exact Nat.succ_pos _
  have cross_le : u*z ≤ max (u*z) (d*v) ∧ d*v ≤ max (u*z) (d*v) := by
    rw [Nat.max_def]
    by_cases order : u*z ≤ d*v
    · rw [if_pos order]; exact ⟨order, Nat.le_refl _⟩
    · rw [if_neg order]; exact ⟨Nat.le_refl _, Nat.le_of_lt (Nat.gt_of_not_le order)⟩
  have first := Nat.le_trans (Nat.mul_le_mul_right (a^k)
    (Nat.le_succ_of_le cross_le.1)) (Nat.le_of_lt strong)
  have second := Nat.le_trans (Nat.mul_le_mul_right (a^k)
    (Nat.le_succ_of_le cross_le.2)) (Nat.le_of_lt strong)
  refine ⟨(k*k)*(p*q), ?_⟩
  intro horizon
  cases horizon with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ n =>
    let N := n+1
    obtain ⟨j, lo, hi⟩ := bracket k kp n
    let h := j+1
    have event_le : mass p q N (fun w => decide (weight v z w ≤ weight u d w)) ≤
        mass p q N (ConditionalWeights.deviates p q h) := by
      unfold mass
      rw [ConditionalWeights.mass_eq_total, ConditionalWeights.mass_eq_total]
      apply total_le_mem
      intro w mem
      change (if decide _ then weight p q w else 0) ≤ _
      by_cases rev : weight v z w ≤ weight u d w
      · rw [if_pos (decide_eq_true rev)]
        by_cases pos : 0 < weight p q w
        · have length := (ones_add_zeros w).trans (mem_courses_iff.mp mem)
          rw [weight_pow, weight_pow] at rev
          rw [weight_pow] at pos
          have far {t : Nat} (ineq : ones w + zeros w ≤ k*t) : h ≤ t :=
            Naturals.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le
              (show n < ones w + zeros w by rw [length]; exact Nat.lt_succ_self _) ineq))
          have deviation : ConditionalWeights.deviates p q h w = true := by
            cases Nat.le_total (p*zeros w) (q*ones w) with
            | inl le =>
              obtain ⟨t, ht⟩ := le_dest le
              have f := far (reversed_gap gap first kp ht pos rev)
              exact ListTests.or_right _ (decide_eq_true (Nat.le_trans (Nat.add_le_add_left f _)
                (Nat.le_of_eq ht.symm)))
            | inr le =>
              obtain ⟨t, ht⟩ := le_dest le
              have sw (i j s t : Nat) : G i j s t = G j i t s := Nat.mul_comm _ _
              have gap' := gap
              rw [sw p q u d, sw p q v z] at gap'
              change d*v*a^k ≤ b^k at second
              have block' : d*v*(G q p d u)^k ≤ (G q p z v)^k := by
                rw [sw q p d u, sw q p z v]; exact second
              have pos' : 0 < G (zeros w) (ones w) q p := by rw [sw]; exact pos
              have rev' : G (zeros w) (ones w) z v ≤ G (zeros w) (ones w) d u := by
                rw [sw _ _ z v, sw _ _ d u]; exact rev
              have orientation := reversed_gap gap' block' kp ht pos' rev'
              rw [Nat.add_comm] at orientation
              exact ListTests.or_left _ (decide_eq_true (Nat.le_trans
                (Nat.add_le_add_left (far orientation) _) (Nat.le_of_eq ht.symm)))
          rw [if_pos deviation]
          exact Nat.le_refl _
        · rw [Nat.eq_zero_of_not_pos pos]
          exact Nat.zero_le _
      · rw [if_neg (fun b => rev (of_decide_eq_true b))]
        exact Nat.zero_le _
    let e := mass p q N (fun w => decide (weight v z w ≤ weight u d w))
    have variance : e*(h*h) ≤ N*(p*q*(p+q)^N) :=
      Nat.le_trans (Nat.mul_le_mul_right _ event_le) (ConditionalWeights.deviates_bound p q h N)
    have nsq := Nat.mul_self_le_mul_self hi
    apply Nat.le_of_mul_le_mul_left (c := N) _ (Nat.succ_pos n)
    calc
      N*(N*e) = e*(N*N) := by rw [Nat.mul_comm e, mul_assoc_nat]
      _ ≤ e*((k*h)*(k*h)) := Nat.mul_le_mul_left _ nsq
      _ = (k*k)*(e*(h*h)) := by rw [Naturals.mul_mul_mul_comm k h k h, mul_turn]
      _ ≤ (k*k)*(N*(p*q*(p+q)^N)) := Nat.mul_le_mul_left _ variance
      _ = N*((k*k*(p*q))*(p+q)^N) := by rw [mul_turn, mul_assoc_nat (k*k)]

/-- A higher one-step mean gives A the larger weighted endpoint sum at every positive
horizon. For any positive precision r, B nevertheless wins strictly except on a share
less than 1/r at every sufficiently late horizon. -/
theorem bet_hedging (p q u d v z : Nat) (gap : G p q u d < G p q v z) :
    (p*v+q*z < p*u+q*d → ∀ n, total (Typicality.courses (n+1)) (fun w => weight p q w * weight v z w) <
          total (Typicality.courses (n+1)) (fun w => weight p q w * weight u d w)) ∧
    ∀ r : Nat, ∃ N, ∀ n, N ≤ n →
      r * mass p q n (fun w => decide (weight v z w ≤ weight u d w)) < (p+q)^n := by
  refine ⟨fun higherMean n => by
    rw [mean, mean]; exact FreeEnergyCounting.pow_succ_lt_pow_succ higherMean n, ?_⟩
  obtain ⟨C, bound⟩ := typical_order p q u d v z gap
  have sp : 0 < p+q := by
    cases p <;> cases q
    · exact absurd gap (Nat.lt_irrefl _)
    all_goals exact Nat.succ_pos _
  intro r
  refine ⟨r*C+1, ?_⟩
  intro n late
  let e := mass p q n (fun w => decide (weight v z w ≤ weight u d w))
  have scaled := Nat.mul_le_mul_left r (bound n)
  have strict := Nat.mul_lt_mul_of_pos_right late (Nat.pow_pos (n := n) sp)
  apply Naturals.lt_of_mul_lt_mul_left (m := n)
  calc
    n*(r*e) = r*(n*e) := mul_turn _ _ _
    _ ≤ r*(C*(p+q)^n) := scaled
    _ < n*(p+q)^n := by rw [← mul_assoc_nat]; exact strict

/-- A strict integer gap below c^(k+1) pays for shaving one unit off a scaled
holding factor. Bernoulli bounds the cost by (k+1)*(s*c)^k. -/
theorem scaled_holding_gap (a c k : Nat) (gap : a < c^(k+1)) :
    ∃ s, 0 < s*c ∧ s^(k+1)*a < (s*c-1)^(k+1) := by
  let s := (k+1)*c^k + 1
  let y := s*c
  let b := y-1
  have positive : 0 < y := Nat.mul_pos (Nat.succ_pos _) (base_pos (Nat.succ_pos k)
    (Nat.lt_of_le_of_lt (Nat.zero_le a) gap))
  have step : b+1 = y := Naturals.sub_add_cancel positive
  let error := (k+1)*y^k
  have expand : (k+1)*b*y^k + error = k*y^(k+1) + y^(k+1) := calc
    _ = (k+1)*(b+1)*y^k := by rw [Nat.mul_succ (k+1) b, add_mul_split ((k+1)*b) (k+1)]
    _ = (k+1)*y^(k+1) := by rw [step, Naturals.mul_right_comm, mul_assoc_nat, Nat.pow_succ]
    _ = _ := Nat.succ_mul _ _
  have cost : y^(k+1) ≤ b^(k+1) + error := by
    apply Naturals.le_of_add_le_add_left (k := k*y^(k+1))
    calc
      k*y^(k+1) + y^(k+1) = _ := expand.symm
      _ ≤ (b^(k+1) + k*y^(k+1)) + error :=
        Nat.add_le_add_right (FreeEnergyCounting.bernoulli b y k) error
      _ = _ := (congrArg (· + error) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _)
  have small : error < s^(k+1) := by
    change (k+1)*(s*c)^k < s^k*s
    rw [Naturals.mul_pow_eq, mul_turn]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.pow_pos (Nat.succ_pos _))
  refine ⟨s, positive, Nat.lt_of_add_lt_add_right (n := error) ?_⟩
  calc
    s^(k+1)*a + error < s^(k+1)*(a+1) := by
      rw [Nat.mul_succ (s^(k+1)) a]
      exact Nat.add_lt_add_left small _
    _ ≤ y^(k+1) := by
      change _ ≤ (s*c)^(k+1)
      rw [Naturals.mul_pow_eq]
      exact Nat.mul_le_mul_left _ gap
    _ ≤ b^(k+1) + error := cost

/-- If the geometric block is below holding, the share reaching any fixed positive
fraction 1/f of the start tends to zero. The mean numerator is still (p*u+q*d)^n. -/
theorem below_every_fraction (p q u d c : Nat) (gap : G p q u d < G p q c c) :
    ∀ r f : Nat, ∃ N, ∀ n, N ≤ n →
      r * mass p q n (fun w => decide (c^n ≤ f * weight u d w)) < (p+q)^n := by
  have positive : 0 < p+q := by
    cases p <;> cases q
    · exact absurd gap (Nat.lt_irrefl _)
    all_goals exact Nat.succ_pos _
  obtain ⟨k, hk⟩ := le_dest positive
  have steps : p+q = k+1 := hk.trans (Nat.add_comm 1 k)
  have flat (x : Nat) : G p q x x = x^(p+q) := (Naturals.pow_add x p q).symm
  rw [flat, steps] at gap
  obtain ⟨s, sc, margin⟩ := scaled_holding_gap _ _ _ gap
  let b := s*c-1
  have step : b+1 = s*c := Naturals.sub_add_cancel sc
  have order : G p q (s*u) (s*d) < G p q b b := by
    rw [← scale_block, flat, steps]
    exact margin
  intro r f
  obtain ⟨N, tail⟩ := (bet_hedging p q (s*u) (s*d) b b order).2 r
  obtain ⟨h, over⟩ := powers_outgrow b (f+1)
  rw [ReadInTime.powers_eq_pow, ReadInTime.powers_eq_pow, step] at over
  refine ⟨N+h, ?_⟩
  intro n late
  have afterN := Nat.le_trans (Nat.le_add_right N h) late
  obtain ⟨j, more⟩ := le_dest (Nat.le_trans (Nat.le_add_left h N) late)
  have absorb : (f+1)*b^n ≤ (s*c)^n := by
    rw [more, Naturals.pow_add, Naturals.pow_add, ← mul_assoc_nat]
    exact Nat.mul_le_mul (Nat.le_of_lt over) (Nat.pow_le_pow_left (Nat.sub_le _ _) j)
  apply Nat.lt_of_le_of_lt _ (tail n afterN)
  apply Nat.mul_le_mul_left
  apply Becoming.mass_mono
  intro w mem hit
  have len := mem_courses_iff.mp mem
  have enough : c^n ≤ f * weight u d w := of_decide_eq_true hit
  apply decide_eq_true
  rw [holding_weight, scaled_weight, len]
  apply Nat.le_of_mul_le_mul_left (c := f+1) _ (Nat.succ_pos f)
  calc
    (f+1)*b^n ≤ (s*c)^n := absorb
    _ = s^n*c^n := Naturals.mul_pow_eq _ _ _
    _ ≤ s^n*(f * weight u d w) := Nat.mul_le_mul_left _ enough
    _ = f*(s^n * weight u d w) := mul_turn _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ f)

/-- On the grid c = p+q, the Kelly stake p-q beats each other fixed stake on a share
tending to one. Its up and down numerators are 2p and 2q. -/
theorem kelly_ahead (p q a : Nat) (edge : q ≤ p) (stake : a ≤ p+q) (other : a ≠ p-q) :
    ∀ r : Nat, ∃ N, ∀ n, N ≤ n →
      r * mass p q n (fun w => decide (weight ((p+q)+(p-q)) ((p+q)-(p-q)) w ≤
        weight ((p+q)+a) ((p+q)-a) w)) < (p+q)^n := by
  have feasible := Nat.le_trans (Nat.sub_le p q) (Nat.le_add_right p q)
  have positive : 0 < p+q := by
    apply Nat.gt_of_not_le
    intro zero
    exact other ((Nat.eq_zero_of_le_zero (Nat.le_trans stake zero)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_trans feasible zero)).symm)
  obtain ⟨bound, attains⟩ := kelly p q (p+q) a edge stake
  have strict := Nat.lt_of_le_of_ne bound
    (fun eq => other (Nat.eq_of_mul_eq_mul_left positive (attains.mp eq)))
  have gap := Naturals.lt_of_mul_lt_mul_left strict
  obtain ⟨up, down⟩ := kelly_factors p q edge
  rw [up, down]
  exact (bet_hedging p q ((p+q)+a) ((p+q)-a) (2*p) (2*q) gap).2

/-! ## Concrete courses and walls -/

theorem bet_hedging_witness :
    2*5+1*5 < 2*9+1*1 ∧ G 2 1 9 1 < G 2 1 5 5 := by decide

theorem above_start_rises :
    mass 2 1 3 (fun w => decide (5^3 < weight 9 1 w)) = 8 ∧
    mass 2 1 4 (fun w => decide (5^4 < weight 9 1 w)) = 48 ∧
    8*3^4 < 48*3^3 := by decide

/-- At equal weights, staking zero and staking everything tie in mean at every horizon. -/
theorem mean_max_tie (n : Nat) :
    total (Typicality.courses n) (fun w => weight 1 1 w * weight 1 1 w) =
      total (Typicality.courses n) (fun w => weight 1 1 w * weight 2 0 w) :=
  (mean 1 1 1 1 n).trans (mean 1 1 2 0 n).symm

/-- With p=1, q=2 and c=3, staking zero satisfies the truncated stake equation
while the geometric block lies strictly below the bound. -/
theorem kelly_equality_fails_below_even :
    3*0 = 3*(1-2) ∧ 3^3 * G 1 2 (3+0) (3-0) < 3^3 * G 1 2 (2*1) (2*2) := by decide

theorem boundaries :
    mass 2 0 3 (fun w => decide (0 < weight 2 0 w)) = 2^3 ∧
    weight 2 0 [false] = 0 ∧
    mass 2 1 2 (fun w => decide (0 < weight 2 0 w)) * 3 <
      mass 2 1 1 (fun w => decide (0 < weight 2 0 (w ++ w))) * 3^2 ∧
    mass 2 1 3 (fun w => decide (weight 5 5 w ≤ weight 5 5 w)) = 3^3 := by decide

/-- Repeated losses at stake 1/3 take wealth below 1/r for any positive r. -/
theorem no_uniform_floor (r : Nat) : ∃ n, r * weight 4 2 (List.replicate n false) < 3^n := by
  obtain ⟨n, low⟩ := powers_outgrow 2 r
  rw [ReadInTime.powers_eq_pow, ReadInTime.powers_eq_pow] at low
  exact ⟨n, by rw [all_down_weight]; exact low⟩

/-- Fair all-in betting reaches the threshold on a share exactly 1/2^n. -/
theorem numeraire_attained (n : Nat) :
    2^n * mass 1 1 n (fun w => decide (2^n * weight 2 2 w * 1^n ≤
      stakeWealth 1 (fun _ => 1) w * 2^n)) = 2^n := by
  apply Nat.le_antisymm (kelly_numeraire 1 1 1 (2^n) n (fun _ => 1)
    (fun _ => Nat.le_refl _) (by decide))
  have unit : mass 1 1 n (fun w => decide (0 < weight 2 0 w)) = 1 :=
    (allIn 1 1 n).trans (Nat.one_pow n)
  calc
    2^n = 2^n * mass 1 1 n (fun w => decide (0 < weight 2 0 w)) := by rw [unit, Nat.mul_one]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply Becoming.mass_mono
      intro w _ alive
      have eq := allIn_indicator 2 2 w
      rw [if_pos alive] at eq
      apply decide_eq_true
      change 2^n * weight 2 2 w * 1^n ≤ stakeWealth 1 (fun _ => 1) w * 2^n
      rw [stakeWealth_const]
      change 2^n * weight 2 2 w * 1^n ≤ weight 2 0 w * 2^n
      exact Nat.le_of_eq (by rw [← eq, Nat.one_pow, Nat.mul_one, Nat.mul_comm])

/-- At zero grid size the whole course weight passes. Above the cap, truncated
subtraction lets a single winning numerator exceed the claimed fair budget. -/
theorem numeraire_walls :
    2 * mass 1 1 1 (fun w => decide (2 * weight 2 2 w * 0^1 ≤
      stakeWealth 0 (fun _ => 0) w * 2^1)) > 2^1 ∧
    3 * mass 1 1 1 (fun w => decide (3 * weight 2 2 w * 1^1 ≤
      stakeWealth 1 (fun _ => 2) w * 2^1)) > 2^1 := by decide

/-- With identical factors every course reaches its starting wealth. -/
theorem fraction_without_gap (p q c n : Nat) :
    mass p q n (fun w => decide (c^n ≤ 1 * weight c c w)) = (p+q)^n := by
  unfold mass
  rw [ConditionalWeights.mass_eq_total, ← total_weight]
  apply total_congr_mem
  intro w mem
  have hits : c^n ≤ 1 * weight c c w := by
    rw [holding_weight, mem_courses_iff.mp mem, Nat.one_mul]
    exact Nat.le_refl _
  exact if_pos (decide_eq_true hits)

example :
    let a : List Bool → Nat := fun | [] => 1 | [false] => 2 | _ => 0
    (Typicality.courses 2).map (stakeWealth 3 a) = [12, 12, 10, 2] ∧
    mass 2 1 2 (fun w => decide (1 * weight 4 2 w * 3^2 ≤ stakeWealth 3 a w * 3^2)) = 4 ∧
    mass 2 1 2 (fun w => decide (2 * weight 4 2 w * 3^2 ≤ stakeWealth 3 a w * 3^2)) = 0 := by decide

example : mass 1 1 6 (fun w => decide (10^6 ≤ 2 * weight 15 6 w)) = 42 ∧
    mass 1 1 4 (fun w => decide (10^4 ≤ 2 * weight 15 6 w)) = 11 := by decide

example : total (Typicality.courses 3) (fun w => weight 2 1 w * weight 9 1 w) = 19^3 := by decide
example : mass 2 1 3 (fun w => decide (0 < weight 2 0 w)) = 8 := by decide
example : 3^3 * G 2 1 (6+2) (6-2) = 6^3 * G 2 1 (2*2) (2*1) := by decide

example : mass 0 2 3 (fun w => decide (weight 0 2 w ≤ weight 5 1 w)) = 0 := by decide

end RuinAndTime
end Becoming
