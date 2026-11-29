import Becoming.FreeEnergyCounting
import Becoming.Typicality
import Becoming.Loops
import Becoming.ReadInTime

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
each other fixed stake on a share of courses tending to one.

The mean calls the product and total laws of Typicality. The course comparison calls its
frequency bound and the outgrowth of powers. Kelly calls the two-part allocation bound.
The n-step mean comparison uses the one-step comparison. The Kelly course comparison
uses the equality condition in the allocation bound and the geometric-block comparison.
This is a leaf because compounded stakes specialize those counting results. Bet-hedging
reads the two products as offspring on the same environmental course. The all-win event
is recognized in ConditionalWeights.mass_meetsEach and PL's unlanded SurvivingDraws.mass_all.
EV17's unlanded SelectionHorizon is cited without an import for its comparison at group ending.

The strict growth gap matters: identical types tie on every course. Copying one draw
changes the all-in survival share. A loss can erase the entire stake, and positive
wealth at every finite time allows arbitrarily small fractions of the starting wealth.
Even under a strict gap the above-start share can rise between consecutive horizons.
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
  have up : (p+q)+(p-q) = 2*p := by rw [Nat.add_assoc, add_sub_of_le edge, Nat.two_mul]
  have down : (p+q)-(p-q) = 2*q := by
    apply add_right_cancel (p-q)
    rw [Naturals.sub_add_cancel feasible, Nat.two_mul, Nat.add_assoc, add_sub_of_le edge, Nat.add_comm q p]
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
  have losses : ∀ j, weight 4 2 (List.replicate j false) = powers 2 j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (2 * ·) ih
  exact ⟨n, by rw [losses, ← ReadInTime.powers_eq_pow]; exact low⟩

example : total (Typicality.courses 3) (fun w => weight 2 1 w * weight 9 1 w) = 19^3 := by decide
example : mass 2 1 3 (fun w => decide (0 < weight 2 0 w)) = 8 := by decide
example : 3^3 * G 2 1 (6+2) (6-2) = 6^3 * G 2 1 (2*2) (2*1) := by decide

example : mass 0 2 3 (fun w => decide (weight 0 2 w ≤ weight 5 1 w)) = 0 := by decide

end RuinAndTime
end Becoming
