import Becoming.FreeEnergyCounting

/-!
# Correlation: properties that more holding never undoes hold together

`Becoming.Typicality` weighs the courses of `n` independent steps, each step `true` with natural
weight `p` and `false` with natural weight `q`, so that the courses of `n` steps weigh
`(p + q) ^ n` together (`Typicality.total_weight`). `Becoming.ConditionalWeights` reads a record as
a restriction of that weighting and compares shares by cross-multiplication.
`ConditionalWeights.mass_restrict` identifies an event's restricted mass with the mass of its
conjunction with the record. This module compares the product of two rising events' masses with
the mass of their conjunction times the whole weight.

A course is below another of the same length where every step `true` in the first is `true` in
the second (`Below`, which relates only courses of equal length). An event is **rising**
(`Correlation.Rising`, not `Optimum.Rising`) where it holds of a course only if it holds of every
course above it, and **falling** (`Falling`) where it holds of a course only if it holds of every
course below it. So `Rising` is monotonicity at each length.

A **product weighting** (`ProductWeighting W P Q T`) weighs a course as the product of its steps'
weights, step `i` (counted from the earliest) weighing `P i` where it is `true` and `Q i` where it is
`false`, with `T n` the whole of the courses of `n` steps. `Typicality.weight p q` is the case of
one weight for every step (`weight_product`); `stepWeights P Q` gives each step its own
(`steps_product`).

* **Rising events hold together at least as often as independence predicts**
  (`ProductWeighting.harris`). For every product weighting, every `n`, and rising `A` and `B`,
  `mass A · mass B ≤ mass (A ∧ B) · T n`. No positivity of any weight is assumed. This is Harris's
  inequality (Harris 1960) for product weights on `{0,1}^n`, in counting form. Its case of one
  weight `p : q` for every step is `harris`, `mass A · mass B ≤ mass (A ∧ B) · (p + q) ^ n`; at
  `p = q = 1` that is Kleitman's inequality (1966) for up-closed families of subsets of an `n`-set,
  whose `Finset` form is Mathlib's `IsUpperSet.le_card_inter_finset`. The induction fixes the latest
  step to `false` or `true`. `Rising.slice_le` orders the two slice masses. `harris_step` combines
  the induction hypotheses for the two slices with the cross inequality from
  `FreeEnergyCounting.rearrange`. `ProductWeighting.mass_step` computes the slices' contributions
  using `Typicality.total_extend`.
* **Falling events hold together too, and a rising and a falling event hold together at most as
  often as independence predicts** (`ProductWeighting.harris_falling`,
  `ProductWeighting.rising_falling_anticorrelate`; one-weight cases `harris_falling`,
  `rising_falling_anticorrelate`), both from `harris` by complements: the law of total weight
  `ConditionalWeights.mass_split` with no subtraction (`cancel_cross`).
* **A record that a rising property holds never lowers another rising property's share**
  (`record_never_lowers`). For a common weight `p : q`, this follows from `harris`,
  `ConditionalWeights.mass_restrict` and `whole_restrict` by cross-multiplication.
* **The independence product is a lower bound on joint holding, for any number of events**
  (`joint_at_least_product`), and for falling events, failures, as well
  (`joint_failure_at_least_product`). Both common-weight bounds use `joint_of_pairwise`. On any
  weighted list with sure-event mass `T`, take a class containing the sure event, closed under
  conjunction, and satisfying the pairwise bound with `T`. For any list of `k` events in the
  class, their conjunction belongs to the class, and the product of their masses times `T` is at
  most the mass of their conjunction times `T^k`. `ConditionalWeights.mass_meetsEach` and
  `share_meetsEach` give equality for one event on each independent step. For failures falling
  in the independent holding steps, the product of the individual failure shares is a lower bound
  on the joint failure share. Several failures may depend on the same step. The reading of
  `FaultEnvelopes` and `Reconfiguration.correlated_faults_break_envelope_channel`, of row WD's
  `copy_share` and `mixture_wall` (on its branch), and of the periphery's
  `CorrectionPopulation.common_mode_floor` is by recognition only.
* **The share comparison holds for every rising event at every length exactly when
  `p · q' ≤ p' · q`** (`rising_share_mono`, `rising_share_mono_iff`). Under that order,
  `mass_{p,q} A · (p' + q') ^ n ≤ mass_{p',q'} A · (p + q) ^ n`.
  `FreeEnergyCounting.rearrange` gives the cross inequality from the ordered weight products
  and the ordered slice masses. `mono_step` combines it with the induction hypotheses for the
  true and false slices. Conversely, if every
  rising event's share is nondecreasing from `p : q` to `p' : q'`, the ratios are ordered: the
  event read off one step, over courses of one step, already forces it.
* **What each premise does** (`Witness.premises_needed`, `Witness.product_not_needed`). Not every
  weighting keeps positive association: one that gives weight only to the two courses on which two
  steps disagree makes the two readings negatively correlated (`0 · 2 < 1 · 1`). On one fair step,
  its reading and its complement each have mass 1 and their conjunction has mass 0, so
  `1 · 1 ≤ 0 · 2` fails. Product weights are sufficient
  but not necessary: the weighting `2` on the courses of two steps that agree and `1` on the others
  agrees on those courses with no product weighting (`ProductWeighting.cross` fails for it), yet
  every pair of rising events is positively correlated under it. That weighting is
  log-supermodular; the general law for such weightings is the FKG inequality, Mathlib's `fkg` and
  `four_functions_theorem`, cited and not proved here.

What this module does not state: a threshold for a whole web, a giant component, a critical
probability, the narrowing window of every symmetric monotone property (Friedgut–Kalai, KKL), or any
limit in `n`. `Becoming.WebEnsembles` applies these laws to webs whose links are kept by the steps,
and states a finite counting window in the kept share for one formation.

The arithmetic uses the core's forms of distributivity and associativity (`add_mul_split`,
`mul_assoc_nat`, `Naturals.mul_mul_mul_comm`, `Naturals.mul_right_comm`), since Lean's prelude
forms of some of these laws use propositional extensionality.
-/

namespace Becoming
namespace Correlation

open Typicality ConditionalWeights

/-! ## Courses below courses, and the events that more holding never undoes -/

/-- One course is below another of the same length: every step `true` in the first is `true` in the
second. Courses of different lengths are not related. -/
inductive Below : List Bool → List Bool → Prop
  | nil : Below [] []
  | cons {b b' : Bool} {w w' : List Bool} : (b = true → b' = true) → Below w w' →
      Below (b :: w) (b' :: w')

/-- Every course is below itself. -/
theorem Below.refl : ∀ w : List Bool, Below w w
  | [] => .nil
  | _ :: w => .cons (fun h => h) (Below.refl w)

/-- An event is rising where it holds of a course only if it holds of every course above it
(of the same length). Named `Correlation.Rising`; `Optimum.Rising` is another notion. -/
def Rising (e : List Bool → Bool) : Prop :=
  ∀ w w', Below w w' → e w = true → e w' = true

/-- An event is falling where it holds of a course only if it holds of every course below it. -/
def Falling (e : List Bool → Bool) : Prop :=
  ∀ w w', Below w w' → e w' = true → e w = true

/-- A slice of a rising event, after a fixed first step, is rising. -/
theorem Rising.slice {A : List Bool → Bool} (hA : Rising A) (b : Bool) :
    Rising (fun w => A (b :: w)) :=
  fun w w' below holds => hA (b :: w) (b :: w') (.cons (fun h => h) below) holds

/-- **The two slices of a rising event are ordered**: under any weighting, after a first step
`false` it weighs at most what it weighs after a first step `true`. -/
theorem Rising.slice_le {A : List Bool → Bool} (hA : Rising A) (W : List Bool → Nat) (n : Nat) :
    mass (Typicality.courses n) W (fun w => A (false :: w)) ≤
      mass (Typicality.courses n) W (fun w => A (true :: w)) :=
  mass_mono W fun w _ holds =>
    hA (false :: w) (true :: w) (.cons (fun _ => rfl) (Below.refl w)) holds

/-- Rising events are closed under conjunction. -/
theorem Rising.and {A B : List Bool → Bool} (hA : Rising A) (hB : Rising B) :
    Rising (fun w => A w && B w) :=
  fun w w' below both =>
    bool_and_true (hA w w' below (bool_of_and_true both).1) (hB w w' below (bool_of_and_true both).2)

/-- Falling events are closed under conjunction. -/
theorem Falling.and {A B : List Bool → Bool} (hA : Falling A) (hB : Falling B) :
    Falling (fun w => A w && B w) :=
  fun w w' below both =>
    bool_and_true (hA w w' below (bool_of_and_true both).1) (hB w w' below (bool_of_and_true both).2)

/-- The complement of a falling event is rising. -/
theorem Falling.not {B : List Bool → Bool} (hB : Falling B) : Rising (fun w => !B w) :=
  fun w w' below (holds : (!B w) = true) =>
    show (!B w') = true from
    match h : B w' with
    | false => rfl
    | true => Bool.noConfusion ((ListTests.false_of_not holds).symm.trans (hB w w' below h))

/-- The complement of a rising event is falling. -/
theorem Rising.not {A : List Bool → Bool} (hA : Rising A) : Falling (fun w => !A w) :=
  fun w w' below (holds : (!A w') = true) =>
    show (!A w) = true from
    match h : A w with
    | false => rfl
    | true => Bool.noConfusion ((ListTests.false_of_not holds).symm.trans (hA w w' below h))

/-! ## Product weightings, and the mass of an event one step at a time -/

/-- **A product weighting of courses.** `W` weighs the course of no steps `1` and weighs a course
extended by step `i` (a course of `i` steps followed by one more, so steps are counted from the
earliest) `P i` times the course where that step is `true` and `Q i` times it where it is `false`;
`T n` is `∏_{i < n} (P i + Q i)`, given by its first value and its recursion. -/
structure ProductWeighting (W : List Bool → Nat) (P Q T : Nat → Nat) : Prop where
  nil : W [] = 1
  onTrue : ∀ w, W (true :: w) = P w.length * W w
  onFalse : ∀ w, W (false :: w) = Q w.length * W w
  whole_zero : T 0 = 1
  whole_succ : ∀ n, T (n + 1) = T n * (P n + Q n)

/-- `Typicality.weight p q`, one weight for every step, is a product weighting, with whole
`(p + q) ^ n`. -/
theorem weight_product (p q : Nat) :
    ProductWeighting (weight p q) (fun _ => p) (fun _ => q) (fun n => (p + q) ^ n) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩

/-- The weight of a course whose step `i`, counted from the earliest, weighs `P i` where it is `true`
and `Q i` where it is `false`. -/
def stepWeights (P Q : Nat → Nat) : List Bool → Nat
  | [] => 1
  | true :: w => P w.length * stepWeights P Q w
  | false :: w => Q w.length * stepWeights P Q w

/-- The whole of `stepWeights P Q` over the courses of `n` steps, `∏_{i < n} (P i + Q i)`. -/
def stepsWhole (P Q : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => stepsWhole P Q n * (P n + Q n)

/-- `stepWeights P Q`, a weight of its own for each step, is a product weighting. -/
theorem steps_product (P Q : Nat → Nat) :
    ProductWeighting (stepWeights P Q) P Q (stepsWhole P Q) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩

/-- **An event's mass over courses of `n + 1` steps, under a product weighting**, is `P n` times the
mass of its slice after a first step `true` with `Q n` times the mass of its slice after a first step
`false`: the sum over the extended courses (`Typicality.total_extend`), each weight split off its
first step. -/
theorem ProductWeighting.mass_step {W : List Bool → Nat} {P Q T : Nat → Nat}
    (h : ProductWeighting W P Q T) (n : Nat) (e : List Bool → Bool) :
    mass (Typicality.courses (n + 1)) W e =
      P n * mass (Typicality.courses n) W (fun w => e (true :: w)) +
        Q n * mass (Typicality.courses n) W (fun w => e (false :: w)) :=
  calc mass (Typicality.courses (n + 1)) W e
      = total (Typicality.extend (Typicality.courses n))
          (fun x => if e x = true then W x else 0) :=
        mass_eq_total W e (Typicality.courses (n + 1))
    _ = total (Typicality.courses n) (fun w =>
          (if e (true :: w) = true then W (true :: w) else 0) +
            (if e (false :: w) = true then W (false :: w) else 0)) :=
        Typicality.total_extend _ (Typicality.courses n)
    _ = total (Typicality.courses n) (fun w =>
          P n * (if e (true :: w) = true then W w else 0) +
            Q n * (if e (false :: w) = true then W w else 0)) :=
        Typicality.total_congr_mem (Typicality.courses n) fun w mem =>
          have len : w.length = n := Typicality.mem_courses_iff.mp mem
          Naturals.add_congr
            ((congrArg (fun c => if e (true :: w) = true then c else 0)
                ((h.onTrue w).trans (congrArg (fun k => P k * W w) len))).trans
              (entry_mul_left (e (true :: w)) (P n) (W w)))
            ((congrArg (fun c => if e (false :: w) = true then c else 0)
                ((h.onFalse w).trans (congrArg (fun k => Q k * W w) len))).trans
              (entry_mul_left (e (false :: w)) (Q n) (W w)))
    _ = total (Typicality.courses n) (fun w => P n * (if e (true :: w) = true then W w else 0)) +
          total (Typicality.courses n) (fun w => Q n * (if e (false :: w) = true then W w else 0)) :=
        Typicality.total_add _ _ (Typicality.courses n)
    _ = P n * total (Typicality.courses n) (fun w => if e (true :: w) = true then W w else 0) +
          Q n * total (Typicality.courses n) (fun w => if e (false :: w) = true then W w else 0) :=
        Naturals.add_congr (Typicality.total_mul (P n) _ _) (Typicality.total_mul (Q n) _ _)
    _ = _ :=
        Naturals.add_congr
          (congrArg (P n * ·) (mass_eq_total W (fun w => e (true :: w)) _).symm)
          (congrArg (Q n * ·) (mass_eq_total W (fun w => e (false :: w)) _).symm)

/-- **An event's mass over courses of `n + 1` steps** under one weight `p : q` for every step: the
case of `ProductWeighting.mass_step` at `weight_product p q`. -/
theorem mass_succ (p q n : Nat) (e : List Bool → Bool) :
    mass (Typicality.courses (n + 1)) (weight p q) e =
      p * mass (Typicality.courses n) (weight p q) (fun w => e (true :: w)) +
        q * mass (Typicality.courses n) (weight p q) (fun w => e (false :: w)) :=
  (weight_product p q).mass_step n e

/-- **The courses of `n` steps weigh `T n` together** under a product weighting. Its case of one
weight for every step is the stock `ConditionalWeights.whole_typical`. -/
theorem ProductWeighting.whole {W : List Bool → Nat} {P Q T : Nat → Nat}
    (h : ProductWeighting W P Q T) : ∀ n, mass (Typicality.courses n) W (fun _ => true) = T n
  | 0 => show (if true = true then W [] else 0) + 0 = T 0 from
      (Nat.add_zero _).trans ((if_pos rfl).trans (h.nil.trans h.whole_zero.symm))
  | n + 1 =>
    (h.mass_step n (fun _ => true)).trans
      (calc P n * mass (Typicality.courses n) W (fun _ => true) +
            Q n * mass (Typicality.courses n) W (fun _ => true)
          = P n * T n + Q n * T n :=
            Naturals.add_congr (congrArg (P n * ·) (ProductWeighting.whole h n))
              (congrArg (Q n * ·) (ProductWeighting.whole h n))
        _ = (P n + Q n) * T n := (add_mul_split (P n) (Q n) (T n)).symm
        _ = T n * (P n + Q n) := Nat.mul_comm _ _
        _ = T (n + 1) := (h.whole_succ n).symm)

/-- **A product weighting crosses evenly on two steps**: the courses on which two steps agree weigh,
multiplied, what the courses on which they disagree weigh, multiplied. -/
theorem ProductWeighting.cross {W : List Bool → Nat} {P Q T : Nat → Nat}
    (h : ProductWeighting W P Q T) :
    W [true, true] * W [false, false] = W [true, false] * W [false, true] :=
  have tt : W [true, true] = P 1 * (P 0 * W []) :=
    (h.onTrue [true]).trans (congrArg (P 1 * ·) (h.onTrue []))
  have ff : W [false, false] = Q 1 * (Q 0 * W []) :=
    (h.onFalse [false]).trans (congrArg (Q 1 * ·) (h.onFalse []))
  have tf : W [true, false] = P 1 * (Q 0 * W []) :=
    (h.onTrue [false]).trans (congrArg (P 1 * ·) (h.onFalse []))
  have ft : W [false, true] = Q 1 * (P 0 * W []) :=
    (h.onFalse [true]).trans (congrArg (Q 1 * ·) (h.onTrue []))
  calc W [true, true] * W [false, false]
      = P 1 * (P 0 * W []) * (Q 1 * (Q 0 * W [])) :=
        (congrArg (· * W [false, false]) tt).trans (congrArg (P 1 * (P 0 * W []) * ·) ff)
    _ = P 1 * Q 1 * (P 0 * W [] * (Q 0 * W [])) := Naturals.mul_mul_mul_comm _ _ _ _
    _ = P 1 * Q 1 * (Q 0 * W [] * (P 0 * W [])) := congrArg (P 1 * Q 1 * ·) (Nat.mul_comm _ _)
    _ = P 1 * (Q 0 * W []) * (Q 1 * (P 0 * W [])) := (Naturals.mul_mul_mul_comm _ _ _ _).symm
    _ = W [true, false] * W [false, true] :=
        ((congrArg (W [true, false] * ·) ft).trans (congrArg (· * (Q 1 * (P 0 * W []))) tf)).symm

/-! ## The arithmetic of one step -/

/-- Four summands regrouped: `(u + v) + (w + z) = u + (v + w) + z`. -/
theorem regroup (u v w z : Nat) : (u + v) + (w + z) = u + (v + w) + z :=
  (Nat.add_assoc (u + v) w z).symm.trans (congrArg (· + z) (Nat.add_assoc u v w))

/-- Two weighted pairs multiplied. -/
theorem pair_product (p q a1 a0 b1 b0 : Nat) :
    (p * a1 + q * a0) * (p * b1 + q * b0) =
      p * p * (a1 * b1) + p * q * (a0 * b1 + a1 * b0) + q * q * (a0 * b0) :=
  calc (p * a1 + q * a0) * (p * b1 + q * b0)
      = (p * a1 * (p * b1) + p * a1 * (q * b0)) + (q * a0 * (p * b1) + q * a0 * (q * b0)) :=
        (add_mul_split (p * a1) (q * a0) _).trans
          (Naturals.add_congr (Nat.mul_add _ _ _) (Nat.mul_add _ _ _))
    _ = (p * p * (a1 * b1) + p * q * (a1 * b0)) + (p * q * (a0 * b1) + q * q * (a0 * b0)) :=
        Naturals.add_congr
          (Naturals.add_congr (Naturals.mul_mul_mul_comm p a1 p b1)
            (Naturals.mul_mul_mul_comm p a1 q b0))
          (Naturals.add_congr
            ((Naturals.mul_mul_mul_comm q a0 p b1).trans (congrArg (· * (a0 * b1)) (Nat.mul_comm q p)))
            (Naturals.mul_mul_mul_comm q a0 q b0))
    _ = p * p * (a1 * b1) + (p * q * (a1 * b0) + p * q * (a0 * b1)) + q * q * (a0 * b0) :=
        regroup _ _ _ _
    _ = p * p * (a1 * b1) + p * q * (a0 * b1 + a1 * b0) + q * q * (a0 * b0) :=
        congrArg (fun y => p * p * (a1 * b1) + y + q * q * (a0 * b0))
          ((Nat.add_comm _ _).trans (Nat.mul_add (p * q) (a0 * b1) (a1 * b0)).symm)

/-- A weighted pair times the sum of the weights. -/
theorem pair_times_sum (p q x1 x0 : Nat) :
    (p * x1 + q * x0) * (p + q) = p * p * x1 + p * q * (x1 + x0) + q * q * x0 :=
  calc (p * x1 + q * x0) * (p + q)
      = (p * x1 + q * x0) * p + (p * x1 + q * x0) * q := Nat.mul_add _ _ _
    _ = (p * x1 * p + q * x0 * p) + (p * x1 * q + q * x0 * q) :=
        Naturals.add_congr (add_mul_split _ _ _) (add_mul_split _ _ _)
    _ = (p * p * x1 + p * q * x0) + (p * q * x1 + q * q * x0) :=
        Naturals.add_congr
          (Naturals.add_congr (Naturals.mul_right_comm p x1 p)
            ((Naturals.mul_right_comm q x0 p).trans (congrArg (· * x0) (Nat.mul_comm q p))))
          (Naturals.add_congr (Naturals.mul_right_comm p x1 q) (Naturals.mul_right_comm q x0 q))
    _ = p * p * x1 + (p * q * x0 + p * q * x1) + q * q * x0 := regroup _ _ _ _
    _ = p * p * x1 + p * q * (x1 + x0) + q * q * x0 :=
        congrArg (fun y => p * p * x1 + y + q * q * x0)
          ((Nat.add_comm _ _).trans (Nat.mul_add (p * q) x1 x0).symm)

/-- `p·p·X + p·q·Y + q·q·Z` is monotone in `X`, `Y` and `Z`. -/
theorem form_le {p q X Y Z X' Y' Z' : Nat} (hX : X ≤ X') (hY : Y ≤ Y') (hZ : Z ≤ Z') :
    p * p * X + p * q * Y + q * q * Z ≤ p * p * X' + p * q * Y' + q * q * Z' :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hX) (Nat.mul_le_mul_left _ hY))
    (Nat.mul_le_mul_left _ hZ)

/-- **The step of `harris`**: from the inequality for both pairs of slices and the cross
inequality between them, the inequality one step on. -/
theorem harris_step {p q a1 a0 b1 b0 c1 c0 T : Nat}
    (cross : a0 * b1 + a1 * b0 ≤ a0 * b0 + a1 * b1)
    (h1 : a1 * b1 ≤ c1 * T) (h0 : a0 * b0 ≤ c0 * T) :
    (p * a1 + q * a0) * (p * b1 + q * b0) ≤ (p * c1 + q * c0) * (T * (p + q)) :=
  calc (p * a1 + q * a0) * (p * b1 + q * b0)
      = p * p * (a1 * b1) + p * q * (a0 * b1 + a1 * b0) + q * q * (a0 * b0) :=
        pair_product p q a1 a0 b1 b0
    _ ≤ p * p * (c1 * T) + p * q * (c1 * T + c0 * T) + q * q * (c0 * T) :=
        form_le h1
          (Nat.le_trans cross (Nat.le_trans (Nat.add_le_add h0 h1) (Nat.le_of_eq (Nat.add_comm _ _))))
          h0
    _ = (p * (c1 * T) + q * (c0 * T)) * (p + q) := (pair_times_sum p q (c1 * T) (c0 * T)).symm
    _ = (p * c1 + q * c0) * (T * (p + q)) :=
        (congrArg (· * (p + q))
          ((Naturals.add_congr (mul_assoc_nat p c1 T).symm (mul_assoc_nat q c0 T).symm).trans
            (add_mul_split (p * c1) (q * c0) T).symm)).trans
          (mul_assoc_nat _ T (p + q))

/-- The base of the inductions: over the one course of no steps. -/
theorem base_le (a b : Bool) :
    ((if a = true then 1 else 0) + 0) * ((if b = true then 1 else 0) + 0) ≤
      ((if (a && b) = true then 1 else 0) + 0) * 1 := by
  cases a <;> cases b <;> decide

/-! ## Harris's inequality for product weights -/

/-- **Rising events are positively correlated under every product weighting (Harris's
inequality).** Over the courses of `n` steps, step `i` `true` with weight `P i` and `false` with
weight `Q i`, two rising events `A` and `B` have `mass A · mass B ≤ mass (A ∧ B) · T n`, for every
`n`. No positivity is assumed. The proof is by induction on `n`; each step calls
`FreeEnergyCounting.rearrange` on the ordered slices (`Rising.slice_le`) and the slice masses of
`ProductWeighting.mass_step` (through `Typicality.total_extend`). -/
theorem ProductWeighting.harris {W : List Bool → Nat} {P Q T : Nat → Nat}
    (h : ProductWeighting W P Q T) {A B : List Bool → Bool} (hA : Rising A) (hB : Rising B) :
    ∀ n, mass (Typicality.courses n) W A * mass (Typicality.courses n) W B ≤
      mass (Typicality.courses n) W (fun w => A w && B w) * T n
  | 0 => by
    show ((if A [] = true then W [] else 0) + 0) * ((if B [] = true then W [] else 0) + 0) ≤
      ((if (A [] && B []) = true then W [] else 0) + 0) * T 0
    rw [h.nil, h.whole_zero]
    exact base_le (A []) (B [])
  | n + 1 => by
    rw [h.mass_step n A, h.mass_step n B, h.mass_step n (fun w => A w && B w), h.whole_succ n]
    exact harris_step (T := T n)
      (FreeEnergyCounting.rearrange (hA.slice_le W n) (hB.slice_le W n))
      (ProductWeighting.harris h (hA.slice true) (hB.slice true) n)
      (ProductWeighting.harris h (hA.slice false) (hB.slice false) n)

/-- **Rising events are positively correlated (Harris's inequality, one weight for every step).**
Over the courses of `n` steps, each step `true` with weight `p` and `false` with weight `q`, two
rising events `A` and `B` have `mass A · mass B ≤ mass (A ∧ B) · (p + q) ^ n`, for every natural
`p`, `q` and `n`: the case of `ProductWeighting.harris` at `weight_product p q`. At `p = q = 1` this
is Kleitman's inequality for up-closed families (Mathlib's `IsUpperSet.le_card_inter_finset` is its
`Finset` form). -/
theorem harris (p q : Nat) {A B : List Bool → Bool} (hA : Rising A) (hB : Rising B) :
    ∀ n, mass (Typicality.courses n) (weight p q) A * mass (Typicality.courses n) (weight p q) B ≤
      mass (Typicality.courses n) (weight p q) (fun w => A w && B w) * (p + q) ^ n :=
  (weight_product p q).harris hA hB

/-- Cancelling a common part: `(x + y)·v ≤ y·(u + v)` gives `x·(u + v) ≤ (x + y)·u`; both say
`x·v ≤ y·u`. -/
theorem cancel_cross {x y u v : Nat} (h : (x + y) * v ≤ y * (u + v)) : x * (u + v) ≤ (x + y) * u :=
  have xv : x * v ≤ y * u :=
    le_of_add_le_add_right (y * v)
      (Nat.le_trans (Nat.le_of_eq (add_mul_split x y v).symm)
        (Nat.le_trans h (Nat.le_of_eq (Nat.mul_add y u v))))
  Nat.le_trans (Nat.le_of_eq (Nat.mul_add x u v))
    (Nat.le_trans (Nat.add_le_add_left xv _) (Nat.le_of_eq (add_mul_split x y u).symm))

/-- **A rising and a falling event are negatively correlated** under every product weighting:
`mass (A ∧ B) · T n ≤ mass A · mass B` for rising `A` and falling `B`. From
`ProductWeighting.harris` on `A` and the rising complement of `B`, through the law of total weight
(`ConditionalWeights.mass_split`) and `cancel_cross`. -/
theorem ProductWeighting.rising_falling_anticorrelate {W : List Bool → Nat} {P Q T : Nat → Nat}
    (h : ProductWeighting W P Q T) {A B : List Bool → Bool} (hA : Rising A) (hB : Falling B) :
    ∀ n, mass (Typicality.courses n) W (fun w => A w && B w) * T n ≤
      mass (Typicality.courses n) W A * mass (Typicality.courses n) W B :=
  fun n =>
  have whole : T n = mass (Typicality.courses n) W B +
      mass (Typicality.courses n) W (fun w => !B w) :=
    (h.whole n).symm.trans (mass_split B W (fun _ => true) _)
  have split : mass (Typicality.courses n) W A =
      mass (Typicality.courses n) W (fun w => A w && B w) +
        mass (Typicality.courses n) W (fun w => A w && !B w) :=
    mass_split B W A _
  have hh := h.harris hA hB.not n
  by
    rw [split, whole] at hh
    rw [whole, split]
    exact cancel_cross hh

/-- **Falling events are positively correlated** under every product weighting:
`mass A · mass B ≤ mass (A ∧ B) · T n` for falling `A` and `B`. From
`ProductWeighting.rising_falling_anticorrelate` on the rising complement of `A` and `B`, through
`ConditionalWeights.mass_split` and `cancel_cross`. -/
theorem ProductWeighting.harris_falling {W : List Bool → Nat} {P Q T : Nat → Nat}
    (h : ProductWeighting W P Q T) {A B : List Bool → Bool} (hA : Falling A) (hB : Falling B) :
    ∀ n, mass (Typicality.courses n) W A * mass (Typicality.courses n) W B ≤
      mass (Typicality.courses n) W (fun w => A w && B w) * T n :=
  fun n =>
  have whole : T n = mass (Typicality.courses n) W A +
      mass (Typicality.courses n) W (fun w => !A w) :=
    (h.whole n).symm.trans (mass_split A W (fun _ => true) _)
  have splitB : mass (Typicality.courses n) W B =
      mass (Typicality.courses n) W (fun w => A w && B w) +
        mass (Typicality.courses n) W (fun w => !A w && B w) :=
    (mass_split A W B _).trans
      (Naturals.add_congr (mass_and_comm _ _ B A) (mass_and_comm _ _ B (fun w => !A w)))
  have hh := h.rising_falling_anticorrelate hA.not hB n
  by
    rw [whole, splitB] at hh
    rw [whole, splitB]
    exact Nat.le_trans (cancel_cross (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) hh))
      (Nat.le_of_eq (Nat.mul_comm _ _))

/-- **A rising and a falling event are negatively correlated**, one weight `p : q` for every step:
the case of `ProductWeighting.rising_falling_anticorrelate` at `weight_product p q`. -/
theorem rising_falling_anticorrelate (p q : Nat) {A B : List Bool → Bool} (hA : Rising A)
    (hB : Falling B) : ∀ n,
    mass (Typicality.courses n) (weight p q) (fun w => A w && B w) * (p + q) ^ n ≤
      mass (Typicality.courses n) (weight p q) A * mass (Typicality.courses n) (weight p q) B :=
  (weight_product p q).rising_falling_anticorrelate hA hB

/-- **Falling events are positively correlated**, one weight `p : q` for every step: the case of
`ProductWeighting.harris_falling` at `weight_product p q`. -/
theorem harris_falling (p q : Nat) {A B : List Bool → Bool} (hA : Falling A) (hB : Falling B) :
    ∀ n, mass (Typicality.courses n) (weight p q) A * mass (Typicality.courses n) (weight p q) B ≤
      mass (Typicality.courses n) (weight p q) (fun w => A w && B w) * (p + q) ^ n :=
  (weight_product p q).harris_falling hA hB

/-- **A record that one rising property holds never lowers another's share**: the share of a
rising `A` under the weighting restricted to the courses where a rising `B` holds is at least its
share under the whole weighting. This is `harris` read as conditioning, through
`ConditionalWeights.mass_restrict`, `whole_restrict` and `whole_typical`; it adds no law. -/
theorem record_never_lowers (p q n : Nat) {A B : List Bool → Bool} (hA : Rising A)
    (hB : Rising B) :
    (share (Typicality.courses n) (weight p q) A).le
      (share (Typicality.courses n) (restrict B (weight p q)) A) :=
  show mass (Typicality.courses n) (weight p q) A *
        mass (Typicality.courses n) (restrict B (weight p q)) (fun _ => true) ≤
      mass (Typicality.courses n) (restrict B (weight p q)) A *
        mass (Typicality.courses n) (weight p q) (fun _ => true) by
  rw [whole_restrict, mass_restrict, whole_typical]
  exact harris p q hA hB n

/-! ## Many events -/

/-- **A pairwise lower bound iterates.** On any listed domain and weighting with whole `T`, for a
class of events containing the event that always holds, closed under conjunction, whose pairs each
have `mass A · mass B ≤ mass (A ∧ B) · T`, every list of events of the class has the product of
their masses, times `T`, at most the mass of all of them holding times `T` to the number of events;
and all of them holding is in the class. -/
theorem joint_of_pairwise {Ω : Type} (l : List Ω) (W : Ω → Nat) (T : Nat)
    (Cls : (Ω → Bool) → Prop) (top : Cls (fun _ => true))
    (meet : ∀ {A B : Ω → Bool}, Cls A → Cls B → Cls (fun x => A x && B x))
    (pair : ∀ {A B : Ω → Bool}, Cls A → Cls B →
      mass l W A * mass l W B ≤ mass l W (fun x => A x && B x) * T)
    (whole : mass l W (fun _ => true) = T) :
    ∀ As : List (Ω → Bool), (∀ A, A ∈ As → Cls A) →
      Cls (fun x => As.all (fun A => A x)) ∧
        (As.map (mass l W)).foldr (· * ·) 1 * T ≤
          mass l W (fun x => As.all (fun A => A x)) * T ^ As.length
  | [], _ => ⟨top, Nat.le_of_eq ((Nat.one_mul T).trans (whole.symm.trans (Nat.mul_one _).symm))⟩
  | A :: rest, inClass =>
    match joint_of_pairwise l W T Cls top meet pair whole rest
      (fun B m => inClass B (.tail A m)) with
    | ⟨restIn, bound⟩ =>
      have hA : Cls A := inClass A (.head rest)
      ⟨meet hA restIn,
        calc mass l W A * (rest.map (mass l W)).foldr (· * ·) 1 * T
            = mass l W A * ((rest.map (mass l W)).foldr (· * ·) 1 * T) := mul_assoc_nat _ _ _
          _ ≤ mass l W A * (mass l W (fun x => rest.all (fun A => A x)) * T ^ rest.length) :=
            Nat.mul_le_mul_left _ bound
          _ = mass l W A * mass l W (fun x => rest.all (fun A => A x)) * T ^ rest.length :=
            (mul_assoc_nat _ _ _).symm
          _ ≤ mass l W (fun x => A x && rest.all (fun A => A x)) * T * T ^ rest.length :=
            Nat.mul_le_mul_right _ (pair hA restIn)
          _ = mass l W (fun x => A x && rest.all (fun A => A x)) * T ^ (rest.length + 1) :=
            (mul_assoc_nat _ _ _).trans (congrArg (_ * ·) (Nat.mul_comm T _))⟩

/-- **Joint holding is at least the independence product.** For every list of rising events, the
product of their masses times `(p + q) ^ n` is at most the mass of all of them holding times
`((p + q) ^ n)` to the number of events: `joint_of_pairwise` with `harris`. -/
theorem joint_at_least_product (p q n : Nat) :
    ∀ As : List (List Bool → Bool), (∀ A, A ∈ As → Rising A) →
      (As.map (mass (Typicality.courses n) (weight p q))).foldr (· * ·) 1 * (p + q) ^ n ≤
        mass (Typicality.courses n) (weight p q) (fun w => As.all (fun A => A w)) *
          ((p + q) ^ n) ^ As.length :=
  fun As inClass =>
    (joint_of_pairwise (Typicality.courses n) (weight p q) ((p + q) ^ n) Rising
      (fun _ _ _ holds => holds) Rising.and (fun hA hB => harris p q hA hB n)
      (whole_typical p q n) As inClass).2

/-- **Joint failure is at least the independence product.** The same for falling events, such as
failures, which more holding never brings about: `joint_of_pairwise` with `harris_falling`. -/
theorem joint_failure_at_least_product (p q n : Nat) :
    ∀ As : List (List Bool → Bool), (∀ A, A ∈ As → Falling A) →
      (As.map (mass (Typicality.courses n) (weight p q))).foldr (· * ·) 1 * (p + q) ^ n ≤
        mass (Typicality.courses n) (weight p q) (fun w => As.all (fun A => A w)) *
          ((p + q) ^ n) ^ As.length :=
  fun As inClass =>
    (joint_of_pairwise (Typicality.courses n) (weight p q) ((p + q) ^ n) Falling
      (fun _ _ _ holds => holds) Falling.and (fun hA hB => harris_falling p q hA hB n)
      (whole_typical p q n) As inClass).2

/-! ## The share of a rising event in the kept share -/

/-- **The step of `rising_share_mono`**, given the cross inequality between the weight products. -/
theorem share_step {p q p' q' x1 x0 : Nat}
    (cross : p * q' * x1 + p' * q * x0 ≤ p * q' * x0 + p' * q * x1) :
    (p * x1 + q * x0) * (p' + q') ≤ (p' * x1 + q' * x0) * (p + q) :=
  have cross' : q * p' * x0 + p * q' * x1 ≤ q' * p * x0 + p' * q * x1 :=
    calc q * p' * x0 + p * q' * x1
        = p * q' * x1 + p' * q * x0 :=
          (Nat.add_comm _ _).trans (congrArg (fun c => p * q' * x1 + c * x0) (Nat.mul_comm q p'))
      _ ≤ p * q' * x0 + p' * q * x1 := cross
      _ = q' * p * x0 + p' * q * x1 := congrArg (· * x0 + p' * q * x1) (Nat.mul_comm p q')
  calc (p * x1 + q * x0) * (p' + q')
      = (p * x1 * p' + q * x0 * p') + (p * x1 * q' + q * x0 * q') :=
        (Nat.mul_add _ _ _).trans (Naturals.add_congr (add_mul_split _ _ _) (add_mul_split _ _ _))
    _ = (p' * p * x1 + q * p' * x0) + (p * q' * x1 + q' * q * x0) :=
        Naturals.add_congr
          (Naturals.add_congr
            ((Naturals.mul_right_comm p x1 p').trans (congrArg (· * x1) (Nat.mul_comm p p')))
            (Naturals.mul_right_comm q x0 p'))
          (Naturals.add_congr (Naturals.mul_right_comm p x1 q')
            ((Naturals.mul_right_comm q x0 q').trans (congrArg (· * x0) (Nat.mul_comm q q'))))
    _ = p' * p * x1 + (q * p' * x0 + p * q' * x1) + q' * q * x0 := regroup _ _ _ _
    _ ≤ p' * p * x1 + (q' * p * x0 + p' * q * x1) + q' * q * x0 :=
        Nat.add_le_add_right (Nat.add_le_add_left cross' _) _
    _ = (p' * p * x1 + q' * p * x0) + (p' * q * x1 + q' * q * x0) := (regroup _ _ _ _).symm
    _ = (p' * x1 * p + q' * x0 * p) + (p' * x1 * q + q' * x0 * q) :=
        (Naturals.add_congr
          (Naturals.add_congr (Naturals.mul_right_comm p' x1 p) (Naturals.mul_right_comm q' x0 p))
          (Naturals.add_congr (Naturals.mul_right_comm p' x1 q)
            (Naturals.mul_right_comm q' x0 q))).symm
    _ = (p' * x1 + q' * x0) * (p + q) :=
        ((Nat.mul_add _ _ _).trans
          (Naturals.add_congr (add_mul_split _ _ _) (add_mul_split _ _ _))).symm

/-- **The step of `rising_share_mono`**: from the inequality for both slices and the cross
inequality of `share_step`, the inequality one step on. -/
theorem mono_step {p q p' q' a1 a0 a1' a0' T T' : Nat}
    (cross : p * q' * a1' + p' * q * a0' ≤ p * q' * a0' + p' * q * a1')
    (h1 : a1 * T' ≤ a1' * T) (h0 : a0 * T' ≤ a0' * T) :
    (p * a1 + q * a0) * (T' * (p' + q')) ≤ (p' * a1' + q' * a0') * (T * (p + q)) :=
  calc (p * a1 + q * a0) * (T' * (p' + q'))
      = (p * (a1 * T') + q * (a0 * T')) * (p' + q') :=
        (mul_assoc_nat _ _ _).symm.trans (congrArg (· * (p' + q'))
          ((add_mul_split _ _ _).trans
            (Naturals.add_congr (mul_assoc_nat _ _ _) (mul_assoc_nat _ _ _))))
    _ ≤ (p * (a1' * T) + q * (a0' * T)) * (p' + q') :=
        Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left p h1) (Nat.mul_le_mul_left q h0))
    _ = T * ((p * a1' + q * a0') * (p' + q')) :=
        (congrArg (· * (p' + q'))
          (((Naturals.add_congr (mul_assoc_nat p a1' T).symm (mul_assoc_nat q a0' T).symm).trans
            (add_mul_split (p * a1') (q * a0') T).symm).trans (Nat.mul_comm _ T))).trans
          (mul_assoc_nat T _ _)
    _ ≤ T * ((p' * a1' + q' * a0') * (p + q)) := Nat.mul_le_mul_left T (share_step cross)
    _ = (p' * a1' + q' * a0') * (T * (p + q)) := mul_turn T _ _

/-- **A rising event's share is nondecreasing in the kept share.** Where the share `p : q` of a
step's being `true` is at most `p' : q'` as ratios (`p * q' ≤ p' * q`), a rising event has
`mass_{p,q} A · (p' + q') ^ n ≤ mass_{p',q'} A · (p + q) ^ n`: its share of the whole is at least as
large under `p' : q'` (read with `ConditionalWeights.whole_typical`). No positivity is assumed. By
induction on `n`; each step calls `FreeEnergyCounting.rearrange` with the weight products as the
ordered pair and the ordered slices (`Rising.slice_le`) as the other. The order premise is exactly
what the law needs (`rising_share_mono_iff`). -/
theorem rising_share_mono {p q p' q' : Nat} (order : p * q' ≤ p' * q) {A : List Bool → Bool}
    (hA : Rising A) : ∀ n,
    mass (Typicality.courses n) (weight p q) A * (p' + q') ^ n ≤
      mass (Typicality.courses n) (weight p' q') A * (p + q) ^ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    rw [mass_succ p q n A, mass_succ p' q' n A]
    exact mono_step (T := (p + q) ^ n) (T' := (p' + q') ^ n)
      (FreeEnergyCounting.rearrange order (hA.slice_le (weight p' q') n))
      (rising_share_mono order (hA.slice true) n)
      (rising_share_mono order (hA.slice false) n)

/-- The value of a course at a position, counted from its latest step; `false` past its end. -/
def entry : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: w, i + 1 => entry w i

/-- A course's values rise to every course above it. -/
theorem entry_rises : ∀ {w w' : List Bool}, Below w w' → ∀ i, entry w i = true → entry w' i = true
  | _, _, .nil, _, holds => holds
  | _, _, .cons rises _, 0, holds => rises holds
  | _, _, .cons _ rest, i + 1, holds => entry_rises rest i holds

/-- Reading one position is a rising event. -/
theorem entry_rising (i : Nat) : Rising (fun w => entry w i) :=
  fun _ _ below => entry_rises below i

/-- Over the courses of one step, the event that the step is `true` weighs `p`. -/
theorem mass_entry_zero (p q : Nat) :
    mass (Typicality.courses 1) (weight p q) (fun w => entry w 0) = p :=
  show p * 1 + (0 + 0) = p from (Nat.add_zero (p * 1)).trans (Nat.mul_one p)

/-- **Every rising event's share is nondecreasing from `p : q` to `p' : q'` exactly where the
ratios are ordered** (`p * q' ≤ p' * q`). The backward direction is `rising_share_mono`; the
forward one reads the event that the one step is `true`, over courses of one step, whose shares are
`p : p + q` and `p' : p' + q'`. -/
theorem rising_share_mono_iff {p q p' q' : Nat} :
    (∀ A : List Bool → Bool, Rising A → ∀ n,
      mass (Typicality.courses n) (weight p q) A * (p' + q') ^ n ≤
        mass (Typicality.courses n) (weight p' q') A * (p + q) ^ n) ↔ p * q' ≤ p' * q :=
  ⟨fun mono =>
    Naturals.le_of_add_le_add_left (k := p * p')
      (calc p * p' + p * q'
          = p * (p' + q') := (Nat.mul_add p p' q').symm
        _ = p * (p' + q') ^ 1 := congrArg (p * ·) (Nat.one_mul (p' + q')).symm
        _ = mass (Typicality.courses 1) (weight p q) (fun w => entry w 0) * (p' + q') ^ 1 :=
          congrArg (· * (p' + q') ^ 1) (mass_entry_zero p q).symm
        _ ≤ mass (Typicality.courses 1) (weight p' q') (fun w => entry w 0) * (p + q) ^ 1 :=
          mono (fun w => entry w 0) (entry_rising 0) 1
        _ = p' * (p + q) ^ 1 := congrArg (· * (p + q) ^ 1) (mass_entry_zero p' q')
        _ = p' * (p + q) := congrArg (p' * ·) (Nat.one_mul (p + q))
        _ = p' * p + p' * q := Nat.mul_add p' p q
        _ = p * p' + p' * q := congrArg (· + p' * q) (Nat.mul_comm p' p)),
   fun order _ hA n => rising_share_mono order hA n⟩

/-! ## What each premise does -/

namespace Witness

/-- A weighting of the courses of two steps that weighs only the two courses on which the steps
disagree: the steps are negatively dependent. -/
def anti : List Bool → Nat
  | [] => 0
  | [_] => 0
  | [a, b] => bif a then (bif b then 0 else 1) else (bif b then 1 else 0)
  | _ :: _ :: _ :: _ => 0

/-- A weighting of the courses of two steps that is not a product: `2` on the courses on which the
steps agree, `1` on the others. It is log-supermodular, the premise of the FKG inequality. -/
def agree : List Bool → Nat
  | [] => 0
  | [_] => 0
  | [a, b] => bif a then (bif b then 2 else 1) else (bif b then 1 else 2)
  | _ :: _ :: _ :: _ => 0

/-- **What two premises do.**
(i) Not every weighting keeps two rising events positively correlated: under `anti`, which weighs
only the courses on which the two steps disagree, the two rising readings of the steps have
`mass (both) · whole = 0 · 2 < 1 · 1 = mass (first) · mass (second)`: a negatively dependent
weighting reverses the inequality.
(ii) A rising event and its complement are not positively correlated: `1 · 1 ≤ 0 · 2` fails.
That the order premise of `rising_share_mono` is needed is `rising_share_mono_iff`. -/
theorem premises_needed :
    (Rising (fun w => entry w 0) ∧ Rising (fun w => entry w 1) ∧
      mass (Typicality.courses 2) anti (fun w => entry w 0 && entry w 1) *
          mass (Typicality.courses 2) anti (fun _ => true) <
        mass (Typicality.courses 2) anti (fun w => entry w 0) *
          mass (Typicality.courses 2) anti (fun w => entry w 1)) ∧
    ¬ (mass (Typicality.courses 1) (weight 1 1) (fun w => entry w 0) *
          mass (Typicality.courses 1) (weight 1 1) (fun w => !entry w 0) ≤
        mass (Typicality.courses 1) (weight 1 1) (fun w => entry w 0 && !entry w 0) * 2 ^ 1) :=
  ⟨⟨entry_rising 0, entry_rising 1, by decide⟩, by decide⟩

/-- The pairwise inequality under `agree`, as a table of the values of two events at the four
courses of two steps (`[t, t]`, `[f, t]`, `[t, f]`, `[f, f]`, in the order of
`Typicality.courses 2`), for every pair of events rising on those courses. -/
theorem agree_table : ∀ a b c d a' b' c' d' : Bool,
    (b = true → a = true) → (c = true → a = true) → (d = true → b = true) →
    (d = true → c = true) →
    (b' = true → a' = true) → (c' = true → a' = true) → (d' = true → b' = true) →
    (d' = true → c' = true) →
    ((if a = true then 2 else 0) + ((if b = true then 1 else 0) +
        ((if c = true then 1 else 0) + ((if d = true then 2 else 0) + 0)))) *
      ((if a' = true then 2 else 0) + ((if b' = true then 1 else 0) +
        ((if c' = true then 1 else 0) + ((if d' = true then 2 else 0) + 0)))) ≤
    ((if (a && a') = true then 2 else 0) + ((if (b && b') = true then 1 else 0) +
        ((if (c && c') = true then 1 else 0) + ((if (d && d') = true then 2 else 0) + 0)))) *
      ((if true = true then 2 else 0) + ((if true = true then 1 else 0) +
        ((if true = true then 1 else 0) + ((if true = true then 2 else 0) + 0)))) := by
  decide

/-- Below-relations among the four courses of two steps. -/
theorem below_ft_tt : Below [false, true] [true, true] := .cons (fun _ => rfl) (Below.refl _)
theorem below_tf_tt : Below [true, false] [true, true] := .cons (fun h => h) (.cons (fun _ => rfl) .nil)
theorem below_ff_ft : Below [false, false] [false, true] := .cons (fun h => h) (.cons (fun _ => rfl) .nil)
theorem below_ff_tf : Below [false, false] [true, false] := .cons (fun _ => rfl) (Below.refl _)

/-- **Product weights are sufficient, not necessary.** No product weighting agrees with `agree`
(`2` on the courses of two steps that agree, `1` on the others) on the courses of two steps, since a
product weighting crosses evenly there (`ProductWeighting.cross`) and `agree` does not
(`2 · 2 ≠ 1 · 1`); yet under `agree` every pair of rising events is positively correlated over the
courses of two steps, the whole weighing `6`. The general law for log-supermodular weightings, of
which `agree` is one, is the FKG inequality (Mathlib's `fkg`). -/
theorem product_not_needed :
    (¬ ∃ (W : List Bool → Nat) (P Q T : Nat → Nat), ProductWeighting W P Q T ∧
      ∀ w, w ∈ Typicality.courses 2 → W w = agree w) ∧
    ∀ A B : List Bool → Bool, Rising A → Rising B →
      mass (Typicality.courses 2) agree A * mass (Typicality.courses 2) agree B ≤
        mass (Typicality.courses 2) agree (fun w => A w && B w) *
          mass (Typicality.courses 2) agree (fun _ => true) :=
  ⟨fun ⟨W, _, _, _, h, on⟩ =>
    have two : ∀ a b : Bool, W [a, b] = agree [a, b] := fun a b =>
      on [a, b] (Typicality.mem_courses_iff.mpr rfl)
    absurd
      (calc agree [true, true] * agree [false, false]
          = W [true, true] * W [false, false] :=
            ((congrArg (· * W [false, false]) (two true true)).trans
              (congrArg (agree [true, true] * ·) (two false false))).symm
        _ = W [true, false] * W [false, true] := h.cross
        _ = agree [true, false] * agree [false, true] :=
            (congrArg (· * W [false, true]) (two true false)).trans
              (congrArg (agree [true, false] * ·) (two false true)))
      (by decide),
   fun A B hA hB =>
    agree_table (A [true, true]) (A [false, true]) (A [true, false]) (A [false, false])
      (B [true, true]) (B [false, true]) (B [true, false]) (B [false, false])
      (hA _ _ below_ft_tt) (hA _ _ below_tf_tt) (hA _ _ below_ff_ft) (hA _ _ below_ff_tf)
      (hB _ _ below_ft_tt) (hB _ _ below_tf_tt) (hB _ _ below_ff_ft) (hB _ _ below_ff_tf)⟩

end Witness

end Correlation
end Becoming
