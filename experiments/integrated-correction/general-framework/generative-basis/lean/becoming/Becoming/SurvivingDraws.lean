import Becoming.ConditionalWeights
import Becoming.Narrowing
import Becoming.Routes
import Becoming.FinerTraces
import Becoming.CoreHelpers

/-!
# How often the first fitting rule has low agreement

AI-written (row PL, 29 November 2026).

The record labels every draw `x` by the target value `f x`, without noise. Suppose a rule
agrees with the target on inputs of weight `a` in a source of total weight `W > 0`.
Under independent draws from that source, the share of records on which the rule survives
all `m` draws is `a^m/W^m`. This gives a bound for the first rule returned by `Narrowing.learn`.

* `mass_all` restricts the one-step weights to a Boolean test and calls
  `ConditionalWeights.whole_courses`. Repeated inputs in the source count with multiplicity.
* `single_survives` gives the exact survival weight for any one rule. For the sublist `B`
  of candidates with agreement mass at most `A`, `bad_survives_le` bounds the mass where
  any survives by `|B|·A^m`, counting each record once via `mass_any_le`. This improves
  on the whole-mass bound exactly when `|B|·A^m < W^m`.
* `output_bad_survives` uses only that the selected rule belongs to the candidate list and fits
  the record. The bound applies to every such consistent selector. `output_bad_le` takes the
  first survivor using `head?` and `Narrowing.mem_learn`. `sample_certificate` gives the
  corresponding failure-share bound. Realizability (`f ∈ H`) is needed only in
  `output_exists`, where `Narrowing.actual_retained` supplies a survivor. With the target
  missing, the learner can abstain (`output_can_abstain`) or give a definite wrong answer
  (`Narrowing.wrong_model_class_can_be_confidently_wrong`). Told beside the abstention witness,
  `UnseenOnAverage.silence` shows why a miss count needs a total guess.
* For positive length and a distinct input list, copying the first draw keeps the
  one-draw survival mass (`copied_does_not_decay`) and the source law at every coordinate
  (`copied_keeps_law`, told beside `ProbabilisticLearning.Agnostic.copied_coord`). The share stays
  `a/W` under copying, while independent draws give `a^m/W^m`. In `two_draw_comparison`
  the learner returns the rival on shares `2/3` and `4/9`, respectively.

The finite consistent-learner bound follows Valiant (1984) and Blumer, Ehrenfeucht, Haussler
and Warmuth (1987). Here the factor `|B|` counts the candidates whose agreement mass is at most the threshold.
-/

namespace Becoming
namespace SurvivingDraws

open ConditionalWeights

universe u
variable {X : Type u}

/-- All length-`m` courses of inputs, with a single possible outcome per move. -/
abbrev draws (xs : List X) (m : Nat) := Becoming.courses xs [()] m

/-- Independent draws all use the same one-step weight. -/
abbrev drawWeight (w : X → Nat) : List (X × Unit) → Nat :=
  independentWeight (fun p => w p.1) ()

theorem draw_unit (c : List (X × Unit)) : drawWeight (fun _ => 1) c = 1 := by
  induction c with
  | nil => rfl
  | cons p c ih => exact (Nat.one_mul _).trans ih

theorem unit_steps : ∀ xs : List X, openSteps xs [()] = xs.map (fun x => (x, ()))
  | [] => rfl
  | x :: xs => congrArg ((x, ()) :: ·) (unit_steps xs)

/-- The whole mass of the product source at a given length. -/
theorem whole_draws (w : X → Nat) (xs : List X) (m : Nat) :
    mass (draws xs m) (drawWeight w) (fun _ => true) = mass xs w (fun _ => true) ^ m := by
  have whole := whole_courses (fun p : X × Unit => w p.1) xs [()] m ()
  rw [unit_steps, mass_map] at whole
  exact whole

/-- Restricting each step to a test restricts the course to passing everywhere. -/
theorem drawWeight_restrict (w : X → Nat) (e : X → Bool) : ∀ c : List (X × Unit),
    drawWeight (restrict e w) c = restrict (fun s => s.all (fun p => e p.1)) (drawWeight w) c
  | [] => rfl
  | p :: c => by
    change restrict e w p.1 * drawWeight (restrict e w) c =
      if (e p.1 && c.all (fun q => e q.1)) = true then w p.1 * drawWeight w c else 0
    rw [drawWeight_restrict w e c]
    change (if e p.1 = true then w p.1 else 0) *
      (if c.all (fun q => e q.1) = true then drawWeight w c else 0) = _
    cases e p.1 <;> cases c.all (fun q => e q.1) <;> first | rfl | exact Nat.zero_mul _

theorem mass_all (w : X → Nat) (xs : List X) (e : X → Bool) (m : Nat) :
    mass (draws xs m) (drawWeight w) (fun c => c.all (fun p => e p.1)) = mass xs w e ^ m := by
  let every := fun c : List (X × Unit) => c.all (fun p => e p.1)
  calc
    _ = mass (draws xs m) (restrict every (drawWeight w)) (fun _ => true) :=
      (whole_restrict every (drawWeight w) _).symm
    _ = mass (draws xs m) (drawWeight (restrict e w)) (fun _ => true) :=
      mass_congr (e := fun _ => true) (e' := fun _ => true)
        (w := restrict every (drawWeight w)) (w' := drawWeight (restrict e w))
        (fun c => (drawWeight_restrict w e c).symm) _
    _ = _ := (whole_draws (restrict e w) xs m).trans (congrArg (· ^ m) (whole_restrict e w xs))

section Learning

-- The sums use `Becoming.total` on lists in `Type`, and `Narrowing.learn` takes questions in `Type`.
variable {X I R : Type}

/-- Finite integration in counting units. -/
abbrev weightedSum (xs : List X) (w : X → Nat) (f : X → Nat) :=
  total xs (fun x => w x * f x)

theorem sum_congr {xs : List X} {w f g : X → Nat} (eq : ∀ x, f x = g x) :
    weightedSum xs w f = weightedSum xs w g :=
  total_congr (fun x => congrArg (w x * ·) (eq x)) xs

theorem sum_add (xs : List X) (w f g : X → Nat) :
    weightedSum xs w (fun x => f x + g x) = weightedSum xs w f + weightedSum xs w g :=
  (total_congr (fun x => Nat.mul_add (w x) (f x) (g x)) xs).trans (total_add _ _ xs)

theorem sum_scale (xs : List X) (w f : X → Nat) (a : Nat) :
    weightedSum xs w (fun x => a * f x) = a * weightedSum xs w f :=
  (total_congr (fun x => mul_turn (w x) a (f x)) xs).trans (total_mul _ _ xs)

theorem sum_swap (xs : List X) (ys : List R) (w : X → Nat) (v : R → Nat) (f : X → R → Nat) :
    weightedSum xs w (fun x => weightedSum ys v (f x)) =
      weightedSum ys v (fun y => weightedSum xs w (fun x => f x y)) := by
  calc
    _ = total xs (fun x => total ys (fun y => w x * (v y * f x y))) :=
      total_congr (fun x => (total_mul _ _ ys).symm) xs
    _ = _ := total_swap _ ys xs
    _ = _ := total_congr (fun y => (total_congr (fun x => mul_turn (w x) (v y) (f x y)) xs).trans
      (total_mul _ _ xs)) ys

theorem sum_indicator (xs : List X) (w : X → Nat) (e : X → Bool) :
    weightedSum xs w (fun x => (e x).toNat) = mass xs w e := by
  rw [mass_eq_total]
  apply total_congr _ xs
  intro x
  change w x * (e x).toNat = if e x = true then w x else 0
  cases e x <;> first | rfl | exact Nat.mul_one _

theorem draw_sum_succ (xs : List X) (w : X → Nat) (n : Nat) (f : List (X × Unit) → Nat) :
    weightedSum (draws xs (n+1)) (drawWeight w) f =
      weightedSum xs w (fun x => weightedSum (draws xs n) (drawWeight w) (fun c => f ((x, ()) :: c))) := by
  change total (joinMap _ (openSteps xs [()])) _ = _
  rw [Routes.total_joinMap, unit_steps, total_map]
  apply total_congr _ xs
  intro x
  rw [total_map, ← total_mul]
  exact total_congr (fun c => mul_assoc_nat (w x) (drawWeight w c) (f ((x, ()) :: c))) _

theorem draw_support (xs : List X) (m : Nat) {c : List (X × Unit)} (mem : c ∈ draws xs m) :
    c.length = m ∧ ∀ p ∈ c, p.1 ∈ xs := by
  induction m generalizing c with
  | zero =>
    cases mem_cons_cases mem with
    | inl eq => subst c; exact ⟨rfl, fun _ h => nomatch h⟩
    | inr bad => cases bad
  | succ m ih =>
    obtain ⟨p, pm, tail⟩ := FinerTraces.of_mem_joinMap mem
    rw [unit_steps] at pm
    obtain ⟨x, xm, rfl⟩ := ListTests.mem_map_iff.mp pm
    obtain ⟨r, rm, rfl⟩ := ListTests.mem_map_iff.mp tail
    obtain ⟨len, support⟩ := ih rm
    exact ⟨congrArg Nat.succ len, fun q h => (mem_cons_cases h).elim
      (fun eq => eq ▸ xm) (support q)⟩

theorem mass_any_le (xs : List X) (w : X → Nat) (hs : List I) (event : I → X → Bool) :
    mass xs w (fun x => hs.any (fun h => event h x)) ≤ total hs (fun h => mass xs w (event h)) := by
  let entry := fun x h => if event h x = true then w x else 0
  calc
    _ = _ := mass_eq_total _ _ xs
    _ ≤ total xs (fun x => total hs (entry x)) := total_le xs fun x _ => by
      change (if hs.any (fun h => event h x) = true then w x else 0) ≤ _
      cases seen : hs.any (fun h => event h x) with
      | false => exact Nat.zero_le _
      | true =>
        obtain ⟨h, mem, yes⟩ := ListTests.any_true_iff.mp seen
        have lower := le_total_of_mem (q := entry x) mem
        unfold entry at lower
        rw [if_pos yes] at lower
        exact lower
    _ = _ := total_swap entry hs xs
    _ = _ := total_congr (fun h => (mass_eq_total w (event h) xs).symm) hs

theorem eighth_tail (rows : List R) (v risk : R → Nat) (n : Nat) (pos : 0 < n)
    (bound : ∀ r ∈ rows, risk r ≤ n) (quarter : n * total rows v ≤ 4 * weightedSum rows v risk) :
    total rows v ≤ 7 * mass rows v (fun r => decide (n ≤ 8 * risk r)) := by
  let event := fun r => decide (n ≤ 8 * risk r)
  have envelope (r : R) (mem : r ∈ rows) :
      8 * risk r ≤ n + (7*n) * (event r).toNat := by
    cases Nat.decLe n (8 * risk r) with
    | isTrue yes =>
      change _ ≤ n + (7*n) * (decide (n ≤ 8 * risk r)).toNat
      rw [decide_eq_true yes, show Bool.true.toNat = 1 from rfl, Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul_left 8 (bound r mem))
        (Nat.le_of_eq ((Nat.succ_mul 7 n).trans (Nat.add_comm _ _)))
    | isFalse no =>
      change _ ≤ n + (7*n) * (decide (n ≤ 8 * risk r)).toNat
      rw [decide_eq_false no]
      exact Nat.le_of_lt (Nat.gt_of_not_le no)
  have upper : 8 * weightedSum rows v risk ≤ n * total rows v + (7*n) * mass rows v event := calc
    _ = _ := (sum_scale rows v risk 8).symm
    _ ≤ _ := total_le rows (fun r mem => Nat.mul_le_mul_left (v r) (envelope r mem))
    _ = _ := (sum_add rows v (fun _ => n) _).trans (Naturals.add_congr
      ((Loops.total_mul_const v n rows).trans (Nat.mul_comm _ _))
      ((sum_scale _ _ _ _).trans (congrArg ((7*n) * ·) (sum_indicator rows v event))))
  have twice := Nat.le_trans (Nat.mul_le_mul_left 2 quarter) (by
    rw [← mul_assoc_nat 2 4]; exact upper)
  rw [Nat.two_mul] at twice
  have one := Naturals.le_of_add_le_add_left twice
  rw [Loops.mul_swap] at one
  exact Nat.le_of_mul_le_mul_left one pos

/-- A comparison of totals on a nonempty list holds at some listed entry. -/
theorem some_entry_ge {as : List X} (pos : 0 < as.length) {u v : X → Nat}
    (le : total as u ≤ total as v) : ∃ a ∈ as, u a ≤ v a := by
  cases e : as.any (fun a => decide (u a ≤ v a)) with
  | true =>
    obtain ⟨a, mem, yes⟩ := ListTests.any_true_iff.mp e
    exact ⟨a, mem, of_decide_eq_true yes⟩
  | false =>
    have less (a : X) (mem : a ∈ as) : v a < u a :=
      Nat.gt_of_not_le fun ok => Bool.noConfusion (e.symm.trans
        (ListTests.any_true_iff.mpr ⟨a, mem, decide_eq_true ok⟩))
    cases as with
    | nil => exact absurd pos (Nat.lt_irrefl 0)
    | cons a as => exact absurd (total_lt_of_mem (.head as) (less a (.head as))
        (fun x mem => Nat.le_of_lt (less x mem))) (Nat.not_lt_of_le le)

/-- The agreement threshold defining a bad rule, measured at the source. -/
def bad (f : X → Bool) (w : X → Nat) (xs : List X) (A : Nat) (h : X → Bool) : Bool :=
  decide (mass xs w (fun x => h x == f x) ≤ A)

def badOf (H : List (X → Bool)) (f : X → Bool) (w : X → Nat) (xs : List X) (A : Nat) :=
  H.filter (bad f w xs A)

/-- At least one listed rival agrees with the target on every draw. -/
def survives (B : List (X → Bool)) (f : X → Bool) (c : List (X × Unit)) : Bool :=
  B.any (fun h => c.all (fun p => h p.1 == f p.1))

theorem bad_survives_le (H : List (X → Bool)) (f : X → Bool) (w : X → Nat) (xs : List X)
    (A m : Nat) :
    mass (draws xs m) (drawWeight w) (survives (badOf H f w xs A) f) ≤
      (badOf H f w xs A).length * A ^ m := by
  let B := badOf H f w xs A
  calc
    _ ≤ _ := mass_any_le (draws xs m) (drawWeight w) B (fun h c => c.all (fun p => h p.1 == f p.1))
    _ ≤ total B (fun _ => A ^ m) := total_le B fun h mem => by
      rw [mass_all w xs (fun x => h x == f x) m]
      exact Loops.pow_le_pow_base (of_decide_eq_true (ListTests.mem_filter_iff.mp mem).2) m
    _ = _ := total_const _ B

theorem single_survives (f h : X → Bool) (w : X → Nat) (xs : List X) (m : Nat) :
    mass (draws xs m) (drawWeight w) (survives [h] f) =
      mass xs w (fun x => h x == f x) ^ m := by
  rw [← mass_all w xs (fun x => h x == f x) m]
  apply mass_congr
  intro c
  change (if (c.all (fun p => h p.1 == f p.1) || false) = true then _ else 0) = _
  cases c.all (fun p => h p.1 == f p.1) <;> rfl

def record (f : X → Bool) (c : List (X × Unit)) : List (Narrowing.Observation X) :=
  c.map (fun p => (p.1, f p.1))

theorem record_agrees {c : List (X × Unit)} {f g : X → Bool}
    (agree : ∀ p ∈ c, f p.1 = g p.1) : record f c = record g c := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    change (p.1, f p.1) :: record f c = (p.1, g p.1) :: record g c
    rw [agree p (.head _), ih (fun q mem => agree q (.tail p mem))]

def output (H : List (X → Bool)) (f : X → Bool) (c : List (X × Unit)) : Option (X → Bool) :=
  (Narrowing.learn H (record f c)).head?

theorem output_exists (H : List (X → Bool)) (f : X → Bool) (real : f ∈ H) (c : List (X × Unit)) :
    ∃ h, output H f c = some h := by
  have faithful : Narrowing.Fits f (record f c) := fun o mem => by
    obtain ⟨p, _, rfl⟩ := ListTests.mem_map_iff.mp mem
    rfl
  have kept := Narrowing.actual_retained f H _ real faithful
  exact ⟨_, List.head?_eq_some_head (List.ne_nil_of_mem kept)⟩

theorem output_can_abstain : output [fun _ => true] id [(false, ())] = none := rfl

def outputBad (H : List (X → Bool)) (f : X → Bool) (w : X → Nat) (xs : List X) (A : Nat)
    (c : List (X × Unit)) : Bool :=
  (output H f c).any (bad f w xs A)

/-- Any low-agreement candidate fitting the record witnesses the same event, however selected. -/
theorem bad_fit_survives {H : List (X → Bool)} {f h : X → Bool} {w : X → Nat} {xs : List X}
    {A : Nat} {c : List (X × Unit)} (candidate : h ∈ H) (fits : Narrowing.Fits h (record f c))
    (low : bad f w xs A h = true) : survives (badOf H f w xs A) f c = true :=
  ListTests.any_true_iff.mpr ⟨h, ListTests.mem_filter_iff.mpr ⟨candidate, low⟩,
    ListTests.all_complete _ fun p mem =>
      (Narrowing.beq_true_iff _ _).mpr (fits (p.1, f p.1) (ListTests.mem_map_of mem))⟩

theorem output_bad_survives (H : List (X → Bool)) (f : X → Bool) (w : X → Nat) (xs : List X)
    (A : Nat) (c : List (X × Unit)) (failure : outputBad H f w xs A c = true) :
    survives (badOf H f w xs A) f c = true := by
  obtain ⟨h, first, low⟩ := ListTests.option_any_true_iff.mp failure
  have fits := (Narrowing.mem_learn h H (record f c)).mp (List.mem_of_head? first)
  exact bad_fit_survives fits.1 fits.2 low

theorem output_bad_le (H : List (X → Bool)) (f : X → Bool) (w : X → Nat) (xs : List X)
    (A m : Nat) :
    mass (draws xs m) (drawWeight w) (outputBad H f w xs A) ≤ (badOf H f w xs A).length * A ^ m :=
  Nat.le_trans (mass_mono _ fun c _ => output_bad_survives H f w xs A c)
    (bad_survives_le H f w xs A m)

/-- A zero denominator certifies nothing. For a positive denominator and a positive whole,
this compares the failure fraction to `N/D` by cross-multiplication. -/
theorem sample_certificate (H : List (X → Bool)) (f : X → Bool) (w : X → Nat) (xs : List X)
    (A m N D : Nat)
    (cert : (⟨(badOf H f w xs A).length * A ^ m, mass xs w (fun _ => true) ^ m⟩ : Share).le ⟨N, D⟩) :
    (share (draws xs m) (drawWeight w) (outputBad H f w xs A)).le ⟨N, D⟩ := by
  change mass (draws xs m) (drawWeight w) (outputBad H f w xs A) * D ≤
    N * mass (draws xs m) (drawWeight w) (fun _ => true)
  rw [whole_draws]
  exact Nat.le_trans (Nat.mul_le_mul_right D (output_bad_le H f w xs A m)) cert

end Learning

/-- Reading each index through `g` commutes with enumerating the courses, including repeated inputs. -/
theorem draws_map {I : Type} (g : I → X) (is : List I) (m : Nat) :
    draws (is.map g) m = (draws is m).map (List.map (fun p : I × Unit => (g p.1, ()))) := by
  let read := List.map (fun p : I × Unit => (g p.1, ()))
  induction m with
  | zero => rfl
  | succ n ih =>
    have prepend (j : I) (cs : List (List (I × Unit))) {r : List (List (I × Unit))}
        {l : List (List (X × Unit))} (tail : l = r.map read) :
        (cs.map read).map ((g j, ()) :: ·) ++ l = (cs.map ((j, ()) :: ·) ++ r).map read := by
      induction cs with
      | nil => exact tail
      | cons c _ rest => exact congrArg (((g j, ()) :: read c) :: ·) rest
    have heads (js : List I) :
        joinMap (fun p => (draws (is.map g) n).map (p :: ·)) (openSteps (js.map g) [()]) =
          (joinMap (fun p => (draws is n).map (p :: ·)) (openSteps js [()])).map read := by
      induction js with
      | nil => rfl
      | cons j js rest =>
        change (draws (is.map g) n).map ((g j, ()) :: ·) ++ _ =
          (((draws is n).map ((j, ()) :: ·)) ++ _).map read
        exact (congrArg (fun ts => ts.map ((g j, ()) :: ·) ++ _) ih).trans
          (prepend j _ rest)
    exact heads is

/-- Split an arbitrary course weight at its first input. Finite indices let `draw_sum_succ`
apply to a source in any universe, including dependent weights such as `copyWeight`. -/
theorem draw_mass_succ (xs : List X) (n : Nat) (w : List (X × Unit) → Nat)
    (e : List (X × Unit) → Bool) :
    mass (draws xs (n+1)) w e = mass xs (fun x =>
      mass (draws xs n) (fun c => w ((x, ()) :: c)) (fun c => e ((x, ()) :: c))) (fun _ => true) := by
  have indices : ∀ l : List X, ∃ (I : Type) (is : List I) (g : I → X), is.map g = l := by
    intro l
    induction l with
    | nil => exact ⟨Empty, [], Empty.elim, rfl⟩
    | cons x l ih =>
      obtain ⟨I, is, g, same⟩ := ih
      refine ⟨Option I, none :: is.map some, fun i => i.elim x g, congrArg (x :: ·) ?_⟩
      refine Eq.trans ?_ same
      clear same
      induction is with
      | nil => rfl
      | cons i _ rest => exact congrArg (g i :: ·) rest
  obtain ⟨I, is, g, rfl⟩ := indices xs
  let read := List.map (fun p : I × Unit => (g p.1, ()))
  have reindex (m : Nat) (v : List (X × Unit) → Nat) (a : List (X × Unit) → Bool) :
      mass (draws (is.map g) m) v a = weightedSum (draws is m) (drawWeight (fun _ => 1))
        (fun c => if a (read c) = true then v (read c) else 0) := by
    rw [draws_map, mass_map, mass_eq_total]
    apply total_congr _ (draws is m)
    intro c
    rw [draw_unit, Nat.one_mul]
  rw [reindex, draw_sum_succ, mass_map, mass_eq_total]
  apply total_congr _ is
  intro i
  exact (Nat.one_mul _).trans (reindex n (fun c => w ((g i, ()) :: c))
    (fun c => e ((g i, ()) :: c))).symm

/-- The first entry draws from `w`. Each remaining entry draws from the unit mass at the first. -/
def copyWeight [DecidableEq X] (w : X → Nat) : List (X × Unit) → Nat
  | [] => 1
  | p :: c => w p.1 * drawWeight (dirac p.1) c

theorem mass_dirac_at [DecidableEq X] {xs : List X} (d : Distinct xs) {x : X} (mem : x ∈ xs)
    (e : X → Bool) : mass xs (dirac x) e = if e x = true then 1 else 0 := by
  refine (mass_congr (w' := fun y => if e y = true then 1 else 0)
    (e' := fun y => decide (y = x)) (fun y => ?_) xs).trans (mass_single _ x d mem)
  change (if e y = true then dirac x y else 0) =
    if decide (y = x) = true then (if e y = true then 1 else 0) else 0
  by_cases same : y = x
  · rw [show dirac x y = 1 from if_pos same, decide_eq_true same]
    rfl
  · rw [show dirac x y = 0 from if_neg same, decide_eq_false same]
    cases e y <;> rfl

/-- Copying places exactly the source weight of each input on its constant course. -/
theorem copied_event [DecidableEq X] (w : X → Nat) (xs : List X) (d : Distinct xs)
    (n : Nat) (E : List (X × Unit) → Bool) :
    mass (draws xs (n+1)) (copyWeight w) E =
      mass xs w (fun x => E (List.replicate (n+1) (x, ()))) := by
  have fixed (x : X) (mem : x ∈ xs) (k : Nat) (test : List (X × Unit) → Bool) :
      mass (draws xs k) (drawWeight (dirac x)) test =
        if test (List.replicate k (x, ())) = true then 1 else 0 := by
    induction k generalizing test with
    | zero => rfl
    | succ k ih =>
      rw [draw_mass_succ]
      refine (mass_congr (w' := dirac x) (e' := fun y => test ((y, ()) :: List.replicate k (x, ())))
        (fun y => ?_) xs).trans (mass_dirac_at d mem _)
      change mass (draws xs k) (fun c => dirac x y * drawWeight (dirac x) c)
        (fun c => test ((y, ()) :: c)) = _
      rw [mass_mul_left, ih]
      change dirac x y * (if test ((y, ()) :: List.replicate k (x, ())) = true then 1 else 0) =
        if test ((y, ()) :: List.replicate k (x, ())) = true then dirac x y else 0
      cases test ((y, ()) :: List.replicate k (x, ())) <;> first | rfl | exact Nat.mul_one _
  rw [draw_mass_succ]
  apply mass_congr_mem
  intro x mem
  change mass (draws xs n) (fun c => w x * drawWeight (dirac x) c) (fun c => E ((x, ()) :: c)) = _
  rw [mass_mul_left, fixed x mem]
  change w x * (if E (List.replicate (n+1) (x, ())) = true then 1 else 0) =
    if E (List.replicate (n+1) (x, ())) = true then w x else 0
  cases E (List.replicate (n+1) (x, ())) <;> first | rfl | exact Nat.mul_one _

theorem copied_does_not_decay [DecidableEq X] (w : X → Nat) (xs : List X) (e : X → Bool)
    (m : Nat) (d : Distinct xs) (pos : 0 < m) :
    mass (draws xs m) (copyWeight w) (fun c => c.all (fun p => e p.1)) = mass xs w e := by
  cases m with
  | zero => exact absurd pos (Nat.lt_irrefl 0)
  | succ n =>
    rw [copied_event w xs d]
    apply mass_congr
    intro x
    have same : ∀ k, (List.replicate (k+1) (x, ())).all (fun p => e p.1) = e x := by
      intro k
      induction k with
      | zero => change (e x && true) = e x; cases e x <;> rfl
      | succ k ih =>
        change (e x && _) = e x
        rw [ih]
        cases e x <;> rfl
    exact congrArg (fun b => if b = true then w x else 0) (same n)

/-- Every in-range coordinate of a copied record has the source mass on every Boolean event. -/
theorem copied_keeps_law [DecidableEq X] (w : X → Nat) (xs : List X) (e : X → Bool)
    (m : Nat) (i : Fin m) (d : Distinct xs) :
    mass (draws xs m) (copyWeight w) (fun c => (CoreHelpers.nth c i.val).any (fun p => e p.1)) =
      mass xs w e := by
  cases m with
  | zero => exact absurd i.isLt (Nat.not_lt_zero _)
  | succ n =>
    rw [copied_event w xs d]
    apply mass_congr
    intro x
    have read (k j : Nat) (lt : j < k) : CoreHelpers.nth (List.replicate k (x, ())) j = some (x, ()) := by
      induction k generalizing j with
      | zero => exact absurd lt (Nat.not_lt_zero j)
      | succ k ih =>
        cases j with
        | zero => rfl
        | succ j => exact ih j (Nat.lt_of_succ_lt_succ lt)
    exact congrArg (fun o : Option (X × Unit) => if o.any (fun p => e p.1) = true then w x else 0)
      (read (n+1) i.val i.isLt)

/-- Copying keeps the rival's survival share at `a/W`, while independent draws give `a^m/W^m`.
Here `a = 2`, `W = 3`, and `m = 2`. With the rival listed first, the learner returns it
with share `2/3` under copying and `4/9` under independent draws. -/
theorem two_draw_comparison :
    let xs := [false, true]
    let w := fun b : Bool => if b then 2 else 1
    let H := [fun _ => true, (id : Bool → Bool)]
    let failure := outputBad H id w xs 2
    mass (draws xs 2) (drawWeight w) failure = (badOf H id w xs 2).length * 2 ^ 2 ∧
    mass (draws xs 2) (drawWeight w) failure = 4 ∧ mass (draws xs 2) (drawWeight w) (fun _ => true) = 9 ∧
    mass (draws xs 2) (copyWeight w) failure = 2 ∧ mass (draws xs 2) (copyWeight w) (fun _ => true) = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end SurvivingDraws
end Becoming
