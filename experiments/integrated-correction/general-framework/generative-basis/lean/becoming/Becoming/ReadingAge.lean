import Becoming.Keeping
import Becoming.Regulation

/-!
# The cost of acting on old readings

On a natural-valued course moving by at most `d` per step, a rule acting on noiseless readings
whose newest is `age` steps old incurs error at least `d * age` on some course. Returning the
newest reading attains that margin. The two witness courses agree through the time of the
reading and then move apart. The upper bound adds the stepwise gaps with `gap_triangle`.

For a weighted average of dated readings with positive total weight, the sharp error is `d`
times their weighted mean age. The proof uses `gap_total` for the upper bound and a rising ramp
for equality. The numerator identities also cover zero total weight. For equally weighted
readings on a ramp, `steps_last` gives lag `n*d/2` over `n+1` readings.

Applied to `GuardHorizon.UniformPolicy`, the age bounds give the least margin for a single
delayed reading. An act chosen from the initial reading keeps a fixed margin at all times on
every course precisely when `d = 0`. On the alternating course of `Regulation.Overshooting`,
the act one keeps margin one even as the level changes at every step.
-/

namespace Becoming.ReadingLag

/-- If the reading rises by d across each of n successive steps, the equally weighted
mean of the n + 1 readings lags the last reading by exactly n·d/2, at every start S. -/
theorem window_mean_lag (q : Nat → Nat) (d S : Nat) : ∀ n,
    (∀ i, i < n → q (S + i + 1) = q (S + i) + d) →
    2 * total (steps S (n + 1)) q + (n + 1) * (n * d) = (n + 1) * (2 * q (S + n))
  | 0, _ => by
    change 2 * (q S + 0) + 1 * (0 * d) = 1 * (2 * q S)
    rw [Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.add_zero, Nat.add_zero]
  | n + 1, rise => by
    have previous := window_mean_lag q d S n fun i hi => rise i (Nat.lt_succ_of_lt hi)
    have last := rise n (Nat.lt_succ_self n)
    have width : (n + 2) * ((n + 1) * d) = (n + 1) * (n * d) + (n + 1) * (2 * d) := by
      rw [mul_turn, add_mul_split n 2, Nat.mul_add]
    calc
      _ = (2 * total (steps S (n + 1)) q + (n + 1) * (n * d)) +
          (2 * q (S + n + 1) + (n + 1) * (2 * d)) := by
        rw [steps_last q S (n + 1), Nat.mul_add, width, Nat.add_add_add_comm,
          Nat.add_assoc S n 1]
      _ = (n + 1) * (2 * q (S + n) + 2 * d) + 2 * q (S + n + 1) := by
        rw [previous, Nat.mul_add, Nat.add_comm (2 * q (S + n + 1))]
        exact (Nat.add_assoc _ _ _).symm
      _ = _ := by
        rw [← Nat.mul_add, ← last, ← Nat.add_assoc S n 1]
        exact (Nat.succ_mul (n + 1) _).symm

/-- Take the whole mean since S, including the present. At every offset n past 2B its
lag exceeds B when each of the n intervening steps rises by the same positive natural d.
Only the observed stretch is constrained. -/
theorem whole_mean_eventually_exceeds {q : Nat → Nat} {d : Nat}
    (positive : 0 < d) (S B n : Nat) (late : 2 * B < n)
    (rise : ∀ i, i < n → q (S + i + 1) = q (S + i) + d) :
    total (steps S (n + 1)) q + (n + 1) * B < (n + 1) * q (S + n) := by
  have below : 2 * B < n * d :=
    Nat.lt_of_lt_of_le late (Nat.le_trans (Nat.le_of_eq (Nat.mul_one n).symm)
      (Nat.mul_le_mul_left n positive))
  apply Naturals.lt_of_mul_lt_mul_left (m := 2)
  calc
    _ = 2 * total (steps S (n + 1)) q + (n + 1) * (2 * B) := by rw [Nat.mul_add, mul_turn]
    _ < 2 * total (steps S (n + 1)) q + (n + 1) * (n * d) :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left below (Nat.succ_pos n)) _
    _ = (n + 1) * (2 * q (S + n)) := window_mean_lag q d S n rise
    _ = _ := mul_turn _ _ _

end Becoming.ReadingLag

namespace Becoming.ReadingAge

/-- If the course moves by at most `d` on the steps between reading and acting,
returning the reading incurs at most `d * age` error. -/
theorem newest_error_le (x : Nat → Nat) (t age d : Nat)
    (moves : ∀ i, i < age → gap (x (t + i)) (x (t + i + 1)) ≤ d) :
    gap (x t) (x (t + age)) ≤ d * age := by
  induction age with
  | zero => exact Nat.le_of_eq (gap_self _)
  | succ k ih =>
    exact Nat.le_trans (gap_triangle _ (x (t + k)) _) (Nat.add_le_add
      (ih fun i hi => moves i (Nat.lt_succ_of_lt hi)) (moves k (Nat.lt_succ_self k)))

/-- Holding a course at its initial level through `t` preserves its step bound. -/
private theorem delayed_moves (x : Nat → Nat) (t d : Nat)
    (moves : ∀ i, gap (x i) (x (i + 1)) ≤ d) (k : Nat) :
    gap (x (k - t)) (x (k + 1 - t)) ≤ d := by
  cases Nat.lt_or_ge k t with
  | inl earlier =>
    rw [sub_eq_zero_of_le (Nat.le_of_lt earlier), sub_eq_zero_of_le earlier, gap_self]
    exact Nat.zero_le _
  | inr later =>
    obtain ⟨j, rfl⟩ := le_dest later
    rw [Naturals.add_sub_cancel_left t j, Nat.add_assoc, Naturals.add_sub_cancel_left]
    exact moves j

/-- A rule seeing only the history through `t` must err by at least `d * age`
on some course moving by at most `d` per step, even with a prescribed constant
prefix of level `d * age`. Errors are compared at the rule's fixed scale. -/
theorem some_course_error_ge_on_constant_history (t age d scale : Nat)
    (act : (Nat → Nat) → Nat)
    (readsThrough : ∀ x y : Nat → Nat, (∀ i, i ≤ t → x i = y i) → act x = act y) :
    ∃ x : Nat → Nat, (∀ k, gap (x k) (x (k + 1)) ≤ d) ∧
      (∀ i, i ≤ t → x i = d * age) ∧
      scale * (d * age) ≤ gap (act x) (scale * x (t + age)) := by
  let r := d * age
  let up := fun k => r + d * (k - t)
  let down := fun k => r - d * (k - t)
  have upPrefix (i : Nat) (hi : i ≤ t) : up i = r := by
    change r + d * (i - t) = r
    rw [sub_eq_zero_of_le hi]
    rfl
  have downPrefix (i : Nat) (hi : i ≤ t) : down i = r := by
    change r - d * (i - t) = r
    rw [sub_eq_zero_of_le hi]
    rfl
  have same := readsThrough up down fun i hi => (upPrefix i hi).trans (downPrefix i hi).symm
  cases Nat.le_total (scale * r) (act up) with
  | inl high =>
    refine ⟨down, delayed_moves (fun j => r - d * j) t d (fun j => ?_), downPrefix, ?_⟩
    · change gap (r - d * j) (r - d * (j + 1)) ≤ d
      rw [Nat.mul_succ, ← Naturals.sub_sub]
      apply gap_le_of
      · exact match Nat.le_total d (r - d * j) with
        | .inl h => Nat.le_of_eq (Naturals.sub_add_cancel h).symm
        | .inr h => Nat.le_trans h (Nat.le_add_left _ _)
      · exact Nat.le_trans (Naturals.sub_antitone _ (Nat.zero_le d)) (Nat.le_add_right _ _)
    · change scale * r ≤ gap (act down) (scale * (r - d * (t + age - t)))
      rw [Naturals.add_sub_cancel_left, show r - d * age = 0 from Nat.sub_self r,
        Nat.mul_zero, gap_zero, ← same]
      exact high
  | inr low =>
    refine ⟨up, delayed_moves (fun j => r + d * j) t d (fun j => ?_), upPrefix, ?_⟩
    · change gap (r + d * j) (r + d * (j + 1)) ≤ d
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact Nat.le_of_eq ((gap_comm _ _).trans (gap_add_self _ _))
    · change scale * r ≤ gap (act up) (scale * (r + d * (t + age - t)))
      rw [Naturals.add_sub_cancel_left, Nat.mul_add]
      let twice := scale * r + scale * r
      rw [gap_comm]
      exact Naturals.le_of_add_le_add_left (Nat.le_trans (le_add_gap twice (act up))
        (Nat.add_le_add_right low (gap twice (act up))))

/-- Every scaled rule determined by readings through `t` incurs error at least
`scale * (d * age)` on some course with step bound `d`. -/
theorem some_course_error_ge (t age d scale : Nat) (act : (Nat → Nat) → Nat)
    (readsThrough : ∀ x y : Nat → Nat, (∀ i, i ≤ t → x i = y i) → act x = act y) :
    ∃ x : Nat → Nat, (∀ k, gap (x k) (x (k + 1)) ≤ d) ∧
      scale * (d * age) ≤ gap (act x) (scale * x (t + age)) := by
  obtain ⟨x, moves, _, far⟩ := some_course_error_ge_on_constant_history t age d scale act readsThrough
  exact ⟨x, moves, far⟩

end Becoming.ReadingAge

namespace Becoming.ReadingWeight

/-- For any finite list of readings dated no later than the present, with natural
weights and values `base + d * date`, the weighted sum falls short of the
present value times total weight by exactly `d` times the weighted sum of ages. -/
theorem lag_eq_weighted_age {α : Type} {now : Nat} (samples : List α)
    (date : α → Fin (now + 1)) (weight : α → Nat) (base d : Nat) :
    total samples (fun a => (base + d * (date a).val) * weight a) +
      d * total samples (fun a => (now - (date a).val) * weight a) =
      (base + d * now) * total samples weight := by
  rw [← total_mul, ← total_add, ← total_mul]
  apply total_congr
  intro a
  have before : (date a).val ≤ now := Nat.le_of_lt_succ (date a).isLt
  rw [← mul_assoc_nat, ← add_mul_split, Nat.add_assoc, ← Nat.mul_add,
    add_sub_of_le before]

/-- On the globally admissible course rising by `d` from zero, the absolute
error numerator equals `d` times weighted age for every list of past readings. -/
theorem ramp_gap_eq_weighted_age {α : Type} {now : Nat} (samples : List α)
    (date : α → Fin (now + 1)) (weight : α → Nat) (d : Nat) :
    gap (total samples (fun a => d * (date a).val * weight a))
      (d * now * total samples weight) =
      d * total samples (fun a => (now - (date a).val) * weight a) := by
  have attains := lag_eq_weighted_age samples date weight 0 d
  have values := total_congr (fun a => congrArg (· * weight a) (Nat.zero_add (d * (date a).val))) samples
  rw [values, Nat.zero_add] at attains
  rw [← attains, gap_comm, gap_add_self]

/-- A scaled error margin holds for every natural course moving at most d at
each step through the present exactly when it covers d times the weighted age
of the listed readings. A course rising by d every step attains that bound. -/
theorem tracks_all_courses_iff {α : Type} {now : Nat} (samples : List α)
    (date : α → Fin (now + 1)) (weight : α → Nat) (d margin : Nat) :
    (∀ x : Nat → Nat, (∀ t, t < now → gap (x t) (x (t + 1)) ≤ d) →
      gap (total samples (fun a => x (date a).val * weight a))
        (x now * total samples weight) ≤ margin) ↔
      d * total samples (fun a => (now - (date a).val) * weight a) ≤ margin := by
  constructor
  · intro allCourses
    have ramp := allCourses (fun t => d * t) fun t _ =>
      Nat.le_of_eq ((gap_comm _ _).trans (gap_add_self (d * t) d))
    exact Nat.le_trans (Nat.le_of_eq (ramp_gap_eq_weighted_age samples date weight d).symm) ramp
  · intro bound x step
    have one (a : α) :
        gap (x (date a).val * weight a) (x now * weight a) ≤
          d * ((now - (date a).val) * weight a) := by
      have ends := add_sub_of_le (Nat.le_of_lt_succ (date a).isLt)
      have change := ReadingAge.newest_error_le x (date a).val (now - (date a).val) d fun i hi =>
        step _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (Nat.le_of_eq ends))
      rw [ends] at change
      rw [Nat.mul_comm (x (date a).val), Nat.mul_comm (x now), ← mul_assoc_nat,
        Nat.mul_comm (d * _)]
      exact Nat.le_trans (gap_mul_le _ _ _) (Nat.mul_le_mul_left _ change)
    rw [← total_mul (x now) weight samples]
    exact Nat.le_trans (gap_total _ _ _) (Nat.le_trans (total_le _ fun a _ => one a)
      (Nat.le_trans (Nat.le_of_eq (total_mul _ _ _)) bound))

/-- At step `n+1`, true denotes the newest reading and false its predecessor. -/
def adjacentDate (n : Nat) : Bool → Fin ((n + 1) + 1)
  | true => ⟨n + 1, Nat.lt_succ_self _⟩
  | false => ⟨n, Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)⟩

/-- A single unit of weight on the newest reading and n+1 on its predecessor. -/
def adjacentWeight (n : Nat) : Bool → Nat
  | true => 1
  | false => n + 1

/-- At every step both weights are positive, and the newest share eventually
falls below every positive reciprocal. The sharp error bound for all courses
moving by at most d is `d * (n+1)` on denominator `n+2`. Every rising ramp attains it,
and at every date it is strictly less than one step of positive drift. -/
theorem vanishing_newest_share_with_bounded_lag :
    (∀ n, 0 < adjacentWeight n true ∧ 0 < adjacentWeight n false ∧
      total [false, true] (adjacentWeight n) = n + 2) ∧
    (∀ k, ∃ T, ∀ n, T ≤ n →
      k * adjacentWeight n true < total [false, true] (adjacentWeight n)) ∧
    (∀ n d, (∀ base, total [false, true]
        (fun a => (base + d * (adjacentDate n a).val) * adjacentWeight n a) +
        d * (n + 1) = (base + d * (n + 1)) * (n + 2)) ∧
      ∀ x : Nat → Nat, (∀ t, t < n + 1 → gap (x t) (x (t + 1)) ≤ d) →
        let error := gap (total [false, true] (fun a => x (adjacentDate n a).val * adjacentWeight n a))
          (x (n + 1) * (n + 2))
        error ≤ d * (n + 1) ∧ (0 < d → error < d * (n + 2))) := by
  refine ⟨fun n => ⟨Nat.zero_lt_one, Nat.succ_pos n, rfl⟩, ?_, ?_⟩
  · intro k
    refine ⟨k, fun n after => ?_⟩
    change k * 1 < n + 2
    rw [Nat.mul_one]
    exact Nat.lt_trans (Nat.lt_succ_of_le after) (Nat.lt_succ_self _)
  · intro n d
    have ages : total [false, true]
        (fun a => (n + 1 - (adjacentDate n a).val) * adjacentWeight n a) = n + 1 := by
      change (n + 1 - n) * (n + 1) + ((n + 1 - (n + 1)) * 1 + 0) = n + 1
      rw [succ_sub_self, Nat.sub_self, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    constructor
    · intro base
      have eqn := lag_eq_weighted_age [false, true] (adjacentDate n) (adjacentWeight n) base d
      rw [ages] at eqn
      exact eqn
    · intro x moves
      have sharp := (tracks_all_courses_iff [false, true] (adjacentDate n) (adjacentWeight n) d _).2
        (Nat.le_of_eq (congrArg (d * ·) ages)) x moves
      exact ⟨sharp, fun positive => Nat.lt_of_le_of_lt sharp
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (n + 1)) positive)⟩

/-- If every sampled date is at most `latest`, its age at `latest + age`
is its age at `latest` plus `age`. The identity persists under any natural weights. -/
theorem weighted_age_split {α : Type} (samples : List α) (date weight : α → Nat)
    (latest age : Nat) (past : ∀ i, i ∈ samples → date i ≤ latest) :
    total samples (fun i => (latest + age - date i) * weight i) =
      age * total samples weight + total samples (fun i => (latest - date i) * weight i) := by
  have split {s t : Nat} (h : s ≤ t) : t + age - s = age + (t - s) := by
    obtain ⟨k, rfl⟩ := le_dest h
    rw [Nat.add_assoc, Naturals.add_sub_cancel_left, Naturals.add_sub_cancel_left, Nat.add_comm k]
  calc
    _ = total samples (fun i => age * weight i + (latest - date i) * weight i) :=
      total_congr_on fun i mem =>
        (congrArg (· * weight i) (split (past i mem))).trans (add_mul_split _ _ _)
    _ = _ := (total_add _ _ samples).trans (congrArg (· + _) (total_mul age weight samples))

/-- Suppose all sampled dates are at most `latest` and the present is
`latest + age`. Over courses moving by at most `d` at every step,
the weighted sum tracks within `d * age` units per unit weight plus a total
allowance `extra` exactly when `extra` covers `d` times the weighted ages at
`latest`. A reading at `latest` has zero extra age. -/
theorem tracks_with_excess_iff {α : Type} (samples : List α) (latest age : Nat)
    (date : α → Fin (latest + age + 1)) (weight : α → Nat) (d extra : Nat)
    (past : ∀ i, i ∈ samples → (date i).val ≤ latest) :
    (∀ x : {x : Nat → Nat // ∀ t, gap (x t) (x (t + 1)) ≤ d},
      gap (total samples (fun i => x.val (date i).val * weight i))
        (x.val (latest + age) * total samples weight) ≤ d * age * total samples weight + extra) ↔
      d * total samples (fun i => (latest - (date i).val) * weight i) ≤ extra := by
  have split : d * total samples (fun i => (latest + age - (date i).val) * weight i) =
      d * age * total samples weight + d * total samples (fun i => (latest - (date i).val) * weight i) := by
    rw [weighted_age_split samples (fun i => (date i).val) weight latest age past,
      Nat.mul_add, mul_assoc_nat d age]
  constructor
  · intro holds
    have sharp := holds ⟨fun t => d * t, fun t =>
      Nat.le_of_eq ((gap_comm _ _).trans (gap_add_self (d * t) d))⟩
    have bound := Nat.le_trans (Nat.le_of_eq (ramp_gap_eq_weighted_age samples date weight d).symm) sharp
    rw [split] at bound
    exact Naturals.le_of_add_le_add_left bound
  · intro enough x
    apply (tracks_all_courses_iff samples date weight d _).mpr _ x.val (fun t _ => x.property t)
    rw [split]
    exact Nat.add_le_add_left enough _

end Becoming.ReadingWeight

namespace Becoming.ReadingAge

/-- The newest listed reading is at `t`, all others are at or before `t`, and
the act is judged at `t + age`. For every rational-valued function of those
readings some course of step at most `d` gives absolute error at least
`d * age`. Returning the newest reading attains this uniform margin.
For natural weights the least extra error numerator is `d` times the sum of
the weighted ages at `t`. Divide by positive total weight to get the excess
in level units. The scaled statement also covers zero total weight. -/
theorem newest_and_weighted_margins {α : Type} (t age d extra : Nat)
    (newest : α) (others : List α) (date : α → Fin (t + 1))
    (atNewest : (date newest).val = t) (weight : α → Nat) :
    let samples := newest :: others
    let read := fun x : Nat → Nat => samples.map fun i => x (date i).val
    let Course := {x : Nat → Nat // ∀ k, gap (x k) (x (k + 1)) ≤ d}
    (∀ rule : List Nat → Nat × {q : Nat // 0 < q}, ∃ x : Course,
      let out := rule (read x.val)
      out.2.val * (d * age) ≤ gap out.1 (out.2.val * x.val (t + age))) ∧
    (∀ x : Course, gap ((read x.val).headD 0) (x.val (t + age)) ≤ d * age) ∧
    ((∀ x : Course, gap (total samples (fun i => x.val (date i).val * weight i))
        (x.val (t + age) * total samples weight) ≤ d * age * total samples weight + extra) ↔
      d * total samples (fun i => (t - (date i).val) * weight i) ≤ extra) := by
  dsimp only
  let samples := newest :: others
  let read := fun x : Nat → Nat => samples.map fun i => x (date i).val
  have sameRead (x y : Nat → Nat) (agree : ∀ k, k ≤ t → x k = y k) : read x = read y :=
    map_eq_of (fun i => agree _ (Nat.le_of_lt_succ (date i).isLt)) samples
  refine ⟨?_, ?_, ?_⟩
  · intro rule
    let flat := fun _ : Nat => d * age
    let denom := fun readings => (rule readings).2.val
    obtain ⟨x, moves, plateau, far⟩ := some_course_error_ge_on_constant_history t age d
      (denom (read flat)) (fun y => (rule (read y)).1)
      (fun x y agree => congrArg (fun readings => (rule readings).1) (sameRead x y agree))
    refine ⟨⟨x, moves⟩, ?_⟩
    change denom (read x) * (d * age) ≤ gap (rule (read x)).1 (denom (read x) * x (t + age))
    rw [congrArg denom (sameRead x flat plateau)]
    exact far
  · intro x
    change gap (x.val (date newest).val) (x.val (t + age)) ≤ d * age
    rw [atNewest]
    exact newest_error_le x.val t age d (fun i _ => x.property (t + i))
  · let stamp (i : α) : Fin (t + age + 1) :=
      ⟨(date i).val, Nat.lt_of_lt_of_le (date i).isLt (Nat.succ_le_succ (Nat.le_add_right t age))⟩
    exact ReadingWeight.tracks_with_excess_iff samples t age stamp weight d extra
      (fun i _ => Nat.le_of_lt_succ (date i).isLt)

end Becoming.ReadingAge

namespace Becoming.TimedReadingFit

/-- A course changing by at most `d` each step. -/
abbrev Course (d : Nat) := {x : Nat → Nat // ∀ t, gap (x t) (x (t + 1)) ≤ d}

/-- From a level read at time `t`, one rule can predict the level at `t + lag`
within `margin` at every time on every course of step at most `d` exactly when
`d * lag ≤ margin`. Returning the reading attains this least uniform bound. -/
theorem late_reading_margin_iff (lag d margin : Nat) :
    GuardHorizon.UniformPolicy (fun c : Course d × Nat => c.1.val c.2)
      (fun c act => gap act (c.1.val (c.2 + lag)) ≤ margin) ↔ d * lag ≤ margin := by
  constructor
  · rintro ⟨rule, holds⟩
    obtain ⟨x, moves, hard⟩ := ReadingAge.some_course_error_ge 0 lag d 1
      (fun x => rule (x 0)) (fun _ _ agree => congrArg rule (agree 0 (Nat.le_refl 0)))
    exact Nat.le_trans (by simpa only [Nat.one_mul] using hard) (holds (⟨x, moves⟩, 0))
  · intro enough
    exact ⟨id, fun ⟨x, t⟩ => Nat.le_trans
      (ReadingAge.newest_error_le x.val t lag d (fun i _ => x.property (t + i))) enough⟩

/-- An act chosen once from the initial level stays within the given margin
for all times on all courses with step at most `d` exactly when `d = 0`. -/
theorem initial_reading_margin_iff (d margin : Nat) :
    (∃ f : Nat → Nat, ∀ x : Course d, ∀ t, gap (f (x.val 0)) (x.val t) ≤ margin) ↔
      d = 0 := by
  constructor
  · intro ⟨f, keeps⟩
    cases d with
    | zero => rfl
    | succ k =>
      have bound := (late_reading_margin_iff (margin + 1) (k + 1) margin).mp
        ⟨f, fun c => by
          let suffix : Course (k + 1) :=
            ⟨fun s => c.1.val (c.2 + s), fun s => c.1.property (c.2 + s)⟩
          exact keeps suffix (margin + 1)⟩
      rw [Nat.succ_mul] at bound
      exact False.elim (Nat.not_succ_le_self margin (Nat.le_trans (Nat.le_add_left _ _) bound))
  · rintro rfl
    refine ⟨id, fun x t => ?_⟩
    have same : x.val 0 = x.val t := by
      induction t with
      | zero => rfl
      | succ k ih => exact ih.trans (gap_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (x.property k)))
    exact Nat.le_trans (Nat.le_of_eq (gap_eq_zero_iff.mpr same)) (Nat.zero_le margin)

/-- With positive step budget, every literal constant fails to keep any proposed
margin over all courses and all times. -/
example {d : Nat} (positive : 0 < d) (a margin : Nat) :
    ¬ ∀ x : Course d, ∀ t, gap a (x.val t) ≤ margin :=
  fun keeps => Nat.ne_of_gt positive ((initial_reading_margin_iff d margin).mp ⟨fun _ => a, keeps⟩)

/-- With any positive step budget, one course starting at zero eventually stays
outside every fixed act's proposed margin. The course is the same for all acts. -/
example {d : Nat} (positive : 0 < d) :
    ∃ x : Course d, x.val 0 = 0 ∧
      ∀ a margin : Nat, ∃ T, ∀ t, T ≤ t → margin < gap a (x.val t) := by
  let ramp : Course d := ⟨id, fun t =>
    Nat.le_trans (Nat.le_of_eq ((gap_comm _ _).trans (gap_add_self t 1))) positive⟩
  refine ⟨ramp, rfl, fun a margin => ⟨a + margin + 1, fun t later => ?_⟩⟩
  exact Nat.lt_of_not_le fun within =>
    Nat.not_succ_le_self (a + margin) (Nat.le_trans later (gap_le_iff.mp within).2)

/-- A fixed act has some finite error bound along a natural-valued course
exactly when the course has an upper bound. -/
theorem fixed_margin_iff_bounded (x : Nat → Nat) (a : Nat) :
    (∃ b, ∀ t, gap a (x t) ≤ b) ↔ ∃ b, ∀ t, x t ≤ b := by
  constructor
  · intro ⟨b, bound⟩
    exact ⟨a + b, fun t => (gap_le_iff.mp (bound t)).2⟩
  · intro ⟨b, bound⟩
    refine ⟨a + b, fun t => gap_le_of ?_ ?_⟩
    · exact Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_left _ _)
    · exact Nat.le_trans (Nat.le_trans (bound t) (Nat.le_add_left b a)) (Nat.le_add_left _ _)

/-- The stock alternating course moves two units at every step and remains
exactly one unit from the fixed act one, with no premises. -/
theorem changing_with_fixed_margin (t : Nat) :
    let x := fun k => Regulation.Overshooting.web.level k ()
    gap (x t) (x (t + 1)) = 2 ∧ gap 1 (x t) = 1 := by
  let amount := Regulation.Overshooting.amount
  let high := Regulation.Overshooting.high
  change gap (amount (high t)) (amount (!high t)) = 2 ∧ gap 1 (amount (high t)) = 1
  cases high t <;> decide

end Becoming.TimedReadingFit
