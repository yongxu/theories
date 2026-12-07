import Becoming.WindowedWaiting
import Becoming.PairForgiveness

/-!
# An answered breach does not end

Formations `F` and a course `g : F → Nat → Prop` of all-or-nothing giving: `g x t` says that `x`
gives at step `t`. The course is any course, of any laws, with any memory, any reading of the
history and any errors; the theorems on courses name no law. A formation `x` **answers `y`
within `d`** (`AnswersWithin d g x y`) where after every step at which `y` withholds, `x` withholds
at some step of the next `d`.

* **Core: a re-triggered event recurs in every window.** Where every occurrence of an event `W`
  on the steps is followed by another within `d` (`RecursWithin d W`), one occurrence at `t₀` puts
  one in every window `(n, n + d]` with `t₀ ≤ n` (`every_window`). Where every occurrence is only
  followed by another at some later step, without a bound (`RecursEventually`), the event still
  never stops for good (`never_settles`): persistence needs no bound. The windows need it: on the
  multiples of `d + 1` the event recurs within `d + 1`, so eventually, yet the window `(0, d]`
  holds none (`multiples_wall`); so no bound gives windows shorter than itself
  (`window_not_shorter`), and eventual recurrence gives windows of no length
  (`eventually_no_window`). Where the event is decided and does stop for good after occurring,
  there is a last occurrence, followed by none (`last_occurrence`).
* **The pair: a breach answered on both sides never ends** (headline, `pair_every_window`,
  `pair_never_returns`). For two formations `a`, `b`, if each answers the other within `d` and one
  of them withholds at `t₀`, then every window of `d` steps after `t₀` holds a withholding of one
  of them, and the pair never gives together at every step from any step on. Only eventual
  answering is needed for the second (`pair_never_returns_of_eventually`). On decided courses
  `g : F → Nat → Bool`, with withholding `g x t = false`, both read as `bool_pair`.
* **The reading: a return to giving leaves its last breach unanswered** (`return_leaves_unanswered`).
  Where the giving is decided, a pair that withholds once and gives together at every step from
  some step on has a last withholding after which both give at every step: that withholding is
  never answered. So at least one of them answers the other within no `d`, nor eventually
  (`return_breaks_answering`); one side may answer (`OneSided`).
* **A closed family** (`family_every_window`, `family_never_returns`). In a family of formations
  in which every withholding of a member is answered within `d` by some member, every window of
  `d` steps after one withholding holds a withholding of a member. The pair reads as the family
  `{a, b}` (a reading; the pair theorems are proved beside it, from the same core).
* **On a chain and a loop of waits** (`carried_along`, `loop_every_window`). Where every formation
  answers within `d` each formation it waits on (`AnswersAlong d g up`, `up b a`: `a` waits on
  `b`, as in `Becoming.Withholding`), a withholding of `b` at `t` passes along a chain of `p` waits
  to its end at some step of `[t + p, t + d * p]`; around a loop of `p ≥ 1` waits, `b` withholds in
  every window of `d * p` steps after its withholding and never gives for good.

**Cases of landed laws.**
- `Withholding.withholding_returns` is the case `d = 1` of `carried_along` on a loop, for the law
  `answers up` (`answers_along`, `withholding_returns_of_answered`): under `answers`, each
  formation answers what it waits on at the next step, so at `d = 1` the window `[t + p, t + p]`
  places the return exactly.
- `WindowedWaiting.Pair.never_together` follows from the pair's answering at `d = 1` for the
  course of `answers Pair.Waits` from `Pair.oneWithheld` (`pair_answers`, through `pair_recurs` and
  `every_step_of_one`: `never_together_of_answered`).
- **A pair run in which each withholds the step after the other withheld never gives together
  again** (`run_answers`, `run_never_together`). Two of its cases:
  - *The never-restoring laws of `WindowedWaiting`.* Any one-step pair law `f` with
    `f a false = false` for both `a` never restores (`never_restores_of_answering`);
    `bothGave_never_restores` and `partnerGave_never_restores` are its cases
    (`bothGave_never_restores_of_answering`, `partnerGave_never_restores_of_answering`), and so is
    the `NeverRestores` branch of `keeps_split`, without the table (`keeps_never_restores`). These
    are proved beside the landed proofs, which stay.
  - *The strict pair of `PairForgiveness`.* `strict_step`, one step of the strict pair (no pardon),
    extends to every step under every course of errors: from one withholding, the strict pair never
    gives together again (`strict_answers`, `strict_never_together`). The `else 0` branch of
    `strict_joint` is the weighted counterpart of `strict_never_together` at `g = 0`; it is not
    derived here. `zero_pardon_trap` (mutual withholding persists) says more than this law gives.

**Walls.** Answering on one side is not enough: in `OneSided`, the first answers the second at the
next step, the second never answers, and the pair gives together from step 2 on
(`OneSided.returns`, `OneSided.first_answers`); so by the reading the second answers the first
within no `d` (`OneSided.second_never_answers`). The windows are no shorter than the bound, and
need one: for every `d`, the multiples of `d + 1` (`multiples_wall`, `window_not_shorter`,
`eventually_no_window`).

No ethical predicate, ranking or axiom occurs. That an actual pair meets these premises (giving all
or nothing, every withholding answered) is a recognition, not a theorem. With amounts of giving the
law is not stated here.
-/

namespace Becoming
namespace AnsweredBreach

open Withholding

universe u

/-! ## The core: an event re-triggered within `d` -/

/-- Every occurrence of `W` is followed by another within `d` steps. -/
def RecursWithin (d : Nat) (W : Nat → Prop) : Prop :=
  ∀ t, W t → ∃ t', t < t' ∧ t' ≤ t + d ∧ W t'

/-- Every occurrence of `W` is followed by another at some later step, without a bound. -/
def RecursEventually (W : Nat → Prop) : Prop :=
  ∀ t, W t → ∃ t', t < t' ∧ W t'

theorem RecursWithin.eventually {d : Nat} {W : Nat → Prop} (re : RecursWithin d W) :
    RecursEventually W :=
  fun t w => let ⟨t', lt, _, w'⟩ := re t w; ⟨t', lt, w'⟩

/-- Behind every step `t₀ + k` lies an occurrence less than `d` steps back. -/
theorem witness_behind {d : Nat} {W : Nat → Prop} (re : RecursWithin d W) {t₀ : Nat}
    (w : W t₀) : ∀ k, ∃ t, t ≤ t₀ + k ∧ t₀ + k < t + d ∧ W t
  | 0 =>
    let ⟨_, lt, le, _⟩ := re t₀ w
    ⟨t₀, Nat.le_refl _, Nat.lt_of_lt_of_le lt le, w⟩
  | k + 1 =>
    let ⟨t, le, lt, wt⟩ := witness_behind re w k
    match Nat.lt_or_ge (t₀ + k + 1) (t + d) with
    | .inl still => ⟨t, Nat.le_succ_of_le le, still, wt⟩
    | .inr ge =>
      let ⟨t', tt', le', wt'⟩ := re t wt
      ⟨t', Nat.le_trans le' ge,
       Nat.lt_of_le_of_lt (Nat.succ_le_of_lt lt) (Nat.add_lt_add_right tt' d), wt'⟩

/-- **A re-triggered event recurs in every window.** Where every occurrence of `W` is followed by
another within `d` steps, one occurrence at `t₀` puts an occurrence in every window `(n, n + d]`
with `t₀ ≤ n`. No premise on `d`: at `d = 0` the premise already refutes any occurrence. -/
theorem every_window {d : Nat} {W : Nat → Prop} (re : RecursWithin d W) {t₀ : Nat} (w : W t₀) :
    ∀ n, t₀ ≤ n → ∃ t, n < t ∧ t ≤ n + d ∧ W t := by
  intro n le
  obtain ⟨k, hk⟩ := Nat.le.dest le
  obtain ⟨t, tle, lt, wt⟩ := witness_behind re w (k + d)
  have e : t₀ + (k + d) = n + d := by rw [← hk, Nat.add_assoc]
  rw [e] at tle lt
  exact ⟨t, Nat.lt_of_add_lt_add_right lt, tle, wt⟩

/-- Under eventual recurrence, an occurrence lies at or after every step `t₀ + k`. -/
theorem occurs_beyond {W : Nat → Prop} (re : RecursEventually W) {t₀ : Nat} (w : W t₀) :
    ∀ k, ∃ t, t₀ + k ≤ t ∧ W t
  | 0 => ⟨t₀, Nat.le_refl _, w⟩
  | k + 1 =>
    let ⟨t, le, wt⟩ := occurs_beyond re w k
    let ⟨t', lt, wt'⟩ := re t wt
    ⟨t', Nat.lt_of_le_of_lt le lt, wt'⟩

/-- **An eventually re-triggered event never stops for good.** Where every occurrence of `W` is
followed by another at some later step, one occurrence leaves no step from which `W` never
occurs. No bound on the delay is needed. -/
theorem never_settles {W : Nat → Prop} (re : RecursEventually W) {t₀ : Nat} (w : W t₀) :
    ¬ ∃ N, ∀ t, N ≤ t → ¬ W t :=
  fun ⟨N, quiet⟩ =>
    let ⟨t, le, wt⟩ := occurs_beyond re w N
    quiet t (Nat.le_trans (Nat.le_add_left N t₀) le) wt

/-- At `d = 1` the next occurrence is at the next step. -/
theorem next_of_one {W : Nat → Prop} (re : RecursWithin 1 W) {t : Nat} (w : W t) : W (t + 1) :=
  let ⟨_, lt, le, w'⟩ := re t w
  Nat.le_antisymm le lt ▸ w'

/-- At `d = 1` the event holds at every step from its first occurrence. -/
theorem every_step_of_one {W : Nat → Prop} (re : RecursWithin 1 W) {t₀ : Nat} (w : W t₀) :
    ∀ k, W (t₀ + k)
  | 0 => w
  | k + 1 => next_of_one re (every_step_of_one re w k)

/-- **A decided event that stops for good after occurring has a last occurrence**, followed by
none. The search runs down from the step `N` from which the event no longer occurs. -/
theorem last_occurrence {W : Nat → Prop} [DecidablePred W] :
    ∀ N t₀, t₀ < N → W t₀ → (∀ t, N ≤ t → ¬ W t) → ∃ t, W t ∧ ∀ t', t < t' → ¬ W t'
  | 0, _, lt, _, _ => absurd lt (Nat.not_lt_zero _)
  | m + 1, t₀, lt, w, after =>
    if h : W m then ⟨m, h, fun t' gt => after t' gt⟩
    else
      have after' : ∀ t, m ≤ t → ¬ W t := fun t le =>
        match Nat.eq_or_lt_of_le le with
        | .inl e => e ▸ h
        | .inr gt => after t gt
      match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with
      | .inl e => absurd (e ▸ w) h
      | .inr lt' => last_occurrence m t₀ lt' w after'

/-! ### Walls: the windows need the bound, and are no shorter than it -/

/-- `t` is a multiple of `m`. -/
def Multiple (m t : Nat) : Prop := ∃ k, t = k * m

/-- **The multiples of `d + 1`**: each recurs within `d + 1` steps, `0` is one, and none lies in
`(0, d]`. -/
theorem multiples_wall (d : Nat) :
    RecursWithin (d + 1) (Multiple (d + 1)) ∧ Multiple (d + 1) 0 ∧
      ∀ t, 0 < t → t ≤ 0 + d → ¬ Multiple (d + 1) t :=
  ⟨fun t ⟨k, e⟩ =>
     ⟨t + (d + 1), Nat.lt_add_of_pos_right (Nat.succ_pos d), Nat.le_refl _,
      k + 1, (congrArg (· + (d + 1)) e).trans (Nat.succ_mul k (d + 1)).symm⟩,
   ⟨0, (Nat.zero_mul _).symm⟩,
   fun t pos le ⟨k, e⟩ => match k, e with
     | 0, e => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le pos (Nat.le_of_eq (e.trans (Nat.zero_mul _))))
     | j + 1, e =>
       have big : d + 1 ≤ t :=
         (e.trans (Nat.succ_mul j (d + 1))) ▸ Nat.le_add_left (d + 1) (j * (d + 1))
       Nat.lt_irrefl d (Nat.lt_of_lt_of_le big (Nat.le_trans le (Nat.le_of_eq (Nat.zero_add d))))⟩

/-- **Wall: no bound gives windows shorter than itself.** For every `d`, recurrence within `d + 1`
does not put an occurrence in every window `(n, n + d]` after an occurrence. -/
theorem window_not_shorter (d : Nat) :
    ¬ ∀ (W : Nat → Prop), RecursWithin (d + 1) W → ∀ t₀, W t₀ →
      ∀ n, t₀ ≤ n → ∃ t, n < t ∧ t ≤ n + d ∧ W t :=
  fun all =>
    let ⟨re, w, empty⟩ := multiples_wall d
    let ⟨t, lt, le, wt⟩ := all _ re 0 w 0 (Nat.le_refl 0)
    empty t lt le wt

/-- **Wall: eventual recurrence gives windows of no length.** For every `d`, recurrence at some
later step does not put an occurrence in every window `(n, n + d]` after an occurrence. -/
theorem eventually_no_window (d : Nat) :
    ¬ ∀ (W : Nat → Prop), RecursEventually W → ∀ t₀, W t₀ →
      ∀ n, t₀ ≤ n → ∃ t, n < t ∧ t ≤ n + d ∧ W t :=
  fun all => window_not_shorter d (fun W re => all W re.eventually)

/-! ## Answering on courses -/


section Courses

variable {F : Type u}

/-- `x` **answers `y` within `d`** on the course `g`: after every step at which `y` withholds,
`x` withholds at some step of the next `d`. -/
def AnswersWithin (d : Nat) (g : F → Nat → Prop) (x y : F) : Prop :=
  ∀ t, ¬ g y t → ∃ t', t < t' ∧ t' ≤ t + d ∧ ¬ g x t'

/-- `x` **answers `y` eventually**: after every withholding of `y`, `x` withholds at some later
step, without a bound. -/
def AnswersEventually (g : F → Nat → Prop) (x y : F) : Prop :=
  ∀ t, ¬ g y t → ∃ t', t < t' ∧ ¬ g x t'

theorem AnswersWithin.eventually {d : Nat} {g : F → Nat → Prop} {x y : F}
    (ans : AnswersWithin d g x y) : AnswersEventually g x y :=
  fun t out => let ⟨t', lt, _, out'⟩ := ans t out; ⟨t', lt, out'⟩

/-- One of `a`, `b` withholds at `t`. -/
def PairWithholds (g : F → Nat → Prop) (a b : F) (t : Nat) : Prop := ¬ g a t ∨ ¬ g b t

instance instDecidablePairWithholds {g : F → Nat → Prop} [∀ x t, Decidable (g x t)] {a b : F} :
    DecidablePred (PairWithholds g a b) :=
  fun t => inferInstanceAs (Decidable (¬ g a t ∨ ¬ g b t))

theorem pair_recurs {d : Nat} {g : F → Nat → Prop} {a b : F} (ab : AnswersWithin d g a b)
    (ba : AnswersWithin d g b a) : RecursWithin d (PairWithholds g a b) :=
  fun t w => w.elim
    (fun out => let ⟨t', lt, le, o⟩ := ba t out; ⟨t', lt, le, .inr o⟩)
    (fun out => let ⟨t', lt, le, o⟩ := ab t out; ⟨t', lt, le, .inl o⟩)

theorem pair_recurs_eventually {g : F → Nat → Prop} {a b : F} (ab : AnswersEventually g a b)
    (ba : AnswersEventually g b a) : RecursEventually (PairWithholds g a b) :=
  fun t w => w.elim
    (fun out => let ⟨t', lt, o⟩ := ba t out; ⟨t', lt, .inr o⟩)
    (fun out => let ⟨t', lt, o⟩ := ab t out; ⟨t', lt, .inl o⟩)

/-- **A breach answered on both sides echoes in every window** (C1). For any course of
all-or-nothing giving, if `a` answers `b` within `d` and `b` answers `a` within `d`, and one of
them withholds at `t₀`, then every window `(n, n + d]` with `t₀ ≤ n` holds a step at which `a` or
`b` withholds. At `d = 1` it reads as `WindowedWaiting.Pair.never_together`, which is proved below
through `pair_recurs` and `every_step_of_one` (`never_together_of_answered`). -/
theorem pair_every_window {d : Nat} {g : F → Nat → Prop} {a b : F}
    (ab : AnswersWithin d g a b) (ba : AnswersWithin d g b a) {t₀ : Nat}
    (breach : PairWithholds g a b t₀) :
    ∀ n, t₀ ≤ n → ∃ t, n < t ∧ t ≤ n + d ∧ (¬ g a t ∨ ¬ g b t) :=
  every_window (pair_recurs ab ba) breach

/-- **A breach answered on both sides, even without a bound, never ends.** If each of `a`, `b`
withholds at some later step after every withholding of the other, one withholding leaves no step
from which the two give together at every step. -/
theorem pair_never_returns_of_eventually {g : F → Nat → Prop} {a b : F}
    (ab : AnswersEventually g a b) (ba : AnswersEventually g b a) {t₀ : Nat}
    (breach : PairWithholds g a b t₀) : ¬ ∃ N, ∀ t, N ≤ t → g a t ∧ g b t :=
  fun ⟨N, both⟩ => never_settles (pair_recurs_eventually ab ba) breach
    ⟨N, fun t le w => w.elim (fun o => o (both t le).1) (fun o => o (both t le).2)⟩

/-- **A breach answered on both sides within `d` never ends** (C1, headline): mutual giving never
returns for good. -/
theorem pair_never_returns {d : Nat} {g : F → Nat → Prop} {a b : F}
    (ab : AnswersWithin d g a b) (ba : AnswersWithin d g b a) {t₀ : Nat}
    (breach : PairWithholds g a b t₀) : ¬ ∃ N, ∀ t, N ≤ t → g a t ∧ g b t :=
  pair_never_returns_of_eventually ab.eventually ba.eventually breach

/-- **The pair law on decided courses** (C1 as the row states it, on `g : F → Nat → Bool`). If
each of `a`, `b` withholds within `d` after every withholding of the other, and one of them withholds
at `t₀`, every window `(n, n + d]` with `t₀ ≤ n` holds a withholding of one of them, and they never
give together at every step from any step on. It is `pair_every_window` and `pair_never_returns`
read on `fun x t => g x t = true`. -/
theorem bool_pair {d : Nat} {g : F → Nat → Bool} {a b : F}
    (ab : ∀ t, g b t = false → ∃ t', t < t' ∧ t' ≤ t + d ∧ g a t' = false)
    (ba : ∀ t, g a t = false → ∃ t', t < t' ∧ t' ≤ t + d ∧ g b t' = false) {t₀ : Nat}
    (breach : g a t₀ = false ∨ g b t₀ = false) :
    (∀ n, t₀ ≤ n → ∃ t, n < t ∧ t ≤ n + d ∧ (g a t = false ∨ g b t = false)) ∧
    ¬ ∃ N, ∀ t, N ≤ t → g a t = true ∧ g b t = true :=
  have conv : ∀ {x y : F}, (∀ t, g y t = false → ∃ t', t < t' ∧ t' ≤ t + d ∧ g x t' = false) →
      AnswersWithin d (fun z t => g z t = true) x y :=
    fun ans t out =>
      let ⟨t', lt, le, o⟩ := ans t (eq_false_of_ne_true out)
      ⟨t', lt, le, ne_true_of_eq_false o⟩
  have br : PairWithholds (fun z t => g z t = true) a b t₀ :=
    breach.elim (fun o => .inl (ne_true_of_eq_false o)) (fun o => .inr (ne_true_of_eq_false o))
  ⟨fun n le =>
     let ⟨t, lt, le', w⟩ := pair_every_window (conv ab) (conv ba) br n le
     ⟨t, lt, le', w.elim (fun o => .inl (eq_false_of_ne_true o))
       (fun o => .inr (eq_false_of_ne_true o))⟩,
   pair_never_returns (conv ab) (conv ba) br⟩

/-- **The reading: a return to giving leaves its last breach unanswered** (C1, contrapositive in
positive form). Where giving is decided, a pair that withholds at `t₀` and gives together at every
step from `N` on has a step `t` at which one of them withholds, after which both give at every
step: that withholding is never answered. -/
theorem return_leaves_unanswered {g : F → Nat → Prop} [∀ x t, Decidable (g x t)] {a b : F}
    {t₀ N : Nat} (breach : PairWithholds g a b t₀) (both : ∀ t, N ≤ t → g a t ∧ g b t) :
    ∃ t, PairWithholds g a b t ∧ ∀ t', t < t' → g a t' ∧ g b t' := by
  have quiet : ∀ t, N ≤ t → ¬ PairWithholds g a b t :=
    fun t le w => w.elim (fun o => o (both t le).1) (fun o => o (both t le).2)
  have early : t₀ < N := match Nat.lt_or_ge t₀ N with
    | .inl lt => lt
    | .inr ge => absurd breach (quiet t₀ ge)
  obtain ⟨t, w, after⟩ := last_occurrence N t₀ early breach quiet
  refine ⟨t, w, fun t' lt => ?_⟩
  have none := after t' lt
  exact ⟨if h : g a t' then h else absurd (.inl h) none,
         if h : g b t' then h else absurd (.inr h) none⟩

/-- **A return to giving after a breach breaks answering on at least one side**: the two cannot
each have answered the other, even eventually. One side may answer (`OneSided.first_answers`). -/
theorem return_breaks_answering {g : F → Nat → Prop} {a b : F} {t₀ : Nat}
    (breach : PairWithholds g a b t₀) (returns : ∃ N, ∀ t, N ≤ t → g a t ∧ g b t) :
    ¬ (AnswersEventually g a b ∧ AnswersEventually g b a) :=
  fun ⟨ab, ba⟩ => pair_never_returns_of_eventually ab ba breach returns

/-! ### A closed family -/

/-- Some member of the family `S` withholds at `t`. -/
def FamilyWithholds (g : F → Nat → Prop) (S : F → Prop) (t : Nat) : Prop := ∃ x, S x ∧ ¬ g x t

/-- Every withholding of a member of `S` is answered within `d` by some member: after it, some
member withholds at some step of the next `d`. -/
def FamilyAnswers (d : Nat) (g : F → Nat → Prop) (S : F → Prop) : Prop :=
  ∀ y t, S y → ¬ g y t → ∃ t', t < t' ∧ t' ≤ t + d ∧ FamilyWithholds g S t'

/-- One member answering each member within `d` is a case of `FamilyAnswers`. -/
theorem FamilyAnswers.of_answerer {d : Nat} {g : F → Nat → Prop} {S : F → Prop}
    (each : ∀ y, S y → ∃ x, S x ∧ AnswersWithin d g x y) : FamilyAnswers d g S :=
  fun y t sy out =>
    let ⟨x, sx, ans⟩ := each y sy
    let ⟨t', lt, le, o⟩ := ans t out
    ⟨t', lt, le, x, sx, o⟩

/-- **A family closed under answering within `d` echoes in every window.** If every withholding of
a member of `S` is answered within `d` by some member (`FamilyAnswers`), one withholding of a
member at `t₀` puts a withholding of a member in every window `(n, n + d]` with `t₀ ≤ n`. The pair
reads as the family `{a, b}`, and a loop of waits as the family of its formations (readings; not
derived here). -/
theorem family_every_window {d : Nat} {g : F → Nat → Prop} {S : F → Prop}
    (closed : FamilyAnswers d g S) {t₀ : Nat} (breach : FamilyWithholds g S t₀) :
    ∀ n, t₀ ≤ n → ∃ t, n < t ∧ t ≤ n + d ∧ FamilyWithholds g S t :=
  every_window (fun t ⟨y, sy, out⟩ => closed y t sy out) breach

/-- **The family never all gives again.** Under the premise of `family_every_window`, the members
never all give at every step from any step on. -/
theorem family_never_returns {d : Nat} {g : F → Nat → Prop} {S : F → Prop}
    (closed : FamilyAnswers d g S) {t₀ : Nat}
    (breach : FamilyWithholds g S t₀) : ¬ ∃ N, ∀ t, N ≤ t → ∀ x, S x → g x t :=
  fun ⟨N, all⟩ =>
    let ⟨t, lt, _, x, sx, out⟩ := family_every_window closed breach (N + t₀) (Nat.le_add_left _ _)
    out (all t (Nat.le_trans (Nat.le_add_right N t₀) (Nat.le_of_lt lt)) x sx)

/-! ### Along chains and loops of waits -/

/-- Every formation answers within `d` each formation it waits on (`up b a`: `a` waits on `b`). -/
def AnswersAlong (d : Nat) (g : F → Nat → Prop) (up : F → F → Prop) : Prop :=
  ∀ b a, up b a → AnswersWithin d g a b

/-- **A withholding is carried along a chain of waits.** Where every formation answers within `d`
what it waits on, a withholding of `b` at `t` makes the end `c` of a chain of `p` waits from `b`
withhold at some step of `[t + p, t + d * p]`. -/
theorem carried_along {d : Nat} {g : F → Nat → Prop} {up : F → F → Prop}
    (ans : AnswersAlong d g up) :
    ∀ {p : Nat} {b c : F}, Chain up p b c → ∀ t, ¬ g b t →
      ∃ t', t + p ≤ t' ∧ t' ≤ t + d * p ∧ ¬ g c t'
  | _, _, _, .here _, t, out => ⟨t, Nat.le_refl _, Nat.le_refl _, out⟩
  | _, _, _, .step (k := k) ch link, t, out =>
    let ⟨t1, lo, hi, o1⟩ := carried_along ans ch t out
    let ⟨t2, lt, le, o2⟩ := ans _ _ link t1 o1
    ⟨t2, Nat.lt_of_le_of_lt lo lt,
     Nat.le_trans le (Nat.le_trans (Nat.add_le_add_right hi d)
       (Nat.le_of_eq (Nat.add_assoc t (d * k) d))),
     o2⟩

/-- **Around a loop, a withholding recurs in every window** (C1, loop form, per formation). Around
a loop of `p ≥ 1` waits from `b` to `b` in which every formation answers within `d` what it waits
on, a withholding of `b` at `t₀` makes `b` withhold in every window `(n, n + d * p]` with `t₀ ≤ n`,
and `b` never gives at every step from any step on. -/
theorem loop_every_window {d p : Nat} {g : F → Nat → Prop} {up : F → F → Prop}
    (ans : AnswersAlong d g up) {b : F} (loop : Chain up p b b) (pos : 0 < p) {t₀ : Nat}
    (out : ¬ g b t₀) :
    (∀ n, t₀ ≤ n → ∃ t, n < t ∧ t ≤ n + d * p ∧ ¬ g b t) ∧ ¬ ∃ N, ∀ t, N ≤ t → g b t :=
  have re : RecursWithin (d * p) (fun t => ¬ g b t) := fun t o =>
    let ⟨t', lo, hi, o'⟩ := carried_along ans loop t o
    ⟨t', Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) lo, hi, o'⟩
  ⟨every_window re out,
   fun ⟨N, gives⟩ => never_settles re.eventually out ⟨N, fun t le o => o (gives t le)⟩⟩

/-- At `d = 1`, the chain's end withholds exactly `p` steps later. -/
theorem carried_exactly {g : F → Nat → Prop} {up : F → F → Prop} (ans : AnswersAlong 1 g up)
    {p : Nat} {b c : F} (ch : Chain up p b c) {t : Nat} (out : ¬ g b t) : ¬ g c (t + p) :=
  let ⟨_, lo, hi, o⟩ := carried_along ans ch t out
  have e : t + 1 * p = t + p := congrArg (t + ·) (Nat.one_mul p)
  have same := Nat.le_antisymm (Nat.le_trans hi (Nat.le_of_eq e)) lo
  same ▸ o

/-- At `d = 1`, around a loop of `p` waits, `b` withholds at every step `t + k * p`. -/
theorem returns_every_turn {g : F → Nat → Prop} {up : F → F → Prop} (ans : AnswersAlong 1 g up)
    {p : Nat} {b : F} (loop : Chain up p b b) {t : Nat} (out : ¬ g b t) :
    ∀ k, ¬ g b (t + k * p)
  | 0 =>
    have e : t = t + 0 * p := congrArg (t + ·) (Nat.zero_mul p).symm
    e ▸ out
  | k + 1 =>
    have e : t + k * p + p = t + (k + 1) * p :=
      (Nat.add_assoc t (k * p) p).trans (congrArg (t + ·) (Nat.succ_mul k p).symm)
    e ▸ carried_exactly ans loop (returns_every_turn ans loop out k)

end Courses

/-! ## Cases of landed laws -/

section Landed

variable {α : Type u}

/-- **Under `answers`, every formation answers within one step what it waits on.** -/
theorem answers_along (up : α → α → Prop) (s : α → Prop) :
    AnswersAlong 1 (fun a n => (Law.run (answers up) s).state n a) up :=
  fun b _ link t out => ⟨t + 1, Nat.lt_succ_self t, Nat.le_refl _, fun gives => out (gives b link)⟩

/-- **`Withholding.withholding_returns` is the case `d = 1` of `carried_along` on a loop.** Its
statement, reproved through `answers_along` and `returns_every_turn`. -/
theorem withholding_returns_of_answered {up : α → α → Prop} {p : Nat} {b : α} {s : α → Prop}
    (loop : Chain up p b b) (out : ¬ s b) :
    ∀ k, ¬ (Law.run (answers up) s).state (k * p) b :=
  fun k => by
    have back := returns_every_turn (g := fun a n => (Law.run (answers up) s).state n a)
      (answers_along up s) loop (t := 0) out k
    rw [Nat.zero_add] at back
    exact back

open WindowedWaiting in
/-- Under `answers Pair.Waits`, each formation of the pair answers the other within one step. -/
theorem pair_answers (s : Pair → Prop) :
    AnswersWithin 1 (fun x n => (Law.run (answers Pair.Waits) s).state n x) Pair.first Pair.second ∧
    AnswersWithin 1 (fun x n => (Law.run (answers Pair.Waits) s).state n x) Pair.second Pair.first :=
  ⟨answers_along Pair.Waits s _ _ Pair.Waits.onSecond,
   answers_along Pair.Waits s _ _ Pair.Waits.onFirst⟩

open WindowedWaiting in
/-- **`WindowedWaiting.Pair.never_together` is the case `d = 1` of the pair law.** Its statement,
reproved through `pair_answers` and `every_step_of_one` from the one withholding of
`Pair.oneWithheld`. -/
theorem never_together_of_answered : ∀ n,
    ¬ ((Law.run (answers Pair.Waits) Pair.oneWithheld).state n Pair.first ∧
      (Law.run (answers Pair.Waits) Pair.oneWithheld).state n Pair.second) :=
  fun n both =>
    have start : PairWithholds (fun x n => (Law.run (answers Pair.Waits) Pair.oneWithheld).state n x)
        Pair.first Pair.second 0 := .inl (fun out => out)
    let ⟨ab, ba⟩ := pair_answers Pair.oneWithheld
    (Nat.zero_add n ▸ every_step_of_one (pair_recurs ab ba) start n).elim
      (fun o => o both.1) (fun o => o both.2)

/-! ### A pair run that answers at the next step -/

/-- The course of a pair run `x` on formations `Bool` (`true` the first). -/
def runCourse (x : Nat → Bool × Bool) (i : Bool) (n : Nat) : Prop :=
  (bif i then (x n).1 else (x n).2) = true

/-- **A pair run in which each withholds the step after the other withheld answers within one
step on both sides.** -/
theorem run_answers {x : Nat → Bool × Bool}
    (first : ∀ n, (x n).2 = false → (x (n + 1)).1 = false)
    (second : ∀ n, (x n).1 = false → (x (n + 1)).2 = false) :
    AnswersWithin 1 (runCourse x) true false ∧ AnswersWithin 1 (runCourse x) false true :=
  ⟨fun t out => ⟨t + 1, Nat.lt_succ_self t, Nat.le_refl _,
      ne_true_of_eq_false (first t (eq_false_of_ne_true out))⟩,
   fun t out => ⟨t + 1, Nat.lt_succ_self t, Nat.le_refl _,
      ne_true_of_eq_false (second t (eq_false_of_ne_true out))⟩⟩

/-- **A pair run in which each withholds the step after the other withheld never gives together
again.** A step at `t₀` other than mutual giving leaves mutual giving at no step from `t₀` on. -/
theorem run_never_together {x : Nat → Bool × Bool}
    (first : ∀ n, (x n).2 = false → (x (n + 1)).1 = false)
    (second : ∀ n, (x n).1 = false → (x (n + 1)).2 = false) {t₀ : Nat}
    (breach : x t₀ ≠ (true, true)) : ∀ k, x (t₀ + k) ≠ (true, true) :=
  have start : PairWithholds (runCourse x) true false t₀ :=
    match h1 : (x t₀).1, h2 : (x t₀).2 with
    | false, _ => .inl (fun g => Bool.noConfusion (h1.symm.trans g))
    | _, false => .inr (fun g => Bool.noConfusion (h2.symm.trans g))
    | true, true => absurd (Prod.ext h1 h2 : x t₀ = (true, true)) breach
  let ⟨ab, ba⟩ := run_answers first second
  fun k same => (every_step_of_one (pair_recurs ab ba) start k).elim
    (fun o => o (congrArg Prod.fst same)) (fun o => o (congrArg Prod.snd same))

/-! ### The never-restoring laws of `WindowedWaiting` -/

open WindowedWaiting in
/-- **A one-step pair law that withholds after its partner withheld never restores** (C1 at
`d = 1`). For any `f` with `f a false = false` for both `a`, two holders of `f` from
`oneWithheldBool` never give together again. -/
theorem never_restores_of_answering {f : Bool → Bool → Bool} (answers : ∀ a, f a false = false) :
    NeverRestores f :=
  fun n =>
    have never := run_never_together (x := fun n => (Law.run (pairStep f) oneWithheldBool).state n)
      (fun _ w => (congrArg (f _) w).trans (answers _))
      (fun _ w => (congrArg (f _) w).trans (answers _))
      (t₀ := 0) (fun e => Bool.noConfusion (congrArg Prod.fst e : false = true)) n
    Nat.zero_add n ▸ never

open WindowedWaiting in
/-- `WindowedWaiting.bothGave_never_restores` is a case of `never_restores_of_answering`. -/
theorem bothGave_never_restores_of_answering : NeverRestores bothGave :=
  never_restores_of_answering fun | true => rfl | false => rfl

open WindowedWaiting in
/-- `WindowedWaiting.partnerGave_never_restores` is a case of `never_restores_of_answering`. -/
theorem partnerGave_never_restores_of_answering : NeverRestores partnerGave :=
  never_restores_of_answering fun | true => rfl | false => rfl

open WindowedWaiting in
/-- **The `NeverRestores` branch of `WindowedWaiting.keeps_split`, without the table.** A one-step
pair law keeping inclusion that withholds after its own giving against a withholding partner
(`f true false = false`) never restores. -/
theorem keeps_never_restores {f : Bool → Bool → Bool} (keeps : PairKeepsInclusion f)
    (tf : f true false = false) : NeverRestores f :=
  have ff : f false false = false := by
    cases h : f false false with
    | false => rfl
    | true =>
      exact Bool.noConfusion (tf.symm.trans (keeps false true false false (fun _ => rfl) id h))
  never_restores_of_answering fun | true => tf | false => ff

/-! ### The strict pair of `PairForgiveness`, under every course of errors -/

open PairForgiveness

/-- One strict step (no pardon) withholds at the first where the second withheld. -/
theorem strict_first (s err : Actions) (h : s.2 = false) : (step s err DD).1 = false := by
  obtain ⟨a, b⟩ := s
  cases b with
  | false => rfl
  | true => exact Bool.noConfusion h

/-- One strict step (no pardon) withholds at the second where the first withheld. -/
theorem strict_second (s err : Actions) (h : s.1 = false) : (step s err DD).2 = false := by
  obtain ⟨a, b⟩ := s
  cases a with
  | false => rfl
  | true => exact Bool.noConfusion h

/-- **The strict pair answers within one step under every course of errors.** For a run `x` of
`PairForgiveness.step` with no pardon and any errors `e`, each formation answers the other within
one step. -/
theorem strict_answers {x : Nat → Actions} {e : Nat → Actions}
    (run : ∀ n, x (n + 1) = step (x n) (e n) DD) :
    AnswersWithin 1 (fun (i : Bool) n => (bif i then (x n).1 else (x n).2) = true) true false ∧
    AnswersWithin 1 (fun (i : Bool) n => (bif i then (x n).1 else (x n).2) = true) false true :=
  run_answers (fun n w => (congrArg Prod.fst (run n)).trans (strict_first (x n) (e n) w))
    (fun n w => (congrArg Prod.snd (run n)).trans (strict_second (x n) (e n) w))

/-- **From one withholding, the strict pair never gives together again, under every course of
errors.** `PairForgiveness.strict_step` says one strict step reaches mutual giving only from mutual
giving with no error; along a whole run of strict steps, any errors, a withholding at `t₀` leaves
mutual giving at no step from `t₀` on. -/
theorem strict_never_together {x : Nat → Actions} {e : Nat → Actions}
    (run : ∀ n, x (n + 1) = step (x n) (e n) DD) {t₀ : Nat} (breach : x t₀ ≠ CC) :
    ∀ k, x (t₀ + k) ≠ CC :=
  run_never_together (fun n w => (congrArg Prod.fst (run n)).trans (strict_first (x n) (e n) w))
    (fun n w => (congrArg Prod.snd (run n)).trans (strict_second (x n) (e n) w)) breach

end Landed

/-! ## Wall: answering on one side is not enough -/

namespace OneSided

/-- The first withholds at step 1 only. -/
def first : Nat → Bool
  | 1 => false
  | _ => true

/-- The second withholds at step 0 only. -/
def second : Nat → Bool
  | 0 => false
  | _ => true

/-- The course of the wall, on formations `Bool` (`true` the first). -/
def course (i : Bool) (n : Nat) : Prop := (bif i then first n else second n) = true

/-- The first answers the second at the next step. -/
theorem first_answers : AnswersWithin 1 course true false := fun t out =>
  match t with
  | 0 => ⟨1, Nat.zero_lt_one, Nat.le_refl _, fun h => Bool.noConfusion h⟩
  | _ + 1 => absurd rfl out

/-- **The pair gives together at every step from step 2 on.** -/
theorem returns : ∀ t, 2 ≤ t → course true t ∧ course false t
  | 0, le => absurd le (by decide)
  | 1, le => absurd le (by decide)
  | _ + 2, _ => ⟨rfl, rfl⟩

/-- **Wall: one-sided answering lets the breach end.** The second answers the first within no
`d`, nor eventually, though the first answers the second at the next step and the pair returns
to giving. -/
theorem second_never_answers : ¬ AnswersEventually course false true :=
  fun ans => return_breaks_answering (g := course) (a := true) (b := false) (t₀ := 1)
    (.inl (fun h => Bool.noConfusion h)) ⟨2, returns⟩
    ⟨first_answers.eventually, ans⟩

end OneSided

end AnsweredBreach
end Becoming
