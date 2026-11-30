import Becoming.Lasting
import Becoming.Attraction
import Becoming.Renewal
import Becoming.Junctures
import Becoming.Labelled
import Becoming.BalanceRegions
import Becoming.Onward

/-!
# ConleySplit: what returns, and a reading that falls exactly off it

In Conley's decomposition of a flow on a compact metric space, the space splits into the
chain-recurrent set and a gradient-like part. A complete Lyapunov function strictly falls along
every course off the chain-recurrent set, is constant on each chain component and takes distinct
values on distinct components. This module proves a finite form of the split, with no topology,
and joins it to the landed laws of return and reaching. It does not prove Conley's theorem: there
is no topology and no chain recurrence, and no reading here separates components from one
another. `Becoming.ConleyResolution`, which imports this module, adds two things in a finite
form, on listed configurations with decided equality and decided steps: a reading that takes
equal values exactly at configurations that reach each other, so that it separates them
(`reach_separate`), and the same split along chains whose steps land within a fixed resolution
`ε` of the law's step (`chain_separate`). It has no topology either, and the passage `ε → 0` that
chain recurrence needs is not taken there.

* **Level where a course can be undone.** For any process, a reading into `Nat` that never rises
  along a step has the same value at configurations that reach each other
  (`level_where_undone`, by `Invariant.reach`). No list and no decision is used. Under a
  determined law, the step from a configuration can be undone exactly where the configuration
  returns (`law_returns_iff_reach`). So such a reading is level at every step from a returning
  configuration (`level_where_returns`).
* **The split for a decided absorbing target.** Let a decided target be absorbing under a law.
  Every course meets it within `n` steps exactly when some reading meets four conditions: it is
  at most `n`, never rises, is `0` exactly on the target, and falls along a step exactly off the
  target (`entry_split_iff`). The reading is `Lasting.hitTime` (`entry_split`). Back from such
  a reading, `Lasting.orbit_reaches_iff_variant` uses only the bound and the fall off the target.
  With no bound, every course meets the target exactly when some reading falls at every step off it
  (`meets_iff_falls`, with no absorbing premise). It also happens exactly when some reading meets
  the last three conditions (`entry_split_iff_eventually`). That reading is the first step at
  which the course is in the target. It is found by the search of `Onward.searchFrom`, accessible
  by `Onward.acc_below`; that the search returns the first place is `Onward.searchFrom_first`.
* **A determined law splits exactly where every course meets a returning configuration.** Let
  returning be decided. A law has a reading that never rises, is `0` exactly where the
  configuration returns and falls exactly where it does not, exactly when every course meets a
  returning configuration (`split_iff_enters`). The bounded form, a reading at most `n` exactly
  where every course meets one within `n` steps, is `entry_split_iff` at
  `Law.returning_absorbing`. A list is one way to meet it (`Law.enters_returning_within`).
  Counting down on `Nat` meets it without a list (`Pred.split`).
* **The split of a listed determined law.** Let equality be decided and every configuration be
  listed. `returnRank` is the count at the target "returns", decided by
  `Law.returns_iff_reachable_count` and a search of the list. It is at most the list's length,
  never rises, is `0` exactly where the configuration returns and falls exactly where it does
  not (`returning_split`). It is the first step at which the course returns
  (`returnRank_entry`). It is at most the number of listed configurations that are reached and
  do not return, and that number is below the list's length (`returnRank_bound`). `Chain4`
  attains the bound.
* **The wall.** A course that never meets a returning configuration admits no reading that falls
  at every step off the returning configurations (`no_fall_off_return`, by
  `falls_not_recurring`). Counting on (`Nat.succ`) is such a law (`succ_no_split`, with
  `Law.succ_open`). On `Nat` the split depends on the law, not on the type.
* **Calibration, on a listed type.** Decided apartness, `∀ a b, Decidable (¬ a = b)`, gives a
  split of every law (`split_of_apartness`). Its zero clause is `V x = 0 ↔ ¬ ¬ Law.Returns T x`.
  A split of every law gives weak excluded middle on equality, `¬ x = y ∨ ¬ ¬ x = y`, at a
  constant law (`split_needs_wem`); this needs no list, and the never-rising clause is not used.
  With the zero clause `V x = 0 ↔ Law.Returns T x`, decided equality suffices
  (`returning_split`), and `x = y ∨ ¬ x = y` is necessary (`zero_level_decides`). In both cases
  the decision on configurations suffices and its `Prop` form is necessary, in the sense of
  `Lasting.numeric_needs_decision`. Whether the `Prop` forms suffice for the existence of a
  split is not settled here. Without a list neither decision suffices: `Nat` has decided
  equality, and `succ_no_split` holds on it.
* **The relational split.** Take a process on listed configurations, with decided equality and
  decided steps. `reachCount` is the number of listed configurations a configuration reaches;
  reach is decided by `reachB_iff`, which drops the premise of `Branching.reach_iff_leads` that
  the end returns, in exchange for decided equality. The count is at most the list's length and
  never rises along a step. Along a step from `x` to `y` it falls exactly where the step cannot be
  undone, `¬ Reach P y x` (`reach_split`). Along a course it falls exactly where the course cannot
  be undone (`reach_along`). The fall is the count reading of `not_returns_iff_loses`; the level
  is `level_where_undone`. So the count is constant on each set of configurations that reach each
  other (`reachCount_component`), though two such sets may share a value. A determined law's step
  can be undone exactly where the configuration returns, so on a listed law the count never rises
  and falls exactly off the returning configurations (`law_split`). It is not `0` on them.
* **The zero clause, exactly where no configuration is a juncture for itself.** Under the same
  premises, some reading never rises, falls along a step exactly where the step cannot be undone,
  and is `0` exactly where the configuration returns, exactly when no configuration is a juncture
  for itself (`zero_split_iff_no_juncture`). A juncture for itself, `Branching.Juncture P x x`, is
  a configuration that returns and has a step that cannot be undone. At one, such a reading would
  be `0` and fall below `0` (`no_zero_split_of_lost`, with no list and no decision). Where there is
  none, the reading is the number of listed configurations reached that do not both lead back and
  return (`strayCount`): what a returning configuration reaches then leads back to it and returns
  (`closed_along`). A determined law has no juncture, by `Branching.Juncture.outcomes_differ`
  (`law_no_juncture`). So every listed law has a split with the zero clause (`law_zero_split`),
  and the existence form of `returning_split`'s last three clauses (it never rises, is zero exactly on
  returning states, falls exactly off them) is a case of the relational split. A branching
  configuration can return and still have a step that falls (`Fork3.falls_from_returning`), and
  then there is no zero split (`Fork3.no_zero_split`). A branching process with no juncture for
  itself has one (`Join3.zero_split`).
* **Tests**, each checked by `decide`:
  - `returnRank` on concrete laws: `(0, 1, 0)` on `Merge3` (`a ↦ a`, `b ↦ a`, `c ↦ c`), `0` on
    the three-cycle `Cycle3`, and `(2, 1, 0, 3)` on `Chain4` (`0 ↦ 1 ↦ 2 ↦ 2`, `3 ↦ 0`).
  - The bound of `returnRank_bound` at `Chain4`'s `3`: `3` on both sides.
  - The reachable count: `(3, 2, 1, 4)` on `Chain4`, and `(3, 3, 1)` on `Fork3` (`p ⇄ q`,
    `q → r`, `r → r`).
  - The strays: `(3, 2, 0, 4)` on `Chain4`, and `(0, 0, 3)` on `Join3` (`p ⇄ q`, `r → p`,
    `r → q`).

Counts are the core's `«计»` (`Becoming.GrammarLaws`), with `GrammarLaws.count_add_not`,
`GrammarLaws.count_pos_of_mem`, `Continuity.count_le_of_imp` and `Continuity.count_lt_of_imp`
(`Becoming.BalanceRegions`, stated there at every universe).

The crosswalk entry on Conley's decomposition says only that "a topology-free shadow of Conley's
split seems near". No Conley split, and no Lyapunov reading of returning, was found in the core
stock (`stmts.jsonl`) before this module. On the Mathlib side there are quantitative Lyapunov
stability laws, but no split: `RealFeedback.lean` (`lyapunov_step`, `lyapunov_contraction`,
`lyapunov_geometric_bound`), in `systems-complexity/analysis`, and the small-gain Lyapunov weight
in `OperationalSpace/WillemsDissipative.lean`.
-/

namespace Becoming

open Generative

universe u v

namespace ConleySplit

/-! ## Level where a course can be undone -/

section Level

variable {S : Type u} {A : Type v}

/-- **Level where a course can be undone.** For any process, take a reading into `Nat` that never
rises along a step. Configurations that reach each other have the same value: `V y = V x` where
`Reach P x y` and `Reach P y x`. In particular it is level along every step that can be undone.
Along a course the reading never rises, by `Invariant.reach` at the region `V z ≤ V x`. No list
and no decision is used. -/
theorem level_where_undone {P : Process S A} {V : S → Nat}
    (mono : ∀ x a y, P.step x a y → V y ≤ V x) {x y : S} (onward : Reach P x y)
    (back : Reach P y x) : V y = V x :=
  have along : ∀ {x y : S}, Reach P x y → V y ≤ V x := fun {x _} reached =>
    Invariant.reach (I := fun z => V z ≤ V x)
      (fun _ a _ step below => Nat.le_trans (mono _ a _ step) below) reached (Nat.le_refl _)
  Nat.le_antisymm (along onward) (along back)

/-- Under a determined law, `x` returns exactly when its step can be undone. -/
theorem law_returns_iff_reach (T : S → S) (x : S) :
    Law.Returns T x ↔ Reach (Law.process T) (T x) x :=
  ⟨fun ⟨_, _, step, back⟩ => Eq.subst (motive := fun w => Reach (Law.process T) w x) step back,
   fun back => ⟨(), T x, rfl, back⟩⟩

/-- **Level where it returns.** Under any law `T`, a reading `V` into `Nat` that never rises along
a step is level at every step from a configuration that returns: `V (T x) = V x`. This is
`level_where_undone` at `Law.process T`: the step from a returning configuration can be undone
(`law_returns_iff_reach`). No finiteness and no decision is used. -/
theorem level_where_returns {T : S → S} {V : S → Nat} (mono : ∀ x, V (T x) ≤ V x) {x : S}
    (ret : Law.Returns T x) : V (T x) = V x :=
  level_where_undone (P := Law.process T)
    (fun x _ _ step => Eq.subst (motive := fun z => V z ≤ V x) (Eq.symm step) (mono x))
    (Reach.of_step (P := Law.process T) (a := ()) rfl) ((law_returns_iff_reach T x).mp ret)

end Level

/-! ## Two first places are one -/

section First

/-- Two first places of one property are the same place. -/
theorem first_unique {g : Nat → Prop} {m m' : Nat} (hm : g m) (bm : ∀ k, k < m → ¬ g k)
    (hm' : g m') (bm' : ∀ k, k < m' → ¬ g k) : m = m' :=
  match Nat.lt_or_ge m m' with
  | .inl lt => absurd hm (bm' m lt)
  | .inr ge => match Nat.lt_or_ge m' m with
    | .inl lt => absurd hm' (bm m' lt)
    | .inr le => Nat.le_antisymm le ge

end First

/-! ## The split for a decided absorbing target -/

section Entry

variable {S : Type u} {target : S → Prop} [dec : DecidablePred target] {next : S → S}

/-- The count is `0` at the target. -/
theorem entry_at_target {n : Nat} {x : S} (inside : target x) :
    Lasting.hitTime target next (n + 1) x = 0 :=
  (Lasting.hitTime_succ (target := target) (next := next) n x).trans (if_pos inside)

/-- Off the target the count is one more than the successor's with one step fewer. -/
theorem entry_off_target {n : Nat} {x : S} (outside : ¬ target x) :
    Lasting.hitTime target next (n + 1) x = Lasting.hitTime target next n (next x) + 1 :=
  (Lasting.hitTime_succ (target := target) (next := next) n x).trans (if_neg outside)

/-- The count with bound `n + 1` is `0` exactly on the target. -/
theorem entry_zero_iff {n : Nat} {x : S} : Lasting.hitTime target next (n + 1) x = 0 ↔ target x :=
  ⟨fun zero => match dec x with
     | isTrue inside => inside
     | isFalse outside => absurd ((entry_off_target outside).symm.trans zero) (Nat.add_one_ne_zero _),
   entry_at_target⟩

/-- **The split for a decided absorbing target.** Let a decided target be absorbing under a law,
and let every course meet it within `n` steps. The count of steps to the target, with bound
`n + 1` (`Lasting.hitTime`), is at most `n` everywhere and never rises along a step. It is `0`
exactly on the target, and falls along a step exactly from a configuration off the target. The
bound and the fall off the target are `Lasting.hitTime_of_reaches` and `Lasting.hitTime_lowers`,
the proof of `Lasting.orbit_reaches_iff_variant`. Absorption gives the level steps on the
target. -/
theorem entry_split {n : Nat} (absorbing : Law.Absorbing next target)
    (enters : ∀ x, ∃ k, k ≤ n ∧ target (Law.orbit next x k)) :
    (∀ x, Lasting.hitTime target next (n + 1) x ≤ n) ∧
    (∀ x, Lasting.hitTime target next (n + 1) (next x) ≤ Lasting.hitTime target next (n + 1) x) ∧
    (∀ x, Lasting.hitTime target next (n + 1) x = 0 ↔ target x) ∧
    ∀ x, (Lasting.hitTime target next (n + 1) (next x) < Lasting.hitTime target next (n + 1) x ↔
      ¬ target x) :=
  have bound : ∀ x, Lasting.hitTime target next (n + 1) x ≤ n := fun x =>
    Lasting.hitTime_of_reaches n x (Lasting.reaches_iff_orbit.mpr (enters x))
  have falls : ∀ x, ¬ target x →
      Lasting.hitTime target next (n + 1) (next x) < Lasting.hitTime target next (n + 1) x :=
    fun x outside => match Lasting.hitTime_lowers n x (bound x) with
      | .inl inside => absurd inside outside
      | .inr lt => lt
  ⟨bound,
   fun x => match dec x with
     | isTrue inside =>
       Nat.le_trans (Nat.le_of_eq (entry_at_target (absorbing x inside))) (Nat.zero_le _)
     | isFalse outside => Nat.le_of_lt (falls x outside),
   fun _ => entry_zero_iff,
   fun x => ⟨fun lt inside => Nat.not_lt_zero _
       (Eq.mp (congrArg (fun m => Lasting.hitTime target next (n + 1) (next x) < m)
         (entry_at_target inside)) lt),
     falls x⟩⟩

/-- **The bounded split exactly where every course meets the target in time.** For a decided
target absorbing under a law, every course meets it within `n` steps exactly when some reading
into `Nat` is at most `n`, never rises, is `0` exactly on the target and falls along a step
exactly off it. From the courses to the reading is `entry_split`. Back, only the bound and the
fall off the target are used, through `Lasting.orbit_reaches_iff_variant`. -/
theorem entry_split_iff {n : Nat} (absorbing : Law.Absorbing next target) :
    (∀ s, ∃ k, k ≤ n ∧ target (Law.orbit next s k)) ↔
      ∃ V : S → Nat, (∀ x, V x ≤ n) ∧ (∀ x, V (next x) ≤ V x) ∧ (∀ x, V x = 0 ↔ target x) ∧
        ∀ x, (V (next x) < V x ↔ ¬ target x) :=
  ⟨fun enters => ⟨Lasting.hitTime target next (n + 1), entry_split absorbing enters⟩,
   fun ⟨V, bound, _, _, strict⟩ s =>
     (Lasting.orbit_reaches_iff_variant (target := target) (next := next) (n := n) (s := s)).mpr
       ⟨V, bound s, fun x _ => match dec x with
         | isTrue inside => .inl inside
         | isFalse outside => .inr ((strict x).mpr outside)⟩⟩

/-- **Off the target the count falls by exactly one**, where it is at most `n`. -/
theorem entry_descends {n : Nat} {x : S} (low : Lasting.hitTime target next (n + 1) x ≤ n)
    (outside : ¬ target x) :
    Lasting.hitTime target next (n + 1) (next x) + 1 = Lasting.hitTime target next (n + 1) x :=
  have counted := entry_off_target (next := next) (n := n) outside
  have below : Lasting.hitTime target next n (next x) < n :=
    Nat.lt_of_succ_le (Eq.mp (congrArg (· ≤ n) counted) low)
  (congrArg (· + 1) (Lasting.hitTime_stable n (next x) below)).trans counted.symm

/-- **The count is the first step in the target.** Let the count with bound `n + 1` be at most
`n` everywhere. A configuration counted `m` is in the target after `m` steps and at no earlier
step. -/
theorem entry_time {n : Nat} (bound : ∀ x, Lasting.hitTime target next (n + 1) x ≤ n) :
    ∀ (m : Nat) (x : S), Lasting.hitTime target next (n + 1) x = m →
      target (Law.orbit next x m) ∧ ∀ k, k < m → ¬ target (Law.orbit next x k)
  | 0, _, zero => ⟨entry_zero_iff.mp zero, fun k lt => absurd lt (Nat.not_lt_zero k)⟩
  | m + 1, x, count =>
    have outside : ¬ target x := fun inside =>
      Nat.add_one_ne_zero m (count.symm.trans (entry_at_target inside))
    have step : Lasting.hitTime target next (n + 1) (next x) = m :=
      Nat.succ.inj ((entry_descends (bound x) outside).trans count)
    match entry_time bound m (next x) step with
    | ⟨reached, before⟩ =>
      ⟨Eq.mpr (congrArg target (Law.orbit_shift next x m)) reached,
       fun k lt => match k, lt with
        | 0, _ => outside
        | k + 1, lt => fun inside => before k (Nat.lt_of_succ_lt_succ lt)
            (Eq.mp (congrArg target (Law.orbit_shift next x k)) inside)⟩

/-! ### With no bound: the first entry -/

/-- Where the course from `x` meets the target, the search for it is accessible from `0`
(`Onward.acc_below`). -/
theorem entry_accessible {x : S} (meets : ∃ k, target (Law.orbit next x k)) :
    Acc (Onward.Later (fun k => decide (target (Law.orbit next x k)))) 0 :=
  match meets with
  | ⟨k, inside⟩ => Onward.acc_below (fun j => decide (target (Law.orbit next x j)))
      (ListTests.decide_true_iff.mpr inside) k 0 (Nat.zero_add k)

variable (target next) in
/-- The first step at which the course from `x` is in a decided target, where it meets it: the
search of `Onward.searchFrom` from `0`. -/
def entryAt (x : S) (meets : ∃ k, target (Law.orbit next x k)) : Nat :=
  (Onward.searchFrom _ (entry_accessible meets)).1

/-- The course is in the target at its first entry, and at no earlier step
(`Onward.searchFrom_first`). -/
theorem entryAt_first {x : S} (meets : ∃ k, target (Law.orbit next x k)) :
    target (Law.orbit next x (entryAt target next x meets)) ∧
      ∀ k, k < entryAt target next x meets → ¬ target (Law.orbit next x k) :=
  match Onward.searchFrom_first _ (entry_accessible meets) with
  | ⟨_, before⟩ => ⟨ListTests.decide_true_iff.mp (Onward.searchFrom _ (entry_accessible meets)).2,
      fun k lt inside => Bool.noConfusion
        ((ListTests.decide_true_iff.mpr inside).symm.trans (before k (Nat.zero_le k) lt))⟩

/-- The first entry is `0` exactly on the target. -/
theorem entryAt_zero_iff {x : S} (meets : ∃ k, target (Law.orbit next x k)) :
    entryAt target next x meets = 0 ↔ target x :=
  ⟨fun zero => Eq.mp (congrArg (fun m => target (Law.orbit next x m)) zero)
      (entryAt_first meets).1,
   fun inside => match entryAt_first meets with
     | ⟨hm, bm⟩ => first_unique (g := fun k => target (Law.orbit next x k)) hm bm inside
         (fun k lt => absurd lt (Nat.not_lt_zero k))⟩

/-- Off the target, the first entry is one more than the successor's. -/
theorem entryAt_off {x : S} (meets : ∃ k, target (Law.orbit next x k))
    (meetsNext : ∃ k, target (Law.orbit next (next x) k)) (outside : ¬ target x) :
    entryAt target next x meets = entryAt target next (next x) meetsNext + 1 :=
  match entryAt_first meets, entryAt_first meetsNext with
  | ⟨hm, bm⟩, ⟨hm', bm'⟩ => first_unique (g := fun k => target (Law.orbit next x k)) hm bm
      (Eq.mpr (congrArg target (Law.orbit_shift next x _)) hm')
      (fun k lt => match k, lt with
        | 0, _ => outside
        | j + 1, lt => fun inside => bm' j (Nat.lt_of_succ_lt_succ lt)
            (Eq.mp (congrArg target (Law.orbit_shift next x j)) inside))

/-- **Every course meets the target exactly where some reading falls off it.** For a decided
target under a law, every course meets the target exactly when some reading into `Nat` falls
along every step from a configuration off the target. No absorbing premise and no bound is used.
The first entry falls by exactly one off the target (`entryAt_off`). Back, a reading that falls
off the target brings the course from `s` to it within its value at `s`, by
`Lasting.orbit_reaches_iff_variant`. -/
theorem meets_iff_falls :
    (∀ s, ∃ k, target (Law.orbit next s k)) ↔
      ∃ V : S → Nat, ∀ x, ¬ target x → V (next x) < V x :=
  ⟨fun meets => ⟨fun x => entryAt target next x (meets x), fun x outside =>
      Eq.mpr (congrArg (fun m => entryAt target next (next x) (meets (next x)) < m)
        (entryAt_off (meets x) (meets (next x)) outside)) (Nat.lt_succ_self _)⟩,
   fun ⟨V, falls⟩ s =>
     match (Lasting.orbit_reaches_iff_variant (target := target) (next := next) (n := V s)
         (s := s)).mpr ⟨V, Nat.le_refl _, fun x _ => match dec x with
           | isTrue inside => .inl inside
           | isFalse outside => .inr (falls x outside)⟩ with
     | ⟨k, _, inside⟩ => ⟨k, inside⟩⟩

/-- **The first entry is a split.** Let a decided target be absorbing under a law, and let every
course meet it. The first step at which the course from `x` is in the target never rises along a
step. It is `0` exactly on the target, and falls along a step exactly from a configuration off
it. -/
theorem first_entry_split (absorbing : Law.Absorbing next target)
    (meets : ∀ s, ∃ k, target (Law.orbit next s k)) :
    (∀ x, entryAt target next (next x) (meets (next x)) ≤ entryAt target next x (meets x)) ∧
    (∀ x, entryAt target next x (meets x) = 0 ↔ target x) ∧
    ∀ x, (entryAt target next (next x) (meets (next x)) < entryAt target next x (meets x) ↔
      ¬ target x) :=
  have falls : ∀ x, ¬ target x →
      entryAt target next (next x) (meets (next x)) < entryAt target next x (meets x) :=
    fun x outside => Eq.mpr
      (congrArg (fun m => entryAt target next (next x) (meets (next x)) < m)
        (entryAt_off (meets x) (meets (next x)) outside)) (Nat.lt_succ_self _)
  have atTarget : ∀ x, target x → entryAt target next x (meets x) = 0 :=
    fun x inside => (entryAt_zero_iff (meets x)).mpr inside
  ⟨fun x => match dec x with
     | isTrue inside =>
       Nat.le_of_eq ((atTarget (next x) (absorbing x inside)).trans (atTarget x inside).symm)
     | isFalse outside => Nat.le_of_lt (falls x outside),
   fun x => entryAt_zero_iff (meets x),
   fun x => ⟨fun lt inside => Nat.not_lt_zero _
       (Eq.mp (congrArg (fun m => entryAt target next (next x) (meets (next x)) < m)
         (atTarget x inside)) lt),
     falls x⟩⟩

/-- **The split exactly where every course meets the target.** For a decided target absorbing
under a law, every course meets it exactly when some reading into `Nat` never rises, is `0`
exactly on the target and falls along a step exactly off it. The reading is the first entry
(`first_entry_split`). Back, only the fall off the target is used (`meets_iff_falls`). -/
theorem entry_split_iff_eventually (absorbing : Law.Absorbing next target) :
    (∀ s, ∃ k, target (Law.orbit next s k)) ↔
      ∃ V : S → Nat, (∀ x, V (next x) ≤ V x) ∧ (∀ x, V x = 0 ↔ target x) ∧
        ∀ x, (V (next x) < V x ↔ ¬ target x) :=
  ⟨fun meets => ⟨fun x => entryAt target next x (meets x), first_entry_split absorbing meets⟩,
   fun ⟨V, _, _, strict⟩ => meets_iff_falls.mpr ⟨V, fun x outside => (strict x).mpr outside⟩⟩

end Entry

/-! ## The split of a listed determined law -/

section Returning

variable {S : Type u} [DecidableEq S]

/-- Whether `x` returns under `T`, decided with every configuration listed. By
`Law.returns_iff_reachable_count`, `x` returns exactly when some listed configuration is at `x`
after as many steps as the list is long, and the list is searched for one. -/
@[reducible] def returnsDecided (T : S → S) {all : List S} (every : ∀ x, x ∈ all) :
    DecidablePred (Law.Returns T) :=
  fun x => decidable_of_iff (all.any (fun z => decide (Law.orbit T z all.length = x)) = true)
    ⟨fun found => match ListTests.any_true_iff.mp found with
      | ⟨z, _, same⟩ => (Law.returns_iff_reachable_count every).mpr
          (Law.reachable_iff.mpr ⟨z, ListTests.decide_true_iff.mp same⟩),
     fun returns => match Law.reachable_iff.mp ((Law.returns_iff_reachable_count every).mp returns) with
      | ⟨z, same⟩ => ListTests.any_true_iff.mpr ⟨z, every z, ListTests.decide_true_iff.mpr same⟩⟩

/-- Whether `z` returns under `T`, as a Boolean test, decided by `returnsDecided`. -/
def returnsB (T : S → S) {all : List S} (every : ∀ x, x ∈ all) (z : S) : Bool :=
  @decide (Law.Returns T z) (returnsDecided T every z)

theorem returnsB_iff {T : S → S} {all : List S} (every : ∀ x, x ∈ all) {z : S} :
    returnsB T every z = true ↔ Law.Returns T z :=
  @ListTests.decide_true_iff _ (returnsDecided T every z)

/-- The number of steps from `x` to a configuration that returns under `T`. It is
`Lasting.hitTime` at the target `Law.Returns T`, decided by `returnsDecided`, with bound one more
than the number of listed configurations. -/
def returnRank (T : S → S) {all : List S} (every : ∀ x, x ∈ all) : S → Nat :=
  @Lasting.hitTime S (Law.Returns T) (returnsDecided T every) T (all.length + 1)

/-- **The split of a listed determined law.** Let equality be decided and every configuration be
listed. The number of steps to a returning configuration (`returnRank`) is at most the number of
listed configurations and never rises along a step. It is `0` exactly where the configuration
returns, and falls along a step exactly from a configuration that does not return. It is the case
of `entry_split` at the target "returns": that target is absorbing (`Law.returning_absorbing`),
and every course meets it before as many steps as there are configurations
(`Law.enters_returning_within`). The reading does not separate cycles from one another; the
sharper bound is `returnRank_bound`. -/
theorem returning_split {T : S → S} {all : List S} (every : ∀ x, x ∈ all) :
    (∀ x, returnRank T every x ≤ all.length) ∧
    (∀ x, returnRank T every (T x) ≤ returnRank T every x) ∧
    (∀ x, returnRank T every x = 0 ↔ Law.Returns T x) ∧
    ∀ x, (returnRank T every (T x) < returnRank T every x ↔ ¬ Law.Returns T x) :=
  entry_split (dec := returnsDecided T every) (Law.returning_absorbing T)
    (fun x => match Law.enters_returning_within every x with
      | ⟨k, lt, returns⟩ => ⟨k, Nat.le_of_lt lt, returns⟩)

/-- **`returnRank` is the first step at which the course returns.** The configuration
`returnRank T every x` steps after `x` returns, and none before it does (`entry_time`). -/
theorem returnRank_entry {T : S → S} {all : List S} (every : ∀ x, x ∈ all) (x : S) :
    Law.Returns T (Law.orbit T x (returnRank T every x)) ∧
      ∀ k, k < returnRank T every x → ¬ Law.Returns T (Law.orbit T x k) :=
  entry_time (dec := returnsDecided T every) (returning_split every).1 (returnRank T every x) x rfl

end Returning

/-! ## Where a split exists, and where none does -/

section Wall

variable {S : Type u}

/-- **A determined law splits exactly where every course meets a returning configuration.** Let
returning under `T` be decided. Every course meets a returning configuration exactly when some
reading into `Nat` never rises along a step, is `0` exactly where the configuration returns, and
falls along a step exactly where it does not. This is `entry_split_iff_eventually` at the
absorbing target `Law.returning_absorbing`. The bounded form, with a reading at most `n` exactly
where every course meets a returning configuration within `n` steps, is `entry_split_iff` there.
No list is used. A list is one way to meet the condition (`Law.enters_returning_within`). -/
theorem split_iff_enters {T : S → S} [DecidablePred (Law.Returns T)] :
    (∀ s, ∃ k, Law.Returns T (Law.orbit T s k)) ↔
      ∃ V : S → Nat, (∀ x, V (T x) ≤ V x) ∧ (∀ x, V x = 0 ↔ Law.Returns T x) ∧
        ∀ x, (V (T x) < V x ↔ ¬ Law.Returns T x) :=
  entry_split_iff_eventually (Law.returning_absorbing T)

/-- **No fall off return where the course never returns.** If the course from `s` never meets a
configuration that returns, no reading into `Nat` falls along every step from a configuration that
does not return. Along the orbit it would fall at every step, and so never rise and fall
infinitely often, against `falls_not_recurring`. Only the fall off the returning configurations
is assumed: no never-rising clause. -/
theorem no_fall_off_return {T : S → S} {s : S}
    (never : ∀ k, ¬ Law.Returns T (Law.orbit T s k)) :
    ¬ ∃ V : S → Nat, ∀ x, ¬ Law.Returns T x → V (T x) < V x :=
  fun ⟨V, falls⟩ => falls_not_recurring (fun n => V (Law.orbit T s n)) 0
    (fun n _ => Nat.le_of_lt (falls (Law.orbit T s n) (never n)))
    (fun N => ⟨N, Nat.le_refl N, falls (Law.orbit T s N) (never N)⟩)

/-- **Counting on has no split.** Under `Nat.succ` nothing returns (`Law.succ_open`). So no
reading into `Nat` never rises and falls exactly where the configuration does not return. This
is the case of `no_fall_off_return` from `0`, and so of `falls_not_recurring`. `Nat` has decided
equality, so the list premise of `returning_split` is needed. -/
theorem succ_no_split :
    ¬ ∃ V : Nat → Nat, (∀ x, V (x + 1) ≤ V x) ∧ ∀ x, (V (x + 1) < V x ↔ ¬ Law.Returns Nat.succ x) :=
  fun ⟨V, _, strict⟩ => no_fall_off_return (T := Nat.succ) (s := 0)
    (fun _ => Law.succ_open.2.1 _) ⟨V, fun x away => (strict x).mpr away⟩

/-- Under a constant law, a configuration returns exactly when it is the constant. -/
theorem const_returns_iff {y z : S} : Law.Returns (fun _ => y) z ↔ z = y :=
  ⟨fun returns => match Law.returns_iff.mp returns with
     | ⟨0, pos, _⟩ => absurd pos (Nat.lt_irrefl 0)
     | ⟨_ + 1, _, back⟩ => back.symm,
   fun same => Law.returns_iff.mpr ⟨1, Nat.succ_pos 0, same.symm⟩⟩

/-- **The split implies weak excluded middle on equality.** Suppose every law on `S` has a reading
into `Nat` that falls along a step exactly where the configuration does not return. Then for all
`x y`, `¬ x = y ∨ ¬ ¬ x = y`: at the constant law to `y`, the step from `x` falls exactly when
`x ≠ y`. No list is used, and no never-rising clause is assumed; the form with that clause in the
premise is a case. On a listed type, decided apartness suffices for the split
(`split_of_apartness`). -/
theorem split_needs_wem (h : ∀ T : S → S, ∃ V : S → Nat, ∀ x, (V (T x) < V x ↔ ¬ Law.Returns T x))
    (x y : S) : ¬ x = y ∨ ¬ ¬ x = y :=
  match h (fun _ => y) with
  | ⟨V, strict⟩ => match Nat.decLt (V y) (V x) with
    | isTrue lt => .inl (fun same => (strict x).mp lt (const_returns_iff.mpr same))
    | isFalse high => .inr (fun apart =>
        high ((strict x).mpr (fun returns => apart (const_returns_iff.mp returns))))

/-- **A zero level on what returns decides equality.** Suppose every law on `S` has a reading into
`Nat` that is `0` exactly where the configuration returns: the third clause of `returning_split`
alone. Then for all `x y`, `x = y ∨ ¬ x = y`: at the constant law to `y`, the reading at `x` is
`0` exactly when `x = y`. So the conclusion of `returning_split`, held for every law on a type,
gives decided equality in the sense of `Lasting.numeric_needs_decision`. On a listed type,
decided equality suffices (`returning_split`). -/
theorem zero_level_decides (h : ∀ T : S → S, ∃ V : S → Nat, ∀ x, V x = 0 ↔ Law.Returns T x)
    (x y : S) : x = y ∨ ¬ x = y :=
  match h (fun _ => y) with
  | ⟨V, zero⟩ => match Nat.decEq (V x) 0 with
    | isTrue z => .inl (const_returns_iff.mp ((zero x).mp z))
    | isFalse nz => .inr (fun same => nz ((zero x).mpr (const_returns_iff.mpr same)))

end Wall

/-! ## Decided apartness suffices on a listed type -/

section Apartness

variable {S : Type u} [∀ a b : S, Decidable (¬ a = b)]

/-- Whether `x` fails to return under `T`, decided with every configuration listed and apartness
decided. By `Law.returns_iff_reachable_count`, `x` fails to return exactly when every listed
configuration is apart from `x` after as many steps as the list is long. -/
@[reducible] def notReturnsDecided (T : S → S) {all : List S} (every : ∀ x, x ∈ all) :
    DecidablePred (fun x => ¬ Law.Returns T x) :=
  fun x => decidable_of_iff (all.all (fun z => decide (¬ Law.orbit T z all.length = x)) = true)
    ⟨fun apartAll returns =>
       match Law.reachable_iff.mp ((Law.returns_iff_reachable_count every).mp returns) with
       | ⟨z, same⟩ =>
         ListTests.decide_true_iff.mp (ListTests.all_true_iff.mp apartAll z (every z)) same,
     fun never => ListTests.all_true_iff.mpr (fun z _ => ListTests.decide_true_iff.mpr
       (fun same => never ((Law.returns_iff_reachable_count every).mpr
         (Law.reachable_iff.mpr ⟨z, same⟩))))⟩

/-- **Decided apartness suffices for a split.** Let every configuration be listed and apartness be
decided, `∀ a b, Decidable (¬ a = b)`. Then every law has a reading into `Nat` that is at most the
number of listed configurations and never rises. It is `0` exactly where the configuration does
not fail to return, and falls along a step exactly where the configuration does not return. This
is `entry_split` at the target `¬ ¬ Law.Returns T x`, which is decided, absorbing by
`Law.returning_absorbing` and met by every course by `Law.enters_returning_within`; the fall off
it is `¬ ¬ ¬ Law.Returns T x`, which is `¬ Law.Returns T x`. With `split_needs_wem` the split of
every law on a listed type is calibrated: decided apartness suffices, and its `Prop` form, weak
excluded middle on equality, is necessary. -/
theorem split_of_apartness (T : S → S) {all : List S} (every : ∀ x, x ∈ all) :
    ∃ V : S → Nat, (∀ x, V x ≤ all.length) ∧ (∀ x, V (T x) ≤ V x) ∧
      (∀ x, V x = 0 ↔ ¬ ¬ Law.Returns T x) ∧ ∀ x, (V (T x) < V x ↔ ¬ Law.Returns T x) :=
  match entry_split (target := fun x => ¬ ¬ Law.Returns T x)
      (dec := fun x => @instDecidableNot _ (notReturnsDecided T every x)) (next := T)
      (n := all.length)
      (fun x kept away => kept (fun returns => away (Law.returning_absorbing T x returns)))
      (fun x => match Law.enters_returning_within every x with
        | ⟨k, lt, returns⟩ => ⟨k, Nat.le_of_lt lt, fun away => away returns⟩) with
  | ⟨bound, mono, zero, strict⟩ => ⟨@Lasting.hitTime S (fun x => ¬ ¬ Law.Returns T x)
      (fun x => @instDecidableNot _ (notReturnsDecided T every x)) T (all.length + 1),
      bound, mono, zero, fun x => (strict x).trans
      ⟨fun thrice returns => thrice (fun away => away returns), fun away kept => kept away⟩⟩

end Apartness

/-! ## The relational split -/

section Relational

variable {S : Type u} {A : Type v} [DecidableEq S] {P : Process S A} {all : List S}
  {edge : S → S → Bool}

/-- `x` reaches `z`, read by decided equality or by the decided steps' search
`Branching.leadsWithin` (a course of one to as many steps as there are listed configurations). -/
def reachB (all : List S) (edge : S → S → Bool) (x z : S) : Bool :=
  decide (x = z) || Branching.leadsWithin all edge z all.length x

/-- **Reach is read by `reachB`.** With every configuration listed and the steps decided by
`edge`, `reachB` decides reach. This drops the premise of `Branching.reach_iff_leads` that the end
returns, by the disjunct `x = z`, in exchange for decided equality (`reachB` tests `x = z` by
`decide`). -/
theorem reachB_iff (every : ∀ x, x ∈ all) (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y)
    {x z : S} : reachB all edge x z = true ↔ Reach P x z :=
  ⟨fun found => match ListTests.or_true_iff.mp found with
    | .inl same => Eq.subst (motive := fun w => Reach P x w) (ListTests.decide_true_iff.mp same)
        (Reach.refl P x)
    | .inr leads => match Branching.leadsWithin_sound decides leads with
      | ⟨_, _, step, back⟩ => (Reach.of_step step).trans back,
   fun
    | ⟨[], path⟩ => ListTests.or_true_iff.mpr
        (.inl (ListTests.decide_true_iff.mpr (trace_nil_iff.mp path)))
    | ⟨_ :: _, .cons step rest⟩ => ListTests.or_true_iff.mpr (.inr
        (Branching.leads_bound every (Branching.leadsWithin_complete every decides rest _ _ step)))⟩

/-- **Reach between listed configurations is decided** with equality and the steps decided. This
is `Branching.reach_decided_listed` without its premise that the end returns, in exchange for
decided equality, by `reachB_iff`. -/
theorem reach_decided (every : ∀ x, x ∈ all)
    (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y) (x z : S) :
    Reach P x z ∨ ¬ Reach P x z :=
  match h : reachB all edge x z with
  | true => .inl ((reachB_iff every decides).mp h)
  | false => .inr (fun r => Bool.noConfusion (((reachB_iff every decides).mpr r).symm.trans h))

/-- The number of listed configurations (counted with the list's repetitions) that `x`
reaches. -/
def reachCount (all : List S) (edge : S → S → Bool) (x : S) : Nat :=
  «计» (reachB all edge x) all

/-- Along a course the count never rises: what `y` reaches, `x` reaches. -/
theorem reachCount_le (every : ∀ x, x ∈ all)
    (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y) {x y : S} (onward : Reach P x y) :
    reachCount all edge y ≤ reachCount all edge x :=
  Continuity.count_le_of_imp (fun _ there => (reachB_iff every decides).mpr
    (onward.trans ((reachB_iff every decides).mp there))) all

/-- **Along a course the count falls exactly where the course cannot be undone.** Take a process
on listed configurations, with decided equality and steps decided by `edge`. Where `x` reaches
`y`, the number of listed configurations `y` reaches is at most the number `x` reaches. It is
strictly less exactly where `y` does not reach `x`. The fall is the count reading of
`not_returns_iff_loses`: where the course cannot be undone, `x` itself is lost. Where it can, the
count is level, by `level_where_undone`. -/
theorem reach_along (every : ∀ x, x ∈ all) (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y)
    {x y : S} (onward : Reach P x y) :
    reachCount all edge y ≤ reachCount all edge x ∧
      (reachCount all edge y < reachCount all edge x ↔ ¬ Reach P y x) :=
  ⟨reachCount_le every decides onward,
   ⟨fun lt back => Nat.lt_irrefl _ (Eq.mp (congrArg (· < reachCount all edge x)
       (level_where_undone (P := P) (V := reachCount all edge)
         (fun _ _ _ step => reachCount_le every decides (Reach.of_step step)) onward back)) lt),
    fun away => match not_returns_iff_loses.mp away with
      | ⟨_, there, lost⟩ =>
        Continuity.count_lt_of_imp (p := reachB all edge y) (q := reachB all edge x)
          (fun _ h => (reachB_iff every decides).mpr (onward.trans ((reachB_iff every decides).mp h)))
          (ListTests.false_of_not_true (fun h => lost ((reachB_iff every decides).mp h)))
          ((reachB_iff every decides).mpr there) (every _)⟩⟩

/-- **The relational split.** Take a process on listed configurations, with decided equality and
steps decided by `edge`. The number of listed configurations a configuration reaches is at most
the list's length and never rises along a step. It falls along a step from `x` to `y` exactly
where the step cannot be undone, `¬ Reach P y x`. This is the case of `reach_along` at one
step. -/
theorem reach_split (every : ∀ x, x ∈ all) (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y) :
    (∀ x, reachCount all edge x ≤ all.length) ∧
    (∀ x a y, P.step x a y → reachCount all edge y ≤ reachCount all edge x) ∧
    ∀ x a y, P.step x a y → (reachCount all edge y < reachCount all edge x ↔ ¬ Reach P y x) :=
  ⟨fun x => Nat.le_trans (Nat.le_add_right _ _)
     (Nat.le_of_eq (GrammarLaws.count_add_not (reachB all edge x) all)),
   fun _ _ _ step => (reach_along every decides (Reach.of_step step)).1,
   fun _ _ _ step => (reach_along every decides (Reach.of_step step)).2⟩

/-- **The count is constant on what reaches each other.** Under the premises of `reach_along`,
configurations that reach each other reach equally many listed configurations. This is
`level_where_undone` at the count. -/
theorem reachCount_component (every : ∀ x, x ∈ all)
    (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y) {x y : S} (onward : Reach P x y)
    (back : Reach P y x) : reachCount all edge y = reachCount all edge x :=
  level_where_undone (P := P) (V := reachCount all edge)
    (fun _ _ _ step => reachCount_le every decides (Reach.of_step step)) onward back

/-- The steps of a determined law, decided by equality. -/
def lawEdge (T : S → S) (x y : S) : Bool := decide (T x = y)

theorem lawEdge_decides (T : S → S) (x y : S) :
    lawEdge T x y = true ↔ ∃ a, (Law.process T).step x a y :=
  ⟨fun h => ⟨(), (ListTests.decide_true_iff.mp h).symm⟩,
   fun ⟨_, step⟩ => ListTests.decide_true_iff.mpr (Eq.symm step)⟩

/-- **The count of reached configurations on a listed determined law**, as the case of
`reach_split` at `Law.process T`: it never rises, and falls along a step exactly where the
configuration does not return. It is not `0` on the returning configurations; the split with the
zero clause is `law_zero_split`. -/
theorem law_split {T : S → S} (every : ∀ x, x ∈ all) :
    (∀ x, reachCount all (lawEdge T) (T x) ≤ reachCount all (lawEdge T) x) ∧
      ∀ x, (reachCount all (lawEdge T) (T x) < reachCount all (lawEdge T) x ↔ ¬ Law.Returns T x) :=
  match reach_split (P := Law.process T) every (lawEdge_decides T) with
  | ⟨_, mono, strict⟩ => ⟨fun x => mono x () (T x) rfl,
      fun x => (strict x () (T x) rfl).trans
        ⟨fun away returns => away ((law_returns_iff_reach T x).mp returns),
         fun never back => never ((law_returns_iff_reach T x).mpr back)⟩⟩

end Relational

/-! ## The zero clause: exactly where no configuration is a juncture for itself -/

section ZeroClause

variable {S : Type u} {A : Type v} {P : Process S A}

/-- **A configuration that is a juncture for itself has no zero split.** Let `x` return and have
a step that cannot be undone, so that `x` is a juncture for itself (`Branching.Juncture P x x`).
Then no reading into `Nat` both falls along each step exactly where the step cannot be undone and
is `0` exactly where the configuration returns: it would be `0` at `x` and fall below `0` along
that step. No list and no decision is used. -/
theorem no_zero_split_of_lost {x y : S} {a : A} (returns : Branching.Returns P x)
    (step : P.step x a y) (away : ¬ Reach P y x) :
    ¬ ∃ V : S → Nat, (∀ x a y, P.step x a y → (V y < V x ↔ ¬ Reach P y x)) ∧
      ∀ x, (V x = 0 ↔ Branching.Returns P x) :=
  fun ⟨V, strict, zero⟩ => Nat.not_lt_zero _
    (Eq.mp (congrArg (V y < ·) ((zero x).mpr returns)) ((strict x a y step).mpr away))

/-- Configurations that reach each other return together: the return of `w` passes to `m` by
`Branching.step_back`. -/
theorem returns_of_mutual {w m : S} (returns : Branching.Returns P w) (onward : Reach P w m)
    (back : Reach P m w) : Branching.Returns P m :=
  match Branching.step_back returns back with
  | ⟨a, y, step, toW⟩ => ⟨a, y, step, toW.trans onward⟩

/-- **What a returning configuration reaches leads back to it and returns**, where every step
from a returning configuration can be undone. Along a course from `w`, which returns and leads
back to `x`, each step can be undone, so each configuration on the course leads back to `x` and
returns (`returns_of_mutual`). -/
theorem closed_along (undone : ∀ x a y, Branching.Returns P x → P.step x a y → Reach P y x)
    {x : S} : ∀ {w : S} {as : List A} {z : S}, Trace P w as z → Reach P w x →
      Branching.Returns P w → Reach P z x ∧ Branching.Returns P z
  | _, _, _, .nil _, back, returns => ⟨back, returns⟩
  | _, _, _, .cons step rest, back, returns =>
    have stepBack := undone _ _ _ returns step
    closed_along undone rest (stepBack.trans back)
      (returns_of_mutual returns (Reach.of_step step) stepBack)

/-- **A determined law has no juncture.** Under `Law.process T` the two steps of a juncture would
lead to one configuration, `T x`, against `Branching.Juncture.outcomes_differ`. -/
theorem law_no_juncture (T : S → S) (s x : S) : ¬ Branching.Juncture (Law.process T) s x :=
  fun juncture => match Branching.Juncture.outcomes_differ juncture with
  | ⟨_, _, _, _, step, step', differ⟩ => differ (Eq.trans step (Eq.symm step'))

end ZeroClause

section ZeroSplit

variable {S : Type u} {A : Type v} [DecidableEq S] {P : Process S A} {all : List S}
  {edge : S → S → Bool}

/-- Whether `z` returns, read by the decided steps and `reachB`: some listed step from `z` leads to
a configuration that reaches `z`. -/
def branchReturnsB (all : List S) (edge : S → S → Bool) (z : S) : Bool :=
  all.any (fun y => edge z y && reachB all edge y z)

theorem branchReturnsB_iff (every : ∀ x, x ∈ all)
    (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y) {z : S} :
    branchReturnsB all edge z = true ↔ Branching.Returns P z :=
  ⟨fun found => match ListTests.any_true_iff.mp found with
    | ⟨y, _, both⟩ => match (decides z y).mp (ListTests.and_left both) with
      | ⟨a, step⟩ => ⟨a, y, step, (reachB_iff every decides).mp (ListTests.and_right both)⟩,
   fun ⟨a, y, step, back⟩ => ListTests.any_true_iff.mpr ⟨y, every y,
     ListTests.and_true_iff.mpr ⟨(decides z y).mpr ⟨a, step⟩, (reachB_iff every decides).mpr back⟩⟩⟩

/-- `z` is a stray from `x`: `x` reaches `z`, and `z` does not both lead back to `x` and
return. -/
def strayB (all : List S) (edge : S → S → Bool) (x z : S) : Bool :=
  reachB all edge x z && !(reachB all edge z x && branchReturnsB all edge z)

/-- The number of listed configurations (counted with the list's repetitions) that are strays
from `x`. -/
def strayCount (all : List S) (edge : S → S → Bool) (x : S) : Nat :=
  «计» (strayB all edge x) all

/-- Where `x` reaches `y`, a stray from `y` is a stray from `x`. -/
theorem stray_mono (every : ∀ x, x ∈ all) (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y)
    {x y : S} (onward : Reach P x y) (z : S) (stray : strayB all edge y z = true) :
    strayB all edge x z = true :=
  have reads : ∀ {u w : S}, reachB all edge u w = true ↔ Reach P u w := reachB_iff every decides
  ListTests.and_true_iff.mpr
    ⟨reads.mpr (onward.trans (reads.mp (ListTests.and_left stray))),
     ListTests.not_true_iff.mpr (ListTests.false_of_not_true (fun both =>
       Bool.noConfusion ((ListTests.and_true_iff.mpr
           ⟨reads.mpr ((reads.mp (ListTests.and_left both)).trans onward),
            ListTests.and_right both⟩).symm.trans
         (ListTests.not_true_iff.mp (ListTests.and_right stray)))))⟩

/-- A configuration that does not return is a stray from itself. -/
theorem self_stray (every : ∀ x, x ∈ all) (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y)
    {x : S} (never : ¬ Branching.Returns P x) : strayB all edge x x = true :=
  ListTests.and_true_iff.mpr ⟨(reachB_iff every decides).mpr (Reach.refl P x),
    ListTests.not_true_iff.mpr (ListTests.false_of_not_true (fun both =>
      never ((branchReturnsB_iff every decides).mp (ListTests.and_right both))))⟩

/-- **The zero split exactly where no configuration is a juncture for itself.** Take a process on
listed configurations, with decided equality and steps decided by `edge`. Some reading into `Nat`
never rises along a step, falls along a step exactly where the step cannot be undone, and is `0`
exactly where the configuration returns, exactly when no configuration is a juncture for itself
(`Branching.Juncture P x x`: it returns and has a step that cannot be undone). From the reading
to no juncture is `no_zero_split_of_lost`, which uses neither the list nor the decision. Back,
the reading is `strayCount`. Where no configuration is a juncture for itself, every step from a
returning configuration can be undone (reach decided by `reach_decided`), so a returning
configuration has no stray (`closed_along`), and a configuration that does not return is its own
stray. The count never rises (`stray_mono`), is level where a step can be undone
(`level_where_undone`) and falls by the stray `x` itself where it cannot
(`Continuity.count_lt_of_imp`). -/
theorem zero_split_iff_no_juncture (every : ∀ x, x ∈ all)
    (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y) :
    (∃ V : S → Nat, (∀ x a y, P.step x a y → V y ≤ V x) ∧
      (∀ x a y, P.step x a y → (V y < V x ↔ ¬ Reach P y x)) ∧
      ∀ x, (V x = 0 ↔ Branching.Returns P x)) ↔
    ∀ x, ¬ Branching.Juncture P x x :=
  ⟨fun ⟨V, _, strict, zero⟩ _ ⟨returns, _, _, step, away⟩ =>
     no_zero_split_of_lost returns step away ⟨V, strict, zero⟩,
   fun none =>
    have undone : ∀ x a y, Branching.Returns P x → P.step x a y → Reach P y x :=
      fun x a y returns step => match reach_decided every decides y x with
        | .inl back => back
        | .inr away => False.elim (none x ⟨returns, a, y, step, away⟩)
    have mono : ∀ x a y, P.step x a y → strayCount all edge y ≤ strayCount all edge x :=
      fun _ _ _ step =>
        Continuity.count_le_of_imp (stray_mono every decides (Reach.of_step step)) all
    ⟨strayCount all edge, mono,
     fun x a y step =>
       ⟨fun lt back => Nat.lt_irrefl _ (Eq.mp (congrArg (· < strayCount all edge x)
           (level_where_undone (P := P) (V := strayCount all edge) mono (Reach.of_step step) back))
           lt),
        fun away => Continuity.count_lt_of_imp (stray_mono every decides (Reach.of_step step))
          (ListTests.false_of_not_true (fun h =>
            away ((reachB_iff every decides).mp (ListTests.and_left h))))
          (self_stray every decides (fun returns => away (undone x a y returns step))) (every x)⟩,
     fun x =>
       ⟨fun zero => match h : branchReturnsB all edge x with
          | true => (branchReturnsB_iff every decides).mp h
          | false => absurd (Eq.mp (congrArg (0 < ·) zero)
              (GrammarLaws.count_pos_of_mem (every x) (self_stray every decides (fun returns =>
                Bool.noConfusion (((branchReturnsB_iff every decides).mpr returns).symm.trans h)))))
              (Nat.lt_irrefl 0),
        fun returns => match hc : strayCount all edge x with
          | 0 => rfl
          | _ + 1 => match GrammarLaws.split_of_count_pos (p := strayB all edge x) (b := all)
                (Eq.mpr (congrArg (0 < ·) hc) (Nat.succ_pos _)) with
            | ⟨_, _, _, _, stray⟩ =>
              match (reachB_iff every decides).mp (ListTests.and_left stray) with
              | ⟨_, path⟩ => match closed_along undone path (Reach.refl P x) returns with
                | ⟨back, returnsZ⟩ => Bool.noConfusion ((ListTests.and_true_iff.mpr
                    ⟨(reachB_iff every decides).mpr back,
                     (branchReturnsB_iff every decides).mpr returnsZ⟩).symm.trans
                    (ListTests.not_true_iff.mp (ListTests.and_right stray)))⟩⟩⟩

/-- **Every listed determined law has a split with the zero clause**, as the case of
`zero_split_iff_no_juncture` at `Law.process T`, which has no juncture (`law_no_juncture`). The
reading never rises, is `0` exactly where the configuration returns and falls exactly where it
does not. So the existence form of `returning_split`'s last three clauses is a case of the relational split
(the bound clause is not restated). Its
reading, `strayCount`, can differ from `returnRank` (`Chain4.strays`). -/
theorem law_zero_split {T : S → S} (every : ∀ x, x ∈ all) :
    ∃ V : S → Nat, (∀ x, V (T x) ≤ V x) ∧ (∀ x, V x = 0 ↔ Law.Returns T x) ∧
      ∀ x, (V (T x) < V x ↔ ¬ Law.Returns T x) :=
  match (zero_split_iff_no_juncture (P := Law.process T) every (lawEdge_decides T)).mpr
      (fun x => law_no_juncture T x x) with
  | ⟨V, mono, strict, zero⟩ => ⟨V, fun x => mono x () (T x) rfl, zero,
      fun x => (strict x () (T x) rfl).trans
        ⟨fun away returns => away ((law_returns_iff_reach T x).mp returns),
         fun never back => never ((law_returns_iff_reach T x).mpr back)⟩⟩

end ZeroSplit

/-! ## The sharp bound on the steps to return -/

section Sharp

variable {S : Type u} [DecidableEq S]

/-- Whether `z` is reached from `x` under `T` and does not return. -/
def unreturnedFrom (T : S → S) {all : List S} (every : ∀ x, x ∈ all) (x z : S) : Bool :=
  reachB all (lawEdge T) x z && !returnsB T every z

/-- A configuration counted `m` by `returnRank` reaches at least `m` listed configurations that do
not return. -/
theorem rank_le_unreturned {T : S → S} {all : List S} (every : ∀ x, x ∈ all) :
    ∀ (m : Nat) (x : S), returnRank T every x = m → m ≤ «计» (unreturnedFrom T every x) all
  | 0, _, _ => Nat.zero_le _
  | m + 1, x, rank =>
    have outside : ¬ Law.Returns T x := fun returns => Nat.add_one_ne_zero m
      (rank.symm.trans (((returning_split every).2.2.1 x).mpr returns))
    have stepRank : returnRank T every (T x) = m := Nat.succ.inj
      ((entry_descends (dec := returnsDecided T every) ((returning_split every).1 x) outside).trans
        rank)
    have reads : ∀ {u w : S}, reachB all (lawEdge T) u w = true ↔ Reach (Law.process T) u w :=
      reachB_iff every (lawEdge_decides T)
    Nat.lt_of_le_of_lt (rank_le_unreturned every m (T x) stepRank)
      (Continuity.count_lt_of_imp
        (fun _ h => match ListTests.and_true_iff.mp h with
          | ⟨there, away⟩ => ListTests.and_true_iff.mpr
              ⟨reads.mpr ((Reach.of_step (P := Law.process T) (a := ()) rfl).trans
                (reads.mp there)), away⟩)
        (ListTests.false_of_not_true (fun h => outside
          ((law_returns_iff_reach T x).mpr (reads.mp (ListTests.and_left h)))))
        (ListTests.and_true_iff.mpr ⟨reads.mpr (Reach.refl _ x), ListTests.not_true_iff.mpr
          (ListTests.false_of_not_true (fun h => outside ((returnsB_iff every).mp h)))⟩)
        (every x))

/-- **The sharp bound on the steps to return.** Let equality be decided and every configuration
be listed. Then `returnRank T every x` is at most the number of listed configurations that are
reached from `x` and do not return. That number is at most the number of listed configurations
that do not return, which is below the list's length: a course meets a returning configuration
(`Law.enters_returning_within`). Along the steps from `x` to its first return the set shrinks
by `x` itself at each step (`Continuity.count_lt_of_imp`).
`Chain4` attains the bound at `3`. -/
theorem returnRank_bound {T : S → S} {all : List S} (every : ∀ x, x ∈ all) (x : S) :
    returnRank T every x ≤ «计» (unreturnedFrom T every x) all ∧
      «计» (unreturnedFrom T every x) all ≤ «计» (fun z => !returnsB T every z) all ∧
      «计» (fun z => !returnsB T every z) all < all.length :=
  ⟨rank_le_unreturned every _ x rfl,
   Continuity.count_le_of_imp (fun _ h => ListTests.and_right h) all,
   match Law.enters_returning_within every x with
   | ⟨k, _, returns⟩ => Nat.lt_of_lt_of_le
       (Nat.lt_add_of_pos_right (GrammarLaws.count_pos_of_mem
         (p := fun z => !(!returnsB T every z)) (every (Law.orbit T x k))
         (congrArg (fun b => !(!b)) ((returnsB_iff every).mpr returns))))
       (Nat.le_of_eq (GrammarLaws.count_add_not (fun z => !returnsB T every z) all))⟩

end Sharp

/-! ## Tests on concrete laws -/

namespace Merge3

inductive C where
  | a
  | b
  | c
  deriving DecidableEq

def next : C → C
  | .a => .a
  | .b => .a
  | .c => .c

def all : List C := [.a, .b, .c]

theorem every : ∀ x, x ∈ all
  | .a => .head _
  | .b => .tail _ (.head _)
  | .c => .tail _ (.tail _ (.head _))

/-- On `a ↦ a`, `b ↦ a`, `c ↦ c` the steps to a returning configuration are `(0, 1, 0)`. -/
theorem ranks : returnRank next every .a = 0 ∧ returnRank next every .b = 1 ∧
    returnRank next every .c = 0 := by decide

/-- The step falls exactly at `b`, the only configuration that does not return. -/
theorem falls_only_at_b :
    ¬ returnRank next every (next .a) < returnRank next every .a ∧
    returnRank next every (next .b) < returnRank next every .b ∧
    ¬ returnRank next every (next .c) < returnRank next every .c := by decide

end Merge3

namespace Cycle3

def next : Merge3.C → Merge3.C
  | .a => .b
  | .b => .c
  | .c => .a

/-- On the three-cycle every configuration returns and the reading is `0` throughout. -/
theorem ranks : returnRank next Merge3.every .a = 0 ∧ returnRank next Merge3.every .b = 0 ∧
    returnRank next Merge3.every .c = 0 := by decide

end Cycle3

namespace Chain4

inductive C where
  | s0
  | s1
  | s2
  | s3
  deriving DecidableEq

def next : C → C
  | .s0 => .s1
  | .s1 => .s2
  | .s2 => .s2
  | .s3 => .s0

def all : List C := [.s0, .s1, .s2, .s3]

theorem every : ∀ x, x ∈ all
  | .s0 => .head _
  | .s1 => .tail _ (.head _)
  | .s2 => .tail _ (.tail _ (.head _))
  | .s3 => .tail _ (.tail _ (.tail _ (.head _)))

/-- On `0 ↦ 1 ↦ 2 ↦ 2`, `3 ↦ 0` the steps to a returning configuration are `(2, 1, 0, 3)`. -/
theorem ranks : returnRank next every .s0 = 2 ∧ returnRank next every .s1 = 1 ∧
    returnRank next every .s2 = 0 ∧ returnRank next every .s3 = 3 := by decide

/-- The step falls exactly off `2`, the only configuration that returns. -/
theorem falls_off_two :
    returnRank next every (next .s0) < returnRank next every .s0 ∧
    returnRank next every (next .s1) < returnRank next every .s1 ∧
    ¬ returnRank next every (next .s2) < returnRank next every .s2 ∧
    returnRank next every (next .s3) < returnRank next every .s3 := by decide

/-- **The bound of `returnRank_bound` is attained at `3`.** The configurations reached from `3`
that do not return are `3`, `0` and `1`, all that do not return, and `returnRank` at `3` is `3`;
the list has `4`. -/
theorem bound_attained : returnRank next every .s3 = 3 ∧
    «计» (unreturnedFrom next every .s3) all = 3 ∧ «计» (fun z => !returnsB next every z) all = 3 :=
  by decide

/-- The number of configurations reached is `(3, 2, 1, 4)`: the reading of `law_split`. -/
theorem counts : reachCount all (lawEdge next) .s0 = 3 ∧ reachCount all (lawEdge next) .s1 = 2 ∧
    reachCount all (lawEdge next) .s2 = 1 ∧ reachCount all (lawEdge next) .s3 = 4 := by decide

/-- The strays are `(3, 2, 0, 4)`: the reading of `law_zero_split`, `0` only at `2`, the one
configuration that returns. It differs from `returnRank`, `(2, 1, 0, 3)`. -/
theorem strays : strayCount all (lawEdge next) .s0 = 3 ∧ strayCount all (lawEdge next) .s1 = 2 ∧
    strayCount all (lawEdge next) .s2 = 0 ∧ strayCount all (lawEdge next) .s3 = 4 := by decide

end Chain4

namespace Fork3

/-- `p ⇄ q`, `q → r`, `r → r`. -/
def edge : Merge3.C → Merge3.C → Bool
  | .a, .a => false
  | .a, .b => true
  | .a, .c => false
  | .b, .a => true
  | .b, .b => false
  | .b, .c => true
  | .c, .a => false
  | .c, .b => false
  | .c, .c => true

def process : Process Merge3.C Unit := ⟨fun x _ y => edge x y = true⟩

theorem decides (x y : Merge3.C) : edge x y = true ↔ ∃ a, process.step x a y :=
  ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩

/-- The number of configurations reached from `p`, `q`, `r` is `(3, 3, 1)`. -/
theorem counts : reachCount Merge3.all edge .a = 3 ∧ reachCount Merge3.all edge .b = 3 ∧
    reachCount Merge3.all edge .c = 1 := by decide

/-- `q` returns, through `p`. -/
theorem returns_q : Branching.Returns process .b :=
  ⟨(), .a, rfl, Reach.of_step (P := process) (s := .a) (t := .b) (a := ()) rfl⟩

/-- `r` does not lead back to `q`. -/
theorem away : ¬ Reach process .c .b := fun back =>
  absurd ((reachB_iff Merge3.every decides).mpr back) (by decide)

/-- **A configuration can return and still have a step that falls.** `q` returns (through `p`),
yet its step to `r` cannot be undone, and along it the count falls (`reach_split`). -/
theorem falls_from_returning :
    Branching.Returns process .b ∧ ¬ Reach process .c .b ∧
      reachCount Merge3.all edge .c < reachCount Merge3.all edge .b :=
  ⟨returns_q, away, ((reach_split Merge3.every decides).2.2 .b () .c rfl).mpr away⟩

/-- **No zero split on `Fork3`.** No reading falls exactly on the steps that cannot be undone and
is `0` exactly where the configuration returns: the case of `no_zero_split_of_lost` at `q`, which
is a juncture for itself. -/
theorem no_zero_split :
    ¬ ∃ V : Merge3.C → Nat, (∀ x a y, process.step x a y → (V y < V x ↔ ¬ Reach process y x)) ∧
      ∀ x, (V x = 0 ↔ Branching.Returns process x) :=
  no_zero_split_of_lost (a := ()) (y := .c) returns_q rfl away

end Fork3

namespace Join3

/-- `p ⇄ q`, `r → p`, `r → q`: the course branches at `r`. -/
def edge : Merge3.C → Merge3.C → Bool
  | .a, .a => false
  | .a, .b => true
  | .a, .c => false
  | .b, .a => true
  | .b, .b => false
  | .b, .c => false
  | .c, .a => true
  | .c, .b => true
  | .c, .c => false

def process : Process Merge3.C Unit := ⟨fun x _ y => edge x y = true⟩

theorem decides (x y : Merge3.C) : edge x y = true ↔ ∃ a, process.step x a y :=
  ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩

/-- The strays from `p`, `q`, `r` number `(0, 0, 3)`. -/
theorem strays : strayCount Merge3.all edge .a = 0 ∧ strayCount Merge3.all edge .b = 0 ∧
    strayCount Merge3.all edge .c = 3 := by decide

/-- No configuration of `Join3` is a juncture for itself. `p` and `q` step only to each other,
and `r`, which nothing steps to, does not return. -/
theorem no_juncture : ∀ x, ¬ Branching.Juncture process x x
  | .a, ⟨_, _, .a, step, _⟩ => (by decide : ¬ edge .a .a = true) step
  | .a, ⟨_, _, .b, _, away⟩ => away (Reach.of_step (P := process) (s := .b) (t := .a) (a := ()) rfl)
  | .a, ⟨_, _, .c, step, _⟩ => (by decide : ¬ edge .a .c = true) step
  | .b, ⟨_, _, .a, _, away⟩ => away (Reach.of_step (P := process) (s := .a) (t := .b) (a := ()) rfl)
  | .b, ⟨_, _, .b, step, _⟩ => (by decide : ¬ edge .b .b = true) step
  | .b, ⟨_, _, .c, step, _⟩ => (by decide : ¬ edge .b .c = true) step
  | .c, ⟨⟨_, .a, _, back⟩, _⟩ => absurd ((reachB_iff Merge3.every decides).mpr back) (by decide)
  | .c, ⟨⟨_, .b, _, back⟩, _⟩ => absurd ((reachB_iff Merge3.every decides).mpr back) (by decide)
  | .c, ⟨⟨_, .c, step, _⟩, _⟩ => (by decide : ¬ edge .c .c = true) step

/-- **A zero split on a branching process.** `Join3` branches at `r` and has no juncture for
itself, so some reading never rises, falls exactly on the steps that cannot be undone and is `0`
exactly where the configuration returns: the case of `zero_split_iff_no_juncture`. `Fork3`, with a
juncture at `q`, has none (`Fork3.no_zero_split`). -/
theorem zero_split : ∃ V : Merge3.C → Nat, (∀ x a y, process.step x a y → V y ≤ V x) ∧
    (∀ x a y, process.step x a y → (V y < V x ↔ ¬ Reach process y x)) ∧
    ∀ x, (V x = 0 ↔ Branching.Returns process x) :=
  (zero_split_iff_no_juncture Merge3.every decides).mpr no_juncture

end Join3

namespace Pred

/-- Counting down from `s` for `k` steps reaches `s - k`. -/
theorem orbit_pred (s : Nat) : ∀ k, Law.orbit Nat.pred s k = s - k
  | 0 => rfl
  | k + 1 => congrArg Nat.pred (orbit_pred s k)

/-- Under counting down, exactly `0` returns. The step from a returning configuration is level
for the reading `fun n => n` (`level_where_returns`), and `Nat.pred` is level only at `0`. -/
theorem returns_iff {x : Nat} : Law.Returns Nat.pred x ↔ x = 0 :=
  ⟨fun returns => match x, level_where_returns (T := Nat.pred) (V := fun n => n) Nat.pred_le
      returns with
     | 0, _ => rfl
     | k + 1, level => absurd level.symm (Nat.succ_ne_self k),
   fun zero => Eq.subst (motive := fun z => Law.Returns Nat.pred z) zero.symm
     (Law.returns_iff.mpr ⟨1, Nat.succ_pos 0, rfl⟩)⟩

/-- Returning under counting down, decided as being `0`. -/
@[reducible] def returnsDecided : DecidablePred (Law.Returns Nat.pred) :=
  fun x => decidable_of_iff (x = 0) (returns_iff (x := x)).symm

/-- Every course of counting down comes to `0` within its start. -/
theorem meets (s : Nat) : ∃ k, Law.Returns Nat.pred (Law.orbit Nat.pred s k) :=
  ⟨s, returns_iff.mpr ((orbit_pred s s).trans (Nat.sub_self s))⟩

/-- **A split with no list.** Counting down on `Nat`, which fixes `0`, has a reading that never
rises, is `0` exactly where the configuration returns, and falls exactly where it does not
(`split_iff_enters`). `succ_no_split` shows that counting on, on the same type, has none. -/
theorem split : ∃ V : Nat → Nat, (∀ x, V (Nat.pred x) ≤ V x) ∧
    (∀ x, V x = 0 ↔ Law.Returns Nat.pred x) ∧ ∀ x, (V (Nat.pred x) < V x ↔ ¬ Law.Returns Nat.pred x) :=
  (@split_iff_enters Nat Nat.pred returnsDecided).mp meets

end Pred

end ConleySplit

end Becoming
