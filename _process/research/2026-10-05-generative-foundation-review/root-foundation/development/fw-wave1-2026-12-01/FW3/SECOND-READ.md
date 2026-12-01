# Row FW3 (`Becoming.AnsweredBreach`): second reader's report

**Verdict.** The Lean proves candidate C1 as written, with three premises loosened, and the statements are sound. One claim in the docstrings and the report is false, and the module's own wall refutes it. That one must be fixed before landing. Four prose overstatements should be fixed. One optional join is worth taking.

I followed the brief: I read only, wrote nothing, and ran no builds or tests. The checks were line-by-line reading against the landed `Withholding.lean`, `WindowedWaiting.lean` and `PairForgiveness.lean`, plus greps. The `check_becoming.py` lists were checked with a small script.

## 1. Main theorems against their docstrings and the report

All of these are as stated, with no vacuous premises:

- **`every_window`** (101–108) and its helper `witness_behind` (84–96):
  - The kept witness `t ≤ t₀+k ∧ t₀+k < t+d` is the right one.
  - It is applied at `k+d` to get `n < t ≤ n+d`. That is correct.
  - "No premise on d" is accurate. At d = 0, `RecursWithin 0 W` together with `W t₀` is contradictory, so dropping C1's `1 ≤ d` costs nothing.
- **`never_settles`, `next_of_one`, `every_step_of_one`, `last_occurrence`:** correct. `last_occurrence` is a sound downward search from N, using `DecidablePred`.
- **`AnswersWithin` and `AnswersEventually`** (172–178): they match C1's definition, moved from Bool to Prop.
  - Under this definition, any withholding of x inside the window counts as an answer. That includes one that "answers" several withholdings at once, and one that was itself unprovoked.
  - The prose says exactly this ("x withholds at some step of the next d"), so it is not a defect.
- **The pair theorems** (`pair_every_window` 208, `pair_never_returns_of_eventually` 217, `pair_never_returns` 225, `bool_pair` 235):
  - The quantifiers are right: "every window (n, n+d] with t₀ ≤ n", and "¬ ∃ N, ∀ t ≥ N, both give".
  - The premises are not vacuous, because `pair_answers` and `strict_answers` show them met by landed courses.
  - `bool_pair` is C1 in the candidate's own Bool form, without `1 ≤ d`.
- **`return_leaves_unanswered`** (257): correct. Its conclusion `∃ t, PairWithholds t ∧ ∀ t' > t, both give` matches the docstring.
- **`carried_along`** (315), **`loop_every_window`** (332), **`carried_exactly`** (343), **`returns_every_turn`** (351): correct.
  - The bounds `[t+p, t+d·p]` follow from the `Chain.step` induction.
  - `loop_every_window` is stated for the loop's base `b` only.
- **`family_every_window`** (288): correct for its Lean premise. The module docstring describes a different premise (finding 2c).
- **`return_breaks_answering`** (273): the Lean is correct, but both its docstring and the module docstring misread it (finding 2a).

## 2. Findings

### a. Must fix before landing: "neither formation answers" is false, and refuted by the module's own wall

The Lean of `return_breaks_answering` (273–276) concludes:

```lean
¬ (AnswersEventually g a b ∧ AnswersEventually g b a)
```

That is "not both answer". It is not "neither answers". Three places say "neither":

- **Theorem docstring, 271–272:** "neither formation can have answered the other, even eventually."
- **Module docstring, 29–30:** "So neither formation answers the other within any `d`, nor eventually (`return_breaks_answering`)."
- **Report §6 item 2:** "Without decidability, neither formation answers even eventually (`return_breaks_answering`)."

The module's own wall shows these sentences false. `OneSided.first_answers` proves that the first answers the second within 1, while `OneSided.returns` proves the pair returns to giving. Even with decidability, `return_leaves_unanswered` only shows that the formation which did not withhold last fails to answer.

The report's §1 wording is correct ("the two cannot each have answered the other").

Corrected sentences:
- **Line 271:** "**A return to giving after a breach breaks answering on at least one side**: the two cannot each have answered the other, even eventually."
- **Line 29:** "So at least one of them answers the other within no `d`, nor eventually (`return_breaks_answering`); one side may answer (`OneSided`)."
- **Report §6.2:** change "neither formation answers" to "the two do not both answer".

### b. Should fix: `zero_pardon_trap` and `strict_joint` are said to be "weighted readings" or "cases"

- **Module docstring, 49–50:** "`zero_pardon_trap` and `strict_joint` are the weighted readings of it at `g = 0`."
- **Board row:** "It would make … `PairForgiveness.strict_joint` and `zero_pardon_trap` cases for their laws."

`zero_pardon_trap` (PairForgiveness 267) says `step DD r.1 r.2 = DD`: from mutual withholding, mutual withholding persists. That is more than C1 gives, so it is not a reading of `strict_never_together`. Only the `else 0` branch of `strict_joint` (221) is the weighted counterpart, and that join through the masses was not done. The report's §6.5 already says this correctly, but the module docstring and the row do not.

Corrected sentence: "The `else 0` branch of `strict_joint` is the weighted counterpart of `strict_never_together` at `g = 0`; it is not derived here. `zero_pardon_trap` (mutual withholding persists) says more than this law gives."

The row's landed clause should name only `never_together` and `withholding_returns` as cases, and `strict_step` as extended to whole runs.

### c. Should fix: the family form's premise is misstated

- **Module docstring, 32–33:** "a family of formations in which every withholding of a member is answered within `d` by some member". This is a ∀t ∃x premise.
- **Report §1:** says the same.
- **The Lean (289):** `∀ y, S y → ∃ x, S x ∧ AnswersWithin d g x y`. This is ∃x ∀t: one fixed answerer for all of y's withholdings, which is a stronger premise.

There are two possible fixes:
- **Prose:** "if every member is answered within `d` by one member of the family". The theorem's own docstring (283–284) already says this correctly.
- **Lean (better):** weaken the premise to the literal `RecursWithin d (FamilyWithholds g S)`, or to `∀ y t, S y → ¬ g y t → ∃ t' ∈ (t, t+d], FamilyWithholds g S t'`. The proof is the same one-line `every_window`, the theorem gets stronger, and the prose becomes true.

### d. Should fix: "the per-formation form is stronger"

**Report §6.6:** "The per-formation form is stronger: each formation on the loop withholds in every window of d·p steps."

There are two problems:
- **The forms are incomparable.** The family form gives some member in every window of length d. The per-formation form gives b in every window of length d·p. Neither implies the other.
- **The Lean covers b only.** `loop_every_window` proves this for the loop's base `b`, after b's own withholding. That other formations on the loop do the same follows by rotating the loop and is not in Lean.

Corrected sentence: "The per-formation form is a different form: the base b of the loop withholds in every window of d·p steps (`loop_every_window`); neither form implies the other."

### e. Should fix: necessity of the bound is implied but not proved

**Module docstring, line 17:** "the bound buys the windows, not the persistence".

Persistence without a bound is proved (`never_settles`). That the bound is needed for the windows is only argued (report §2). Two options:
- **Reword:** "persistence needs no bound (`never_settles`); the windows are proved under the bound."
- **Add the wall (cheap):** the report skipped it to avoid powers of two, but a per-d witness avoids them.
  - Let withholdings occur exactly at the multiples of `d+1`, using `t % (d+1) = 0`, which is decidable in Init.
  - Each withholding is then answered within `d+1`, so eventually, while the window `(0, d]` holds none.
  - The proof needs only `Nat.add_mod_right` and `Nat.mod_eq_of_lt`.
  - The same course with multiples of `d` gives the second missing wall: windows of length `d−1` can be empty.

### f. Notes

- **"Its `d = 1` case is `Pair.never_together`"** (206; report §3): true mathematically. In Lean, `never_together_of_answered` goes through `pair_recurs` and `every_step_of_one`, not through `pair_every_window`. The report's §6.4 correction of w-repair's "through `Pair.exactly_one`" is right: C1 does not give `exactly_one` or `echo`.
- **"The pair is the family {a, b}; a loop of waits is the family of its formations"** (286–287): both are true readings, but neither is derived in Lean. `pair_every_window` and `family_every_window` are parallel instances of `every_window`. Add "(a reading)", or derive the pair theorem from the family one.
- **"nothing below names a law"** (line 9): literally false for the `Landed` section, which names `answers` and `PairForgiveness.step`. Better: "the theorems on courses name no law."
- **Helper lemmas duplicate Init.** `false_of_ne_true` and `ne_true_of_false` (158–163) duplicate `eq_false_of_ne_true` and `ne_true_of_eq_false` in `Init/Prelude.lean` (lines 747 and 759 of the pinned toolchain). By rule 4, use those instead.
- **Redundant import.** `import Becoming.WindowedWaiting` is redundant, since `PairForgiveness` → `PairSelection` → `WindowedWaiting`. It is harmless.
- **Missing docstring.** `family_never_returns` (299) has none.
- **`strict_never_together`** (444) also follows by a two-line induction straight from `strict_step`. Routing it through C1 is still the right join, and is honestly told as an extension, not a reproof.
- **Literal reproofs.** `withholding_returns_of_answered` (377) and `never_together_of_answered` (398) restate the landed statements exactly (`Withholding.lean` 276; `WindowedWaiting.lean` 746). These are genuine derivations. Ring direction keeps the old proofs in place, so they stand as parallel proofs.

## 3. "Makes X a case" claims

| Claim | Verdict |
|---|---|
| `Withholding.withholding_returns` (d = 1 of `carried_along`) | Literally reproved, same statement |
| `WindowedWaiting.Pair.never_together` (d = 1 of the pair law) | Literally reproved, same statement |
| `PairForgiveness.strict_step` extended to runs | A new run-level theorem built on it; correctly told as an extension |
| `strict_joint`, `zero_pardon_trap` (row) | Not cases; see 2b |
| `agreement_restores_at_two` "consistent" | Noted only, correctly labelled. It could be an instance cheaply: the last withholding is at step 1 (both withhold) and is unanswered. |

## 4. The wall

`OneSided` (461–496) meets every premise of `pair_never_returns` except the one it names:
- **Breach:** first withholds at t₀ = 1.
- **`ab`:** the first answers the second within 1 (`first_answers`).
- **`ba` fails:** `second_never_answers`, even eventually.
- **The conclusion fails:** the pair gives together from step 2 on (`returns`).

`decide` is used only on `¬ 2 ≤ 0` and `¬ 2 ≤ 1`. There is no `omega`, `Classical`, `sorry`, `native_decide` or `simp` anywhere in the file, and there are 36 theorems, matching the report.

## 5. Ring direction

The module imports `Becoming.WindowedWaiting` and `Becoming.PairForgiveness`. Neither appears in `INSTANCES` or `APPLICATIONS` in `experiments/.../becoming/check_becoming.py`, so the direction is clean.

## 6. Missed join (optional, worth taking)

C1 at d = 1 makes the landed never-restores laws of `WindowedWaiting` its cases.

For any one-step pair law `f` with `∀ a, f a false = false` (a holder withholds right after its partner withheld), the course of `pairStep f` from `oneWithheldBool` has each side answering the other within 1, with a breach at step 0. So `every_step_of_one` gives `NeverRestores f` at once.

That single lemma:
- has both `bothGave_never_restores` and `partnerGave_never_restores` as cases (`WindowedWaiting.lean` 433, 437);
- replaces the whole `NeverRestores` branch of the headline `keeps_split` (≈452). Its `tf`/`ff` cases already give `f · false = false`, so the `ft` split and the `eq_table_of` detour become unnecessary.

This is a rule-4 compression of a landed headline. Because of ring direction, `keeps_split` itself cannot import `AnsweredBreach`. So the join would be shown as a parallel corollary here, or the lemma would be placed lower down.

## 7. Files

- `/Users/ren/theories/tmp/frontier-wave1-1201/FW3/Becoming/AnsweredBreach.lean`
- `/Users/ren/theories/tmp/frontier-wave1-1201/FW3/REPORT.md`
- `/Users/ren/theories/_process/board/rows/FW3.md`
- `/Users/ren/theories/tmp/frontier-2026-12-01/w-repair.md` (§3, C1)
- `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/{Withholding,WindowedWaiting,PairForgiveness}.lean`