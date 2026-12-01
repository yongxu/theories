I've applied every must-fix and should-fix finding for FW3 (`Becoming.AnsweredBreach`), plus the optional join and the Init helper swap. The final build is clean: `"unclean": []`, `"theorems": 44`, `"with_axioms": {}`. That took 4 of the 25 Lean runs. I edited only `/Users/ren/theories/tmp/frontier-wave1-1201/FW3/Becoming/AnsweredBreach.lean`.

## Findings and what I did

- **2a (must fix), fixed in prose.** "Neither formation answers" was false; the Lean proves only "not both". I used the reader's wording:
  - The `return_breaks_answering` docstring now says "breaks answering on at least one side: the two cannot each have answered the other, even eventually". It points to `OneSided.first_answers`.
  - The module docstring now says "at least one of them answers the other within no `d`, nor eventually … one side may answer (`OneSided`)".
- **2b (should fix), fixed in prose.** The module docstring no longer calls `zero_pardon_trap` and `strict_joint` weighted readings. It now says: "The `else 0` branch of `strict_joint` is the weighted counterpart of `strict_never_together` at `g = 0`; it is not derived here. `zero_pardon_trap` (mutual withholding persists) says more than this law gives."
- **2c (should fix), fixed in Lean.** The family premise is now the weaker "every withholding of a member is answered within `d` by some member".
  - It is a new definition, `FamilyAnswers d g S`: `∀ y t, S y → ¬ g y t → ∃ t' ∈ (t, t+d], FamilyWithholds g S t'`.
  - `family_every_window` and `family_never_returns` both take it, so they are now stronger. The proof is a one-line `every_window`.
  - The old premise (one fixed answerer per member) is now a case: `FamilyAnswers.of_answerer`.
  - The docstrings mark "the pair is the family `{a, b}`" and "a loop is the family of its formations" as readings that are not derived.
- **2d (should fix), nothing in the module.** The module never claimed the per-formation form is stronger, and its loop sentence already speaks of `b`. The claim is only in REPORT.md, listed below.
- **2e (should fix), fixed in Lean with the walls.** I used multiples of `d + 1`, written as `Multiple m t := ∃ k, t = k * m` rather than `%`, so no axioms are risked.
  - `multiples_wall d`: the event recurs within `d + 1`, occurs at 0, and has no occurrence in `(0, d]`.
  - `window_not_shorter d`: recurrence within `d + 1` does not give windows of length `d`. This covers the reader's "multiples of `d`" wall, shifted by one.
  - `eventually_no_window d`: eventual recurrence gives windows of no length.
  - The docstring now reads "persistence needs no bound (`never_settles`). The windows need it", citing these three walls.
- **2f notes:**
  - "nothing below names a law" became "the theorems on courses name no law".
  - The `d = 1` sentence on `pair_every_window` (in its docstring and the module docstring) now says the result is proved through `pair_recurs` and `every_step_of_one`.
  - `family_never_returns` now has a docstring.
  - I kept the import of `Becoming.WindowedWaiting`. It is harmless, and the new join uses that module directly.
- **Init helpers, done.** I removed `false_of_ne_true` and `ne_true_of_false` and use Init's `eq_false_of_ne_true` and `ne_true_of_eq_false` everywhere.
- **§6 optional join, taken in Lean.** I wrote it through a general pair-run lemma that both the strict pair and the `WindowedWaiting` laws use:
  - `run_answers` and `run_never_together`: in a pair run where each side withholds the step after the other withheld, the pair answers within 1 on both sides, and a step other than `(true, true)` at `t₀` means mutual giving never comes back from `t₀` on.
  - `never_restores_of_answering`: any one-step pair law `f` with `f a false = false` for both `a` never restores.
  - `bothGave_never_restores_of_answering` and `partnerGave_never_restores_of_answering` are its two cases.
  - `keeps_never_restores`: the `NeverRestores` branch of `keeps_split`, without the table detour. Its premises are `PairKeepsInclusion f` and `f true false = false`; it does not need `f true true = true`.
  - These sit beside the landed proofs, which stay, because ring direction keeps `keeps_split` from importing this module.
  - `strict_answers` and `strict_never_together` keep their names and statements; they are now proved through `run_answers` and `run_never_together`.

## Names
- **Renamed:** none.
- **Removed:** `false_of_ne_true`, `ne_true_of_false`.
- **Added:** `Multiple`, `multiples_wall`, `window_not_shorter`, `eventually_no_window`, `FamilyAnswers`, `FamilyAnswers.of_answerer`, `runCourse`, `run_answers`, `run_never_together`, `never_restores_of_answering`, `bothGave_never_restores_of_answering`, `partnerGave_never_restores_of_answering`, `keeps_never_restores`.

## Sentences the fixes make wrong

**REPORT.md:**
- **Line 65:** the build counts are now `"theorems": 44, "declarations": 57` (it says 36 and 46).
- **Line 77 (§6.2):** "neither formation answers even eventually" should read "the two do not both answer, even eventually".
- **Line 83 (§6.5):** "plausibly the weighted reading" should match the module: "the weighted counterpart …; not derived here".
- **Line 84 (§6.6):** replace with the reader's sentence: "The per-formation form is a different form: the base b of the loop withholds in every window of d·p steps (`loop_every_window`); neither form implies the other."
- **Line 30:** now matches the Lean exactly, so it is no longer wrong. Its family-premise wording also appears in §1.
- **Additions the report does not yet have:** the §6 join (`never_restores_of_answering` and the rest) and the two walls (`window_not_shorter`, `eventually_no_window`).

**Board row `_process/board/rows/FW3.md`:**
- "It would make … `PairForgiveness.strict_joint` and `zero_pardon_trap` cases" is wrong. The cases are `Pair.never_together` and `withholding_returns`, plus `bothGave_never_restores` and `partnerGave_never_restores` (and the `NeverRestores` branch of `keeps_split`), all as parallel proofs. `strict_step` is extended to whole runs. `strict_joint` and `zero_pardon_trap` are not cases.
- "A return … needs some withholding left unanswered for d steps" understates the result, as the report's §6.2 already says: on decided courses the last withholding is never answered at all.