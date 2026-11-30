All the should-fix findings (F1 to F5) are fixed in `Becoming.CascadeError`, and I also took the cheap notes F6 to F8. The build is clean after 2 Lean runs: `unclean` is empty, `with_axioms` is `{}`, and there are 55 theorems and 77 declarations (up from 53 and 75 because of two new walls). I wrote only the module file, `/Users/ren/theories/tmp/frontier-wave1-1201/FW2/Becoming/CascadeError.lean`, now 945 lines.

## Findings and what I did

- **F1 (should fix): fixed in prose.** In the header's "Where it fails", the case is now "members whose own readings are counted rather than their acts heard in turn (that is (e))". I rewrapped the paragraph.
- **F2 (should fix): fixed in prose, plus a new wall in Lean.**
  - The header (a) and the `no_fixed_member` docstring now limit the claim to "the worlds of all reading sequences (`W = Nat → Bool`, `r n w = w n`)", where `Turns.cascade_through_along` "does not apply there".
  - The `locked_wrong` docstring has the same qualifier.
  - New theorem `scripted_fixed_member : ∀ w : W, (hearing (fun _ _ => true)).ReadsOnlyActsAlong 2 w`. It is proved through `locked_wrong`. It is the reader's counter-case: when every reading is wrong, `cascade_through_along`'s premise holds at every world. The header and the `no_fixed_member` docstring cite it.
- **F3 (should fix): fixed in prose.**
  - The header now reads "At each world whose lead reaches two, it holds from that member on".
  - "This is the world-dependent position…" is replaced by "This gives, for the hearing rule, a case of the world-dependent position `ReachedCascade` lists as not derived: the premise holds from the member at which `w`'s lead reaches two. Some worlds never reach it."
- **F4 (should fix): fixed in Lean.**
  - New theorem `ge_counted_wall : heardError 1 2 2 = 188 ∧ JudgingTogether.errorMass 1 2 2 = 192 := by decide`. Its docstring says that at weights (1,2), five members of 243, hearing in turn errs less, and that at three members the two coincide.
  - The `heard_ge_counted` docstring and header (e) both cite it. The build confirms the numbers.
- **F5 (should fix): fixed in prose.** The Proverbs reading now says "the first lead of two acts fixes the course until a reading is heard as a reason."
- **F6 (note): taken.**
  - "Ties are broken to the member's own reading" became "Where the lead is under two, including a lead of one (where the Bayesian member is indifferent), it acts on its own reading".
  - "a coin for ties" became "a coin where the lead is one".
  - "this tie rule" became "this rule at a lead of one".
- **F7 (note): taken in prose.** "falls to `L`" became "tends to `L`" in the header, and the `heard_tends` docstring heading now reads "The share tends to the floor". I added no monotonicity lemma.
- **F8 (note): taken in prose.**
  - Header (b) now reads "Every weighing of the standings after `2*m` members sits on the level and the two cascade standings alone (`expect_pairs`)".
  - The `expect_pairs` docstring heading now reads "After each pair of members the weighing sits on level or cascade standings".
  - I did not prove the combinatorial even-length fact.
- **F9 and F10:** these concern the board row and the report, so they are covered in the list below. No module change.
- **Section 6 options (a general stopping-time law, a strict `heard_ge_counted` for m ≥ 2):** skipped as large.

No theorem was renamed and no statement changed. The two additions are `ge_counted_wall` and `scripted_fixed_member`.

## Last `scratch_build` lines

`"unclean": []`, `"theorems": 55`, `"declarations": 77`, `"with_axioms": {}`. Lean runs: 2.

## Record sentences the fixes make wrong

In `tmp/frontier-wave1-1201/FW2/REPORT.md`:
- **l.5:** "918 lines … 53 theorems and 75 declarations" is now 945 lines, 55 theorems and 77 declarations.
- **l.9:** "So ties go to the member's own reading" needs F6's wording: a lead under two, including a lead of one.
- **l.19:** "So `Turns.cascade_through_along` never applies either" needs "on the worlds of all reading sequences (`W = Nat → Bool`, `r n w = w n`); with constant readings it does apply (`scripted_fixed_member`)."
- **l.25:** "This is the world-dependent starting position that `ReachedCascade` lists as not derived" needs F3's wording: a case of that item for the hearing rule, from the member at which `w`'s lead reaches two, and some worlds never reach it.
- **l.36:** "(after each pair, the acts are level or in a cascade)" should say that the weighing sits on the level and cascade standings.
- **l.58:** "a tie rule broken by coin" should read "a coin where the lead is one".
- **l.93:** "which proves `ReachedCascade`'s own remark about natural choosers for this rule" needs the same all-reading-sequences qualifier.
- **The theorem list** should add `ge_counted_wall`, as the wall of `heard_ge_counted`'s `q ≤ p`, and `scripted_fixed_member`.

In `_process/board/rows/FW2.md`:
- "the cascade begins at a world-dependent member" needs F3's qualifier: in some worlds it never begins.
- The title "readings counted let it vanish" is consistent with the Lean (`heard_vs_counted`).