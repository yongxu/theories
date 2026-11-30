*Second Opus reader, read-only; written down by the coordinating session from the reader's final answer.*

The harness refused to let me write FINDINGS-2.md, so the full findings are below. **Verdict: ready after the listed fixes.** The fix is sound and complete in the Lean. One record sentence states an equivalence wrongly (finding 1); the rest are wording, citation and reference nits.

I did not run Lean or tests. I read the lane files and WD6's versions, and opened on main the modules the proofs call: Weighted, Typicality, ConditionalWeights and Drift. I recovered the pre-fix WD6b module from the fix run's log (`/Users/ren/.cache/cx/runs/20261130-033313-73816/events.jsonl`) to compare statements.

## What checks out

**(1) `learner_endpoint_mass` (:333).**
- It states that `learnerEndpointShare a b (n+1) G fall` equals `⟨endMass (riseWeight a b (n+1)) (b^(n+1)) G fall, T a b (n+1) ^ G⟩`. That is an exact equality of part and whole, for both sides and every G.
- N > 0 is built in as n+1, and there are no other premises. That premise matters: at N = 0 an empty cohort reads as a rise, so for G ≥ 1 the part is 1 while `endMass 0 1 G false` is 0.
- The learner model is the one-handoff model iterated:
  - A history is G cohorts, each any Bool list of length N.
  - Its weight is `independentWeight (fun c => weight a b c.2) []`. That is a product within and across cohorts that ignores the state, so learners are independent within a cohort and across generations.
  - Each cohort's step is read by `matchesHandoff`, where a fall means all learners lose (`best_cons`).
  - "Copying the previous best" is carried by steps measured from the teacher. No Lean object tracks the level, and "at or above" is defined as falls ≤ rises. The REPORT, the head comment (:22–23) and record law 6 all say so.
- The proof chain holds:
  - `matching_course_total` shows exactly one pattern matches each history.
  - `generation_course_weight` gives that pattern's weight through `mass_meetsEach`.
  - `learner_course_total` swaps the two sums with `total_swap`.
  - The denominator comes from `whole_courses` and `whole_typical`.
- The `rfl` examples (:543–547) compute raw learner histories directly, not through the theorem, so they check it independently: 7/27, 425/729, 304/729, 3/4 and 1/1.

**(2) Lost and kept.**
- `lost_across_generations` (:433) and `kept_across_generations` (:445) now bound `learnerEndpointShare`: for every M and all k ≥ K, M × part < whole. The premises are u < d and d < u respectively, and the directions are right.
- Each body names `learner_endpoint_mass` and the retained lemma. `lost_generation_courses` calls `JudgingTogether.jury_vanishes d u M loss` (:420), and `kept_generation_courses` calls `jury_vanishes u d M rise` (:425). So the call is present by proof term, through the lemma, as the REPORT says.
- The retained lemmas carry the pre-fix statements word for word.

**(3) `generations_change` (:251).**
- It is a cross-multiplied identity in natural numbers, not a pair (`Share`) and not an integer: (u+d)·R + G·d·(u+d)^G = (u+d)·F + G·u·(u+d)^G, with R and F the weighted rise and fall counts. It is proved from `Drift.expected_zeros` and `Drift.expected_ones`, both named in the body.
- Dividing gives a mean change of G(u−d)/(u+d) when u+d > 0. Every telling says "linear in G", never "grows".

**(4) First findings 1–11.** All applied except the "by recognition" part of finding 4 (finding 5 below).
- **1:** the learner endpoint mass is proved, and lost and kept go through it.
- **2:** the fall count is added through `expected_ones`, worded as "linear in G".
- **3:** record law 9 and the REPORT row now say "for 0 < N, reading u and d as generation weights".
- **4:** partly. The head comment says "can keep", but the recognition remark is missing.
- **5:** the Gītā and Henrich sentences are worded as readings, and "also appears" is gone.
- **6:** "can be read with Henrich", and "the bias is toward a fall".
- **7:** HOME now defines the size it refers to.
- **8:** WD6's self-refitting sentence is restored word for word.
- **9:** the one-handoff walls are back in the head comment.
- **10:** `odd-jury-error` is listed as a formal-reuse dependency.
- **11:** the definitions are referenced, and law 4 says "every positive cohort size N".

**(5) Old theorems.**
- Every WD6 declaration keeps its name and statement; I compared them by script.
- Against the pre-fix WD6b, only `lost_across_generations` and `kept_across_generations` changed, as FIX.md directed. No file outside the lane cites the old names.
- `JudgingTogether.lean` is byte-identical to WD2's.
- The scratch build's PassingOn.lean is byte-identical to the overlay, and `build.json` is newer than the last edit.
- All reference hashes match the overlay or main.

**(6) Record shape and readings.**
- All caps pass: the statement is 296 of 300 characters with no Lean names, and `does_not_show` has 8 items.
- Every dependency id exists except `odd-jury-error`, which is WD2's draft.
- The Henrich and Gītā sentences are worded as readings in HOME:7, the record's correspondence and REPORT:23. They say the model takes one-level steps while Henrich's Gumbel gains grow with ln N.

## Findings

1. **Imprecise (record.json `laws[6]`).**
   - "Each side requires and suffices for at least k+1 steps toward it" states the same direction twice. "Requires" and "suffices for" both mean A → B, but `odd_endpoint` is an "if and only if".
   - **Fix:** "each side holds exactly when at least k+1 steps point toward it". Also define "upper endpoint mass" there and add "for N > 0".
2. **Nit (PassingOn.lean:23, record statement, `laws[5]`).**
   - The rise count and the signed change are stated on rise/fall courses. Their learner-history form follows from `learner_course_total` with F := zeros and F := ones, but it is not stated.
   - **Fix:** add a short corollary, or word it as "on rise/fall courses, carried to learner histories by the exact transfer". Law 5 could also say "as a cross-multiplied identity in naturals".
3. **Nit (HOME.md:5).**
   - "From there…" joins `first_rising_size`, `handoff_bias` and `kept_across_generations`, but cites only the first and last.
   - **Fix:** cite `PassingOn.handoff_bias`.
4. **Nit (HOME.md:5, third column; HOME.md:7).**
   - The boundary column omits `copied_luck_wall`: one draw shared across generations keeps the disfavoured side at 1/3. That is the premise the vanishing most needs.
   - **Fix:** add it. Also "**Reading.** Read with…" repeats itself; write "**Reading.** With Henrich (2004): …".
5. **Nit (REPORT.md:19, record `does_not_show[3]`).**
   - `shared_error_wall` is proved `by decide` and never calls `copied_learners`. The first reader asked for this to be said once.
   - **Fix:** say that the n = 1 case matches it by recognition.
6. **Nit (record `laws[4]`, `laws[6]`, `laws[9]`).**
   - Each has three sentences, so the lint will warn.
   - **Fix:** merge each into two. In law 4, "preserves its weighted total" would be clearer as "has the same weighted total on learner histories as on rise/fall courses".
7. **Nit (record `references[2]`).**
   - `Typicality.ones` and `Typicality.zeros` appear in the statements but are not listed.
   - **Fix:** add them.
8. **Nit (REPORT.md:19).**
   - "keeps the best at least level" is missing words.
   - **Fix:** "at least at the teacher's level".
9. **Note.** `odd-jury-error` has to land in the same batch as WD2, or the record check fails. The names `lost_across_generations` and `kept_across_generations` now carry the learner-history form; the generation-course form is under `*_generation_courses`.