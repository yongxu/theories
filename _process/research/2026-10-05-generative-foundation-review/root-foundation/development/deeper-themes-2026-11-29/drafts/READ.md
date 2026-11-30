# Row DT drafts: independent read

Read against `36cf73fab`. The 46 added laws name real declarations at their premises. Fixes, most serious first:

1. **`a-response-common-over-a-reading` needs a revision that is not drafted.**
   - Its GuardHorizon.lean reference still binds `GuardHorizon.uniform_policy_iff_common`, which the payload moved to Keeping.lean.
   - Its `does_not_show[1]` says choice "cannot be dropped is shown for plans (Viability.plans_iff_choice), not for this rule". `common_to_rule_iff_choice` now shows it for this rule, and the payload's 03 sentence says so.
   - Delete that item. Move when-to-inquire's law 9 (`common_to_rule_iff_choice`) here as a new law, in the same words. Its proof calls this record's `«静之共应当且仅当遍»` and `uniform_policy_iff_common`.
   - Drop when-to-inquire's added `does_not_show` on `ungiven_reading_not_uniform`. It is already law 6 here.

2. **`when-to-inquire-and-when-to-respond` rewrites an existing law and drops its Chinese.**
   - Restore law 0 verbatim from main, `en` and `zh`: "A choice of good moves made from a reading of the configurations always gives each reading one move good at every configuration giving it, with no premise; …". Propose the Fin k precision separately, with Chinese.
   - The replaced dosing scope sentence and both extended records' `validation_scope` lose `zh`. Mark these owed.
   - history[6] "in both languages" → "in English; its Chinese is owed".

3. **A missing dependency.** The holding proofs call `HeldForReading.after_le_after`, `after_eq_after_iff` and `cell_policy_iff`.
   - Move `what-holding-for-a-reading-is-worth` from `related` to `dependencies` (formal-reuse). Output: "An open rule totals at most a policy best at each listed candidate, equal exactly when they tie on positive-weight candidates; with choice over cells, a tying cell rule exists where each cell admits one."
   - Remove its witnesses `choose_go_ties` and `choose_off_ties` from this record.

4. **Overtaken sentences outside the drafts.**
   - `eventual-widening` statement: "生生's second order stays open." → "Comparing courses by keeping widening gives a second order; when its priority is warranted stays open."
   - Its `does_not_show[0]`: "It stays open, and the study names what a next attempt needs." → "Comparing courses by keeping widening gives one; when its priority is warranted stays open."
   - `what-keeping-widening-needs` `does_not_show[0]`: "so the second-order direction of widening stays open" → "; comparing-courses-by-keeping-widening compares two".
   - 08-METHOD#known-results repeats the clause HOMES replaces in 07: "a finite family whose kept widening goes on is fed from beyond" → "a finite family without repetition that carries the opening has, under the first law, net gifts from the rest or an open boundary arbitrarily late".

5. **`renewal-from-an-opening` `does_not_show[1]` omits the non-implication.**
   - Replace: "Fresh kinds can arise arbitrarily late while the possible does not keep widening: when admissions are lost, when every kind is possible from the start (no finite snapshot cover), or when only kind zero is admitted (arisings not admitted)."
   - Add, witness `five_cases`: "With one kind the possible keeps widening while no kind arises outside [0]; realization fails."

6. **Near-definitional, as the page says.** Append "Near-definitional: keeping status first, then eventual widening." to comparing-courses law 0 and to the first sentence of HOMES §9.

7. **`what-does-not-end-holds-room` → `bounded-census-keeps-pace`.** `length_le_of_sub` is a utility, not one of its laws. The join is `Web.Census` (law 4).
   - Detail → "The room bound is stated on Web.Census, that record's exact census."
   - Output → "Web.Census lists exactly the active formations at each time, each once."

8. **HOMES §1.** Cite `LocatingKindChange.locating_splits_iff_markov` and `Law.firstOfKind_opening` in their sentences.

9. **HOMES 07#r-eventual-widening, second replacement.** "What carries an opening is a separate question (`[below](#r-what-keeping-widening-needs)`)." → "What one opening requires of its carrier is stated `[below](#r-counted-levels-that-carry-an-opening)`."

10. **`how-much-of-a-fresh-reading-keeps-a-margin` law 2.** "With positive denominators," → "On a course with step bound d, with positive initial denominator and weight sums,".

11. **Family.** `when-an-older-reading-helps` is F01; its siblings are F11. Set it to F11.

**Correct as drafted.** Every wall and withdrawal the page names is in `does_not_show`. feedback-and-reach keeps its ten laws. Every anchor and "Current" passage exists, and the eight replacements are true.

**Verdict: install after fixes: 1, 2, 3 (needed); 4, 5 (overtaken or incomplete sentences); 6–11 (wording).**
