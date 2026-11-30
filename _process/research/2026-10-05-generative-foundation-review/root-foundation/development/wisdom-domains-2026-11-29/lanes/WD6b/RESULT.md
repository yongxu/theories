# Passing on across generations

Each of *N*>0 learners independently copies the preceding best, gaining one level with weight *a* or losing one with weight *b*. The cohort falls exactly when all lose. Write *T* = (*a*+*b*)ᴺ for the cohort’s total weight, *d* = *b*ᴺ for falls, and *u* = *T*−*d* for rises. Over *G* fresh cohorts, **the learner histories ending at or above their starting level weigh exactly `endMass u d G false` out of *T*ᴳ**. At or above means rises ≥ falls. The same identity holds for the lower endpoint with `true`. [Lean proof](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PassingOn.lean)

| Theorem | What it proves |
|---|---|
| `handoff_weights`, `handoff_total` | The nonempty cohort’s two maximum-score events weigh *d* and *u*, with *u*+*d*=*T*. |
| `matching_course_total` | By induction on *G*, exactly one rise/fall sequence contributes for each listed learner history. |
| `generation_course_weight`, `learner_course_total` | Each sequence’s learner histories have its product weight by `ConditionalWeights.mass_meetsEach`. Exchanging the two finite sums preserves the weighted total of any natural-valued statistic of that sequence. |
| `learner_endpoint_mass` | Taking the endpoint indicator gives the exact learner mass on either side. `ConditionalWeights.whole_courses` gives the denominator. |
| `odd_endpoint`, `swap_counts`, `odd_endpoint_mass` | At *G*=2*k*+1 either side is reached exactly when at least *k*+1 steps point toward it. Exchanging rise and fall counts identifies each mass with the corresponding jury majority. |
| `lost_across_generations`, `kept_across_generations` | For *u*<*d* the upper learner share vanishes along odd horizons. For *d*<*u* the lower share vanishes. Both use the endpoint identity and the retained `lost_generation_courses` and `kept_generation_courses` lemmas through `jury_vanishes`. |
| `tied_across_generations` | Equal positive weights give half on either side at odd horizons by `fair_stays_half`. |
| `generations_balance`, `generations_change` | The weighted rise count is *GuT*ᴳ⁻¹ for *G*>0 and zero at *G*=0. The rise and fall moments from `Drift.expected_zeros` and `expected_ones` give signed mean change *G*(*u*−*d*)/*T* for *T*>0, linear in *G*. |
| `handoff_bias`, `lost_iff_below_threshold` | For *N*>0, reading *u*, *d* as generation weights, *u*<*d* iff *T*<2*d*. For *a*>0 this holds exactly below the first rising size, except at a tie. |

In one handoff, `best_cons` gives the maximum score, 0 or 2. For weighted score *B*, `best_balance` gives *B*+2*d*=2*T* and `best_direction` gives its comparison with *T*. For *a*>0, `rises_by_bound` and `first_rising_size` put the cutoff between 1 and *b*+1. The cutoff retains the explicit tie exception. Both endpoint bounds hold without the optional classification of all ties.

`one_learner_falls`, `tie_wall`, `no_gain_wall` and `empty_cohort` cover a loss-biased singleton, one fair learner, zero gain and no maximum. `retaining_teacher` keeps the best at least at the teacher's level. In `weaker_teacher_wall` one gain still falls short of a supplied score of three. `copied_learners` recovers the shared-draw count in `shared_error_wall` for two learners. `copied_luck_wall` keeps the upper share at 1/3 at every odd horizon when generations share a single draw. `even_tie_wall` gives both weak sides weight 3/4 after two fair steps.

All 150 handoffs, 25 empty cohorts and 135 generation grids passed. At weights (1,2) over three generations, Lean checked upper learner shares 7/27 for one learner and 425/729 for two. The first compile reached the numerical check, where `Share` equality required a direct proof. The queued rerun reports `"unclean": []` and `"with_axioms": {}` for both modules. PassingOn has 550 lines. JudgingTogether’s 389 lines are byte-identical to the WD2 source. [Build](scratch-build.json)

The draft records `odd-jury-error` as formal reuse. Whether actual cohorts have independent one-level steps remains empirical. Henrich’s Gumbel gains (2004) grow with ln *N*. Bhagavad Gītā 4.1–3 recounts a teaching lost over a long succession. The chapter also restores WD6’s self-refitting reading. [Draft record](record-draft.json) · [Chapter text](HOME-draft.txt)

**After the second independent read (FINDINGS-2.md), applied by the coordinating session:** record law 6 now says "holds exactly when" (the endpoint equivalence is an iff), with N > 0 and the endpoint mass named; laws 4, 5 and 9 merged to two sentences, and law 5 says the rise count is stated on rise/fall courses and carried by the exact transfer; `Typicality.ones`/`zeros` referenced; HOME cites `handoff_bias` and `copied_luck_wall`; the shared-error wall's n = 1 recognition said once. No Lean changed.
