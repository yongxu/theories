**WD6 fix complete.** At gain weight 1 and loss weight 2, one learner’s expected score is below the teacher’s. With two independent learners, their best gains on weight 5 of 9 and loses on weight 4 of 9, so its expected score is 10/9 against the teacher’s 1. Repeating one draw loses on weight 2 of 3. [Lean module](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PassingOn.lean)

The three main theorems now include size zero. For natural gain and loss weights `a,b`, let `B` be the sum of the best scores under product weights and `T = (a+b)^N` their total weight. An empty cohort has no best learner. Its default score gives `B = 0` and `T = 1`.

| Theorem | What Lean proves |
|---|---|
| `best_balance` | At every size, `B + 2bᴺ = 2T`. |
| `best_direction` | Comparing `B` with `T` gives the same ordering as comparing `T` with `2bᴺ`, including ties. |
| `first_rising_size` | If `a > 0`, some `1 ≤ k ≤ b+1` satisfies `k ≤ N ↔ T < B` for every size. |
| `best_cons` | On a nonempty course the best scores 0 if all lose and 2 otherwise. |
| `rises_by_bound` | If `a > 0`, total weight at size `b+1` exceeds twice the all-loss weight. |
| `one_learner_falls` | If `a < b`, one learner has `B < T`. |
| `tie_wall` | One learner ties at unit weights. |
| `no_gain_wall` | At weights (0,1), `B = 0` at every size. |
| `empty_cohort` | The empty list has no maximum learner score. |
| `shared_error_wall` | At (1,2) the independent pair has `B = 10`, `T = 9`. The repeated draw loses on weight 2 of 3. |
| `retaining_teacher` | Keeping the teacher among the candidates gives a best score of at least 1 on every course. |
| `weaker_teacher_wall` | A single gain scores 2, below the supplied score 3. |

The balance reuses `Drift.lost_weight` and `Typicality.total_weight` through `total_add`, `total_mul` and `total_congr`. The cutoff uses `FreeEnergyCounting.bernoulli`, `self_pow_pos`, `Clear.first_of_true`, `Clear.false_before` and `Clear.not_both`. The open draft record links their source. The chapter recognizes full self-refitting through the existing drift results and places recovery by mutation outside their scope. [Draft record](record-draft.json) · [Chapter text](HOME-draft.txt)

The queued build reports `"unclean": []` and `"with_axioms": {}` for all 15 declarations in the 149-line module. All 150 frozen comparisons passed and are retained in Lean. The fixture also checks the empty cohort for arbitrary weights. [Build JSON](scratch-build.json) · [Lean checks](PassingOnChecks.lean.txt)

The lane-only fix leaves two edits for landing. The workboard should say that below the cutoff the expected best can tie or fall after one handoff. Henrich (2004) is a reading whose Gumbel gain grows with ln *N*. Here the gain is capped at one level. Link PL’s `SurvivingDraws.mass_all` and `copied_does_not_decay` once they reach main. Whether actual learners’ copying errors have product weights remains an empirical question.
