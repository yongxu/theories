For independent judges with common natural weights `p` for correct and `q` for wrong on one binary question, adding two judges to an odd jury strictly lowers its error share when `0 < q < p`. Fair judges stay at one half at every odd size when their weights are positive. Both results follow from one balance identity valid for every ordering of the weights. [Lean proof](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/JudgingTogether.lean)

Let `n = 2k+1`, `S = p+q`, `E(k)` be majority-error mass, and `G = C(n,k)(pq)^(k+1)`. A ratio requires `S > 0`.

| Theorem | Statement |
|---|---|
| `jury_balance` | `E(k+1) + Gp = S²E(k) + Gq`. The proof counts verdict changes at the two middle tallies. |
| `jury_step` | For `q ≤ p`, the balance gives `E(k+1) + G(p−q) = S²E(k)`. |
| `binom_pos`, `jury_improves` | `C(n,i) > 0` for `i ≤ n`. Thus for `0 < q < p`, the gain is positive and `E(k+1) < S²E(k)`. |
| `fair_stays_half` | `E(k) = p(2p)^(2k)` when `q = p`. |
| `jury_share`, `jury_vs_one` | Majority error has share `⟨E(k), S^n⟩`. For `q ≤ p`, `E(k) ≤ qS^(2k)`. |
| `jury_tail`, `jury_vanishes` | For `q ≤ p`, `E(k) ≤ 2q(4pq)^k`. For `q < p` and each natural `M`, eventually `M E(k) < S^n` at every larger size. |
| `tally_step`, `tally_indicator` | Extending a course replaces a tally summand `f(i)` by `f(i+1)+f(i)`. Exactly `C(n,i)` courses contain `i` occurrences of a chosen bit. |
| `tail_step`, `tail_cut` | Threshold mass satisfies `T(n+1,j+1)=qT(n,j)+pT(n,j+1)`. Lowering the threshold from `a+1` to `a` at length `a+b` adds `C(a+b,a)q^a p^b`. |
| `copied_acts`, `maj_copies`, `copy_share` | Copying repeats the first report. Every nonempty repetition has that report as its majority and preserves its share on any weighted list of worlds. |
| `mixture_wall` | At `(p,q)=(2,1)`, three independent judges err on 7/27, three copies on 9/27, and their equal mixture on 16/54. Each judge in that mixture errs on 18/54. |
| `tail_bound_fails`, `competence_and_tie_walls` | Three fair unit-weight votes err on 4/8. At `(0,1)` three judges exceed the tail bound, 1 > 0. At `(1,2)` error rises from 2/3 to 20/27. At `(2,1)` two judges counting ties wrong err on 5/9, three on 7/27 and five on 51/243. |
| `majority_cycle` | The rankings ABC, BCA, CAB give A over B, B over C and C over A by strict majority, violating transitivity. |

The count uses `Typicality.total_extend`, `weight_pow` and Pascal recursion. The tail calls `Typicality.concentrated`, and convergence uses `powers_outgrow`, `ReadInTime.powers_eq_pow` and `Loops.pow_mul_nat`. The share proofs use `ConditionalWeights.mass_eq_total`, `whole_typical`, `mass_congr` and the replication lemmas in `GrammarLaws`.

The queued build checked 389 lines, 20 theorems and 30 declarations. It returned `"unclean": []` and `"with_axioms": {}`. The frozen enumeration passed 105 triples. A separate count checked the balance on 180 triples across both weight orderings. [Build output](scratch-build.json)

The chapter and open draft record read 兼听则明，偏信则暗 alongside 吳子·圖國 (BI1-S-WZ.txt:11). A ruler weighing challenges from advisers goes beyond counting votes. Whether an actual panel’s errors have product weights remains empirical. [Chapter paragraph](HOME-draft.txt) · [Draft record](record-draft.json)

For the coordinator’s shared row, strict gain requires `0 < q < p` and convergence requires `q < p`. The three-judge correspondence with `CorrectionPopulation.independent_error_formula` is by recognition. The coordinator deferred expressing independent reports through `Turns` and generalizing `copy_share` to cover PL’s `SurvivingDraws.copied_does_not_decay`.
