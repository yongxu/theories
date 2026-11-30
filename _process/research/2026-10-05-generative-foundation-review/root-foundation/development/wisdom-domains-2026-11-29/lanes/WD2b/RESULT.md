**Arrow’s theorem now has a checked witness for ties.** For a finite nonempty electorate with at least three alternatives and decidable equality, suppose a rule takes every profile of decidable weak orders to a decidable weak order. If it preserves unanimous strict preferences and satisfies pairwise independence, one fixed voter prevails on every pair they rank strictly. The proof extends a coalition’s win on one divided pair to all pairs, then splits off one voter at a time. [Lean module](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ArrowAggregation.lean)

Three new theorems describe the two-voter lexicographic rule.

- `lex_view` follows the first voter’s comparison on a strict pair and the second voter’s comparison on a tied pair.
- `lex_laws` proves that the rule satisfies Pareto and pairwise independence, with the first voter decisive on strict pairs.
- `lex_tie` fixes the first ballot at complete indifference on three alternatives. Varying the second ballot realizes A above C, C above A, or a tie.

The Borda boundary now cites `borda_wall`, which proves both Pareto and failure of independence. The two majority witnesses use this module’s own rules. The kernel’s crossed-context and clone-ranking results are siblings with separate proofs. The neighbouring `JudgingTogether.majority_cycle` shows why transitive social output matters. The classical infinite-electorate counterexample requires a free ultrafilter, whose existence lies outside the zero-axiom core. The chapter and record read Arrow beside the king of Chu’s question in the *Wuzi* about who can challenge his judgment. The 兼听则明 reading belongs with `JudgingTogether`. [Chapter paragraph](HOME-draft.txt) · [Draft record](record-draft.json)

**Verification.** The first compile exposed a failed reduction in `lex_view`. Splitting on the four decidable weak comparisons closed the proof. The final queued scratch build checked 70 declarations, including 30 theorems, in 548 lines. It reports `"unclean": []` and `"with_axioms": {}`. The frozen enumeration passed. A separate check covered all 169 two-voter profiles of weak orders on three alternatives and recovered all three outcomes on the fixed tied pair. [Build output](scratch-build.json)

The coordinator deferred the `WO` and `Place` join. The remaining design question is whether shared types can preserve the decidability this proof uses. The draft record stays `open` pending the integrated core receipt at landing.
