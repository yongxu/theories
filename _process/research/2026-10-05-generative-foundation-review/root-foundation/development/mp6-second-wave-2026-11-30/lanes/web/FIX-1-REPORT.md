# MP6 web — fix pass 1

All eleven review items are addressed. The guarded build passed with **43 theorems, 57 declarations, and zero reported axioms**. The three declarations used by the tree lane, `target_bound`, `OneLink`, and `exactly`, are byte-identical to the reviewed version.

Write `D = p + q`, `r = Δ * p`, `S = srcs.length`, and `μ` for mass on the length-`N` courses with weights `p, q`. The **source premises** are `OneLink ups`, out-lists covering every in-link, out-list lengths at most `Δ`, and a list `srcs` containing every start.

1. **Header premises.** The fixed-target estimate now explicitly assumes `OneLink ups` and in-degree at most `Δ`. The summed first-arrival estimate names all four source premises and `Distinct all`. The finite-time estimate repeats those premises and adds `c + r = D`.
2. **Path obstruction.** The header and lane report mark the path objection to a positive distance-uniform floor above `1/Δ` as an argument outside the module’s proofs.
3. **One-position cylinder.** The docstring and lane report now say that, for all natural `p, q`, the instance of `cylinder_eq` at `N = 1` and positions `[0]` is `Correlation.mass_entry_zero` multiplied on both sides by `p + q`. The connection is by statement. No proof in this module calls the stock law.
4. **First-moment swap.** The docstring identifies `first_moment` as the general form of the swap in `VotedElimination.survivors_first_moment` for independent draws. The general proof counts indicators, exchanges the sums with `total_swap` from `Flow`, and applies `mass_eq_total`. Neither theorem calls the other.
5. **Kept-chain equality.** The docstring now gives the full value. If every listed chain has `n` distinct positions below `N`, the weighted count of kept chains, counting each listed occurrence, times `D^n` equals `cs.length * p^n * D^N`.
6. **New — `exists_exactly_of_sourceEvent`.** For arbitrary out-lists and candidate starts, a true source event at `n` implies that some formation first arrives at `n`. The forward proof of `sourceEvent_iff` and the proof of `source_bound` call this lemma. The converse in the iff uses coverage and inclusion of every start.
7. **Changed — `connected_total_bound`.** Under the source premises, `Distinct all`, completeness of `all`, and `c + r = D`, the event `reached ups w s₀ all.length b = true` holds exactly when a kept chain of some finite length reaches `b`, and `c * Σ_b μ(reached at all.length) ≤ S * D * D^N` over `all`. The characterization calls `WebEnsembles.kept_connected` directly.
8. **Positive gap.** The `reached_total_bound` docstring explains that under `c + r = D`, the coefficient on reached mass is positive exactly when `r < D`. At `c = 0`, the conclusion is `0 ≤ S * D * D^N`.
9. **Changed — `shell_mass_le`.** Under the source premises and `Distinct all`, the sum over `all` of first-arrival masses at `n`, times `D^n`, is at most `S * r^n * D^N`. Its right-hand side now matches `source_bound` in factor order and grouping.
10. **Indexed shortest-chain facts.** The lists run from endpoint to start. Neither new lemma needs `OneLink`.

    - **New — `chain_vertex_at`.** For a `Shortest` chain of length `n` and `j ≤ n`, vertex offset `j` contains a formation first reached at distance `n − j`.
    - **New — `chain_link_at`.** For a `Shortest` chain of length `n` and `j < n`, position offset `j` contains a kept position labeling a listed link from vertex offset `j + 1` to vertex offset `j`.

11. **Docstring coverage.** All 57 named declarations have docstrings, including the definitions, abbreviations, inductive chain witness, and every theorem. The lane report’s theorem inventory includes all 43 theorems.

**Last build.** The focused guarded runner exited 0 with empty stderr, `unclean: []`, and `with_axioms: {}`. [Build verdict](build.json)

**SHA-256** `0df3a5a4414592692dc80b52cdeeb3a211fb332969cacb2297668af583fc7507`. [WebSubcritical.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/WebSubcritical.lean)
