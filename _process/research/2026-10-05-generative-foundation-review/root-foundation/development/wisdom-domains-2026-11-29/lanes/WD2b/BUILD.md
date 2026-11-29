# Lane WD2b-arrow: build

Module: `Becoming.ArrowAggregation` (file `overlay/Becoming/ArrowAggregation.lean` in this lane folder: `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/WD2b-arrow/`).

Read `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/BUILD-COMMON.md` first and do what it says. Your design is `../WD2-judging-together/scout.out` in this lane folder. The coordinator's notes on it follow.

Arrow's theorem for at least three alternatives and finitely many voters, in the core (`Init` only, 0 axioms, decidable weak orders as the design sketches in `../WD2-judging-together/scout.out`, section "Arrow and walls").
- Statement: Pareto and independence of irrelevant alternatives imply a dictator.
- Walls, each a concrete witness: two alternatives admit majority; ballots restricted to `ABC/BAC` admit majority; constant indifference drops Pareto; Borda drops IIA; a dictatorship satisfies both.
- Choose the proof route that is shortest in a constructive setting: the decisive-coalition route (contraction to one voter) or Geanakoplos's pivotal-voter route. Report which you chose and why.
- Say in the head comment how it sits beside `Becoming.Kernel.Enriched.total_refutes_crossed_relations`, `monotone_scalar_collapse` and `monotone_aggregator_clone_dominates`: siblings, or a case by proof. If one of them shortens the proof, call it.
- Budget about 450–750 lines. If the constructive proof needs funext or choice in a way you cannot avoid, stop and report exactly where.
