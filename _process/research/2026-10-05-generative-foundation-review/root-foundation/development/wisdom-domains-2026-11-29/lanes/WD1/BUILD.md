# Lane WD1-ruin-and-time: build

Module: `Becoming.RuinAndTime` (file `overlay/Becoming/RuinAndTime.lean` in this lane folder: `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/WD1-ruin-and-time/`).

Read `/Users/ren/theories/tmp/wisdom-domains-2026-11-29/BUILD-COMMON.md` first and do what it says. Your design is `scout.out` in this lane folder. The coordinator's notes on it follow.

Build all six of the design's statements: `mean`, `allIn`, `mean_max`, `typical_order`, `survives` and `kelly`.
- Keep the scout's counterexample to monotone decay, `(p,q,c,a) = (2,1,5,4)`, as a wall in the file: the above-start share rises from step three to step four. The vanishing is in the limit, not step by step.
- Add the **bet-hedging comparison** as its own named theorem. Two types face the same course of environments, type A with factors `(u,d)` and type B with `(v,z)`. Where `G(u,d) < G(v,z)`, B ends ahead of A on a share of courses tending to one, even when A's mean `p*u + q*d` is the greater. Give a concrete witness in natural numbers where A has the greater mean and the smaller geometric step, checked by `decide`.
- In the head comment, say that EV17's `SelectionHorizon` (unlanded) is the group-ending side and is not imported.
