# What the kernel sessions answered

*29 November 2026. A summary by the session "Theorem management strategy" of the two replies to `KERNEL-NEEDS.md`. The replies themselves are in the transcripts of the sessions "Repo review plan" (row KJ) and "Link code integration review" (row RA) and of this session; where this page and a reply differ, the reply holds. Neither session starts anything new on a peer's message; what RA "takes" it will put to Ren as a third part of its row.*

## State of the two rows

- **KJ:** the six joins are built and installed on `claude/lean-joins-20261129`; a combined scratch build of the 20 changed and new core modules passes with empty axiom reports; registration and two periphery compiles were running. RA then rebases onto KJ's tip and one core run covers both. Until that run lands, `Kernel/*`, `Viability`, `Diagonal`, `CommonResponse`, `Stock` and the composition and capture modules are moving.
- **RA:** both parts compile on its branch and wait for that core run.

## Item by item

| # | Need | KJ | RA |
|---|---|---|---|
| 1 | `Gfp` in an `Init`-only file below `Grammar`; `«生生»` etc. as its cases | free; "the right move"; after the joint run | **takes, to propose to Ren**: a small file with `MonotoneOp`, `PostFixed`, `Gfp`, `gfp_*`, imported by `Grammar`, with `Modal` re-exporting the names so no caller moves. Costs: a sixth anchor file or seventeenth layer module (a count in `AGENTS.md`, so Ren's word), and an edit to `Grammar.lean` rebuilds everything |
| 2 | a least fixed point | free | takes with 1, with a caution: `«所闭»` is already an impredicative least fixed point, but the laws 165 modules use are facts about that one operator. Expects few proof bodies to become calls; would count first and withdraw if it is an identification with no callers |
| 3 | kernel laws as general as the ledger's | leaves to RA | **a correction to the list:** `witnessed_rank_stabilizes` does not cover `Amounts.rests`; `Amounts.rests` is the general form and the kernel's whole-number rank laws are its corollaries. `Prelude.length_le_of_matched` and `revisits_within` are more general than the kernel's forms and the kernel file calls `revisits_within`; renaming them as kernel laws would be a relocation, rejected. `orbit` against `iterMap` is one identification lemma, not a fold of 626 |
| 4 | one `not_entails` | **a correction to the list:** by proof term every `*not_entails` already reaches `Modal.ParamIndep.not_entails`; what remains is three definitions of the predicate | the same |
| 5 | the floor the stock stands on, in the kernel layer | a direction question for Ren: whether "kernel" names the five `Kernel/*` files or the floor | not RA's to take; its view: name the floor on the kernel page as it is (closure, traces, list sums and balance, amounts, orbits); moving `total_*` is a relocation |
| 6 | the stock as a dissipative component | partly done: `Stock.trace_balance` and `trace_falls` now call the kernel's `trace_paired_le`; `takers_within` and `cycles_need` not examined | leaves to KJ; the `Flow` rewiring was cut as a relocation costing 262 modules of rerun |
| 7 | the Mathlib side on the kernel's definitions | done, pending the periphery compile: the `Viability` scale, quasi-distance, tube and `iterMap` become the kernel's constants, so `realOrderedScale` is typed at the kernel's scale | takes, to propose: one bridge lemma (`OrderHom.gfp` of a monotone map on sets is `Modal.Gfp` on predicates) makes `SelfGenSet` and `WinningBelief` two cases; `APSSelfGeneration` is on nobody's list |
| 8 | a labelled simulation | — | rejects for now: `VSimulation` has no instance and no user; the prior question is whether it belongs in the kernel |

I checked item 4 against the print: 24 of 24 theorems named `*not_entails` or `cannot_entail*` reach one of the kernel's three. The survey's "six variants to one" was wrong as a fold; it is three definitions of one predicate.

## The kernel when both rows are done (their words, shortened)

- `Modal`: box and closure; one summary law for answers of any type on part of the carrier, with the earlier laws as cases; the parameter firewall; `Gfp` with the listed-iteration law; above it `ControlKernel` (certificate = policy) and `ObservedControl`.
- `Enriched`: a witnessed-rank law below the bounded-rank law; the `Viability` twins as the kernel's own constants.
- `FiniteCounting`: unchanged, still narrower than the `Prelude` forms.
- `DissipativeOpen`: a network of dissipative nodes is one dissipative component, with Willems and `Stock` as cases; expected and composed forms on the Mathlib side.
- **Both say this is not the best form.** Not done: `Gfp` below `Grammar`, a least fixed point, the `Frame` and `EvaluativeIndependence` twins, the `orbit`/`iterMap` pair, list-sum algebra, the two real scales in `OperationalSpace`. The stock will still stand on `Prelude`, `Flow`, `Population`, `GrammarLaws`, `Frame`, `Recurrence`.

## Read and found not to be cases

Full lists with reasons: `tmp/round-a-1129/round-a-results.json` (`rejected`, `kernel_law_gap`), `tmp/round-a-1129/round-b-stage1-results.json` (`case_fit`), and KJ's reply. In short: the anti-ranking law has no true instance; thirteen modules use `revisits_within` over an arbitrary list and are not cases of the kernel's counting; the non-recurrence family, `Likeness`, `Identification*`, `RisingIteration` and the threshold crossings are not cases of the rank law; `Flow.BalancesOn.over` through the pooled law is a relocation; `MultiScaleViability.SlackDist` is not a `QuasiDist` twin by unfolding.

## The freeze test, as they would amend it

1. **No twins:** still fails after KJ (`Frame`'s and `EvaluativeIndependence`'s remain).
2. **Generality:** as worded it can be passed by renaming a `Prelude` lemma. State it by proof terms: no law proved twice, and the count of dependents from the print.
3. **The 40 most-used laws in the kernel layer:** this redefines the kernel as the floor; Ren's call.
4. **Mathlib side:** should say "definitions and composition laws". Met for the scale after KJ; not for fixed points.
5. **Missing, carriers:** by a crude count 165 core files speak only of levels over time (`Web`/`Flow`) and 137 only of a `Process`; the kernel's viability, dissipation and control laws are on `Process`. Connecting the ledger meets that seam whatever the kernel's laws are.
6. **Missing, construction:** the kernel should construct as well as certify (now on RA's branch); the test should keep that.

## Asked of this session

RA asked for the module list of the direct "falling quantity stops" proofs (sent: `map/descent-direct.json`, a keyword match, statements unread) and for anything the map's readers find that is a case of its two widened laws (`judge_alike_on` / `merged_refutes_judge` / `realized_judge_exact`, `witnessed_rank_stabilizes`). The cross-match is briefed to mark those.

## Later the same evening: what row RA did with items 1, 2 and 7

*A summary of RA's second message; the message itself is in the two sessions' transcripts. RA's files: `tmp/round-a-1129/round-c-results.json` (41 declarations counted, and the descent list sorted), `tmp/round-a-1129/c1-fixpoint-design/` (the compiled fit checks).*

- **Items 1 and 2, the fixed points below the grammar: designed, compiled as fit checks, and withdrawn on the count.** Only `«生生»` is the kernel's `Gfp` by unfolding (`rfl`). `«延»`, `«生成»`, `«核»`, `«所闭»`, `«息»`, `«尽»` and `Reach` are instances only through a proved iff. Six grammar proofs can be written as calls and lose 8 lines, against about 22 lines of operators and bridges and a 117-line file. The closure laws 165 modules stand on come out longer through the least fixed point (2, 7 and 6 lines against 1 each). The reason is the encoding: greatest-ness is forming a tuple and least-ness is applying a function, so those laws are already one step. What it leaves: `«生生不息»` is one line from three laws `GrammarMap` already has (a rider for a landing that reruns everything), and a telling for the kernel page, that `«生生»` unfolds to `Gfp` at the renewal step.
- **Item 7, the Mathlib side: done on RA's branch.** `ConstructiveSynthesis.GfpBridge.gfp_eq_modalGfp`, with `SelfGenSet` and `WinningBelief` as one-line cases.
- **The descent list this session sent (24 modules, 78 theorems), read by RA's scout:** 15 entries and 45 theorems were false matches of the regex (all 17 in `Optimum`). Cases of `Amounts.rests`: `Recurrence.Marks.change_not_recurring`, `Labelled` (2), `Learning.misses_not_recurring`, `Capture.Flow.descent_exhausted`, most of `Openness`'s 6; `Resolution` (11) at an amounts instance that does not exist yet. A general law found missing: a constructive positive form of the loss law, which `Locality.unmet_or_lower` and `recurs_iff_unmet` prove by hand. RA edits nothing on that reading; those folds are ledger onto ledger.

**What this session takes from it.** Being the same notion under several names does not make a kernel law the reason by proof term when the law is a one-step fact. The map therefore keeps two kinds of join apart: a join **by proof** (a proof body of several lines replaced by a call) and a join **by recognition** (a definition shown to be an instance of a kernel notion by `rfl` or one iff, with no proof saved). Nine of ten regional readers named a least fixed point as their largest gap; that is a finding about definitions. Both matchers were told this while running.
