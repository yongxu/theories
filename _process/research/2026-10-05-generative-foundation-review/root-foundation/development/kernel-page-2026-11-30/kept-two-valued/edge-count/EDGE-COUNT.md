# Where the November kernel laws stand against the root's edge

*30 November 2026, scratch, at Ren's word "Yes, count them". Nothing built into the package, no board claim. This is the version after an independent read (Opus, read-only) of the first draft, which found three faults, all taken: the first draft counted reach to any grammar constant where the record's rule asks for a grammar law; it said nothing uses the bridges, which is false outside the kernel files; and its prints came from the tree before train TR-30N landed. The rerun on main `e4b8fa24aa` and this rewrite have had no second read.*

## The question

[Chapter 08 §7](../../../../../../../../theories/becoming/chapters/08-METHOD.md#r-one-root-to-its-edge) places 117 central declarations against the root (continuation relative to a class), in a record of 1 November. The five kernel files (`Becoming.Kernel.*`) and the thirteen laws of the 29 November kernel proposal (`tmp/theorem-stock-survey-2026-11-29/KERNEL-AS-FOUND.md`) came later and had not been placed. This count applies that record's rules to them.

## Method

1. **What is placed.** (a) The thirteen laws of the proposal, each by its first-named theorem, with ten named relatives. (b) Twenty-four further theorems of the five kernel files: principal ones of the ten items of `KERNEL.md` §1.1, and three bridges. (c) Every theorem of the five kernel files, for reach only: 139 on main `e4b8fa24aa`, Lean's generated theorems (`mk.inj`, `injEq`, `sizeOf_spec`) and structure projections left out.
2. **The measure.** A Lean function walks from each theorem through every constant its statement and proof use, through every package constant and through Lean's generated auxiliaries, and stops at a «» name, as the record's walk does (`DESIGN-BOUNDARY.md` §2). A grammar law is a «» theorem of a `Becoming.Grammar*` module; any other «» constant of one is a grammar term. Balance in a statement: the statement and the definitions it unfolds reach `Flow.Balances`, `Flow.BalancesOn` or `Flow.BalancesBetween`, or the statement's own type names `Dependence.level`, `Flow.taken` and `Flow.given`. Files: `EdgeUses.lean`, `KernelAll.lean`, the stub `ScratchEdgeStub.lean`; prints `edge-uses.tsv`, `kernel-all.tsv`.
3. **The rules**, in the record's order: balance in its statement; else reaches a grammar law, which is *connected*; else unplaced by rule. The record's third rule rests on F5's items, which do not exist for these theorems, so it is not applied.
4. **What the rules leave** gets a reading only where one of the record's standings plainly fits: *counting* ("laws over lists and maps to `Nat`, holding for any carrier"; the record's own sentence on `balance_over_stretch_on` is "That is a law of counting") and *amounts* ("its statement compares amounts, or a hypothesis constrains them"). The rest are left **without a standing**; their base in chapter 01's sense is given (any type, or the steps), which is a scope and not a standing.
5. ***Derived* is claimed for nothing.** The record gives it by a reading that names the grammar law a row is a case of and the bridges its proof applies. No such reading was made here.

**What the measure cannot do.** It reports what a proof reaches, not what it could be proved from, and so it measures packaging as well as content (the record's §0, finding 1). See "What the count shows", 2.

## The thirteen laws

| # | Law | First-named theorem | By rule | Grammar laws reached | Reading, where the rule leaves it |
|---|---|---|---|---|---|
| 1 | Kept along reach | `«闭之及»` | a grammar law itself | | |
| 2 | The kept region is greatest | `Viability.Certificate.kernel` | connected | `«所闭之自反»`, `«所闭之传递»`, `«缘在所闭»` | |
| 3 | Balance over a stretch | `balance_over_stretch_on` | unplaced | none | counting (the record's word) |
| 4 | Descent | `Amounts.rests` | connected (so on the 1 November record) | `«尽则不或屡»` | |
| 5 | Drawdown of a family | `Flow.family_excess_ends` | balance in its statement | none | |
| 6 | A judge through a summary | `Kernel.Modal.agree_refutes_closed_cert` | unplaced | none | no standing; any type, in the kernel's `Closed` |
| 7 | Alike off the closure of a difference | `Flow.alike_within_closed` | balance in its statement | none (its statement names the term `«闭»`) | |
| 8 | The lock holds | `RuleCapture.locked_stays` | connected | `«所闭之自反»`, `«所闭之传递»`, `«缘在所闭»` | |
| 9 | The firewall | `Kernel.Modal.Closed.not_entails` | unplaced | none | no standing; any type, in the kernel's `Closed` |
| 10 | The diagonal | `Kernel.Diagonal.gap_unsaid` | unplaced | none | no standing; any type, in its own terms |
| 11 | Pigeonhole | `revisits_within` | unplaced | none | counting |
| 12 | Turning too late | `NoReturnAt.recoverable_iff` | unplaced | none | no standing; courses over the steps, compared by step index |
| 13 | Composition across scales | `lax_kernel_of_certificate` | connected | `«所闭之自反»`, `«所闭之传递»`, `«缘在所闭»` | |

**Count.** One is a grammar law itself. Four are connected. Two have balance in their statements. Six are unplaced by rule: two read as counting, four left without a standing. None is derived.

**The relatives.** Connected: `Invariant.reach`, `kernel_largest`, `falls_not_recurring`, `Mechanism.carries_law_iff`. `Learning.goAlike_iff_lumped` is *derived* on the 1 November record, a case of `«像定后当且仅当同行»`, and is the only theorem placed here that the record has as a case of the grammar. Unplaced: `le_over_stretch` and `length_le_of_matched` (counting), `Amounts.losses_within` (amounts), `gfp_greatest` and `exactSummary_iff_fibers` (no standing).

## The five kernel files

**Every theorem**, on main `e4b8fa24aa` (`kernel-all.tsv`):

| File | Theorems | Reaching a grammar law | Reaching any grammar constant |
|---|---:|---:|---:|
| `Modal` | 47 | 2 | 5 |
| `DissipativeOpen` | 27 | 0 | 0 |
| `Enriched` | 31 | 0 | 0 |
| `Diagonal` | 18 | 0 | 0 |
| `FiniteCounting` | 16 | 0 | 0 |
| all | 139 | 2 | 5 |

The five are the bridge theorems of `Modal`: `closed_closure` and `gfp_guardBoxOp_iff_within_closure` reach a grammar law; `closed_iff_grammar_closed`, `box_iff_grammar_held` and `contextEq_is_grammar_class` reach grammar terms only. The walk passes through theorems, so a kernel theorem whose proof called a bridge would reach the grammar through it. Only the two law-reaching bridges do (each calls another bridge). So: **no theorem of the five files other than the five bridges reaches a grammar constant or a bridge.**

**The bridges are used outside the kernel files** (a search of the sources, not the lister): `contextEq_is_grammar_class` is named in `Frame` and in `ScaleIrreducibility` (`Core`, `LearnedInterface`), `OpenOntology.ScaleCondensation` and `ConcernEmergence.ScaleConcern`; `gfp_guardBoxOp_iff_within_closure` in `Soundness` and `CommonResponse`. The other three are named only in `Modal`.

**The principal theorems of the ten items**, the 24 beyond the table above: 3 are bridges (2 connected, 1 reaching terms only); 5 read as amounts over the kernel's `OrderedScale` (`neutral_pair_invariant`, `cyclic_pair_dissipative_invariant`, `nat_stretch_balance`, `dpi_scale_comp`, `VSimulation.trace_sim`); 4 read as counting (`BoundedRankChain.stabilizes`, `nat_pigeonhole_bounded`, `stock_unheld`, `no_two_three_collision`); 12 left without a standing (eight in `Modal`'s `Closed`, `Box`, `Gfp` and `ParamIndep`; `BoundaryCone.certifies_gfp`; `total_refutes_crossed_relations`; `fixed_of_complete`; `Unfolds.never_returns`).

## The root's own notions

Of the 47 theorems placed, walking without stopping:

- continuation (`«续»`) is reached by 2, `Amounts.rests` and `falls_not_recurring`;
- going alike (`«同行»`) by 2, `carries_law_iff` and `goAlike_iff_lumped`;
- constancy (`«有常»`), the core (`«核»`) and the root theorem (`«根»`) by none.

## What the count shows

1. **By the record's rules, eleven of the 47 reach a grammar law:** ten connected and the one derived on the record. (`«闭之及»` is a grammar law itself and is counted apart.) The laws reached are closure's elementary ones for five (`Invariant.reach`, the two kernel-region theorems, the lock, coarse to fine), `«尽则不或屡»` for the two descent theorems, lumping's (`«像定后当且仅当同行»`, `«同行之逐点»`, `«保之像»`) for the two judge relatives, and `«闭含所闭»` with closure's for the two bridges.
2. **The kernel files do not reach the grammar except in their bridges, and for `Modal` that is packaging.** `Box` is the grammar's "held of the converse" by `Iff.rfl`, and `Closed` is `«闭»` with its arguments in another order, proved equivalent and not defined through it. So that `agree_refutes_closed_cert` or `Closed.not_entails` reaches no grammar constant says how they are written, not that their content is off the root. For `DissipativeOpen` and `Enriched` (an ordered scale), `FiniteCounting` and `Diagonal`, no bridge to the grammar exists in the files.
3. **The root theorem's own notions are not reached** by any theorem placed here: no constancy, no core.

## Not done

- No reading for *derived*: whether a `Modal` law is a case of a grammar law through `closed_iff_grammar_closed` was not examined. That reading, not this count, would say where they stand on the edge.
- No comparison with the record's 45 of 117. Those are central results under F5's rules; these are laws and kernel theorems picked by hand, and the two figures are not alike.
- The periphery packages are not counted.
- The other direction, which ledger modules call kernel theorems, is not counted; train TR-30N raised it, by the kernel page's own account.
- The lister was written today. Its first version was read; this one was not.
