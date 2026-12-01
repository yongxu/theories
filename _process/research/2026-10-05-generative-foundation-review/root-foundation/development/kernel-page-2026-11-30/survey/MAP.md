# The map of law families: what it found

*29 November 2026, the session "Theorem management strategy", at Ren's word "Yes, start both". Read-only: ten regional Opus readers and two cross-match readers; nothing built, nothing edited outside this folder. Briefs, cards, families and every return word for word are under `map/`. This page is the session's reading of the returns; the checks it made itself are marked "checked".*

## What was done

| Step | Result |
|---|---|
| Unit | the laws of the live records: 4,679 laws naming 15,761 core theorems (`map/laws.jsonl`) |
| Ten regional readers | 778 law-kinds (`map/cards/`), every law on a card; 453 kinds rest on Lean statements the reader opened, about 320 on the records' words only |
| Two cross-match readers | 73 families (`map/families/A.jsonl`, `B.jsonl`): 39 joined **by proof**, 25 **by recognition**, 9 neither; about 166 kinds stand alone or are witness bundles |
| Cost | about 3.8 million Opus tokens for the twelve readers |

**Not covered:** 7,068 theorems that no record law names; the periphery's Lean (sorted from the records' words); a second reader on any family; any compile. Lines-saved figures are the matchers' estimates from the proofs they opened.

## The main finding

**At the level of proofs the ledger is not heavily duplicated.** The unions that would replace a proof body of several lines by a call add up to roughly 400 to 450 lines, in a core of about 368,000 lines. Several duplicates that regional readers proposed turned out to be joined already by proof term (checked for three: `RuleShaping.grouped_rises_iff` calls `SelectionLevels.rises_iff_kept`; `DrawnReplacement.fixation` calls `Drift.Replacement.fixationBy`; `Sides.no_order_ranks_keeping_over_alike` uses `Web.ranks_self_of_crossed`).

**What the stock has instead is a few notions under many names.** The largest family on the cards is "the least closed set containing a seed" (ten packets, 54 modules). No member has a proof body over five lines that a general law would replace. Row RA compiled the fixed-point fold and withdrew it: 8 lines saved against about 140 added, and the closure laws 165 modules use came out longer (`KERNEL-REPLIES.md`).

So two kinds of join have to be kept apart:

- **by proof:** a proof body goes. Rare, small, and the general law is nearly always already in the ledger.
- **by recognition:** a definition is shown to be an instance of one notion, by unfolding or one equivalence. Common, costs one statement per notion, saves nothing, and is what makes the map readable.

This also explains the earlier survey's "15 to 25% restatement": those are mostly theorems that are one-line calls of a general law (readings, transports onto a process, aliases). They are already derived. They add to the count and not to the proofs.

## Unions by proof worth building (none needs a new kernel law)

| # | Union | Lines that would go | Seen |
|---|---|---|---|
| 1 | Two balanced courses stay alike off the closure of their difference: four separate inductions with one skeleton (`Testing.Flow.alike_within_closed` 32 lines, `TimedResponse.levels_alike_before` 38, `Observation.apart_only_downstream` 40, `Thresholds.held_while` 35; lengths checked) | ~70 | statements opened |
| 2 | Stretch-balance inductions that bypass `Amounts.losses_within` / `Prelude.balance_over_stretch_on` (`Reserve.Web.lasts_on`, `Novelty.Web.changes_le_stock`, `Change.family_over_stretch`) | ~60 | opened; one identity unchecked |
| 3 | The commutation sort proved twice (`Reordering`, `OrderNormal`) | 30–40 | opened |
| 4 | Cases of RA's widened rank law (`RenewalBound`, `LastChange.still_within`, `Countdown.exits`, `RegimeMargin` `rests_by`) | ~35 | opened, one inferred |
| 5 | Idle removal from stuttering (`World.withoutIdle_premises`, 34 lines, used by nothing) | ~30 | opened; needs one lemma not proved |
| 6 | Coupled drawers at zero coupling are the uncoupled races (`Optimum.AtOnce.drain_perfect_iff`) | ~25 | opened; a side condition to discharge |
| 7 | Strict excess lowers the stock: `RuleRebuilding`'s own 22-line proof against `Amounts.falls_by_stretch` | ~20 | opened |
| 8 | Two re-proofs across an import order (`Blanket.ThresholdDrain`, `ConditionalWeights.restrict_independent`) | ~35 | from one reader |
| 9 | Smaller: `Listed.coming_of_ceasing`; `ProjectedLaws.reduced_law_exists_iff` as a call of `Mechanism.carries_law_iff`; Attraction's `Law.*` as Branching at `Law.process`; Loops' finite-order law from Remainder's; Bool-count library copies | ~80 together | mixed |

Pure restatements that can simply go: `ScopeDynamics`, `UnifiedDrawdown` and `MasterSpine` re-saying `Significance.dynamicsLaw_not_entails`; `SeamLoop.agree_refutes_factorizing_cert` (Frame's, verbatim); `LineageRegimes.doubling_needs_of_draw` (a duplicate of `Flow.Balances.doubling_needs`); `Histories.same_finite_histories_iff`.

## The kernel as found

**Anchor laws the families confirm** (callers on main, checked): `ParamIndep.not_entails` (every `*not_entails` reaches it), the judge and fibre laws (`agree_refutes_closed_cert`, `exactSummary_iff_fibers`, now widened by RA; six ledger modules restate the negative half without calling it), `Diagonal.gap_unsaid`, RA's witnessed-rank law, and `Gfp` by recognition (`«生生»` unfolds to it).

**Anchor laws with no caller, or that wrap an older lemma** (checked: used by 0 theorems): `nat_stretch_balance`, `storage_trace_le`, `nat_pigeonhole_bounded`, `no_injective_into_shorter_list`, `iterMap_mono`. `VSimulation` has no instance; the anti-ranking law has none (a look-alike in three modules has other premises).

**Ledger laws that carry cases across regions and are in no anchor file:**

| Law | Where | Used by |
|---|---|---|
| what is kept along reach | `Frame.Invariant.reach`; the grammar's `«闭之及»` | 58; 16 |
| stretch balance | `Prelude.balance_over_stretch_on`, `Amounts.losses_within` | 13; the kernel's copy 0 |
| descent | `Amounts.rests` (the general form; the rank laws are its finite half) | 3 directly, 134 through it |
| drawdown of a family | `Flow.family_excess_ends`, `below_of_excess` | 8; nine modules by the 23 November note |
| finite recurrence | `Prelude.revisits_within`, `length_le_of_matched` | 21; 9 |
| alike off the closure of a difference | four inductions, no common statement yet (union 1) | — |
| the deadline cut | `DeadlineCore.NoReturnAt.recoverable_iff`, `RegimeMargin.leading_exact` | four calling modules, three that argue it on their own |

**Not kernel:** the omniscience walls (LPO, WLPO, Markov in seven or more modules) are the boundary of the no-axiom rule, one row of the atlas; arithmetic and list lemmas are library.

## What it means for the approach

1. **"Unite the pieces" is mostly recognition.** The work that pays is a page that says, for each of a dozen notions, which definitions across the ledger are instances of it, each with its `rfl` or its one equivalence; and the short list of unions by proof above.
2. **The kernel's laws are already in the ledger.** The laws with cases across regions are October's (`Invariant.reach`, stretch balance, `Amounts.rests`, the family drawdown, `revisits_within`) plus the firewall, the fibre law and the diagonal. Five anchor laws have no caller. "Best form" is then a choice of which of these the kernel page names, not new Lean.
3. **A test before any fold:** compile a fit check and count the lines that go, as RA did. A fold that saves nothing is told as a recognition.
4. **The carrier seam stays.** One by-proof join crosses it (`Counterfactual.levels_fixed` as a determined orbit, 0 to 12 lines). Everything else across it is recognition.

## For row RA (asked for)

Cases of the widened judge laws not on its list: `BeyondCoupling.not_tracks_of_alike`, `Learnable.claim_not_right_on_both`, `RuleHandoff.no_count_only_decision`, `Regulation.ReadsLate.alike`, the fit half of `EndogenousDetectionRace.watch_quiet_iff_fits`, `Learning.lumped_determines`, `Retrodiction.reading_right_iff` (inferred); from the cards `Parting.not_right_on_both`, `PremiseRecognition.no_green_light_from_agreement`. Cases of the rank law: union 4 above, `Learning.misses_not_recurring` (inferred), `BandRest.rests_on_band` through `LastChange.still_within`. Details: `map/returns/matchA.md`, `matchB.md`.
