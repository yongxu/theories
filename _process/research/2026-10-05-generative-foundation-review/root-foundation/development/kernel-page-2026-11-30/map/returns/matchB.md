# Matcher B: what I found

*29 November 2026. My patterns: deadline-too-late, coarser-step-sampling, ordering-ranking, counting-enumeration, learning-identification, selection-among-units, transport-to-process, arithmetic-library, grammar-reading, witness, restates-on-process, and every "other: …". The families are in `families/B.jsonl` (41 families). Each family has a `join` field set to by-proof, by-recognition or none, a `lines_that_would_go` estimate, and a `union_survives` flag.*

## Method, and how far to trust it

- I read all ten returns and all 425 cards of digest B. I also took cards from digest A that are mine by content: P8-015, P8-016, P8-043 (re-timing), P6-029 (ranking) and P7-022 (precedence as reach). I read RA's two widened laws from commit `1c47a6707` with `git show` (read-only).
- I opened about 150 statements through `stmts.jsonl`, with their proof-use rows, and grepped the sources for the definitions of the omniscience principles. That is about 45 tool calls. No Lean, lake or tests were run.
- Labels used below:
  - **READ**: I opened the statement or the print myself.
  - **CARDS**: it rests on a reader's card or return.
  - **INFERRED**: it is my own argument.
- 302 of the 425 cards are in families. The other 122 (681 laws by the readers' counts) are witness bundles or laws that stand alone. Both are listed below.
- Law counts are the readers' member counts. They are not statement-checked. Line counts come from `proof_lines` of statements I opened, unless a line says otherwise.
- I applied the coordinator's lesson to every family. A union counts as valuable only if a proof body of several lines goes. A family whose members are instances of one notion under several names, with no proof shortened, is a **recognition**. It earns one line on the map and saves nothing.

## The finding that changes the picture

Several cross-packet "duplicates" the readers proposed are **already joined by proof term**. Each pair below is READ in the print.

| What a reader proposed as a union | How it is already joined |
|---|---|
| RuleShaping's multilevel rule and SelectionLevels (P4 / P10) | `RuleShaping.grouped_rises_iff` calls `SelectionLevels.rises_iff_kept` |
| DrawnReplacement and Drift's Moran chain (P3 / P10) | `DrawnReplacement.fixation` calls `Drift.Replacement.fixationBy` |
| Three Chebyshev bounds (P2 / P3 / P7) | `Situations.situations_typical` and `ConditionalWeights.deviates_bound` call `Typicality.typical` |
| The 2h horizon laws (P1 / P5) | `DownstreamConcernAndMediatedReturn.mediated_chain_*` calls `CausalConeDownstream.delayed_latency_*` |
| Causal sets (P5 / P8) | Presence calls CausalGrowth 45 times; ReorderingGrowth calls Presence 24 times |
| The order chain of choices | ShownOrder → PersistingChoices → FromTheDynamics |
| Carried amounts | `carried_le_pow_always` calls `carried_le_count` |
| The crossed-cycle law | `Sides.no_order_ranks_keeping_over_alike` uses `Web.ranks_self_of_crossed` (ub 3). P5 said nobody uses it; that is wrong |

So the regional laws in my patterns are less duplicated than the readers' words suggest. Most of what remains is either a recognition or a small by-proof union inside one region.

## Families, most valuable first

Value here means proof bodies that would go, and joins across the Process / Web-Flow seam.

1. **B-01: the commutation sort, proved twice.** By proof. READ for the statements; the line count is from P8's READ.
   - `Footprinted.sorts_iff` (Reordering) is the same as `sorts_by_iff` (OrderNormal, line 307), read at J := Joined through `independent_iff_commutes`.
   - About 30–40 lines go: `sorts_step` is about 30 lines, plus the lowering lemmas.
   - In the way: the module order. The abstract sort must move below Reordering.
   - Side: other. No join across the seam.
2. **B-04: coupled drawers at c = 0 are the uncoupled races.** By proof. READ.
   - `Optimum.AtOnce.drain_perfect_iff` (28 lines) would become the c = 0 case of `Coupled.AtOnce.drain_perfect_iff` (29 lines).
   - About 25 lines go, and more for the in-turn race.
   - Check first: the coupled law carries `0 < m`, and the c = 0 reading must discharge or avoid it. Its module also sits above Optimum.
3. **B-02: idle removal is not derived from stuttering.** By proof inside Stuttering / IdleRemoval. READ.
   - `World.withoutIdle_premises` (34 lines, ub 0) does not call `World.stutter_premises_iff`, although idle removal is the inverse of a stutter.
   - About 30 lines would go, given the lemma that a world equals its idle-free form read through a stutter (INFERRED).
   - The general law "window-matching transforms keep premises" (stutter, reorder, normal form, sampling one way, Frame.blocks) is only a **recognition**. Every premise keeps its own window lemma.
   - It touches the seam only by recognition. Frame.blocks is on Process (Granularity, PacedStock); Sampling and Stuttering are on Web/Flow; no statement joins them.
4. **B-37 and B-38: two small restatements.** By proof. CARDS (P1 READ).
   - `Blanket.ThresholdDrain.blanket_iff_through` (19 lines) re-proves `BlanketCouplings.ThresholdCase.threshold_case`.
   - `ConditionalWeights.restrict_independent` (18 lines) re-proves `BlanketWeights.restrict_independent_case`.
   - In the way: import order.
5. **B-13: Bool-count library duplicates.** By proof. READ.
   - `Tolerance.countTrue_add_not` (12 lines) and `Web.holdsCount_add_not` (5 lines) state one fact.
   - `Presence.count` is a local copy of `Frequency.count` with 13 laws (P8 READ).
   - About 15 lines plus 13 copied laws. This is library and belongs in Prelude.
6. **B-03: the frontier law for orders containing an improvement relation.** By proof, small. READ.
   - `Optimum.least_iff` and `Optimum.atSetPoint_iff` are both 8 lines and both use nothing. They have one shape: (every order containing I, every frontier outcome has P) iff every eligible non-P outcome is not-not I-improved.
   - The definitions confirm it: `Rising` is "contains `Exceeds`" (Optimum.lean:550) and `Nearing` is "contains `Nearer`" (SetPointOptimum.lean:196).
   - Net saving about 6 lines. The value is the named join.
   - Axiom-free as worded. The not-not form stays. The step from "not Least" to a not-not existence is constructive on Nat (INFERRED).
   - It spans one region and two modules, so it is **not** a kernel law by the brief's test.
7. **B-16: the counterfactual course as a determined orbit.** By proof, net uncertain. READ.
   - `levels_fixed` (Counterfactual, Web/Flow, 15 lines, own induction) could be `GoAlike.runs_agree` (Mechanism, Process) once a balanced following flow is shown to be a run of the history law.
   - The gain is 0–12 lines.
   - This is the one join across the seam in my patterns that removes a proof body, and it is small.
8. **B-10: same traces iff same steps, proved twice.** Restatement. READ.
   - `Histories.same_finite_histories_iff` (5 lines, ub 0) is `Labelled.same_steps_iff_traces` (4 lines) with its sides swapped.
   - Process side; packets P7 and P8.
9. **B-12, B-11, B-31, B-32, B-23, B-24, B-25.** Smaller by-proof unions or restatements, mostly CARDS:
   - B-12: Loops' finite-order law is Remainder's without the listing premise (7 lines → 1). In the way: import order.
   - B-11: Attraction's four drawing laws as Branching at `Law.process`.
   - B-31: Ranking's three easing laws.
   - B-32: CourseWorlds' seven `_worlds` theorems through one transport lemma.
   - B-23: Habitat/Commons, ten skeleton twins. Needs the world re-defined; not opened by me.
   - B-24: the GrammarPath tiers.
   - B-25: Standing's copies of the counting-under-premises laws, under embodiment.
10. **B-05: deadline as a cut.** By recognition. READ.
    - DeadlineCore's `NoReturnAt.recoverable_iff` (4 lines) and `Web.readableInTime_iff` are already called by TurningInTime, LevelAlone, ReadOffInTime and UnifiedDrawdown.
    - The capture side argues "kept or turned at a reading past N" with its own arithmetic and does not call DeadlineCore: `ClosedCapture.Thinned.read_late_kept` / `kept_iff`, ReadInTime and EndogenousDetectionRace.
    - The first-crossing search exists once: `RegimeMargin.leading_exact` is a bounded search, called only inside RegimeMargin.
    - Joining the two hubs gives a common telling, not shorter proofs.
11. **B-08: invariance along a trace, re-proved in several vocabularies.** By recognition. READ. The anchor is `Kernel.Modal.postFixed_trace_preserved` (ub 1). The re-proofs:
    - `Gated.leaving_passes_gate` (7 lines, Process; it could call the anchor if a "process restricted to ungated moves" were defined);
    - `Pace.stays_turned` (the lock);
    - `Law.KeepsRelation.run`, with `Law.Commutes.iterate` as its graph-of-σ case (2 lines each);
    - the grammar mark law «两端分则中有标» (16 lines, on lines).

    About 5 lines net at most.

**Recognitions that saved nothing, with the union dropped** (`union_survives: false`):

- B-15: strict extension of a preorder and crossed cycles. `strictJoin_trans` exists. False friend: `Kernel.Enriched.total_refutes_crossed_relations` needs totality (READ).
- B-17: re-identification and correspondence transport. The bridge `World.reidentify_carries` exists with ub 0. The web readings are not grammar terms.
- B-20: no list holds an unbounded family. `length_le_of_sub` would be re-pointed at `Prelude.length_le_of_matched`; that is a relocation.
- B-22: share rises on counts.
- B-14: narrowing filters.
- B-26: the omniscience walls. Each principle is defined once (READ: LPO Change:361, WLPO Sensitivity:391, Markov Horizon:367, LLPO and EitherThroughout Likeness, DependentChoice Onward). The reductions are each module's own. This is one atlas row, not a union.
- B-28: what every order containing a relation ranks. It is already chained on each side, and the strict and linear forms differ in strength.
- B-30: dominance over a separating family.
- B-36: the renewal readings.
- B-39: ChoiceOver policies.
- B-40: restricted inclusion.
- B-07: lag accumulation. Regulation and ReadingSchedule overlap only in shared helpers (`join` = none).

## The three lists

All law and theorem counts here are from the cards, not from statements I opened.

| List | Families | Laws | Theorems a union would change |
|---|---|---|---|
| Needs the kernel | 1 (B-06, a recognition) | 35 | 0 |
| Needs nothing from the kernel: by proof | 9 | 425 | about 40 |
| Needs nothing from the kernel: recognition, union kept | 5 | 283 | about 5 |
| Needs nothing from the kernel: union dropped | 11 | 371 | 0 |
| Restatements: by proof | 8 | 247 | about 35 |
| Already joined | 7 | 439 | about 2 |

The restatement families are B-10, B-11, B-12, B-13, B-19, B-25, B-37 and B-38:

- Where the restating module is claimed: B-19 (Listing).
- What the module headers say about the restatement was not checked.

Held by RA or KJ:

- B-09: IdentificationRuns.
- B-19: Listing.
- B-27: Identification, IdentificationRuns and Learning.
- B-32: Listing.
- B-39: ReflexivePrediction.

The total line saving across all the by-proof unions I could count is roughly 150–200 lines. Most of it comes from five unions: the sort (B-01), the drawers (B-04), idle removal (B-02), and the two restatements B-37 and B-38.

## Cases of RA's two widened laws

**`judge_alike_on`, `merged_refutes_judge` and `realized_judge_exact`:**

- `Regulation.ReadsLate.alike`: judge on the record truncated at T. 2 lines, uses nothing. READ.
- The last step of `TimedResponse.answer_alike_before`. 1 line; its content is the reach induction `coupling_alike_before`. READ.
- `EndogenousDetectionRace.watch_quiet_iff_fits`. Its right side, ∃ b, ∀ k < T, ret k = b (key (act k)), is a judge on the sub-domain {k < T} with summary key∘act. The case is exact in form (READ). Whether the 17-line proof shortens is INFERRED.
- `Learning.lumped_determines`: an observed d with π d = π x is the `hPick` premise of `realized_judge_exact` (READ; Learning is claimed).
- `Retrodiction.reading_right_iff`: content fixed on the fitting histories iff rivals are separated (READ statement; the case is INFERRED).

**`witnessed_rank_stabilizes`:**

- `Learning.misses_not_recurring`, with Steady := False and the elimination index bounded by j (`index_le_of_accords`, READ). The fit is INFERRED.
- `BandRest.rests_on_band` through `LastChange.still_within`. INFERRED; the family is matcher A's.

No other case was found in my patterns. `Frequency.settled_of_each` is a finite maximum over a list, not a rank argument (READ).

## The kernel as found, for my patterns

**Part 1: an anchor law unites a family.**

- `postFixed_trace_preserved` / `closed_iff_process_invariant` (B-08). The family spans P3, P4, P7, P9 and P10, and five or more modules. Only Process-trace members could call it. By recognition. READ.
- `Kernel.FiniteCounting.no_injective_into_shorter_list` (B-20), but only through `Prelude.length_le_of_matched`. READ.

**Part 2: anchors with no case, or only a wrapper.**

- `Kernel.Enriched.iterMap_mono`: ub 0 (READ). The ledger's forms use two maps, F ≤ G, on predicates or on paced courses (B-18).
- `no_injective_into_shorter_list`: ub 0; it wraps `length_le_of_matched` (READ).
- `total_refutes_crossed_relations`: no case in my patterns. Its ledger look-alike has other premises (READ).

**Part 3: families spanning regions or carriers that have no anchor.**

| Candidate | Spans | Verdict |
|---|---|---|
| Deadline / first crossing (B-05) | P1, P4, P5: 4 calling modules + 3 non-calling, web-flow and capture courses | `NoReturnAt.recoverable_iff` + `leading_exact` = a definition and a bounded search; kernel only if Ren wants "turning too late" in the kernel's language; no proof saving (READ) |
| Orders containing an improvement relation (B-03) | one region, 2 modules | not kernel (READ) |
| Premises kept under re-timing or reordering (B-02) | P1, P2, P4, P8, P10, both sides of the seam | no common statement exists; it would sit just above the kernel; by recognition (READ) |
| Omniscience walls (B-26) | all ten packets | the boundary of the no-axiom rule; one atlas row; not a kernel law |
| What a family of orders agrees on (B-28, B-30) | P2, P5, P6, P8 | already chained per side; recognition |
| Invariance of a relation along runs (B-08/B-09) | P7, P9, P10 | would be the trace anchor on S×S; recognition |

## Laws that stand alone in the whole map

These are 122 cards. Mostly CARDS; some were opened.

- **Segmentation and resolution:** Segmentation P1-012, P1-013; bracket settles P1-015; parity and contextuality P1-051, P1-052; FallibleInquiry P2-045; CrossSituational resolution P1-010; Retrodiction P1-014 (also an RA judge candidate).
- **Valuation and ranking:** holding value P1-059; ListingValuation P2-026, P2-027; gain–loss plans P6-070 with P2-029 (ReadStages uses GainLoss); RunTurns P3-029; two-unit comparisons P4-070; transformative viability P4-094; lifted comparison P10-005.
- **Counts and draws:** horizon accounting P9-022 (the equality form of the stretch balance, matcher A's part-3 row); free energy in counts P1-047, P1-048, P2-023, P2-024; copying use P10-044; relative position P9-029; shared codes P9-044; Relabel equivariance P2-033 (Leibniz, matcher A); pool selection P5-021 (23 Nov theme 5).
- **Margins and dependence:** band, break and restoration P3-034, P9-011, P3-030; support passing P5-008, P3-035; need as only member P6-041; tail laws P10-075; representation limits P10-076; monotone representation P8-048; interference P7-091; irreversibility and record P3-021; history decides P3-028; opened by the opened P5-052.
- **Identity and change readings:** P7-005, P7-032, P7-035, P7-037, P7-019, P7-071, P7-046.
- **Verification and derivation:** P5-050, P2-035, P6-035, P10-051.
- **Internally joined:** epoch handoff P4-086; fault envelopes P1-007.
- **Lineage and transmission:** P10-035; P8-027, where two proofs of one bound exist per P10.
- **Small constructive results:** tree search P1-008; minimax DP P1-070; chain template P5-073; Nash under widening P5-072; code acquisition P1-072; pulse discovery P4-089; order learning P5-070; scope selection P4-088.
- **Library:** P4-054, P5-056, P7-036, P2-052.
- **Periphery or no Lean:** P10-079, P10-054, P10-055, P6-079, P9-042, P2-062, P4-098, P4-026 (notes, no Lean); P4-087 is a bundle of 136 fields, not a law.

## The "other" and witness cards

**Witness bundles, and the law each serves:**

| Law served | Witness cards |
|---|---|
| Turn in time (B-05) | P4-045, P4-049, P4-055, P4-057, P4-071 |
| Frontier law (B-03) | P9-026, P9-027, P9-028 |
| Drawer races (B-04) | P9-021 |
| Late reader alike: the reach bound is attained (B-06) | P2-044 |
| Crossed and strict orders (B-15) | P5-049, P5-062 |
| Causal sets (B-29) | P5-043, P5-045, P5-047, P8-058 |
| Easing laws (B-31) | P6-030, P6-031 |
| Sort (B-01) | P8-018 |
| Covariance (B-21) | P10-032 |
| Step-relative premises (B-02) | P8-017, P4-093 |
| Counting tables (B-25); one parametrised queue world would serve them | P7-053, P7-054 |
| Bundles of the premises of their own regions' laws | P1-011, P1-018, P1-030, P1-045, P1-049, P1-052, P1-056, P1-060, P2-017, P3-002, P3-018, P3-023, P3-031, P3-052, P4-004, P4-011, P4-023, P4-025, P4-034, P4-066, P4-075, P4-078, P5-009, P5-010, P5-017, P5-028, P5-053, P5-057, P6-015, P6-024, P6-036, P6-071, P7-008, P7-021, P7-033, P7-040, P7-041, P7-060, P7-066, P7-076, P7-079, P8-023, P8-040, P8-064, P9-009, P10-009, P10-036, P10-047, P10-078, P10-080 |

The Clearing world (P5-010) serves about 30 laws and should count as one witness (P5).

**"Other" cards hiding a real kind the reader filed loosely:**

- Invariance along a trace (B-08): P7-080, P4-041, P4-044, P4-074, P3-056, P9-046, P7-064.
- Monotone iterate (B-18): P4-006, P4-042, P9-049.
- Deadline cut (B-05): P4-007.
- Restatements: P3-003 (B-11, Attraction / Branching), P4-030 (B-12), P1-044 (B-38).
- Least or greatest fixed point (matcher A's rows): P7-072 (renewing along a continuation is a Gfp, consuming a least fixed point) and P8-006 (the live law).
- P5-006: a Box, if retaining is re-defined as one.

## What the kernel would have to carry for the "needs the kernel" list

1. Nothing new for my patterns beyond RA's widened judge law, which is already on its branch. Its cases here are naming only (B-06).
2. If Ren wants it, a one-line name for the deadline cut in the kernel's language, `NoReturnAt.recoverable_iff` with `leading_exact` (B-05). It saves no proof.
3. Optionally, a two-map plain-preorder form of `iterMap_mono` (B-18), so the anchor has users. About 3 lines of the ledger would go.

## What I could not check

- Six statements named in the cards were not found under those names: `RegimeMargin.Coupled.Indexed.step_mono`, `World.stutter_total`, `count_add_not`, `Generative.projection_exact_iff`, `PersistingChoices.Crossed.not_selfConcerned`, and `Readout`'s `projection_exact_iff` partner. Whether `Weights.sum_courses` and `Situations.sum_finer` repeat each other beyond shared sum algebra is also unchecked.
- I did not prove that `w = (w.withoutIdle).sample ρ` holds, which B-02's union needs.
- I did not check the c = 0 discharge of `0 < m`, which B-04's union needs.
- Line counts for B-11, B-23, B-24, B-25, B-31 and B-32 rest on the readers' reads.
- The module headers of the restating modules were not read.
- The periphery is WORDS throughout.
- P8.jsonl has a duplicate card id, P8-052 (normal forms, and the Triple witness).
