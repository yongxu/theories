# Reads of row OE's Lean

*AI-written by row OE's session, 30 November 2026. This page condenses the reports of independent readers on Sonnet, none of whom wrote the files they read. Each reader read the Lean and its imports, ran nothing, and edited nothing. Under each finding is what the implementing lane did with it. The files are in `joined-9/symmetry-ladder/`; `RESULT.md`, section "Row OE", gives what they state.*

## First round: one reader per file group

No reader found a false theorem or a hidden premise. Every finding was about wording or about reach.

### `SubalgebraBound` (C1, C2)

The reader found no mathematical defect and no vacuity.

Findings:
- An unsourced numeric figure.
- `IsScalarTower` left out of the head.
- The Mathlib "Burnside" hits misnamed.
- `n` used both for the index type and for its cardinality.
- "Replacement channel" was a gloss.
- The C2 theorem's Kraus index was overstated, and its universe too.
- An undefined `B`.
- Sharpness for `N ≤ 2` not said.

Done:
- The figure now cites `review/SCOUT-OE.md`, which records the exact counts.
- The wording was fixed.
- The replacement channel was proved (`replacement_of_line`).
- `fin_two_step_bound_sharp` was generalized to `Type*`.
- A witness at `N = 3` was added: `rotThree` needs step 3, and every channel is constant from step 6.

### `IterateSteps` (C3) and `ParityChoice` (P1)

The reader confirmed C3, its twin, the forms `…_eq_of_succ_eq` and the lasso wall.

Findings:
- A wall cited for a claim it does not state.
- A "fails one step lower" with no Lean behind it.
- The `k = 0` and faithful branches described inexactly.
- An inclusion-propagation form in reach.
- For P1: "Lean's logic" should be "the choice-free fragment", since with `Classical.choice` the question is trivial.
- `fe` is provable from `funext`.
- A weaker premise in reach.

Done:
- The citations were fixed.
- `shift_step_zero_wall` was proved.
- The inclusion step `zeroGap_iterChannel_succ_le_of_le` was proved, with its antitone corollary and twins. The equality theorems now follow from it.
- P1 is now worded for the choice-free fragment, with `fe` noted as provable.
- `separating_of_wem_of_uniqueChoice` now needs weak excluded middle only at the propositions `z = x`.

### `DecayIdeal`, `LazyScalarWall`, `GramEquiv` (H1, H2, K2)

All end forms match the register.

Findings:
- The wall did not reach H1's right half.
- The nil wall was cited only at matrix level.
- "Every channel" was used where items need premises.
- "It fails" should be "it can fail".
- A claim was carried by an unnamed `example`.
- A lemma was cited for more than it states.
- Two forms were in reach.

Done:
- `ampDamp_decaying_mul_wall` and `drop_decayIdeal_not_nil` were proved.
- The reader proposed "a left ideal of `M_n`", but that is false: `B * A` decays but need not be stable. In its place `mem_decaying_of_mem_span_stable_decaying` was proved: the left ideal generated lies in the decaying part.
- The ideal is nilpotent, not only nil, where `stableAdjoint Φ` is injective (`isNilpotent_decayIdeal_of_injective`).
- `decayIdeal_eq_bot_iff_le_peripheral` was proved.
- The `example` is now a named theorem.
- The wording was fixed.

### `GeometricRate`

Findings:
- A sentence on `chain_rate_ge_of_eigen` was wrong as written.
- "The exact rate" overclaimed.
- "One law under all of them" was false for the counting route.
- `avgPow_mono`'s premise was misstated.
- Head restatements dropped premises.
- A real-number lemma was presented as a spectral one.
- The boundary and the absorbed and spread limits were in reach.

Done:
- The text now says "sharp up to the boundary".
- A step lemma now carries both routes, and `mass_off_geometric` is derived from `mass_off_card_rate`.
- `avgPow_mono`'s premise was weakened to nonnegative entries.
- The boundary under a no-Jordan-block premise was proved (`exists_bound_of_eigen_le`, `channel_rate_of_eigen_le`, `chain_rate_of_eigen_le`).
- The absorbed and spread limits were added.
- `δ` is now explicit.
- The rate is tighter, `c ^ (1/m)`.

### `PathMeasure`

Findings:
- "The class entered" was an interpretation.
- `E[∑' gaps]` was not stated.
- "Doob's decomposition" named more than was proved.
- The one-start martingale was in reach.
- The Markov property and filtration were worded loosely.
- A citation was misplaced.
- The pushforward law was in reach.

Done:
- Entering a class was proved: `ae_stays`, `measureReal_enter`, `ae_enter`, `ae_enter_unique`, `ae_eventually_const`, `ae_limit_of_enter`.
- `tsum_gaps` was proved, and the predictable part `predictablePart_sq`.
- `martingale_iff_at` was proved.
- `map_limit` and `integral_limit_comp` were proved.
- The wording was fixed.

## Second round: a recheck of each fix round

No reader found anything stated beyond the Lean.

- **`DecayIdeal`.** The refusal of "left ideal of `M_n`" was right. Five wording points were applied.
- **`PathMeasure`.** `tsum_gaps` did not state integrability, and a Bochner integral of a non-integrable function is `0`. The conjunct was added. Seven wording points were applied.
- **`GeometricRate`.** The boundary wall `shift3_boundary_wall` sits at modulus `0`, outside the theorems' `0 < s`, so it did not show the no-Jordan-block premise needed. The new wall `halfJ_boundary_wall` is the chain `[[1/2,1/2,0],[0,1/2,1/2],[0,0,1]]`, with a Jordan block at `1/2`. With `chain_rate_of_eigen_le_needs_jordan`, it shows the premise cannot be dropped at `s = 1/2 > 0`. Eight wording points were applied.
- **`SubalgebraBound` and `IterateSteps`.** Wording only:
  - a premise in a docstring stated as a disjunction;
  - a universe overstated;
  - step indices that were ambiguous;
  - a `k = 0` description that did not match the Lean;
  - a garbled sentence about the shift chain.
  
  All were applied. The same reader found the scout note's C2 count inexact: 20,000 was the number of draws, and 16,865 were checked. The note now gives the exact counts from a rerun.

## Third round: the prose read against the Lean

One more independent reader on Sonnet read the study's prose on row OE, at commit `6a4a45afe8`, against the stored Lean. The prose it read was in five places:
- `FRONT.md`;
- the new `INDEX.md` lines;
- the register's row OE paragraphs;
- `RESULT.md`'s section "Row OE";
- this page and `SCOUT-OE.md`.

It found no sentence that contradicts a Lean statement. Its checks all held:
- **Index lines.** All 71 `ml/<File>.lean:<line>` numbers in the new `INDEX.md` lines match their declarations.
- **Counts.** The theorem and axiom counts are right (255 new, 1,226 in all; 1,207, 12, 5, 2), and the "32 files" count holds.
- **Statements.** The C3, H1, H2, K2, rate and path-measure sentences are no wider than the Lean.

It found fifteen places where the prose was wider than the Lean or dropped a premise. All were fixed by wording:
- **Front.** Premises restored to the sentences on Doob's predictable part (`f` conserved), the mass off the absorbing states (reachability), and P1 (both `fe` and unique choice, as hypotheses).
- **Front, the boundary rate.** The "Still short" item said it was "needed at one" modulus. It now says this is shown for chains only, with no wall for channels.
- **Front, the reads.** It now says one reader per group of files, and that the fix rounds of five files were rechecked. `ParityChoice`, `LazyScalarWall` and `GramEquiv` have a first-round fix but no recorded recheck.
- **Register, P1.** "Exactly a question about models" is narrowed: a proof could still close P1 positively. The model needed is now described as in `ParityChoice`'s head.
- **Index and register, C1.** `replacement_of_line` needs a proper zero-gap set. `eq_top_of_hyperplane` concerns zero-gap sets containing a hyperplane's stabilizer, not ones that merely keep a hyperplane. The step-1 claim needs `N ≥ 2`.
- **Index lines.** `ae_limit_of_enter` gets its premises. `ae_enter_unique` gets its own line. `channel_rate` names the decaying part. `ParityChoice`'s location is explained.
- **Register header.** The rate and path measure are rows G6 and G32 of `REGISTER.md`, not entries of this register.
- **`RESULT.md`.** "In a lane of its own" now says six lanes. The two tree logs it cites are now stored.
- **`LocksAndSpread`'s comment.** It now says the martingale is for `f` conserved on average. The code is unchanged, and the file was compiled again with exit 0.
