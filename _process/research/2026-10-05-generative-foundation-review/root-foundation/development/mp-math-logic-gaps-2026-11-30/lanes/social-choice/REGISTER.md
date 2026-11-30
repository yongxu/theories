# Lane social-choice (row MP): register

## What the lane proves

With decidable equality and three distinct alternatives, every onto choice rule on all strict ballots of `Fin (m+1)` voters that is strategy-proof (agree-off-one-voter form) has a dictator (`gibbard_satterthwaite`). The proof calls row WD's `ArrowAggregation.arrow` on the social weak order the rule induces. On those ballots strategy-proofness is exactly Maskin monotonicity (`strategyProof_iff_monotone`), and a strategy-proof rule whose range is exactly a decidable set holding three distinct alternatives has a dictator on that range (`gibbard_satterthwaite_range`, which calls `gibbard_satterthwaite`). Walls show what escapes: majority between two alternatives, whose range is exactly those two, with no dictator on it (`range_two_wall`); the random dictatorship (`randomDictatorship_wall`); and the median of three set points (`median_strategyProof`, `median_strategyProofOn`). Sen: weak Pareto, together with two distinct voters each decisive over a pair, gives a social cycle at an explicit profile (`pareto_and_two_spheres_cycle`) and a nonempty menu with no undominated member (`pareto_and_two_spheres_no_choice`), and walls show both premises are needed. Beside it is the choice law `acyclic_iff_choosable`: with weakly decided comparisons, a listed menu chooses on every nonempty part exactly where it has no cycle, and the way from choosing to acyclicity needs no decidedness.

## Modules

- `overlay/Becoming/StrategyProof.lean`: 86 theorems, 137 declarations.
- `overlay/Becoming/RightsAndUnanimity.lean`: 37 theorems, 44 declarations.
- Stacked on `overlay/Becoming/ArrowAggregation.lean`, unedited: `git show 521e0815b:…/Becoming/ArrowAggregation.lean`, sha256 `c923f9aad0a38d5c233bcc3fa54d41f583bb1fe6c7cb3be38a3467650247571c`.
- Total: 123 theorems. The last build is run11 (`build-*.json`): `unclean: []` and `with_axioms: {}` for both modules, and the build directory's sources equal the overlay.
- The lane used 11 Lean runs. The full suite was deliberately not run.

## Fixed in the finishing round

- **N1.** `range_two_wall`'s second conjunct is now the exact range, `∀ u, pairSet a b u = true ↔ ∃ P, pairChoice a b P = u`. Its third conjunct is stated with `pairSet a b`, so the wall is the range form's conclusion failing at `S = pairSet a b`.
- **N2.** The docstring of `pareto_and_two_spheres_no_choice` now gives the directions apart. A cycle leaves such a part (`cycle_menu`). Through the iff, such a part only refutes acyclicity.
- **N3.** The module docstring now says "Hence", not "Equivalently", and says why.
- **N4.** The header of `t4_enumeration.py` now gives the true order: the second-round checks were written after run9 and the lister, so they are not a test frozen before the build. The hand recount is in the header.
- **F7's unclear phrase** in `one_sphere_wall` is reworded.

## Owed (cannot be done in this lane)

**Payload status (30 November, after the folds):** item 1 (F4) is done on the payload branch: the acyclic-choice law moved into `Decidedness`, and `exists_undominated`'s proof calls it; the moved helper is `WeaklyDecided.decided_not_not`. Item 2 is met: row WD's `ArrowAggregation` landed in train TR-30N. Item 4 is the batch's `proof_uses.py` step.

1. **F4: make the stock `exists_undominated` call the new law.** Owner: the landing integrator, with the yes of whoever owns `Decidedness`.
   - In `L/becoming/Becoming/Decidedness.lean`, section `Undominated`, insert these from `RightsAndUnanimity`, after `Undominated` and before `exists_undominated`: `Among`, `among_sub`, `decided_not_not`, `undominated_or_bettered`, `undominated_or_chain`, `reach_of_chain`, `exists_undominated_of_acyclic`, `among_closed`, `acyclic_of_transitive`.
   - Their dependencies (`«及»`, `«无环»`, `«及之单调»`, `revisits_within`, `le_dest`, `Decided.exists_mem`) are already below `Decidedness`. No name clash was found in `stmts.jsonl` or in the stock `def`s.
   - Replace the body of `exists_undominated` with `fun x rest weakly irreflexive transitive => exists_undominated_of_acyclic x rest weakly (acyclic_of_transitive irreflexive transitive)`. This is the lane's `example`, which the compiler checked at `type_of% @Becoming.exists_undominated`.
   - Delete the moved declarations and the `example` from `RightsAndUnanimity`, then rebuild `Decidedness` and its dependents.
2. **GS waits on row WD.** Owner: the integrator, after row WD's batch (WD2b).
   - `StrategyProof` imports `ArrowAggregation`, which is unlanded.
   - Land it only with or after `ArrowAggregation` at `521e0815b`, or at a successor whose `arrow`, `lexRule`, `lex_view`, `view_gt`, `view_swap`, `scores`, `Place`, `WO`, `Strict` and `ranked` keep their statements.
   - Drop the overlay copy at landing.
3. **Order plumbing beside WD's `WO`.** Owner: row WD and the integrator. This is a doubt, not a forced edit.
   - `Ballot` (a tieless `WO`), `Members` and `pullOrder` sit beside WD's `WO`.
   - If row WD lands a strict-order or pulled-order notion, replace these by it.
4. **Proof-uses index.** Owner: the integrator.
   - Run `tools/research/proof_uses.py` at landing; never merge its files by hand.
   - The lane's `ProofUses.lean` and `proof-uses.txt` are from run9's sources. `range_two_wall` now also calls `pairSet_mem`, `pairSet_left`, `pairSet_right` and `ballotBAC`.
5. **The crosswalk's history-only line.** Owner: the integrator, after item 2.
   - The line is "Arrow's impossibility and the Paretian liberal", from `theories/becoming/results/atlas/entries/correspondence_groups.json`; the crosswalk page is generated.
   - Add the Lean anchors `Becoming.RightsAndUnanimity.pareto_and_two_spheres_cycle`, `Becoming.StrategyProof.gibbard_satterthwaite` and `gibbard_satterthwaite_range`, beside WD's `arrow`. Then re-render the page; never hand-edit it.
6. **Record wording.** Owner: whoever writes the result record.
   - T4's second round counts as checks made after the build, with counts derived by hand, and not as frozen.
   - T5 (`sen_premises_met`) is met by construction.
