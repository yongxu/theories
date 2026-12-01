# Lane simpson (row MP): register, 30 November 2026

## What the lane proves

Shares are compared by cross-multiplication and pooled as mediants. Over any listed strata, one arm's pool is at most the other's under every positive weighting exactly when every stratum of the one arm is at most every stratum of the other. This needs no premise on the shares, because any weight at least an explicit natural threshold on a strictly ordered pair decides the pool. An arm can mix its own contexts strictly above a fixed share exactly where one of them lies above it. Collapsibility holds where the strata are alike in weight across the arms and the lower arm is grounded, and a product weighting with the arm on one coordinate supplies those weights. Lean-checked counterexamples show that the alike premise cannot be dropped. For a binary amount, the selection term is the comparison of mean offspring. So groups that do not select for an amount, and a whole that does, force the term of the groups' means to select for it (through `SelectionLevels.rises_iff_sized`, for any amount and any group sizes).

## Modules and count

- `overlay/Becoming/PooledShares.lean`: 51 theorems, 61 declarations.
- `overlay/Becoming/PooledSelection.lean`: 25 theorems, 32 declarations.
- In all: 76 theorems. The final joint scratch build gives `unclean: []` and `with_axioms: {}` for both modules (`build-*.json`).
- Receipts: `uses/uses.txt`, reprinted after the final build. `StockCase.among_for_of_rises_is_case` depends on no axioms.
- sha256:
  - PooledShares `f2603f67…224c`
  - PooledSelection `47ff27af…2618`
- Lean runs: 3 in this pass, 15 in the lane. The full suite, core run and gate were deferred, as the brief requires.

## Owed

**Payload status (30 November, after the folds):** items 1 and 2 are done on the payload branch: `among_for_of_rises_sized`, `means_by_one` and `means_lt_iff_among` moved into `SelectionLevels`, whose `among_for_of_rises` is the case at factor one, and `Share.Same.trans` moved into `ConditionalWeights`. Item 3 is the batch's.

1. **The stock proof should call the sized law** (F1/N1, a landing edit). Owner: the integrator, for `SelectionLevels`.
   - Move `among_for_of_rises_sized`, `means_by_one` and `means_lt_iff_among` from `PooledSelection` into `Becoming/SelectionLevels.lean`, after `rises_iff_sized` and `among_by_one`.
   - Replace the proof of `SelectionLevels.among_for_of_rises` with the term of `StockCase.among_for_of_rises_is_case` (`uses/PrintUses.lean`): at `m = 0`, `whole_nil`; at `m + 1`, `means_lt_iff_among ∘ among_for_of_rises_sized` with `within_by_one`.
   - Then the PooledSelection bullet "follows from it at factor one … not stated in the core" becomes "is its case at factor one".
2. **Move `ConditionalWeights.Share.Same.trans`** from `PooledShares.lean` (top `namespace ConditionalWeights` block) into `Becoming/ConditionalWeights.lean`, beside `Share.le_trans`. It uses only `Naturals.mul_right_comm`. Owner: the integrator.
3. **Landing steps.** Owner: the integrator.
   - The core run.
   - `tools/research/proof_uses.py`, before the render.
   - Result records for the two modules, and a crosswalk entry for reversal and collapsibility.
4. **Attribution of the cross-dominance iff.** Whose result it is has not been checked. Owner: the reader who writes the record.
5. **Test (c) is met only by construction.** `Witness.reversal_on_records` evaluates its stratum shares by `rfl`. Its work is done in `Witness.alike_needed`. Nothing more can be done in this lane.
