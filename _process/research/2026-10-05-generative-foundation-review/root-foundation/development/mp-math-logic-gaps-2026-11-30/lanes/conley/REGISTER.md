# Lane conley (row MP): register, 30 November 2026

## What the lane proves

`Becoming.ConleySplit` proves a finite split with no topology. Under any process, a reading into `Nat` that never rises has the same value at configurations that reach each other (`level_where_undone`). Let a determined law have returning decided. It has a reading that never rises, is `0` exactly on the returning configurations and falls exactly off them, exactly when every course meets a returning configuration (`split_iff_enters`, through `Lasting.orbit_reaches_iff_variant`).

- On listed configurations with decided equality, that reading is `returnRank`, bounded by the reached configurations that do not return (`returning_split`, `returnRank_bound`).
- Counting on (`Nat.succ`) has no such reading (`succ_no_split`, by `falls_not_recurring`).
- A split of every law gives weak excluded middle on equality (`split_needs_wem`).

Now take a branching process on listed configurations, with decided equality and decided steps. The count of configurations reached never rises, and it falls exactly on the steps that cannot be undone (`reach_split`). A reading that is also `0` exactly on the returning configurations exists exactly when no configuration is a juncture for itself (`zero_split_iff_no_juncture`, on `Branching.Juncture`). A determined law has no juncture (`law_no_juncture`, by `Juncture.outcomes_differ`), so the deterministic split is a case of the relational one (`law_zero_split`). This is not Conley's theorem: there is no topology and no chain recurrence, and components are not separated.

## Module and count

- One core module: `overlay/Becoming/ConleySplit.lean`, sha256 `568cc798048b4e6a3ba97d4d895c80a8f16a19396b669692ff883cb8ab81f278`.
- Run 13 (`run13.out`, copied to `build-ConleySplit.json`) is clean: 74 theorems, 98 declarations, `unclean: []`, `with_axioms: {}`, no warnings.
- The lister was rerun on that file (`calls.out`, run 14). Every call that a docstring names matches it.
- Lane runs: 14 (runs 12–14 by this fixer). The full suite was deliberately not run.

## Second read: what was done

All of F1 to F11 had already been resolved. The new findings were handled as follows:

1. **Heading.** Retitled "The zero clause: exactly where no configuration is a juncture for itself".
2. **Stops short.** Pushed to its end. `zero_split_iff_no_juncture` is the iff; the condition is stated through the landed `Branching.Juncture P x x`. Its witness is `strayCount`, proved with `closed_along` and `returns_of_mutual` (the latter by `Branching.step_back`). Added `law_no_juncture` and `law_zero_split`, and tests `Join3.zero_split`, `Join3.strays` and `Chain4.strays`.
   - `law_split` now names its reading, `reachCount`, instead of an ∃ that `law_zero_split` would cover. The name is kept.
3. **`reachB_iff`.** The docstring now says that it trades the return premise for decided equality.
4. **`firstFrom`.** Removed. `entryAt` is now `Onward.searchFrom`'s own search. Its first-place property is `searchFrom_first`, proved here.
5. **`count_mono` / `count_lt`.** Kept as universe-lifted copies (see owed item 1). `returnRank_bound`'s docstring now names the local `count_lt`.
6. **`split_iff_enters` and the module bullet.** Both now say "meets a returning configuration".
7. **Rename.** `zero_split_decides` became `zero_level_decides`. No other lane or file cites the old name.

## Owed

**Payload status (30 November, after the folds, and the fix of the readers' finding):** item 2 is done (`Onward.searchFrom_first`). Item 1 was done another way: a fold may not change a stock statement, so `Continuity.count_le_count` and `count_lt_count` keep `R : Type` and are proved as calls of new universe-general laws, `Continuity.count_le_of_imp` and `count_lt_of_imp`, beside them in `BalanceRegions`; `ConleySplit` calls those, and its own `count_mono` and `count_lt` are deleted.

1. **Universe lift in BalanceRegions** (owner: row MP's landing edit; check the board for a claim on BalanceRegions first).
   - In `L/becoming/Becoming/BalanceRegions.lean`, line 75, `variable {R : Type}` (namespace `Continuity`) becomes `variable {R : Type u}`, with `universe u`, if the namespace still compiles.
   - Then delete `ConleySplit.count_mono` and `ConleySplit.count_lt`. Call `Continuity.count_le_count` and `Continuity.count_lt_count` in `reachCount_le`, `reach_along`, `rank_le_unreturned`, `returnRank_bound` and `zero_split_iff_no_juncture`.
2. **Move `searchFrom_first` into Onward** (owner: row MP's landing edit).
   - Move it to `L/becoming/Becoming/Onward.lean`, right after `searchFrom`, as `Onward.searchFrom_first`, with the statement and proof unchanged.
   - Repoint `ConleySplit.entryAt_first` to it.
3. **Crosswalk `cx-dpc-attractor`** (owner: row MP's landing, through the crosswalk source `theories/becoming/results/atlas/entries/correspondences.json` and its render; never the generated `.md`).
   - Replace "A topology-free shadow of Conley's split seems near; that is my reading." with: "A finite split with no topology is proved (`Becoming.ConleySplit`): under a law with returning decided, a reading that never rises, is 0 exactly on the returning configurations and falls exactly off them exists exactly when every course meets a returning configuration; it is not Conley's theorem (no chain recurrence, no separation of components)."
4. **Result record and home** (owner: row MP's landing): one record for `ConleySplit`, with its home in `02-MAP.md` beside `r-attraction-is-not-returning`, following `_process/RESULT-WORKFLOW.md`.
5. **Kernel page line for row KP** (owner: MP sends it; owed in `OWED.md`): "ConleySplit: cases of `Lasting.orbit_reaches_iff_variant` (`meets_iff_falls`, `entry_split_iff`) and `falls_not_recurring` (`no_fall_off_return`); its zero clause is exactly the absence of `Branching.Juncture P x x`, which adds a case to Junctures."
6. **Row SY** (owner: MP tells SY's session; SY's tree cites this leaf when it lands): the names to cite are `returning_split`, `split_iff_enters` and `zero_split_iff_no_juncture`.

Left open, with no edit owed:

- whether the `Prop` forms of the decisions suffice;
- separating chain components;
- the `RecurrentCore` restatement, which would stack on SY's unlanded branch.
