# Register: row MP, lane nofreesearch (30 November 2026)

## What the lane proves

`Becoming.NoFreeSearch` proves a counting form of Wolpert and Macready (1997), Theorem 1, for Boolean values. It is an `Init`-only leaf with no axioms, stacked on row PL's `FreeMass`. Take the `2^|ks|` tables of `FreeMass.labelTables ks`: fair independent labels, with unlisted keys reading `false`. A deterministic search policy sees each value sequence of length `m ≤ |ks|` on exactly `2^(|ks|-m)` tables if and only if, at the history of every value sequence shorter than `ks`, it asks a listed key it has not asked (`values_uniform_iff`).

So every score of the values seen has the same sum over the tables for all such policies (`performance_eq`, `same_performance`). The same holds for a policy chosen by an independent coin (`mixed_performance`). The induction step calls `half_given_blind`: at a listed key, an event that is blind to that key holds with each label on exactly half of its tables. That theorem proves `FreeMass.unread_bit`'s statement (`unread_bit_from_half`).

Walls show that each premise is needed:
- each half of the freshness condition (`revisit_wall`, `unlisted_wall`; each wall policy meets the other half);
- the listed and blindness premises of `half_given_blind` (`unlisted_zero`, `blind_needed`);
- the uniform tables themselves: on dependent tables an adaptive policy wins (`dependence_wall`).

## Modules and count

- `Becoming.NoFreeSearch`: `overlay/Becoming/NoFreeSearch.lean`, 886 lines, sha256 `c99bcd7f48bdbaae919112ea01e61dbf23c5adbc93a4286641a49421aa5242bc`.
  - 43 theorems, 58 declarations.
  - Scratch build: `unclean: []`, `with_axioms: {}` (`build-NoFreeSearch.json`, log `history/run7.log`).
- Stacked byte for byte from PL's `20b15e84d`, with no edits and their hashes re-checked:
  - `FreeMass.lean`: `c3cd9a8f…fbe9`;
  - `UnseenOnAverage.lean`: `64ef7adb…aa4e6`;
  - `SurvivingDraws.lean`: `54c93d90…5e62`.
- Checks run: one module scratch build (run 7 of the lane's queue). The full suite and the gate were deliberately deferred.

## This pass (the second reader's new findings)

- **N1 (fixed).** The module docstring now states that `ordered_fresh` needs `ks` without repetition. It also says that "each table counted once" holds for such `ks`, which `fresh_distinct` forces.
- **N2 (pushed to its end).**
  - `unlisted_wall` now takes `Distinct ks` and the new policy `unlistedFirst ks j`: ask `j` first, then the ordered policy.
  - It proves that this policy never asks a key twice at the history of any value sequence shorter than `ks`, and that it asks listed keys at every such history except the empty one. The policy is not `FreshOnRuns`, it shows `[true]` on 0 tables, and `2^(|ks|-1) > 0`.
  - The new helper `ordered_fresh_at` drops `Fresh`'s unused listed-history premise. `ordered_fresh` now calls it.
  - The name `unlisted_wall` is kept. Its statement is stronger, and it gains the premise `Distinct ks` and the policy argument.
- **N3 (fixed).** `half_on_three` keeps the critic's literal instance `E := (h 0 == true)` at `k = 1` (computed counts 4 and 2) beside `E := (h 0 != h 2)`.
- **N4 (partly pushed; rest registered below).**
  - The new theorem `half_given_unread_head` proves the LANES setLabel form at the first listed key with no extensionality.
  - The head case of `half_given_blind` now calls it through `unread_of_blind`, so that case is no longer written twice.

## Owed

**Payload status (30 November, after the folds):** item 2 is done on the payload branch: `half_given_blind`, `half_given_unread_head` and `unread_of_blind` moved into `FreeMass`, `FreeMass.unread_bit` is proved by two calls of `half_given_blind`, and `unread_bit_from_half` was deleted. Item 1 is the batch's; item 3 is now due to row KP.

1. **Landing.** Row MP owes it, through the train integrator after row PL's batch (TR-30N) or in the same batch.
   - Copy `overlay/Becoming/NoFreeSearch.lean` to `L/becoming/Becoming/NoFreeSearch.lean`.
   - Add `import Becoming.NoFreeSearch` after `import Becoming.FreeMass` in `L/becoming/Becoming.lean`, together with its module line.
   - Do both through the result workflow (core run, proof-uses step, render). Hand-edit no generated page.
   - Row MP's board row says that the leaf waits for PL.
2. **Fold of `FreeMass.unread_bit`.** This comes after both land. MP does it, or tells PL (OWED.md).
   - Move `unread_of_blind`, `half_given_unread_head` and `half_given_blind` into `FreeMass.lean`, section `Labels`, before `unread_bit`.
   - Replace `unread_bit`'s proof body with the body of `unread_bit_from_half`: two calls of `half_given_blind`, then `total_ones` and `tables_length`.
   - Delete `unread_bit_from_half` from the leaf, and repoint the leaf's docstrings to `FreeMass.unread_bit`.
   - Then check whether `UnseenOnAverage.fair_half` still has callers.
3. **Kernel-page line, for row KP.** This is sent when the fold lands.
   - "NoFreeSearch: `FreeMass.unread_bit` is a case of `half_given_blind`, the conditional half-count at an unread key."
   - "`values_uniform_iff` is the exact condition for uniform search counts."
4. **The setLabel form at a later key (N4 remainder).** This is open, and no row owns it.
   - Without an extensionality premise, `half_given_unread` is proved only at the first listed key.
   - The reader argues that the narrowing is forced: an `E` that tells pointwise-equal tables apart can meet the premise and break the count.
   - That claim is an independence result about `funext` in Lean without `Quot.sound`. It is a metatheorem that cannot be proved inside this lane. It is argued, not proved.
   - No stock edit is owed. The narrowing is stated in the module docstring.
5. **`FreshOnRuns` against freshness at the reached histories.** This is open and optional, for row MP after landing.
   - It is argued, not proved, that freshness is needed only at the histories some table reaches.
   - The edit: restate `values_count` with freshness at lengths below `m` only. Then derive the reached-histories form from the positivity of the counts.
6. **Narrowings left.**
   - Values are Boolean. Wolpert and Macready allow any finite value set.
   - Labels are fair and independent.
   - Policies are deterministic. A stochastic policy is a mixture over an independent coin.
   - Nothing is owed by another row for these.
