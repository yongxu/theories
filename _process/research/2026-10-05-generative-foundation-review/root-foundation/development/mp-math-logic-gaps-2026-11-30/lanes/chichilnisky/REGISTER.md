# Lane chichilnisky (row MP): register

## What the lane proves

Two parties each name one of `n` places on a cycle. A rule on the discrete torus is *near* when moving one party one place moves the outcome at most one place.

- On at least five places no near rule is both anonymous and unanimous.
- Such a rule exists exactly when `1 ≤ n ≤ 4`. If moving both parties at once must also move the outcome at most one place, it exists exactly when `1 ≤ n ≤ 3`.

The proof runs through three laws:

1. A discrete lifting lemma: a closed near walk goes round a whole number of times, and a walk whose first and last places are below `n` is closed exactly when it does so.
2. A grid law stated over labels: the cells are flat exactly when the labels are differences of a potential, and then the staircase sum is the row sum plus the column sum.
3. A two-condition law: on at least two places, flat cells and flat stairs together rule out an anonymous, unanimous rule. It ends in the kernel's `two_ne_odd`.

Walls show that each premise is needed. This is a finite two-party analogue of Chichilnisky (1980), not the continuous theorem.

## Module and count

- `Becoming.CircleAggregation`: a core module, `Init` and core imports only. File: `overlay/Becoming/CircleAggregation.lean`, sha256 `44be9d6773bf90d8cfb341dee15c68929205314b15647801687e31e588a7091e`.
- Build `r3run1.out` (copied to `build-CircleAggregation.json`): `unclean: []`, `with_axioms: {}`, 109 theorems, 146 declarations.
- Both instances are now named, so every declaration has its own audit row.
- The lister was rerun on this olean (`lister/lister-out.txt`; the round-2 copy is `lister/lister-out-round2.txt`). Its 40 earlier rows are unchanged, and one row was added.
- This round used 2 Lean runs (1 build, 1 lister); the lane total is 12. The full suite was deliberately not run.

## Fixed this round (second reader's new findings)

1. **Module docstring.**
   - The even-staircase sentence now carries the flat-cells premise. Its counterexample is proved: `four_stair_turns_once` shows that `fourRule` is anonymous and its staircase turns alike `(4, 0)`. The proof calls `stair_turns_same_diagonal_turns_of_stairFlat`, `stairFlat_of_four` and `unanimous_diagonal_turns_once`.
   - "Five places, the perimeter of a cell" now reads "one more than the four steps round a cell".
   - The citation of `Nat.eq_of_mul_eq_mul_left` now says "Init's".
2. **`stair_turns_same_diagonal_turns_of_stairFlat`.** The docstring now says that the proof uses no nearness, although `F` carries it.
3. **Decidable instance for `Integers.Same`.** It is now `local instance decidableSame`, so importers do not acquire it. The instance for `Near` is named `decidableNear`.
4. **`closed_iff_turns_whole`.** The premise `∀ t ≤ m, w t < n` is replaced by `first : w 0 < n` and `last : w m < n`, the two bounds the proof uses. Its docstring, `closed_turns_whole`'s docstring and the module docstring are updated to match.
5. **Lister timing.** The lister was rerun on the final olean (see above).

There were no findings still `unresolved`.

Correction to `PUSH-RESULT.json`: the `n = 0` case of the existence iffs is not the first use of `NearGrid.within`. `anonymous_diagonal_not_odd_of_flat` also uses it, to get `0 < n`.

## Owed

1. **Landing.** Owner: row MP's integrator.
   - Copy the overlay file to `L/becoming/Becoming/CircleAggregation.lean`.
   - Add `import Becoming.CircleAggregation` to the core root `Becoming.lean`, and enter the module in the checker's core module list.
   - Then run the core, `tools/research/proof_uses.py`, the result record and the renders, per `_process/RESULT-WORKFLOW.md`.
   - The kernel-page line has already been sent to row KP (`OWED.md`).
2. **Home of `decidableSame`.** Optional. Owner: the integrator; it is a stock edit to `Integers.lean`.
   - When a second module needs it, add `instance decidableSame (x y : Nat × Nat) : Decidable (Same x y) := inferInstanceAs (Decidable (x.1 + y.2 = y.1 + x.2))` inside `namespace Becoming.Integers` in `L/becoming/Becoming/Integers.lean`.
   - Then delete the `local instance` in `CircleAggregation`.
3. **Potential-game join.** Owner: row MP's joiner, per `LANES.md` (lane equilibria was told not to build it).
   - State the two-player exact-potential (four-cycle) criterion as a case of `CircleAggregation.flat_iff_potential`.
   - Take `h x y` as player 1's payoff change along `x` and `v x y` as player 2's along `y`, both as difference pairs. The four-cycle condition is then `Flat N h v`.
4. **Rotation and reflection cases.** Owner: row MP, this lane in a later round.
   - Both apply `anonymous_diagonal_not_odd_of_flat`: at `j = 1, l = 0` for a rule with `rule x x = (x + r) mod n`, and at `j = 0, l = 1` for `rule x x = (n - x) mod n`.
   - Each needs a diagonal-turns lemma like `unanimous_diagonal_turns_once`. Not stated.
5. **More than two parties.** Not attempted. Owner: row MP.
6. **Literature check.** Owner: a row MP reader, before any record claims novelty for the combinatorics.
   - Check Baigent's proximity preservation (1987) and Baryshnikov's discrete account (1993).
   - Both were named from memory by the critic.
7. **Not owed.** The continuous Mathlib form `CircleChoice` was cut by the critic.
