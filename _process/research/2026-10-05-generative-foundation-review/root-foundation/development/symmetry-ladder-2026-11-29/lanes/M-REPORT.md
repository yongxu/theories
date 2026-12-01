# Lane M (push lane of BRIEF-6): finite chains: conserved readings, closed classes, summed gaps

AI-written, 29 November 2026. Saved by the coordinating session from the lane's final message, because the harness refused the lane's own write. Edited only the copy `lanes/M/joined/symmetry-ladder/{MarkovConserved,OpennessStorage,LocksAndSpread,TwoStateFlow}.lean`; nothing in `joined/` or the repository changed; nothing landed. Helpers: `lanes/M/joined/run-mathlib-M.sh`, `lanes/M/probe/Probe.lean`.

Counts: rows pushed 4 (G10, G6, G7, G16), derived 3 (G43, G44, G45), wall row 1 (G40; 11 wall theorems in all with those of G10 and G6). No row ended as recorded. Recorded inside rows: rates and a path measure; the `LinearEquiv` repackaging; chains of more than two states; a nonnegativity wall for `telescope_le`.

## Outcome per register row

- **G45, derived.** `gap`, `gap_eq` now live in `MarkovConserved`; new there `gap_def` (`rfl`), `avg_sq_eq_add_gap`, `gap_nonneg`, and `gap_eq_zero` ((rows sum to 1) → `P f i = f i` → `P f² i = f i²` → `gap P f i = 0`, without `Stochastic`). `spread_eq_zero` keeps name and statement and is a call of `gap_eq_zero`.
- **G44, derived.** `succ_eq_of_local_max`, `le_zero_of_reach_set`, `eq_zero_of_reach_set`, `eq_of_agree_reach_set`, `absorbing_off` moved down into `OpennessStorage`; `succ_eq_of_max`, `le_zero_of_absorbing`, `eq_zero_of_absorbing`, `eq_of_agree_absorbing` are one-line calls at `A = Absorbing P`; `gap_absorbing` from `absorbing_off`; `eq_zero_of_absorbing_as_case` is a call.
- **G43, derived.** `conserved_and_square_iff` has one proof, through the gap (the state-by-state law at every state, from `gap_eq_zero` and `gap_eq_zero_iff_at`); `conserved_and_square_iff_by_gap` and `gap_zero_iff_const_along` are calls. Lane Q's `conserved_and_square_iff_by_kraus` untouched (a separate route through the Kraus law).
- **G10, pushed.** `conserved_and_square_iff_at : (P f i = f i ∧ P f² i = f i²) ↔ ∀ j, 0 < P i j → f j = f i`; `square_le_iff_const_along(_at)` (given `P f = f`, `P f² ≤ f²` exactly where `f` is constant along every step); `const_along_iff_commute` (constant along steps ↔ `diagonal f * Matrix.of P = Matrix.of P * diagonal f`, nonnegative entries only); `baezFong_thm3` (`diag f` commutes with `P` exactly where every distribution `μ` keeps `E f` and `E f²` under one step `μ ↦ μP`; Baez–Fong Theorem 3 at a finite state space, their `U` our `Pᵀ`). Wall `swap_square_wall` (two-state swap, `f = (1, −1)`: `f²` kept on average, yet `P f ≠ f` and `f` changes along every step).
- **G6, pushed.** Form (1) `gaps_sum_tendsto`: for `Stochastic P` and `P f = f`, `∑_{t<n} Pᵗ gap i → (⨆ₙ Pⁿ f² i) − f i²`, no other premise. Form (2) `gaps_sum_tendsto_absorbed`: under `hreach` the limit is `∑_{a absorbing} absorbLimit a i · (f a − f i)²`, no condition on the values. Form (2) is a case of the general `gaps_sum_tendsto_classes`: with no premise at all the limit is `∑_{c∈R} classLimit c i · (f c − f i)²`. Wall `three_ends_wall` (three absorbing ends with values 0, 1/2, 1, each reached from the middle with probability 1/3: `V = 1/4`, the summed gaps tend to 1/6). Recorded: a rate (needs a length-indexed `Reach`, as G32) and a path measure.
- **G7, pushed.** (a) `exists_recurrent`: every state reaches a recurrent state (any matrix on a finite space). (b) `reach_closedClass`, `classLimit_conserved`, `classLimit_eq_one`, `classLimit_eq_zero`. (c) For any set of representatives `R` of the closed classes: `conserved_eq_sum_classes` (`f i = ∑_{c∈R} f c · classLimit c i`), `sum_conserved_classes` (every assignment of values to the classes gives a reading conserved on average), `classReps_exists`, `sum_classLimit_eq_one`. Case: `conserved_eq_sum` keeps its statement and is a call through `classReps_absorbing`, `classLimit_absorbing`. Also `sum_absorbLimit_eq_one`. Recorded: the `LinearEquiv` repackaging.
- **G16, pushed.** `gen a b = !![1−a, a; b, 1−b]`; `eq_gen_of_rows` (every 2×2 matrix with rows summing to one is a `gen`); for all real `a b`, no sign condition: `tv_coarsen_iter_gen` (`tv (coarsen^[n] (gen a b)) = |1−a−b|^(2^n)`), `tv_tendsto_zero_iff_gen` (tends to 0 exactly where `|1−a−b| < 1`), `coarsen_fixed_iff_gen` (`coarsen (gen a b) = gen a b ↔ gen a b = 1 ∨ a+b = 1`); `tv_coarsen_iter_rows` for any `M` with rows summing to one. Case: `coarsen_fixed_iff`, `tv_coarsen_iter`, `tv_tendsto_zero_iff` are calls through `P_eq_gen`. Recorded: general finite chains (aperiodicity and a contraction coefficient are not in the tree).
- **G40, walls.** `signed_square_wall` (nonnegativity needed in `conserved_and_square_iff` and `gap_zero_iff_const_along`, even with rows summing to one); `signed_absorbing_wall` (in `gap_absorbing`; gap −3 at the absorbing state); `telescope_le_wall` (bounds `m ≤ f ≤ M` needed); `reach_set_wall` (reaching a nonempty set needed in `eq_zero_of_reach_set` and `spread_unique`); `leak_wall` (`closed`) and `closed_not_connected_wall` (`connected`) for `const_on_closed_class`; `swap_alternation_wall` (the absorbing premise of `absorbedBy_mono` and `tendsto_absorbLimit`: the chance alternates and has no limit); `P_two_not_nonneg` (at `l = 2` an entry of `P l` is −1/2); beyond the register, `signed_lock_wall` (nonnegativity needed in the lock law and `succ_eq_of_max`; R4 had listed it as not found). Recorded: a nonnegativity wall for `telescope_le`.

Smaller fixes: G46 (`gap_def` the `rfl` lemma; `position_conserved` kept and documented as an alias); G71 (`spread_eq_zero_of_end` the new name, `spread_absorbing` kept as a call); G72 (`absorbLimit` docstring: a limit only for absorbing `a`); G74 (`avg_spread` docstring and module head no longer lean on "no absorbing state assumed"). G70 not done: renaming `Absorbing` is a landing step.

## Builds and axioms

12 Lean runs (1 probe, 3 failed attempts then fixed, 8 final). Every file in final form exits 0 with no warning; `LocksAndSpread`'s log prints two `#check` lines confirming the moved names resolve.

| File | Theorems before → after | `#print axioms` lines |
|---|---|---|
| `MarkovConserved` | 4 → 17 | 7 |
| `OpennessStorage` | 23 → 28 | 13 |
| `LocksAndSpread` | 43 → 91 | 31 |
| `TwoStateFlow` | 14 → 28 | 8 |

Every printed theorem depends only on `propext`, `Classical.choice`, `Quot.sound`. Lane Q's importers `KrausConserved` and `SchwarzGap`, taken unchanged from `joined/`, compile against the new oleans with empty logs. A script compared every theorem signature of the four originals with the copies: no statement changed (one textual difference, `SymmetryLadderG.swap2` written `swap2` through `open`, the same constant).

## Public names

`SymmetryLadderG.gap` and `SymmetryLadderG.gap_eq` are `export` aliases of the `SymmetryLadderD` versions (same constants and statements; `SchwarzGap` uses them as before). `SymmetryLadderJ.{succ_eq_of_local_max, le_zero_of_reach_set, eq_zero_of_reach_set, eq_of_agree_reach_set, absorbing_off}` are aliases of the `SymmetryLadderG` versions. Every other old name keeps its statement and is a call. New names in `SymmetryLadderD` (also used by lane Q's `GeneratorExchange`): `gap`, `gap_def`, `gap_eq`, `avg_sq_eq_add_gap`, `gap_nonneg`, `gap_eq_zero_iff_at`, `gap_eq_zero`, `conserved_and_square_iff_at`, `square_le_iff_const_along(_at)`, `const_along_iff_commute`, `expect_step`, `kept_for_all_iff`, `baezFong_thm3`.

## Page edits proposed (THE-LADDER.md, not edited)

Finding 2 (line 13) and line 150: call it Baez–Fong Theorem 3 at a finite state space (`baezFong_thm3`), drop "it has no commutation form". Finding J (line 120): the summed gaps converge for every chain, their limit the variance of the value of the class entered; the two-valued premise only names the limit `V`; the correspondence covers closed classes of several states. Lines 98 and 158: one `gap`, one expansion. Line 128: remove the closed-class correspondence and the spread limit for other values; keep rates and the path measure. Lines 82, 92, 147: the two-state flow covers every two-state chain.

## Doubtful

The `export` aliases are not declarations of their own, so a script listing constants will not see the old full names. `conserved_and_square_iff_by_gap` names a route its proof no longer takes (its docstring says so). `classReps_exists` picks representatives with `Classical.epsilon`. The Kemeny–Snell results are cited "as stated in" the secondary pages `LITERATURE.md` gives; the book was not opened. No independent reader has read these files.
