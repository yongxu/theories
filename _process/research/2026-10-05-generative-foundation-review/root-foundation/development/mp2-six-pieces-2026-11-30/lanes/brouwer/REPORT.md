All nine items are done and the module builds clean: `unclean: []`, `with_axioms: {}`, 85 theorems, 143 declarations, no errors or warnings. That took two more Lean runs (four for the lane). Nothing in the brief or your message was narrowed. The file tool again refused `REPORT.md`, so the updated report is below; please save it as `/Users/ren/theories/tmp/mp-round2-2026-11-30/lanes/brouwer/REPORT.md`.

# Lane brouwer: a nearly fixed cell in two dimensions (`Becoming.GridFixedPoint`)

Module: `/Users/ren/theories/tmp/mp-round2-2026-11-30/lanes/brouwer/overlay/Becoming/GridFixedPoint.lean` (1300 lines, core). It imports `Becoming.CircleAggregation`, `Becoming.Hexagrams` and `Becoming.CausalGrowth`. Logs are in the lane folder: `last-build.log` is the clean run, `build-1.log` to `build-4.log` are all runs.

## 1. What the lane proves

**The map theorem.** Take a map of the grid square `{0..N}²` to itself in which one step along an axis changes each coordinate of the image by at most one (so the image of an axis neighbour may be a diagonal neighbour). It moves some point by at most one in each coordinate (`nearly_fixed_point`). The bound is least at every size: a map of this kind with no fixed point exists exactly when `1 ≤ N` (`fixed_free_iff`).

**The general readings theorem it is a case of** (`small_readings_point`):
- Premises: two integer readings `u`, `v` on the grid square, with `u ≤ 0` on the left side and `u ≥ 0` on the right, and `v ≤ 0` on the bottom and `v ≥ 0` on the top.
- Along an x-step, `u` rises by 0, 1 or 2 and `v` changes by at most 1; along a y-step, the same with `u` and `v` swapped.
- Conclusion: some point has both readings within one of zero.

**The chain underneath:**
- One path-independence law on flat cells (`path_potential`). The degree law and the stock's staircase law are both its cases.
- A sign-change cell (`zero_or_sign_change_cell` and `sign_change_cell`), the grid form of Poincaré–Miranda.
- A four-place cell law: a cell that is not flat goes round once and carries all four places.

**One dimension:** the line statement is proved by calling `Hexagram.rises_between`, and also as a case of the grid theorem.

## 2. Theorems

Each line gives the name, what it proves, and the stock theorems its proof calls.

**Walks**
- `plus_zero_right`: `plus x (0,0) = x`.
- `turns_cons`: the turns of a walk are its first step plus the turns of the rest. Calls `plus_comm` and `plus_assoc`.
- `turns_reverse`: on at least 3 places, a near walk taken backwards turns by the swap. Calls `move_reverse`, `turns_congr`, `swap_plus`, `Naturals.succ_sub_succ` and `Naturals.add_sub_cancel`.

**Paths (item 4)**
- `pathSum` and `pathEnd` are defined on `List Bool` (true is a step right, false a step up). `pathEnd_ge` says the end is no lower or further left than the start.
- **`path_potential`**: on `Flat N h v`, for any up-and-right path from `(x,y)` ending at `(x',y')` inside the grid, `potential(x,y) + pathSum` is alike `potential(x',y')`. Calls `potential_first` and `potential_second`.
- `path_independent`: two paths with the same ends have alike sums. Calls `path_potential` and `same_cancel_left`.
- `pathEnd_append`, `pathSum_append`, `pathEnd_rights`, `pathEnd_ups`, `pathEnd_stairs`: the ends and sums of standard paths.
- `rights_sum`, `ups_sum`, `stairs_sum`: the standard paths' sums equal `rowSum`, `colSum` and `stairSum`.
- `boundary_same_of_flat`: on flat cells, `rowSum h 0 N + colSum v N N` is alike `colSum v 0 N + rowSum h N N`. It is the case of `path_potential` at the path "up N, then right N".
- An `example` whose type is `type_of% @CircleAggregation.stair_same_row_then_column`, proved from `path_potential` and `stairs_sum`. The compiler checks that the stock theorem is a case of the law.

**Target 1: the degree law and its contrapositives**
- `rowSum_eq_at`: row sums of `hMove F` are the outcome's turns along the row.
- `sides_same_of_flat`: on flat cells, bottom + right is alike left + top. Calls `boundary_same_of_flat`, `rowSum_eq_at` and `colSum_eq`.
- `loop_shift`: `Same X (Y + k)` implies `Same (X + swap Y) k`.
- `boundary_turns_zero_of_flat`: on at least 3 places with flat cells, the boundary walk turns zero times. Calls `turns_reverse` and `sides_same_of_flat`.
- `flat_or_unflat`: every cell is flat, or one that is not is found by search. Calls `CausalGrowth.searchBelow`.
- `unflat_cell_of_sides`: the two-sides contrapositive. Calls `flat_or_unflat` and `sides_same_of_flat`.
- **`unflat_cell_of_boundary_turns`** (item 5): on at least 3 places, a boundary walk that turns a nonzero number of times has a cell that is not flat. Calls `flat_or_unflat` and `boundary_turns_zero_of_flat`.
- `twoCorner_lt`: the two-place wall's labels are below 2.
- **`boundary_needs_three_places`** (item 5): on two places, with `N = 1` and corners 0, 1, 1, 1, the cell is flat but the boundary walk turns `(2,0)`. Checked by `decide`. Uses `near_two`; the cause is `move_reverse_fails_two`, which is cited.

**Target 2: four places**
- `closed_turns_once`: for any `n`, a closed near walk of at most `n` steps that is a whole number of rounds and not alike zero turns exactly `(n,0)` or `(0,n)`. Calls `eq_of_wrap`.
- `unflat_cell_once`: in a `NearGrid N 4`, a cell that is not flat goes round exactly once. Calls `closed_turns_once`, `closed_turns_whole`, `turns_le`, `loop4_near`, `loop4_turns`, `move_reverse` and `same_of_loop`. Its docstring now says it stands beside the main chain.
- `unflat_all_places`: a finite check over 256 labellings that a cell that is not flat carries all four places.
- `unflat_cell_all_places`: the same, for any `NearGrid N 4` cell.

**Target 3: signs and the sign-change cell**
- Sign lemmas: `signOf_lt`, `signOf_le_one`, `one_le_signOf`, `eq_of_signOf_one`.
- Quadrant lemmas: `quadS_lt` (labels are below 4) and `bottom_avoids`, `right_avoids`, `top_avoids`, `left_avoids` (each side's sign condition excludes one quadrant).
- `lift_step`: a 64-case check that a near step avoiding `c` moves the lift that cuts the cycle open at `c` by exactly its turn.
- `side_turns`: a near walk on 4 places that never visits `c` has turns alike (lift of its end, lift of its start). Calls `lift_step`.
- Corner lemmas: `corner_lower_left`, `corner_lower_right`, `corner_upper_right`, `corner_upper_left`.
- `winding_once`: the four sides add to one round.
- `not_same_shift`: `X` is never alike `X + (4,0)`.
- `sign_change_cell`:
  - Premises: the four side conditions, `u` and `v` not both zero on the left side, and quadrant labels near across every step.
  - Conclusion: some cell is not flat and carries all four quadrants.
  - Calls `side_turns`, the corner lemmas, `winding_once`, `not_same_shift`, `unflat_cell_of_sides` and `unflat_cell_all_places`.
- **`zero_or_sign_change_cell`** (item 1): with the same premises minus "not both zero", some point of the left side is a common zero, or a cell is not flat and carries all four quadrants. Calls `CausalGrowth.searchBelow` and `sign_change_cell`.
- An `example` of type `type_of% @sign_change_cell`, proved from `zero_or_sign_change_cell` by `resolve_left`.
- **`common_zero_needed`** (item 1): with `u = v = 0` everywhere, on every `N`, the four side conditions and nearness hold, every label is 0, and every cell is flat.
- `near_labels_needed`: on `N = 1`, all premises hold except nearness (labels 2 and 0 at `(0,1)` and `(1,1)`), and the one cell carries only the quadrants {2, 3, 0}.

**Target 4: from readings to the nearly fixed point**
- `step_le`: if a coordinate moves by at most one, `a ≤ b + 1`.
- Band lemmas: `band_lt`, `band_le_succ`, `band_succ_le`; and new for item 2, `band_shift`, `band_mono`, `band_add_le`, `band_le_of`, `band_le_add_of`.
- `band_up2_of`: a reading premise `RiseUpTo2 p q` gives `Up2` on the bands.
- `band_near1_of`: `MoveAtMostOne p q` gives `Near1` on the bands.
- `stepOne_rise`, `stepOne_within`: a map's coordinate steps meet the reading premises.
- `signOf_eq_band`: the sign is read off the band.
- `near_of_band`: a band strictly inside `0..4` is a displacement of at most 1.
- `far_of_not_near`: a point that is not near zero has some band at 0 or 4.
- Checker soundness: `forBelow_sound`, `orNot_sound`.
- Kernel-evaluated checks: `checkNearX_ok`, `checkNearY_ok`, `checkCell_ok`, each proved with `decide +kernel`.
- `nearX_of_bands`, `nearY_of_bands`: two points one step apart, each displaced by at least 2 in some coordinate, have near quadrant labels.
- `cellFlat_of_bands`: a cell whose four corners are each displaced by at least 2 in some coordinate is flat.
- `nearZero_of_eq`: a reading at zero is within one of zero.
- `quadrant_eq_band`: the quadrant label equals `quadC` of the two bands.
- **`small_readings_point`** (item 2):
  - Premises: the side conditions; `RiseUpTo2` for `u` along x-steps and for `v` along y-steps; `MoveAtMostOne` for `v` along x-steps and for `u` along y-steps.
  - Conclusion: some point has `NearZero (u x y)` and `NearZero (v x y)`.
  - Calls `searchBelow`, `far_of_not_near`, `nearX_of_bands`, `nearY_of_bands`, `cellFlat_of_bands`, `band_up2_of`, `band_near1_of` and **`sign_change_cell`**.
- **`nearly_fixed_point`**: the case of `small_readings_point` at `u = x − first`, `v = y − second`. Calls `stepOne_rise` and `stepOne_within`.

**Walls (item 3)**
- `shift_lt`, `shift_ge`: the two branches of `shiftFirst`.
- `shiftMap N`: each column moves one on, the last column moves back one, the row is kept. It is a `GridMap N` for every `N`.
- **`shift_no_fixed`**: for `1 ≤ N`, the shift fixes no point.
- **`fixed_free_iff`**: a `GridMap N` with no fixed point exists if and only if `1 ≤ N`.
- `one_is_least`: K = 1 holds for every `GridMap N`, and for every `N ≥ 1` K = 0 fails.

**One dimension**
- `nearly_fixed_on_line`: a map of `{0..N}` that changes by at most one per step moves some point by at most one. Calls `Hexagram.rises_between` and `step_le`.
- `nearly_fixed_on_line_of_grid`: the same, from `nearly_fixed_point` applied to `lineMap`.
- `upto_one`: a helper for bounded checks.

## 3. Last build

`scratch_build.py` on `Becoming.GridFixedPoint`:

| `unclean` | `with_axioms` | theorems | declarations | errors or warnings | exit |
|---|---|---|---|---|---|
| `[]` | `{}` | 85 | 143 | none | 0 |

Four Lean runs in all, two of them in this round. Run 3 failed on one proof (`rw` through the `GridMap` field projection in `shift_no_fixed`); run 4 was clean.

## 4. The frozen targets

1. **Degree law: proved, and pushed further.**
   - It is now a case of the path law (`path_potential`), in the two-sides form (`boundary_same_of_flat`) and the walk form (`boundary_turns_zero_of_flat`, on at least 3 places).
   - Two contrapositives find the cell by search: `unflat_cell_of_sides` and `unflat_cell_of_boundary_turns`.
   - The 3-places premise has its wall (`boundary_needs_three_places`).
2. **Four labels at one cell: proved.**
   - `closed_turns_once` is general in `n`, with `unflat_cell_once` its case at 4.
   - `unflat_cell_all_places` stays a finite check; `unflat_cell_once` stands beside it.
3. **Sign-change cell: proved, and pushed further.**
   - End form `zero_or_sign_change_cell`, without the not-both-zero premise; `sign_change_cell` is its case, checked by an `example`.
   - Walls `common_zero_needed` and `near_labels_needed`.
   - Nearness is now derived from premises on the readings (`small_readings_point`), not assumed.
4. **Nearly fixed cell: proved with K = 1, least at every size** (`fixed_free_iff`, `one_is_least`). It is a case of `small_readings_point`, which calls `sign_change_cell` by proof term.
5. **One dimension: proved** (`Hexagram.rises_between`), and also as a case of the grid theorem. `Equilibria.sperner_one` is cited, not called.

What stays unproved is stated in the module docstring and in section 6.

## 5. Already in the stock

The sweep covered names, statement shapes, `stmts.jsonl` and the records for Brouwer, Poincaré, Miranda, Sperner, approximate or nearly fixed, winding, degree and fixed point.
- No two-dimensional fixed-point, winding or degree statement exists.
- Called from the stock: the circle lane's turns, lifting and potential laws; `Hexagram.rises_between`; `CausalGrowth.searchBelow` (the lane's own `decBelow` was removed).
- Cited only: `Equilibria.sperner_one`, `move_reverse_fails_two`, `Population.rises_between`.
- The path law is new; the stock's `stair_same_row_then_column` is shown to be its case.

## 6. What stays unproved, and doubts

- **Not proved:** dimensions above two; continuous or real fixed points (the intermediate value theorem is LLPO, cited only); the limit passage from grids to continuous maps; Kakutani; Nash beyond 2×2.
- **Fold owed at landing:** `CircleAggregation.stair_same_row_then_column` should be re-proved through `path_potential` inside `CircleAggregation`. Here the case relation is only checked by an `example`; no stock file was edited.
- **The direction of the end-form case** runs the other way in the proof. `zero_or_sign_change_cell` calls `sign_change_cell`, because its second branch needs exactly that theorem. The case relation "`sign_change_cell` from the end form" is compiler-checked by an `example`.
- **Kernel-evaluated checks:** nearness across steps and flatness of cells away from small readings rest on three `decide +kernel` enumerations over bands clamped to `−2..2`. `decide +kernel` is used nowhere else in the stock. All three enumerations, and the 256-case claim, were recomputed independently in Python by the reader. They show that the facts hold, not why.
- **Neighbours mean axis steps.** The image of an axis neighbour may be a diagonal neighbour; diagonal steps of the domain are not assumed.
- **The reading is marked as one:** a regulator that responds by at most one step to a one-step change along an axis, and keeps its situation in the square, has a situation it nearly keeps. Whether any actual regulator meets the premises is not claimed.

## 7. One line per item of the coordinator's message

1. Done: wall `common_zero_needed` (`u = v = 0`: side conditions and nearness hold, every label 0, every cell flat), and end form `zero_or_sign_change_cell`. `sign_change_cell` is its case by an `example`; in the proof, the end form calls it.
2. Done, not narrowed: `small_readings_point`, with the reading premises `RiseUpTo2` and `MoveAtMostOne` exactly as the checks need. `nearly_fixed_point` is its case. It cost about 90 lines and 2 runs.
3. Done: `shiftMap`, `shift_no_fixed`, `fixed_free_iff` (a fixed-point-free `GridMap N` exists iff `1 ≤ N`), and `one_is_least` restated at every size. `swapMap` and the end-column remark were dropped.
4. Done: `path_potential` and `path_independent`. `boundary_same_of_flat` is derived from them, and `stair_same_row_then_column` is checked as an `example` of its stock type; the fold is owed at landing. The old `row_potential` was removed.
5. Done: `unflat_cell_of_boundary_turns` (the walk-form contrapositive), and the wall `boundary_needs_three_places` (`n = 2`, corners 0, 1, 1, 1: flat cell, walk turns `(2,0)`). `move_reverse_fails_two` is cited as the cause.
6. Kept the 256-case check; the docstring of `unflat_cell_once` says it stands beside the main chain and is not called by it.
7. Done: `decBelow` removed; `CausalGrowth.searchBelow` is called everywhere.
8. Done: the `GridMap` docstring and the header say "one step along an axis changes each coordinate of the image by at most one (so the image of an axis neighbour may be a diagonal neighbour)".
9. Kept `decide +kernel`; section 6 says it is used nowhere else in the stock and that the reader recomputed the three enumerations independently.
