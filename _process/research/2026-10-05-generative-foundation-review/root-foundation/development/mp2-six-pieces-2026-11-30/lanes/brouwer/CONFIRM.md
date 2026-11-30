The revision handles all nine findings: seven are fixed, and two (6 and 9) are left as they were with a stated reason, which I accept. I read the new file and the build log only; I did not build. The log shows `unclean: []`, `with_axioms: {}` and 85 theorems. One small wording point remains in the module header.

**1. The nine findings**

1. **Common-zero premise without a wall:** handled. `common_zero_needed` shows all-zero readings meet the side conditions and nearness while every cell is flat. `zero_or_sign_change_cell` is the form without that premise.
2. **Nearness assumed, not derived:** handled. `small_readings_point` derives it from `RiseUpTo2` and `MoveAtMostOne`, and `nearly_fixed_point` is now its case.
3. **Fixed-point-free map shown only at N = 1:** handled. `shiftMap`, `shift_no_fixed` and `fixed_free_iff` cover every N, and `one_is_least` now holds at every size.
4. **No single law under both potential results:** handled in the Lean. `path_potential` and `path_independent` are the law, and `boundary_same_of_flat` is re-derived from them. The stock staircase law is checked by an `example`; its proof is not yet folded (see 2d).
5. **Walk-form gaps:** handled. `unflat_cell_of_boundary_turns` is the contrapositive, and `boundary_needs_three_places` is the n = 2 wall.
6. **`unflat_cell_once` an island:** left as is, now said in its docstring. Acceptable.
7. **`decBelow` duplicated the stock search:** handled. It is removed and `CausalGrowth.searchBelow` is called everywhere.
8. **"Neighbours" wording in `GridMap`:** handled, in both the docstring and the header.
9. **`decide +kernel` used nowhere else in the stock:** left as is and disclosed in report §6. It adds no axiom, and the guards are unchanged.

**2. What is new or changed**

**a. Path potential.**
- `pathSum` and `pathEnd` read `true` as a step right (label `h`) and `false` as a step up (label `v`), as documented.
- **`path_potential` is right for every up-and-right path.** Its premises are visible: the end `(x', y')` is given and each coordinate is at most `N`.
  - A right step needs `x < N`. This comes from `x + 1 ≤ x'` (`pathEnd_ge`) and `x' ≤ N`; `y ≤ y' ≤ N` comes the same way.
  - An up step uses `potential_second`, which needs no flatness and no bound.
  - The start need not be stated inside the grid, because paths only go up and right.
- `path_independent` cancels the common potential with the stock's `same_cancel_left`. It is right.
- The standard-path lemmas (`pathEnd_rights`, `pathEnd_ups`, `pathEnd_stairs`, `pathEnd_append`, `pathSum_append`, `rights_sum`, `ups_sum`, `stairs_sum`) are routine inductions and match their statements.
- `boundary_same_of_flat` is re-derived through the path "up N, then right N". This uses that `gridPotential h v 0 0` reduces to `(0,0)` and that the potential at `(N, N)` is row 0 plus column N.

**b. The `example` for the stock staircase law.**
- `type_of% @CircleAggregation.stair_same_row_then_column` elaborates to the stock statement's own type.
- Its proof calls `path_potential` at `stairs N`, through `stairs_sum`. So it really is derived from the new law.
- Because it is an `example`, nothing named enters the environment. The stock obstruction (`anonymous_stair_turns_even_of_flat`) still reaches `potential_first` through `stair_same_upto`, not through `path_potential`.

**c. Search and the walk form.**
- `flat_or_unflat` is a bounded search with no classical step. `unflat_cell_of_sides` and `unflat_cell_of_boundary_turns` are its `resolve_left` against `sides_same_of_flat` and `boundary_turns_zero_of_flat`.
- **`boundary_needs_three_places` checked by hand.** On two places with corners 0, 1, 1, 1, the cell is flat: right then up gives `(1,0) + (0,0)`, and up then right gives `(1,0) + (0,0)`. The boundary walk turns `(1,0) + 0 + 0 + (1,0) = (2,0)`. `twoGrid` uses the stock's `near_two`.

**d. The common-zero form.**
- **`zero_or_sign_change_cell`:** a search for a common zero on the left side; if none is found, it calls `sign_change_cell`. The `example` gets `sign_change_cell` back by `resolve_left` and is checked against its type.
- The report's account is accurate: the end form calls `sign_change_cell`, and `sign_change_cell` is recovered from it only by the `example`. The two are interderivable by a decidable split; the winding content sits in `sign_change_cell`.
- The header is honest about which is the case of which.
- **`common_zero_needed` is correct.** It states that every cell is flat rather than the negated conclusion, but that gives the negation at once.
- **`sign_change_cell`'s docstring** still cites only `near_labels_needed`. It could also cite `common_zero_needed` (cosmetic).

**e. The readings and the general theorem.**
- **`RiseUpTo2 p q`** says `p.1 + q.2 ≤ q.1 + p.2 ≤ p.1 + q.2 + 2`. Reading a pair as first minus second, this means `0 ≤ q − p ≤ 2`, i.e. "rises by 0, 1 or 2". Correct.
- **`MoveAtMostOne`** means `|q − p| ≤ 1`. Correct.
- **`NearZero p`** says `p.2 ≤ p.1 + 1 ∧ p.1 ≤ p.2 + 1`, i.e. `−1 ≤ p ≤ 1`. Correct.
- **Band lemmas checked by hand:**
  - `band_shift`: the band depends only on the difference.
  - `band_mono` and `band_add_le`: the band rises with the first argument, by at most what it rises. Built from `band_le_succ` and `band_succ_le`.
  - `band_le_of` and `band_le_add_of`: a band cannot fall where the difference does not, and rises at most by what the difference rises. Proved through `le_dest` from `Prelude`.
  - `band_up2_of` and `band_near1_of`: I checked each of the four inequalities against `r.1`, `r.2`, `m.1` and `m.2`, with the argument roles swapped where needed. All four are right.
- **The kernel checks are unchanged.** `checkNearX`, `checkNearY` and `checkCell` have the same text and the same guards as before. Under the general premises, every corner yields band values below 5. Steps satisfy `EdgeX`/`EdgeY` through `band_up2_of`/`band_near1_of`, and corners satisfy `Far` through `far_of_not_near`, whose hypothesis is exactly the four inequalities of `NearZero` for the two readings. So my earlier recomputation still covers them: every far pair across a step is near, and all 384 admissible cells are flat.
- `apart` follows from `none` at the left side through `nearZero_of_eq`.
- **A note for readers:** `RiseUpTo2` makes `u` never fall along x and `v` never fall along y. That is a strong, monotone-type premise, and the docstring states it plainly.

**f. `nearly_fixed_point` is now an honest case of `small_readings_point`.**
- **Side conditions** come from the map staying in the square: `0 ≤ first`, `first N y ≤ N` (from `firstWithin`), and the same for `second` with `secondWithin`.
- **`uAlongX` and `vAlongY`** come from `stepOne_rise`. I checked all three `StepOne` branches: the rise is 1, 0 or 2.
- **`vAlongX` and `uAlongY`** come from `stepOne_within`, which also checks out.
- **The conclusion** unpacks `NearZero (x, first)` and `NearZero (y, second)` into exactly the four parts of `NearlyFixed F 1`.

**g. Walls.**
- **`shiftMap` is a `GridMap N` for every N, N = 0 included.** At N = 0, `shiftFirst 0 x y = 0 − 1 = 0`, and the step fields are vacuous.
  - For x < N − 1 the step is `x + 1 → x + 2`.
  - At x + 1 = N the step is `x + 1 → N − 1 = x`, i.e. `a = b + 1`.
- **`fixed_free_iff` is right in both directions.**
  - At N = 0, `(0,0)` is fixed for every map, since `firstWithin` forces `first 0 0 ≤ 0`.
  - At N ≥ 1, `shift_no_fixed` holds: `x + 1 ≤ x` fails for x < N, and `N ≤ N − 1` fails at x = N.
- `one_is_least` is correct at every size.

**h. Remaining wording point (low).** The header says "Chichilnisky's finite obstruction and this fixed-point theorem are cases of one law". Today that holds only through the `example`: the stock obstruction's proof term does not call `path_potential` until the fold owed at landing. The header says the fold is owed, but the first clause reads as already done. Fix: say the stock law "is shown derivable (an `example`) and becomes a case by proof term when the fold lands".

**3. A telling for a reader of the map**

Take a map of the grid square {0…N}² to itself in which one step along an axis changes each coordinate of the image by at most one. Such a map moves some point by at most one in each coordinate. For every N ≥ 1 some such map moves every point, so the bound one cannot be lowered. The proof goes through a grid form of Poincaré–Miranda. Two integer readings satisfy sign conditions on opposite sides. One rises by 0 to 2 along its own axis while the other changes by at most one, and likewise along the other axis. Then some point has both readings within one of zero. Behind this is one path-independence law: on flat cells, any two up-and-right paths with the same ends have alike sums. Through it, the quadrant labels' walk around the boundary goes round once and forces a cell that is not flat. Finite checks, evaluated by the kernel, confirm that without such a point every label step is near and every cell is flat.

**4. Verdict**

Ready. Nothing in the Lean blocks it. Two things are owed at landing:
- **The header sentence in 2h:** reword it, or land the fold.
- **The fold itself:** re-prove `stair_same_row_then_column` inside `CircleAggregation` through `path_potential`. That would make the join with the circle lane's obstruction hold by proof term, not only by the `example`.

The gate's acceptance of `decide +kernel` is still untested in the stock.
