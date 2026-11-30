# MP4 green lane report

For arbitrary difference-pair edge labels on a rectangle, bottom then right is alike left then top plus the sum of all cell turns. On a flat grid the one-column specialization proves the stock strip law. The grid fixed-point argument and the two-party obstruction both use the resulting path law by proof term. For a three-place near grid with `w` whole boundary rounds in either direction, the excess of cells turning that way is `w`, and the tricolored triangle count has the parity of `w`. On the standard right triangle with three available labels, distinct corner labels and only endpoint labels on each side, the corner orientation gives a directional cell excess of one and the tricolored triangle count is odd.

## Theorems

Equality of turns below means `Integers.Same`. A tricolored triangle has three pairwise distinct labels. In the triangle’s directional counts, a full cell contributes its square walk. A cell clipped by the hypotenuse contributes its triangular walk with one stationary step.

### Becoming.CircleAggregation

| Theorem | Statement | Proof calls |
|---|---|---|
| `loop_zero_of_same` | Following a pair and reversing an alike pair gives zero turn. | `Nat.zero_add`, `Nat.add_comm` |
| `flat_iff_zero` | A square grid is flat iff each cell turn is zero. | `loop_zero_of_same`, `same_of_loop` |
| `sumBelow_succ` | Extending a natural-number sum from indices below `n` to indices below `n + 1` adds `f n`. | `total_steps_add`, `Nat.zero_add` |
| `pairSum_succ` | Extending a difference-pair sum by one index adds the pair at that index. | `sumBelow_succ`, `Prod.ext` |
| `plus_left_comm` | The first two pairs in a right-associated sum may be exchanged. | `Nat.add_left_comm`, `Prod.ext` |
| `erase_edge` | Adding an edge and its reverse preserves any difference pair up to `Same`. | `Nat.add_assoc`, `Nat.add_comm`, `Nat.add_left_comm` |
| `glue_horizontal` | Two adjacent rims with the same shared vertical edge sum to the outer rim. | `erase_edge`, `plus_left_comm`, `swap_plus`, `plus_assoc`, `plus_comm`, `Same.trans/of_eq` |
| `glue_vertical` | Two stacked rims with the same shared horizontal edge sum to the outer rim. | `erase_edge`, `plus_left_comm`, `swap_plus`, `plus_assoc`, `plus_comm`, `Same.trans/of_eq` |
| `strip_turns` | For arbitrary labels, the sum of cell turns across any row prefix equals its rim. | `pairSum_succ`, `glue_horizontal`, `Same.add/refl/trans` |
| `rectangle_turns` | For arbitrary labels and any width and height, the sum of all cell turns equals the oriented rim. | `pairSum_succ`, `strip_turns`, `glue_vertical`, `Same.add/trans` |
| `green_identity` | Bottom then right equals left then top plus the total cell turn on any rectangle. | `rectangle_turns`, `erase_edge`, `plus_left_comm`, `Same.of_eq/refl/add/symm/trans` |
| `pairSum_zero` | If each summand below the bound is alike zero, so is their sum. | `pairSum_succ`, `Same.add` |
| `flat_rectangle_sides` | If each cell of a rectangle is flat, bottom then right is alike left then top. | `green_identity`, `pairSum_zero`, `loop_zero_of_same`, `Same.refl/add/trans` |
| `flat_square_sides` | On a flat square grid, bottom then right equals left then top, with the stock statement’s type. | `flat_rectangle_sides` at equal width and height |
| `colSum_shift` | Under a horizontal shift by x, column i has the original sum at x + i for every height. | Induction on height and `congrArg` for pair addition |
| `strip_same` (stock statement) | If the N-square is flat, x < N and y ≤ N, going up column x and crossing at height y is alike crossing at height zero and going up column x + 1. | `flat_rectangle_sides` at width one, `colSum_shift`, `plus_zero_left`, `Same.symm` |

The checked specialization in `strip_same` is

```lean
    have sides := flat_rectangle_sides (w := 1) (k := y)
      (h := fun i => h (x + i)) (v := fun i => v (x + i)) (fun i j hi hj => by
        have ei : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
        subst i
        exact flat x j hx (Nat.lt_of_lt_of_le hj hy))
    change Same (plus (plus (0, 0) (h x 0)) _) (plus _ (plus (0, 0) (h x y))) at sides
    rw [plus_zero_left, plus_zero_left, colSum_shift, colSum_shift] at sides
    exact sides.symm
```

Here the shifted column index i is below one, so i = 0. The two column sums translate back to x and x + 1, and symmetry gives the stock orientation. The worktree’s `GridFixedPoint.boundary_same_of_flat` calls `path_potential` on the up-then-right path. The staircase law calls it on the staircase path. Both reach `potential_first`, then `strip_same`, then `flat_rectangle_sides` and `green_identity`. Only `CircleAggregation` and `GridSperner` are overlay modules.

### Becoming.GridSperner

| Theorem | Statement | Proof calls |
|---|---|---|
| `on_corners` | A predicate valid on every quadruple below three holds at the corners of each in-bounds cell of a three-place near grid. | `NearGrid.within`, `Nat.le_of_lt` |
| `three_place_cell` | In such a cell, zero walk turn gives zero or two tricolored triangles, and one full turn in either direction gives one. These cases exhaust the possibilities. | `on_corners`, `below_three`, finite reduction |
| `cell_counts` | In such a cell, the turn is three times its signed full-turn indicator pair. The triangle count is the two directional indicators plus twice the double-hit indicator. | `on_corners`, `below_three`, finite reduction |
| `boundary_rim` | On a near grid into a cycle of at least three places, the actual boundary walk equals the rim computed from the four forward side sums. | `turns_reverse` twice, `plus_comm`, `Same.refl/add/trans/of_eq` |
| `boundary_cell_sum` | On the same near grid, the boundary walk equals the sum of the edge-label cell turns. | `boundary_rim`, `rectangle_turns`, `rowSum_eq_at`, `colSum_eq`, `Same.trans/symm` |
| `flat_boundary_walk` | On a flat near grid into a cycle of at least three places the boundary walk is alike zero. | `boundary_cell_sum`, `CircleAggregation.pairSum_zero`, `CircleAggregation.flat_iff_zero`, `Same.trans` |
| `flat_forward_sides` | On a flat near grid of any cycle size the two forward side sums are alike. | `CircleAggregation.flat_square_sides`, `rowSum_eq_at`, `colSum_eq` |
| `sumBelow_congr` | Natural-valued functions agreeing below a bound have equal sums there. | `total_congr_on`, `steps_within`, `Nat.zero_add` |
| `gridTotal_congr` | Natural-valued functions agreeing on the cells of a rectangle have equal totals there. | `sumBelow_congr` twice |
| `gridTotal_add` | The rectangle total of a pointwise sum is the sum of the two totals. | `sumBelow_congr`, `total_add` |
| `sum_scaled` | If each pair below a bound is alike `(s * p i, s * m i)`, their sum is alike the pair of scaled component totals. | `pairSum_succ`, `sumBelow_succ`, `Nat.mul_add`, `Same.refl/add` |
| `grid_counts` | For any three-place near grid, the boundary is alike `(3P, 3M)` and the triangle count is `P + M + 2D`, where the counts are forward cells, backward cells, and double-hit cells. | `boundary_cell_sum`, `cell_counts`, `sum_scaled`, `gridTotal_congr`, `gridTotal_add`, `Naturals.add_congr`, `Same.trans` |
| `square_winding` | On a three-place near grid with `w` whole boundary rounds in either direction, the matching cell count equals the opposite count plus `w`, and the triangle count equals `j + j + w % 2` for some `j`. | `grid_counts`, `CoreHelpers.div_mod_decomp`, `Nat.eq_of_mul_eq_mul_left`, `Nat.mul_two`, `Nat.mul_add`, natural addition laws, `Same.symm/trans` |
| `square_zero_rounds` | On a three-place near grid with boundary turn alike zero, the two directional counts agree and the tricolored triangle count is even. | `square_winding` at zero |
| `square_sperner` | On a three-place near grid with one boundary round, the matching directional count exceeds the other by one and the triangle count equals `j + j + 1` for some natural `j`. | `square_winding` at one |
| `two_label_side` | A walk starting at `a` and staying in `{a,b}` through step `n`, with both places below three, has the turn of the single move from `a` to its endpoint. | `move_self`, `below_three`, `Same.refl/add/trans`, finite reduction |
| `fill_cell_total` | If a cell statistic vanishes on the two repeated hypotenuse labels of each filler row, its filled-square total equals its total on the triangle’s full and clipped cells. | `gridTotal_congr`, `CoreHelpers.sub_eq_sub_succ_add_one`, `CoreHelpers.natMin_eq_left/right`, `Nat.lt_trichotomy` |
| `fill_count` | For any labeling, copying each hypotenuse label rightward along its row preserves the tricolored triangle count exactly. | `fill_cell_total`, `gridTotal_congr`, `Naturals.add_congr`, `mark_zero`, `Nat.lt_trichotomy` |
| `corner_round` | For three distinct places below three, the rim with successive corner labels `a,b,c,c` is one positive or one negative round. | `below_three`, finite reduction |
| `triangle_sperner_signed` | For labels below three on the standard right triangle, with distinct corners and each side using only its endpoints’ labels, the corner orientation determines which directional cell count exceeds the other by one. The tricolored triangle count is odd. | `two_label_side`, `boundary_rim`, `corner_round`, `square_sperner`, `fill_cell_total`, `fill_count`, `below_three`, `CoreHelpers.natMin_eq_left/right`, `Same.add/swap/trans/of_eq` |
| `triangle_sperner` | For labels below three on `x + y ≤ N`, distinct corner labels and only endpoint labels on each side imply an odd tricolored triangle count. | `triangle_sperner_signed` |
| `repeated_corner_wall` | There is a unit triangle with equal bottom corner labels, the other two corner inequalities, valid labels and endpoint-only sides, and zero tricolored triangles. | `GridFixedPoint.upto_one`, `Nat.lt_of_le_of_lt`, reduction on `f x y = y` |
| `bottom_side_wall` | On the side-two triangle the bottom midpoint is the third label, the corners are distinct, the other two sides use only endpoint labels, every label in the domain is below three, and exactly two small triangles are tricolored. | `upto_two`, `Nat.sub_le`, `Nat.le_trans`, reduction of `triangleCount` |

## Last guarded build

**Passed.** The requested five modules were built together. The final guarded invocation exited 0 with no warnings, `unclean = []`, and `with_axioms = {}` for every target. [Build receipt](build.json)

| Module | Theorems | Audited declarations |
|---|---:|---:|
| `Becoming.CircleAggregation` | 136 | 185 |
| `Becoming.GridFixedPoint` | 73 | 126 |
| `Becoming.Equilibria` | 103 | 143 |
| `Becoming.OpenGamesOneShot` | 7 | 7 |
| `Becoming.GridSperner` | 23 | 38 |

| Overlay source | SHA-256 |
|---|---|
| [CircleAggregation.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CircleAggregation.lean) | `3558109699f0c9edeb1e1f26ec5b2b30f345b8aa5082d266f0971a4c322e1ab8` |
| [GridSperner.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/GridSperner.lean) | `a1102bcf990097279330e6cd24761e301addc19eb56a565b18b28be651f4fbf4` |

The prescribed statement extractor found 163 stock entries and 185 overlay entries for `CircleAggregation`. A byte comparison of the entries found the first 42 unchanged, 22 new entries immediately before `strip_same`, and the last 121 unchanged. The diff contains only additions. Outside the requested header bullet, added section and proof of `strip_same`, the two sources are byte-identical. Worktree list (`circle-statements-stock.txt`, in the round's working folder, not kept here) · Overlay list (`circle-statements-overlay.txt`, in the round's working folder, not kept here) · [Statement diff](circle-statements.diff)

## Frozen targets

| Target | Verdict |
|---|---|
| 1. Cell turn and flatness | **Proved.** `CircleAggregation.cellTurn` defines the turn and `flat_iff_zero` characterizes flatness. |
| 2. Green’s identity | **Proved on rectangles**, including zero width or height, by `CircleAggregation.green_identity`. |
| 3. Flat specialization | **Folded into stock.** `strip_same` calls `flat_rectangle_sides` on the translated one-column strip. The stock fixed-point and staircase arguments retain their calls through `path_potential`. |
| 4. Three-place cell turns | **Proved.** `GridSperner.three_place_cell` classifies the stock walk turn of each in-bounds cell. |
| 5. Turning cells and triangles | **Proved.** On the lower-right to upper-left diagonal, a turning cell has exactly one tricolored triangle. A zero-turn cell has zero or two. |
| 6. Square parity and signed count | **Proved for every winding magnitude**, in both orientations, by `GridSperner.square_winding`. The zero- and one-round results specialize it. |
| 7. Right-triangle Sperner parity | **Proved with a signed excess.** `GridSperner.triangle_sperner_signed` applies square parity to the row filling and transports both directional counts and the tricolored triangle count back to the triangle. |

### Independent review findings

- **N2.** `flat_forward_sides` now uses the flat edge-label identity for every cycle size, followed by the row and column walk equalities. The header identifies the result as the stock all-size equal-sides law. The boundary-walk formula itself still requires at least three places.
- **N4.** The `cell_counts` docstring identifies reversal of a near step as the mathematical reason the walk turn and edge turn agree on three places. It identifies the Lean proof as an exhaustive finite check of the 81 corner labelings.
- **Finding 6.** The four label triples for the specified side-two triangle are (0,2,0), (2,1,0), (2,1,1), and (0,1,2). The second and fourth are tricolored. `bottom_side_wall` checks the exact count, the label range, all three corners, both other side conditions and the failure at the bottom midpoint. The earlier `repeated_corner_wall` separately witnesses the failure of one corner inequality.
- **Definition docstrings.** Every definition, alias and local instance in the new Green section and in `GridSperner` has a docstring. This includes the sums, turns, cell indicators, filled grid and wall labeling.

## Existing stock

The stock `GridFixedPoint` is used directly from the worktree. Its two-sides proof passes through `CircleAggregation.path_potential`, as does the staircase proof used in `anonymous_stair_turns_even_of_flat`. Green’s identity now sits below their shared path law. For a near grid on at least three places, `GridSperner.boundary_cell_sum` identifies the actual boundary walk with the sum of the cell turns. On a flat grid of any cycle size, the two forward side sums are alike by the edge-label identity.

## Remaining scope

All frozen green targets and requested revisions are complete in the two-file overlay. The three-file fallback is preserved in `variantA/`. The result covers the specified diagonal triangulation in dimension two. The independent reader’s record and home-page drafts still describe variant A.
