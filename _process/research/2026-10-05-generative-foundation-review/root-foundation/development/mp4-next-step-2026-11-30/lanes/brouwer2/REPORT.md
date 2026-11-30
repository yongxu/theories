# MP4 · brouwer2

For continuous real functions `u, v` on the unit square, suppose `u ≤ 0` on the left and `u ≥ 0` on the right, with `v ≤ 0` on the bottom and `v ≥ 0` on the top. For every `ε > 0`, the core’s grid degree law yields a point where both absolute values are below `ε`. Compactness then gives a common zero. Applying this to coordinate displacements proves that every continuous self-map of the unit square, or of any nonempty closed rectangle, has a fixed point.

## Theorems

All names are relative to `PlaneFixedPoint`.

| Theorem | Statement | Main proof dependencies |
|---|---|---|
| `approximate_common_zero` | Under the continuity and four side signs above, every positive tolerance admits a point satisfying both strict bounds. | `Becoming.GridFixedPoint.zero_or_sign_change_cell`, `CompactSpace.uniformContinuous_of_continuous`, `Metric.uniformContinuous_iff`, `exists_nat_one_div_lt`, and the seven grid lemmas below. |
| `poincare_miranda_square` | Under the same continuity and side signs, some point has both readings zero. | `approximate_common_zero`, `IsCompact.exists_isMinOn` applied to the larger absolute reading on the whole square. |
| `left_side_needed` | The continuous readings `u = 1` and `v = y − 1/2` satisfy the right, bottom and top signs, violate the left sign, and have no common zero. | `continuous_const`, continuity of the second coordinate and subtraction, `zero_lt_one`, `one_ne_zero`. |
| `brouwer_square` | Every continuous self-map of the unit square fixes a point. | `poincare_miranda_square` on the two coordinate displacements, `sub_eq_zero`, `Subtype.ext`, `Prod.ext`. |
| `brouwer_rectangle` | For `a ≤ b` and `c ≤ d`, every continuous self-map of `[a,b] × [c,d]` fixes a point. | `poincare_miranda_square`, `Set.Icc.continuous_convexCombo`, `convexCombo_zero`, `convexCombo_one`, and coordinate extensionality. |
| `no_fixed_point_of_empty_rectangle` | If `b < a` or `d < c`, every self-map of `[a,b] × [c,d]` has no fixed point. | Transitivity of the endpoint inequalities satisfied by any putative point. |
| `Grid.reading_order` | The sign pair of a real number encodes its weak comparisons with zero and its equality to zero. | `lt_trichotomy` and evaluation of the three readings. |
| `Grid.stable_sign` | If `0 < ε ≤ abs(a)` and `abs(a − b) < ε`, then `a` and `b` have the same nonzero sign. | `abs_lt`, `abs_of_neg`, `abs_of_nonneg`, linear arithmetic. |
| `Grid.near_of_shared_sign` | Two sign pairs sharing a nonzero sign in either coordinate have near quadrant labels on the four-cycle. | Finite decision using the core’s `signOf`, `quadS`, and `CircleAggregation.Near`. |
| `Grid.all_places_excludes_near` | If the other three labels are each near the first, the four labels cannot cover the four-cycle. | Finite decision on the core’s `Near` and `AllPlaces`. |
| `Grid.coord_zero` | For each natural `n`, grid coordinate zero is the left endpoint. | `Subtype.ext` and simplification of the coordinate formula. |
| `Grid.coord_last` | For each natural `n`, grid coordinate `n+1` is the right endpoint. | `Subtype.ext`, simplification, and positivity of the denominator. |
| `Grid.coord_dist` | If `i ≤ j ≤ i+1` and `j ≤ n+1`, the two grid coordinates are at distance at most `1/(n+1)`. | `min_eq_left`, `sub_div`, `abs_div`, `div_le_div_of_nonneg_right`. |

Lean also counted these generated declarations.

| Declaration | Statement | Source |
|---|---|---|
| `SideSigns.left` | Given the side signs, `u (0,y) ≤ 0` for every unit-interval `y`. | Field projection. |
| `SideSigns.right` | Given the side signs, `0 ≤ u (1,y)` for every unit-interval `y`. | Field projection. |
| `SideSigns.bottom` | Given the side signs, `v (x,0) ≤ 0` for every unit-interval `x`. | Field projection. |
| `SideSigns.top` | Given the side signs, `0 ≤ v (x,1)` for every unit-interval `x`. | Field projection. |
| `Grid.realSign.eq_1` | Negative, zero, and positive reals receive codes 0, 1, and 2. | Defining equation. |
| `Grid.reading.eq_1` | Codes 0, 1, and 2 receive difference pairs `(0,1)`, `(0,0)`, and `(1,0)`. | Defining equation. |
| `Grid.coord.eq_1` | Coordinate `i` is `min(i,n+1)/(n+1)` in the unit interval. | Defining equation using `unitInterval.div_mem`. |

## Last build

**Clean.** The guarded Lean 4.30.0-rc2 build and module audit exited 0 with warnings treated as errors. The audit counted 20 theorem declarations, including 13 explicitly stated theorems, four field projections, and three defining equations. The module’s axiom dependencies are exactly `propext`, `Classical.choice`, and `Quot.sound`.

`PlaneFixedPoint.lean` SHA-256: `8b09f8635d8c3025046a33191529df435fa2b7fc45b69b2a626b652d0ad2f1ec`.

## Frozen targets

1. **Approximate common zero — proved.** The proof calls `zero_or_sign_change_cell` directly. Uniform continuity at ε gives the strict bound used by `Grid.stable_sign`. In the product maximum metric the diagonal is one mesh step long, so sign stability reaches every corner from the lower-left corner.
2. **Poincaré–Miranda on the square — proved.** A positive minimum of the larger absolute reading would contradict target 1 at that very tolerance.
3. **Fixed point on the square — proved.** A common zero of the coordinate displacements is a fixed point.
4. **Fixed point on a closed rectangle — proved for every nonempty rectangle.** Interpolation between endpoints handles segments and singletons as well. If either interval is empty, `no_fixed_point_of_empty_rectangle` rules out a fixed point for every self-map.

## Existing stock

Row MP2’s `GridFixedPoint.zero_or_sign_change_cell` supplies the alternative between a left-edge common zero and a cell carrying all four quadrants, given the integer boundary signs and near labels across edges. Its `small_readings_point` uses additional directional step bounds. The pinned Mathlib supplies uniform continuity on compact spaces, attainment of a minimum, and continuous interval interpolation. The stock sweep found no exact continuous-square theorem.

## Remaining scope

All four lane targets are proved. Higher-dimensional Brouwer and a constructive exact fixed point remain outside this result. The constructive result used here is the core’s finite grid theorem.
