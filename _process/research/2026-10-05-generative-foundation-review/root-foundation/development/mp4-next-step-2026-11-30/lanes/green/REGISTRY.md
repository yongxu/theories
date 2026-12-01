# MP4 green registry text

## 1. Package table row

````text
| L1 | [`Becoming.GridSperner`](Becoming/GridSperner.lean) | winding and Sperner parity on the triangulated grid (L1 through `Becoming.GridFixedPoint` and `Becoming.Flow`): on a square near grid into a cycle of at least three places, the boundary walk is alike the sum of the cell turns (`boundary_cell_sum`). On a three-place near grid with every cell cut from lower right to upper left, if the boundary makes `w` whole rounds in either direction, the number of cells turning that way equals the opposite count plus `w`, and the number of tricolored triangles has the parity of `w` (`square_winding`). On the standard right triangle `x + y ≤ N` with the same diagonal, labels in `{0,1,2}`, distinct corner labels and only the two endpoint labels on each side, the tricolored triangle count is odd and the corner orientation determines which directional cell count exceeds the other by one (`triangle_sperner`, `triangle_sperner_signed`). With only one corner inequality dropped the count can be zero (`repeated_corner_wall` on the unit triangle), and with distinct corners and only the bottom side condition dropped it can be two (`bottom_side_wall` at `N = 2`). Arbitrary triangulations and dimensions above two remain outside these results |
````

## 2. Replacement within the `Becoming.CircleAggregation` package row

File: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/README.md`. Replace only the following clause, retaining the comma immediately after it.

Old

````text
a grid has a potential exactly where it is flat (`flat_iff_potential`), on flat cells every up-and-right path between two points inside the grid has a sum alike the difference of the potential at its ends (`path_potential`, `path_independent`; the staircase law is its case)
````

New

````text
for arbitrary difference-pair edge labels on any grid rectangle, bottom then right is alike left then top plus the sum of all cell turns (`green_identity`), and on a flat `N`-square the strip at column `x < N` up to height `y ≤ N` is its width-one flat case (`strip_same`). A square grid with such labels is flat exactly when they are the edge differences of a potential (`flat_iff_potential`, whose construction from flatness uses the strip law). On that flat grid the potential at the start of any up-and-right path ending inside the grid plus its sum is alike the potential at the end (`path_potential`, through the strip law), so two such paths with the same start and end have alike sums (`path_independent`, with the staircase as a case of the path law)
````

## 3. Region note for `Becoming.GridSperner`

````text
On the standard triangulation of x + y ≤ N, labels in {0,1,2}, distinct corner labels and only endpoint labels on each side give an odd number of tricolored triangles (row MP4 green, 03)
````

## 4. Potential-game proof trace

**Yes.** In `Equilibria.lean`, the direct caller is `Becoming.Equilibria.exact_of_flat`. Two choosers have natural-valued payoffs on `{0,…,N}²`. Each may change its own coordinate to any in-bounds value. If the first chooser’s horizontal unit gains and the second chooser’s vertical unit gains are flat on every cell, the theorem constructs an exact natural-valued potential for all those moves.

| Proof location | Call and premises |
|---|---|
| `Equilibria.lean`, lines 886–903 | `match CircleAggregation.flat_iff_potential.mp flat with` uses flatness of those two gain labels to obtain a difference-pair potential and both unit-edge laws. The same proof sums the differences along each chooser’s line and bounds the negative components on the finite grid to obtain a natural-valued potential. |
| `CircleAggregation.lean`, lines 651–656 | For arbitrary difference-pair labels on the square, the flat-to-potential direction chooses `gridPotential h v`. At each horizontal edge with `x < N` and `y ≤ N`, its proof calls `potential_first flat hx hy`. |
| `CircleAggregation.lean`, lines 635–640 | For the same flat square and the same edge bounds, the proof contains `strip_same flat hx y hy`, equating the two ways around the strip from column `x` to `x + 1` up to height `y`. |
| `CircleAggregation.lean`, lines 620–631 | With those bounds, the width-one strip uses `flat_rectangle_sides (w := 1) (k := y)` on labels translated right by `x`. Its local flatness proof supplies `flat x j hx (Nat.lt_of_lt_of_le hj hy)` at each row `j < y`. For any rectangle whose cells satisfy that flatness condition, the body of `flat_rectangle_sides` calls `green_identity h v w k` and sums the zero cell turns. |

In the same two-chooser grid game, the flatness-to-existence direction of `exact_potential_iff_flat` uses `exact_of_flat` directly. The zero-four-cycles-to-existence direction of `exact_potential_iff_cycles` uses `exact_of_flat (flat_of_cycles cycles)`, where `cycles` says the gain around **every** in-bounds unilateral rectangle is alike zero. The converse proofs start from a given exact potential and call `cycles_of_exact`; the converse for flatness also calls `flat_of_cycles`. These directions are visible in `Equilibria.lean`, lines 910–921.

## 5. Stock and MP2 module prose

Paths below are relative to `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/`. Old blocks preserve the source line breaks and indentation.

### `Equilibria.lean` — the dimension limit

Old

````text
Not here: mixed existence beyond two acts each (Nash) and the matrix-game minimax (von Neumann),
which in the pinned Mathlib would go through `Sion.exists_isSaddlePointOn`; Sperner beyond one
dimension; and any claim about what actual players do.
````

New

````text
This module leaves open mixed existence beyond two acts each (Nash) and the matrix-game minimax
(von Neumann), which in the pinned Mathlib would go through `Sion.exists_isSaddlePointOn`.
It makes no claim about what actual players do. Its Sperner result is for a Boolean-labeled
line with first label false and last label true. In two dimensions, on the standard triangulation
of the right triangle x + y ≤ N with labels in {0,1,2}, distinct corner labels and each side
using only its two endpoint labels, `Becoming.GridSperner.triangle_sperner` gives an odd
number of tricolored small triangles.
````

### `GridFixedPoint.lean` — the two-dimensional result already mentioned in the header

Old

````text
`Becoming.GridSperner` reads Sperner's lemma in two dimensions off the same boundary walk.
````

New

````text
On a three-place near square grid cut along each lower-right to upper-left diagonal, if the
boundary walk makes w whole rounds in either direction, `Becoming.GridSperner.square_winding`
gives a tricolored triangle count of the same parity as w. On the standard right triangle
x + y ≤ N with the same cuts, labels in {0,1,2}, distinct corner labels and only endpoint
labels on each side, `Becoming.GridSperner.triangle_sperner` gives odd parity.
````

### `CircleAggregation.lean` — the potential-game application described as prospective

Old

````text
This
  discrete Stokes step is stated once, over labels, so that other grids (a potential game's
  four-cycle criterion) can be its cases.
````

New

````text
For two choosers on 0, …, N with natural-valued payoffs and unilateral moves to any
  in-bounds value of their own coordinate, flatness of the two unit gain labels gives an exact
  natural-valued potential by this construction in `Equilibria.exact_of_flat`. For a square
  near grid into a cycle of at least three places, `GridSperner.boundary_cell_sum` uses the
  rectangle identity to equate the boundary walk and the sum of all cell turns.
````
