# MP4 brouwer2 registry

## Core package table

This lane adds one Mathlib-side module, `PlaneFixedPoint`. It requires no core package row.

## Region note for PlaneFixedPoint

PlaneFixedPoint gives a fixed point for every continuous self-map of a nonempty closed real rectangle, including segments and singletons, by applying the square common-zero theorem to displacements (row MP4 brouwer2, 03)

## Checker SCOPE for PlaneFixedPoint

Let u and v be continuous real functions on the real unit square, with u <= 0 on the left, u >= 0 on the right, v <= 0 on the bottom and v >= 0 on the top. For every epsilon > 0 there is a point where both absolute values are less than epsilon. The proof applies the finite grid law to their signs on a mesh where each reading changes by less than epsilon between any two corners of a cell. If both readings are never small together, one has magnitude at least epsilon at each corner and keeps its sign throughout the corners of that cell. This supplies near quadrant labels at neighbours and rules out a cell with all four quadrants. A common zero on the left edge, the grid law's other outcome, also contradicts the assumption. With the same continuity and four side signs, u and v have an exact common zero because max(abs(u), abs(v)) attains its minimum on the square. The continuous functions u = 1 and v(x,y) = y - 1/2 meet the right, bottom and top signs, violate the left sign and have no common zero. Every continuous self-map of the unit square has a fixed point. For real endpoints a <= b and c <= d, every continuous self-map of [a,b] x [c,d] has a fixed point, including when an interval is a singleton. If b < a or d < c, every self-map of that rectangle has no fixed point. The proof over the reals is classical and gives no algorithm for computing an exact point. Higher-dimensional fixed points and arbitrary compact convex domains are outside its scope.

## Stale passage in the MP2 module

File: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/GridFixedPoint.lean`, module header.

Exact old text

```text
Not proved here. Dimensions above two (a longer induction on the cube's faces); exact fixed points
of continuous maps over the reals, which is not provable without a classical principle (already the
one-dimensional intermediate value theorem is equivalent to LLPO; cited, not proved here); the
limit passage from grids to continuous maps; Kakutani's theorem; Nash equilibria beyond the stock's
two-by-two games.
```

New text

```text
This module stops at the finite grid. On the Mathlib side, `PlaneFixedPoint` uses the grid
alternative for continuous real readings on the unit square with the first nonpositive on the left
and nonnegative on the right, the second nonpositive on the bottom and nonnegative on the top.
For every positive tolerance it gives a point where both absolute readings are below that tolerance,
then a common zero by compactness. Every continuous self-map of the unit square or of a nonempty closed rectangle
therefore has a fixed point. The comparison of the one-dimensional intermediate value theorem with
LLPO is cited here only. Dimensions above two, Kakutani's theorem and Nash equilibria beyond the
stock's two-by-two games remain outside this grid module.
```
