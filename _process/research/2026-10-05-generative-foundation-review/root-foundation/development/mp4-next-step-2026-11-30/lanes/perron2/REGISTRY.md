# MP4 perron2 registry

## Core package table

The lane contains one Mathlib-side module and has no core package row.

## regions.json note

If a nonnegative real matrix on n > 0 kinds has an entrywise positive k-th power at k > 0, its normalized ratios converge to one level and its complex generalized Perron eigenspace is a line (row MP4 perron2, 08)

## Checker SCOPE for Representation.PerronPrimitive

For a finite nonnegative real square matrix P with row sums one, lo <= f <= hi implies lo <= (P f)_i <= hi and (P f)_i - (P f)_j <= hi - lo for all i,j. For the power results take a finite nonempty index type of n kinds with decidable equality. If M is a nonnegative real matrix and M^k has strictly positive entries for a natural k > 0, there are positive right and left eigenvectors at a common rho > 0. For any given v > 0 with M v = rho v under these same matrix assumptions, there is a positive left eigenvector at that rho. For any positive v,w with M v = rho v and M^T w = rho w under those assumptions, let delta be the attained positive minimum of (M^k)_ij v_j / (rho^k v_i). For every real x with lo <= x/v <= hi, each (M^t x)_i / (rho^t v_i) converges to (w . x)/(w . v), with absolute error <= (1 - n delta)^floor(t/k) (hi - lo) at every natural t. For any real M with M^k entrywise positive for some natural k and M v = rho v for v > 0, every complex vector killed by (M - rho I)^m for some natural m is a complex multiple of v. Three 2 x 2 matrices lack an entrywise positive power. The swap fixes the ones on both sides, but the first ratio from (1,-1) equals (-1)^t and has no real limit. The identity fixes every complex vector, including (1,0) outside the line of the ones at index one. The matrix with rows (2,0) and (1,1) doubles the ones, but every left eigenvector at two has second coordinate zero. The exact decay rate, the exact second eigenvalue modulus, simplicity as a characteristic-polynomial root, and the general cyclic structure of irreducible imprimitive matrices remain open here.

## Stale sentences in the precursor modules

Paths below are relative to the worktree's Lean package directory, `experiments/integrated-correction/general-framework/generative-basis/lean/`. Each old block is literal source text, including its line breaks.

### representation/Representation/Perron.lean — the primitive case in the module header

Old

```text
For a nonnegative matrix with a positive power, every complex eigenvalue
other than the rate is strictly smaller in modulus (`primitive_dominance`).
```

New

```text
On a finite nonempty index set, if a nonnegative real matrix has an entrywise positive
power at some k > 0, every complex eigenvalue other than the rate is strictly smaller in
modulus (`primitive_dominance` in `Representation.PerronGap`). Under the same premises,
`Representation.PerronPrimitive` gives positive right and left eigenvectors at a common
positive root, convergence of every coordinate ratio to the left ratio, and one complex
generalized eigenline at that root.
```

### representation/Representation/PerronGap.lean — end of the primitive-matrices paragraph

Old

```text
For nonnegative
  `M` with `k > 0` the positive eigenvector exists and `ρ` is the rate `rate (step M)`.
```

New

```text
On a finite nonempty index set, for nonnegative
  `M` with `k > 0` and `M ^ k` entrywise positive, the positive eigenvector exists at
  `rate (step M)`. Under these same premises, `Representation.PerronPrimitive` gives
  positive right and left eigenvectors `v, w` at a common positive root `ρ`. For
  `lo ≤ x / v ≤ hi`, each ratio converges to `(w · x) / (w · v)` with error at most
  `(1 - n δ) ^ (t / k) * (hi - lo)`, where `δ` is the least divided entry of `M ^ k`.
  Every complex vector killed by a power of `M - ρI` lies on the line through `v`.
```

### representation/Representation/PerronGap.lean — reading of the walls

Old

```text
Dividing by `v` reads `n` kinds in their reproductive units; the
settling says that a web whose kinds all breed into all kinds forgets its start at the rate
`1 - n δ`, the `n`-kind form of the core's two-kind `ShareMixing.uniform_forgetting`. The walls are
the map's dichotomy: a web some power of which is positive forgets, and one that keeps its kinds
apart (the identity) or swaps them for ever (the swap) keeps where it started.
```

New

```text
Dividing by `v` reads each kind in its reproductive units. For a positive real matrix on
a finite nonempty set with positive right and left eigenvectors at the same positive root,
the least divided entry gives a geometric upper bound on the ratio error. This suggests
a connection with the two-kind counting result. The identity keeps its kinds apart and
the swap exchanges them at each step. For a fixed nonnegative real matrix on a finite nonempty set with an entrywise positive
power at some k > 0, `Representation.PerronPrimitive` gives convergence of the normalized
coordinates to a common level along the whole sequence. The level depends on the initial
profile through its left eigenvector weighting. For the two-kind swap the first normalized
coordinate from (1, -1) alternates forever.
```

### representation/Representation/PerronGap.lean — scope of the generalized-eigenvector statement

Old

```text
algebraic simplicity as a statement about the characteristic
polynomial (what is proved is that the generalized eigenspace at `ρ` is the line through `v`).
```

New

```text
algebraic simplicity as a statement about the characteristic
polynomial. On a finite nonempty index set, this module identifies the complex generalized
eigenline through a positive right eigenvector of a positive real matrix.
`Representation.PerronPrimitive` gives the same conclusion for any real matrix with a
positive right eigenvector at ρ and an entrywise positive power at some natural exponent.
```
