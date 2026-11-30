# MP6 perron3 registry handoff

## 1. Core package table

No core module or L1 table row. The lane adds `representation/Representation/PerronIrreducible.lean` as the fifth root of the Mathlib-side `Representation` library.

## 2. Region note

`Representation.PerronIrreducible` in chapter 08

```text
For a finite nonempty irreducible nonnegative real matrix of period h and rate ρ, the outer eigenvalues are the h values ρω with ω^h = 1, and some M^k with k > 0 is entrywise positive iff h = 1 (row MP6 perron3, 08)
```

## 3. Checker text

`representation/check_perron_irreducible.py`, following `check_perron_primitive.py`.

First docstring line

```text
Check the peripheral eigenvalues, period and cyclic classes of a finite nonempty irreducible nonnegative real matrix, and the equivalence of period one with an entrywise positive power at a positive exponent.
```

Import sentence

```text
`Representation.PerronIrreducible` imports `Representation.PerronPrimitive`, `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs` and `Mathlib.NumberTheory.FrobeniusNumber`, so it is compiled with Lean 4.30.0-rc2 against the installed Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default `~/repos/生生不息`).
```

SCOPE

```text
Take a real square matrix M on a finite index type with decidable equality. Write A for its complexification and rho for the rate of its action on real profiles. Eigenvalues have a nonzero complex eigenvector. Irreducibility means M is nonnegative and each ordered pair has a positive entry in some M^k with k > 0. Primitivity means M is nonnegative and one such exponent works for every pair. A return at i has length k when (M^k)_ii > 0. The period at i divides every return length there and is divisible by every common divisor. For complex omega the equations omega^k = 1 for all returns at i are equivalent to omega raised to the period being one. For a set of naturals closed under addition, membership above some threshold is equivalent to divisibility by its gcd. Thus for nonnegative M the sufficiently large returns at i are precisely the multiples of its period. Now assume the index type is nonempty and M is irreducible. Some positive power of I + M is entrywise positive, rho > 0, and M has a positive right eigenvector v at rho. For any such v, every nonnegative nonzero real eigenvector has eigenvalue rho and is a positive multiple of v, and a positive left eigenvector exists at rho. If Au = lambda u with u nonzero and abs(lambda) = rho, then abs(u_i) = c v_i at every i for one c > 0, and the unit phase at j equals lambda/rho times the unit phase at i whenever M_ij > 0. Independently, for a finite family of real weights a_j >= 0 and complex z_j, if s is their weighted sum and abs(s) equals the weighted sum of abs(z_j), then abs(s) z_j = abs(z_j) s wherever a_j > 0. Under the same irreducibility and nonemptiness assumptions, the period h is positive and independent of i. Above any bound there are returns k and k+h at i whose gcd is h. The eigenvalues of modulus rho form a finite set of exactly h distinct values rho omega with omega^h = 1. For each such omega, mu is an eigenvalue iff omega mu is. Given v as above, there are unit phases phi with phi_j = omega phi_i on every positive entry such that the complex vectors killed by some power of A - rho omega I are exactly the complex multiples of the vector with coordinates phi_i v_i. For any prescribed unit phases advancing by omega on the positive entries and any natural m, each vector killed by the m-th power lies on the corresponding line. At omega = 1 the generalized Perron line is the span of v. Walk lengths from any fixed vertex label all vertices onto the residues modulo h, and each positive entry advances the label by one. A positive diagonal entry forces h = 1. For any finite nonempty real matrix and chosen vertex, primitivity is equivalent to irreducibility and period one there. Under irreducibility, period one makes all sufficiently high powers entrywise positive, and some entrywise positive power at k > 0 exists iff rho is the only eigenvalue of modulus rho. For primitive M, omega satisfies the return equations at a chosen vertex iff omega = 1, and abs(omega) = 1 together with an eigenvalue at rho omega also holds iff omega = 1. The unit shift on n+1 vertices is irreducible and has rate one, period n+1 and all (n+1)-th roots of unity as peripheral eigenvalues. The two-vertex swap has period two and eigenvalue -1 with no entrywise positive power. The two-vertex identity fixes two independent nonnegative vectors at its rate one. The swap beside a fixed vertex has rate one and eigenvalue -1, which fails the length-one return equation there. The matrix with rows (2,1) and (1,1) is primitive with period one and rate (3+sqrt(5))/2. Open here are characteristic-polynomial simplicity, cyclic block form after a permutation, a general classification for reducible matrices, and Gelfand's formula without a positive eigenvector.
```

## 4. Stale sentences in stock modules

Paths below are relative to the `representation/` package. Each old passage is a literal replacement target.

### PerronGap header · parent row, for assembly

`Representation/PerronGap.lean`

Old

```text
*Not proved here.* Perron–Frobenius for irreducible but imprimitive matrices (the cyclic structure
of the peripheral spectrum); the second eigenvalue's exact modulus (the gap above is a bound, not
the ratio of the two largest moduli); algebraic simplicity as a statement about the characteristic
polynomial (what is proved is that the generalized eigenspace at `ρ` is the line through `v`).
```

New

```text
The bound above leaves the second eigenvalue's exact modulus open. The generalized Perron line
does not state simplicity as a root of the characteristic polynomial.
For a finite nonempty irreducible nonnegative real matrix with rate `ρ` and return period `h`,
`Representation.PerronIrreducible` identifies the eigenvalues of modulus `ρ` as the `h` distinct
values `ρ ω` with `ω ^ h = 1`, and labels the kinds onto the residues modulo `h`, advancing
by one on every positive entry.
```

### PerronPrimitive header · parent row, for assembly

`Representation/PerronPrimitive.lean`

Old

```text
Each of the three walls drops the premise that some power is entrywise positive.
The two-kind swap is the wall for settling. It fixes the ones on both sides, so it has the
positive left eigenvector, but the first ratio of `(1, -1)` alternates between one and minus one.
For the generalized Perron line, the two-kind identity fixes every complex vector, including
`(1, 0)` outside the line of the ones. For the positive left eigenvector, the matrix with
rows `(2, 0)` and `(1, 1)` doubles the ones, while its left eigenvectors at two vanish
in the second coordinate.
```

New

```text
Each of the three walls drops the premise that some power is entrywise positive.
The two-kind swap is the wall for settling. It fixes the ones on both sides, so it has the
positive left eigenvector, but the first ratio of `(1, -1)` alternates between one and minus one.
For the generalized Perron line, the two-kind identity fixes every complex vector, including
`(1, 0)` outside the line of the ones. For the positive left eigenvector, the matrix with
rows `(2, 0)` and `(1, 1)` doubles the ones, while its left eigenvectors at two vanish
in the second coordinate.

The swap has period two. More generally, for a finite nonempty irreducible nonnegative real
matrix, `Representation.PerronIrreducible` proves that the period is one exactly when some
positive exponent gives an entrywise positive power. With period `h` and rate `ρ`, the
eigenvalues of modulus `ρ` are exactly the `h` values `ρ ω` with `ω ^ h = 1`. Given a positive
right eigenvector at `ρ`, the complex generalized eigenspace at each such value is a line.
```

### Perron header on the pinned imports · offered to its owner

`Representation/Perron.lean`

Old

```text
Mathlib's own `Matrix.linftyOpNormedRing` and `Matrix.IsPrimitive` are not compiled at this pin, so
the step is taken as an operator and primitivity is spelled out as its premise (a positive power with
positive entries).
```

New

```text
This module takes the step as an operator and spells out the primitivity premise.
For a finite real square matrix, `Representation.PerronIrreducible.primitive_iff_positive_power`
identifies `Matrix.IsPrimitive M` with entrywise nonnegativity and an entrywise positive
power at some exponent `k > 0`.
```

### Perron header on open results and bridges · offered to its owner

`Representation/Perron.lean`

Old

```text
Simplicity as a root of the characteristic polynomial, and the irreducible but imprimitive case,
are not proved there either. The existence proof is classical
(compactness, choice). At landing, once Mathlib's `Analysis.Matrix.Normed` and
`LinearAlgebra.Matrix.Irreducible.Defs` are compiled at the pin, two bridges are owed:
`rate (step M)` equals `rate M` in `Matrix.linftyOpNormedRing` (`Matrix.linfty_opNorm_eq_opNorm`),
and `Matrix.IsPrimitive M` is the premise spelled out here (nonnegative, with a positive power).
```

New

```text
The existence proof here is classical (compactness, choice). For a finite nonempty irreducible
nonnegative real matrix, `Representation.PerronIrreducible` gives a positive eigenvector at the
positive rate `ρ`. The return period `h` is independent of the vertex, and the eigenvalues of
modulus `ρ` are exactly the `h` distinct values `ρ ω` with `ω ^ h = 1`. Given a positive right
eigenvector at `ρ`, each of these values has a one-dimensional complex generalized eigenspace.
Characteristic-polynomial simplicity remains open. The same module identifies Mathlib primitivity
with entrywise nonnegativity and an entrywise positive power at positive exponent for finite real
square matrices. The comparison of `rate (step M)` with `rate M` in
`Matrix.linftyOpNormedRing` through `Matrix.linfty_opNorm_eq_opNorm` remains open.
```

### Perron existence docstring on the pinned import · offered to its owner

`Representation/Perron.lean`

Old

```text
Mathlib's `Matrix.IsPrimitive` is this premise;
its module is not compiled at the pin, so the premise is spelled out.
```

New

```text
For finite real square matrices, `Representation.PerronIrreducible.primitive_iff_positive_power`
identifies the premise spelled out here (nonnegativity and an entrywise positive power at a
positive exponent) with Mathlib's `Matrix.IsPrimitive`.
```
