# MP6 · perron3 · Peripheral spectrum of an irreducible matrix

For a finite nonempty irreducible real matrix, the positive rate `ρ` has positive right and left eigenvectors, and the generalized eigenspace at `ρ` is a complex line. The gcd `h` of the return lengths is positive and independent of the vertex, and the finite set of peripheral eigenvalues consists of exactly `h` values, the rate times the `h`-th roots of unity. Each allowed phase rotates the full eigenvalue set onto itself and carries the Perron line to the generalized eigenspace at the rotated rate. Walk lengths from a base vertex label the vertices onto the residues modulo `h`, with every positive edge advancing by one. An entrywise positive power at positive exponent exists exactly when `h = 1`, equivalently when `ρ` is the only peripheral eigenvalue.

## Theorems and proof calls

All declarations are in `Becoming.Representation.PerronIrreducible`. Matrix statements use finite real square matrices. The Perron results use a nonempty index set. Write `A` for the complexification of `M`, `v` for a positive right eigenvector at `ρ = rate (step M)` when specified, and `hᵢ = period M i`. A return of length `k` at `i` means `(M ^ k) i i > 0`. The condition `C(i,ω) = ClosedAt M i ω` requires `ω^k = 1` for every such return. Every eigenvalue has a nonzero eigenvector, and a peripheral eigenvalue has modulus `ρ`.

### Perron vectors and the phase equation

| Theorem | Statement | Principal proof calls |
|---|---|---|
| `weighted_sum_phase` | If `a ≥ 0`, `s = ∑ aⱼ • zⱼ` and `‖s‖ = ∑ aⱼ ‖zⱼ‖`, then `‖s‖ zⱼ = ‖zⱼ‖ s` wherever `aⱼ > 0`, including when `s = 0`. | `Finset.add_sum_erase`, `norm_sum_le`, `sameRay_iff_norm_add`, `sameRay_iff_norm_smul_eq` |
| `irreducible_iff_walks` | Irreducibility is equivalent to entrywise nonnegativity and, for each ordered pair, a positive entry in some positive power. | `Matrix.isIrreducible_iff_exists_pow_pos` |
| `primitive_iff_positive_power` | Primitivity is equivalent to entrywise nonnegativity and one positive exponent whose power is positive everywhere. | `Matrix.isPrimitive_iff` |
| `shift_nonneg` | If `M ≥ 0` entrywise, then `I + M ≥ 0` entrywise. | `Matrix.one_apply`, `Matrix.add_apply` |
| `pow_le_shift_pow` | For `M ≥ 0` and `r ≤ a`, every entry of `M^r` is at most the corresponding entry of `(I + M)^a`. | `Perron.pow_entry_nonneg`, `shift_nonneg`, `Finset.sum_le_sum` |
| `shift_positive_power` | If `M` is irreducible, some positive power of `I + M` is entrywise positive. | `irreducible_iff_walks`, `Finite.exists_max`, `pow_le_shift_pow` |
| `shift_eigen_iff` | For every real vector `x` and real `r`, `(I + M)x = (1 + r)x ↔ Mx = rx`. | `Matrix.add_mulVec`, `Matrix.one_mulVec`, `add_smul` |
| `positive_incoming` | Every vertex of an irreducible matrix has a positive incoming entry, including on a singleton. | `irreducible_iff_walks`, `Perron.pow_entry_nonneg`, `Finset.sum_pos_iff_of_nonneg` |
| `irreducible_perron` | Irreducibility gives `ρ > 0` and a positive right eigenvector at `ρ`. | `Perron.exists_pos_eigen_of_primitive` at `I + M`, `Perron.rate_eq_of_eigen` at `M`, `shift_positive_power`, `shift_nonneg`, `shift_eigen_iff`, `positive_incoming` |
| `irreducible_unique` | Given irreducibility and a Perron vector `v`, every nonnegative nonzero real eigenvector has eigenvalue `ρ` and is a positive multiple of `v`. | `Perron.pos_eigen_unique_of_primitive` at `I + M`, `shift_positive_power`, `shift_nonneg`, `shift_eigen_iff` |
| `irreducible_left` | Given irreducibility and a Perron vector, there is a positive left eigenvector at `ρ`. | `PerronPrimitive.primitive_left_eigen` at `I + M`, `shift_positive_power`, `shift_nonneg`, `shift_eigen_iff` |
| `irreducible_generalized` | Given irreducibility and a Perron vector `v`, every vector killed by `(A − ρI)^m` is a complex multiple of `v`, for each natural `m`. | `PerronPrimitive.primitive_generalized` at `I + M`, `shift_positive_power`, `shift_eigen_iff` |
| `wielandt_phase` | Given irreducibility, a Perron vector `v`, and `Au = λu` with `u ≠ 0` and `‖λ‖ = ρ`, all moduli equal `c vᵢ` for one `c > 0`. No coordinate vanishes, and normalized phases advance by `λ/ρ` on every positive entry. | `irreducible_left`, `irreducible_unique`, `irreducible_perron`, `weighted_sum_phase`, `dotProduct_mulVec`, `Finset.sum_eq_sum_iff_of_le` |

### Closed walks and spectral rotation

| Theorem | Statement | Principal proof calls |
|---|---|---|
| `walk_append` | For `M ≥ 0`, positive entries from `i` to `j` at length `a` and from `j` to `l` at length `b` give a positive entry from `i` to `l` at length `a+b`. | `Perron.pow_entry_nonneg`, `pow_add`, `Finset.sum_pos_iff_of_nonneg` |
| `phase_along_walk` | For `M ≥ 0`, the edge equation `φⱼ = ωφᵢ` extends to `φⱼ = ωᵏφᵢ` wherever `(M^k) i j > 0`. | `Perron.pow_entry_nonneg`, `Matrix.mul_apply`, `Finset.sum_pos_iff_of_nonneg` |
| `phases_of_closed` | Irreducibility and `C(i₀,ω)` imply `‖ω‖ = 1` and give unit phases `φ` satisfying the edge equation. | `irreducible_iff_walks`, `walk_append`, `pow_eq_one_iff_of_nonneg` |
| `phase_mulVec` | For `M ≥ 0` and unit edge phases advancing by `ω`, `A(φz)ᵢ = ωφᵢ(Az)ᵢ` for every complex vector `z`. | `EdgePhases.edge`, `Finset.mul_sum` |
| `rotate_eigen` | For nonnegative `M` and unit edge phases `φ` advancing by `ω`, `Az = μz` implies `A(φz) = (ωμ)(φz)`, and multiplication by `φ` preserves the support of `z`. | `phase_mulVec`, `EdgePhases.unit` |
| `peripheral_iff_closed` | For irreducible `M`, `‖ω‖ = 1` and existence of an eigenvector at `ρω` together are equivalent to `C(i₀,ω)`. | `irreducible_perron`, `wielandt_phase`, `phase_along_walk`, `phases_of_closed`, `rotate_eigen`, `PerronGap.mulVec_ofReal_eigen` |
| `peripheral_spectrum` | For irreducible `M`, `λ` is an eigenvalue of modulus `ρ` iff `λ = ρω` for some `ω` satisfying `C(i₀,ω)`. | `irreducible_perron`, `peripheral_iff_closed` |
| `two_return_gcd` | If `C(i,ω)` holds and lengths `a,b` both give positive returns at `i`, then `ω^(gcd a b) = 1`. | `pow_gcd_eq_one` |
| `rotation_iff` | For irreducible `M` and `C(i₀,ω)`, `μ` is an eigenvalue iff `ωμ` is an eigenvalue. | `phases_of_closed`, `rotate_eigen`, `inv_pow` |
| `rotated_generalized` | Given irreducibility, a Perron vector `v`, and unit vertex phases `φ` advancing by `ω` on positive edges, every vector killed by `(A − ρωI)^m` is a complex multiple of `φv`. | `positive_incoming`, `EdgePhases.edge`, `EdgePhases.unit`, `irreducible_generalized`, `SemiconjBy.pow_right`, `Matrix.diagonal_mul`, `Matrix.mul_diagonal`, `Matrix.mulVec_diagonal` |
| `peripheral_line` | Given irreducibility, a Perron vector `v` and `C(i₀,ω)`, there are unit edge phases `φ` for which annihilation by some power of `A − ρωI` is equivalent to membership in the complex line through `φv`. | `phases_of_closed`, `rotated_generalized`, `rotate_eigen`, `PerronGap.mulVec_ofReal_eigen` |

### Primitive case, walls, and cycles

| Theorem | Statement | Principal proof calls |
|---|---|---|
| `primitive_only_one` | For primitive `M`, both `C(i₀,ω)` and the unit-phase peripheral eigenvalue condition hold exactly at `ω = 1`. | `Matrix.IsPrimitive.isIrreducible`, `positive_incoming`, `walk_append`, `peripheral_iff_closed` |
| `swap_parity` | For every `m`, the two-kind swap has power `I` at `2m` and power `swap2` at `2m+1`. | `PerronGap.swap2_mul_self`, `pow_mul`, `pow_succ` |
| `swap_return_wall` | The swap is irreducible, has no entrywise positive power, satisfies `C(0,−1)`, and has eigenvalue `−1` of modulus its rate. | `PerronGap.swap_wall`, `PerronGap.swap2_mul_self`, `irreducible_iff_walks`, `swap_parity`, `peripheral_iff_closed` |
| `identity_irreducibility_wall` | The two-kind identity is nonnegative and reducible, has rate one, and fixes the linearly independent vectors `(1,0)` and `(1,1)`. | `PerronGap.identity_wall`, `irreducible_iff_walks`, `linearIndependent_fin2` |
| `fixed_vertex_wall` | The nonnegative swap beside a fixed vertex is reducible and fixes the ones at rate one. Its eigenvalue `−1` has modulus one and violates the return equation at the fixed vertex at length one. | `Perron.rate_eq_of_eigen`, `irreducible_iff_walks`, `pow_succ'`, `Matrix.mul_apply`, `Fin.sum_univ_three`. Row 2 keeps the entry to vertex 0 zero in every power. |
| `cycle_power` | On `Fin (n+1)`, the entry from `i` to `j` in power `k` is one if `j = i+k` modulo `n+1`, and zero otherwise. | `Matrix.one_apply`, `Matrix.mul_apply`, `Finset.sum_ite_eq` |
| `cycle_irreducible` | The unit shift on `Fin (n+1)` is irreducible, including when `n = 0`. | `irreducible_iff_walks`, `cycle_power` |
| `cycle_rate` | The unit shift on `Fin (n+1)` has rate one. | `cycle_irreducible`, `Perron.rate_eq_of_eigen` on the ones |
| `cycle_return_iff` | At vertex zero, power `k` of the unit shift has a positive return entry iff `n+1` divides `k`. | `cycle_power`, simplification by cases on divisibility |
| `cycle_peripheral` | For the unit shift on `Fin (n+1)`, `ω` has norm one and is an eigenvalue iff `ω^(n+1) = 1`. | `peripheral_iff_closed`, `cycle_irreducible`, `cycle_rate`, `cycle_return_iff` |

### Period and exact count

| Theorem | Statement | Principal proof calls |
|---|---|---|
| `period_dvd_return` | `hᵢ` divides each return length at `i`, including zero. | `Nat.setGcd_dvd_of_mem` |
| `dvd_period_iff` | A natural `d` divides `hᵢ` iff it divides every return length at `i`. | `Nat.dvd_setGcd_iff` |
| `period_pos` | Irreducibility gives `0 < hᵢ` at every vertex. | `irreducible_iff_walks`, `period_dvd_return`, `Nat.pos_of_dvd_of_pos` |
| `closed_iff_period_root` | For any complex `ω`, the return equations at `i` are equivalent to `ω^hᵢ = 1`. | `orderOf_dvd_iff_pow_eq_one`, `dvd_period_iff` |
| `peripheral_iff_period_root` | Under irreducibility, `‖ω‖ = 1` and existence of a nonzero eigenvector at `ρω` together are equivalent to `ω^hᵢ = 1`. | `peripheral_iff_closed`, `closed_iff_period_root` |
| `peripheral_spectrum_period` | Under irreducibility, `λ` is peripheral iff `λ = ρω` for some `ω` with `ω^hᵢ = 1`. | `peripheral_spectrum`, `closed_iff_period_root` |
| `period_eq` | Under irreducibility, `hᵢ = hⱼ` for every pair of vertices. | `irreducible_iff_walks`, `walk_append`, `period_dvd_return`, `dvd_period_iff`, `Nat.dvd_add_right` |
| `peripheral_ncard` | For irreducible `M`, the set of complex eigenvalues of modulus `ρ` is finite and its `Set.ncard` equals `hᵢ`. | `peripheral_spectrum_period`, `period_pos`, `irreducible_perron`, `Polynomial.mem_nthRootsFinset`, `Finset.finite_toSet`, `Set.Finite.image`, `Set.ncard_image_of_injective`, `Set.ncard_coe_finset`, `Complex.isPrimitiveRoot_exp`, `IsPrimitiveRoot.card_nthRootsFinset` |

### Eventual returns, primitivity, and cyclic classes

| Theorem | Statement | Principal proof calls |
|---|---|---|
| `zero_or_mem_of_mem_closure` | For an additively closed set `S` of naturals, every member of its additive monoid closure is zero or belongs to `S`. | `AddSubmonoid.closure_induction` |
| `eventual_mem_iff_gcd_dvd` | For an additively closed set `S` of naturals, every sufficiently large `n` belongs to `S` iff `Nat.setGcd S` divides `n`. | `Nat.exists_mem_closure_of_ge`, `Nat.setGcd_dvd_of_mem`, `zero_or_mem_of_mem_closure` |
| `eventual_return_iff_period_dvd` | For any nonnegative matrix, the sufficiently large return lengths at `i` are exactly the multiples of `hᵢ`. | `eventual_mem_iff_gcd_dvd`, `walk_append` |
| `period_attained_by_returns` | Under irreducibility, above any bound there is a return length `k` such that `k+hᵢ` is also a return length and `gcd(k,k+hᵢ) = hᵢ`. | `eventual_return_iff_period_dvd`, `period_pos`, `Nat.dvd_add_right`, `Nat.dvd_gcd` |
| `eventually_positive_power` | Under irreducibility, `hᵢ = 1` at one vertex implies that every sufficiently high power of `M` is positive at every entry. | `eventual_return_iff_period_dvd`, `irreducible_iff_walks`, `Finite.exists_max`, `walk_append` |
| `primitive_iff_irreducible_period_one` | At any chosen vertex, `M.IsPrimitive ↔ M.IsIrreducible ∧ hᵢ = 1`. | `Matrix.IsPrimitive.isIrreducible`, `positive_incoming`, `walk_append`, `period_dvd_return`, `eventually_positive_power`, `primitive_iff_positive_power` |
| `positive_power_iff_only_perron` | Under irreducibility, an entrywise positive power at a positive exponent exists iff every peripheral eigenvalue equals `ρ`. | `primitive_only_one`, `peripheral_spectrum`, `peripheral_spectrum_period`, `peripheral_ncard`, `primitive_iff_positive_power`, `primitive_iff_irreducible_period_one`, `Set.ncard_singleton` |
| `cyclic_classes` | Under irreducibility, some onto labelling into `ZMod hᵢ` gives each endpoint the residue of every walk length to it from `i`. Every positive edge adds one. | `irreducible_iff_walks`, `walk_append`, `period_dvd_return`, `period_pos`, `positive_incoming` on the transpose, `ZMod.natCast_eq_zero_iff`, `ZMod.natCast_zmod_surjective` |
| `period_one_of_diagonal` | For irreducible `M`, one positive diagonal entry gives period one at every vertex. | `period_eq`, `period_dvd_return`, `Nat.dvd_one` |
| `cycle_period` | At every vertex of the unit shift on `Fin (n+1)`, the period is `n+1`. | `cycle_irreducible`, `cycle_return_iff`, `period_eq`, `period_dvd_return`, `dvd_period_iff` |
| `swap_period` | Both vertices of the stock two-kind swap have period two. | `cycle_period` after identifying `swap2` with the length-two cycle |
| `golden_period` | The stock golden matrix with rows `(2,1)` and `(1,1)` is primitive, has period one at both vertices, and has rate `(3 + √5)/2`. | `primitive_iff_positive_power`, `period_one_of_diagonal`, `Perron.golden_rate` |

### Generated theorems

| Theorem | Statement | Origin |
|---|---|---|
| `EdgePhases.unit` | Given edge phases, each coordinate has norm one. | Structure projection |
| `EdgePhases.edge` | Given edge phases and `M i j > 0`, `φⱼ = ωφᵢ`. | Structure projection |
| `ClosedAt.eq_1` | `ClosedAt M i ω` unfolds to `ω^k = 1` for every `k` with a positive return entry at `i`. | Defining equation |
| `ClosedAt.congr_simp` | Equal matrices, base vertices and phases give equal return predicates. | Simplifier congruence |
| `period.congr_simp` | Equal matrices and equal base vertices give equal periods. | Simplifier congruence |
| `swapFixed.eq_1` | `swapFixed` unfolds to the two-kind swap beside the fixed third vertex. | Defining equation |
| `cycle.eq_1` | `cycle n` unfolds to the matrix with entry one exactly at `i+1 = j` in `Fin (n+1)`. | Defining equation |

## Last build

**Clean.** The guarded Lean 4.30.0-rc2 build with warnings treated as errors and the guarded axiom check each exited `0`. The module contains **112 constants and 61 theorems** (54 explicitly stated and seven generated). The union of axioms over all module constants is exactly `Quot.sound`, `Classical.choice`, and `propext`. [Build log](build.log) · [Axiom log](axioms.log)

| Lean file | SHA-256 |
|---|---|
| [Representation/PerronIrreducible.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation/PerronIrreducible.lean) | `551284d2e64261fc49eef32a7f696fe91e36d406e3a7ccc90c17f1d534b6ebd3` |
| olean/Ax.lean (`Ax.lean`, in the row's working folder, not kept here) | `7c7c53483cccdb03991fdc9b635c7d14322e2d3b71e85fb82fd4be7371d64f17` |

## Frozen targets

### Stage 1

1. **Proved.** A common positive exponent for `I + M` comes from the maximum of finitely many pairwise witness lengths.
2. **Proved.** Existence, uniqueness on the nonnegative cone, the left eigenvector and the generalized Perron line call the four requested primitive results at `I + M`. The positive right eigenvector identifies the rate of `M`.
3. **Proved.** The finite triangle-equality theorem uses the requested cross-multiplied form.
4. **Proved.** Pairing the entrywise modulus inequality with a positive left eigenvector forces equality in every row and yields the edge phase equation.
5. **Proved.** The one-vertex iff derives the unit modulus from a positive-length return. The arbitrary-`λ` classification and two-return gcd corollary both follow.
6. **Proved in both directions.** Rotation preserves support and the eigenvalue set. The diagonal of the reciprocal phases transports generalized vectors back to the Perron line. Every multiple of the rotated Perron vector is already killed at exponent one.
7. **Proved.** For a positive power at exponent `k > 0`, there are returns at `k` and `k+1`. Together their equations force `ω = 1`.
8. **Proved.** The swap realizes a peripheral `−1` through the return criterion. The identity witnesses failure of uniqueness without irreducibility. The swap beside a fixed vertex witnesses failure of the forward return criterion without irreducibility.
9. **Proved.** The cycle instance covers every positive cycle length and calls the one-vertex iff. Its agreement with row RS at a single cycle is a recognition.
10. **Proved.** The primitivity bridge directly restates Mathlib’s `Matrix.isPrimitive_iff`.

### Stage 2

| Target | Verdict |
|---|---|
| A · Period | **Proved and strengthened.** The period is positive under irreducibility and satisfies both gcd divisibility properties. Two actual return lengths attain that gcd arbitrarily far out. |
| B · Peripheral roots | **Proved.** The phase and eigenvalue equivalences use the stage-1 return criterion. |
| C · Base vertex | **Proved.** Inserting a return at one vertex between fixed outward and return walks from another gives divisibility in both directions. |
| D · Count | **Pushed further.** Finiteness is an explicit conjunct, and the natural cardinality of the set of distinct peripheral eigenvalues equals the period. Multiplication by the positive rate is injective on the finite set of roots. |
| E · Primitivity | **Proved as revised.** Primitivity is equivalent to irreducibility and period one. Sufficiently long returns at a vertex are exactly the multiples of its period, giving eventual entrywise positivity at period one. Under irreducibility, a positive power is equivalent to the rate being the only peripheral eigenvalue. The originally requested standalone bound from two consecutive lengths was proved in stage 2 and removed under the row’s [second fix brief](FIX-2.md) because no proof called it and it restated Mathlib’s `frobeniusNumber_pair`. |
| F · Cyclic classes | **Proved.** Walk lengths from the base determine the labels modulo the period. Following positive edges reaches every residue. |
| G · Instances | **Proved.** The swap has period two, a cycle has its length as period, and the golden matrix has period one. The positive-diagonal lemma applies at every vertex of an irreducible matrix with one self-loop. |

## Existing stock

The stock Perron modules supply the primitive right and left eigenvectors, uniqueness and the generalized Perron line, strict dominance through a computable gap, the identity and swap examples, and the golden matrix’s rate. Applying the primitive results to `I + M` gives the Perron data under irreducibility. Mathlib supplies the matrix predicates and walk characterization, two-term triangle equality via `SameRay`, the gcd and multiplicative-order lemmas, eventual membership of large gcd multiples in the additive closure, and the cardinality of the finite complex root set. The stock search found no finite weighted-sum phase theorem or general one-vertex peripheral classification.

## What stays unproved

Simplicity as a root of the characteristic polynomial, cyclic block form after an explicit permutation, the general reducible spectral classification, and Gelfand’s formula for a matrix without a positive eigenvector remain open here. Row RS’s single-cycle agreement is a recognition. Its `ResidueSpectrum.lean.txt` is stored outside the build.
