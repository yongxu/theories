# MP6 · perron3 · Stage 2

For a finite nonempty irreducible nonnegative real matrix, the closed-walk lengths have a positive gcd `h` independent of the base vertex. There are exactly `h` distinct complex peripheral eigenvalues, namely the rate `ρ` times the `h`-th roots of unity. The matrix is primitive exactly when `h = 1`, in which case every sufficiently high power is entrywise positive. The vertices have a surjective labelling modulo `h` under which every positive entry advances the label by one.

This report records the stage-2 build before the two fix passes. The [consolidated lane report](REPORT.md) covers the final file.

## Stage-2 theorems

The namespace is `Becoming.Representation.PerronIrreducible`. Below, a return at `i` of length `k` means `0 < (M ^ k) i i`. Write `hᵢ = period M i` and `ρ = rate (step M)`. A peripheral eigenvalue has modulus `ρ` and a nonzero complex eigenvector.

| Theorem | Statement | Principal proof calls |
|---|---|---|
| `period_dvd_return` | `hᵢ` divides each return length at `i`, including zero. | `Nat.setGcd_dvd_of_mem` |
| `dvd_period_iff` | A natural `d` divides `hᵢ` iff it divides every return length at `i`. | `Nat.dvd_setGcd_iff` |
| `period_pos` | Irreducibility gives `0 < hᵢ` at every vertex. | `irreducible_iff_walks`, `period_dvd_return`, `Nat.pos_of_dvd_of_pos` |
| `closed_iff_period_root` | For any complex `ω`, the return equations at `i` are equivalent to `ω^hᵢ = 1`. | `orderOf_dvd_iff_pow_eq_one`, `dvd_period_iff` |
| `peripheral_iff_period_root` | Under irreducibility, `‖ω‖ = 1` and existence of a nonzero eigenvector at `ρω` together are equivalent to `ω^hᵢ = 1`. | `peripheral_iff_closed`, `closed_iff_period_root` |
| `peripheral_spectrum_period` | Under irreducibility, `λ` is peripheral iff `λ = ρω` for some `ω` with `ω^hᵢ = 1`. | `peripheral_spectrum`, `closed_iff_period_root` |
| `period_eq` | Under irreducibility, `hᵢ = hⱼ` for every pair of vertices. | `irreducible_iff_walks`, `walk_append`, `period_dvd_return`, `dvd_period_iff`, `Nat.dvd_add_right` |
| `peripheral_ncard` | Under irreducibility, the set of peripheral complex eigenvalues has `Set.ncard` equal to `hᵢ`. | `peripheral_spectrum_period`, `irreducible_perron`, `period_pos`, `Set.ncard_image_of_injective`, `Complex.isPrimitiveRoot_exp`, `IsPrimitiveRoot.card_nthRootsFinset` |
| `zero_or_mem_of_mem_closure` | For an additively closed set `S` of naturals, every member of its additive monoid closure is zero or belongs to `S`. | `AddSubmonoid.closure_induction` |
| `eventual_mem_iff_gcd_dvd` | For an additively closed set `S` of naturals, every sufficiently large `n` belongs to `S` iff `Nat.setGcd S` divides `n`. | `Nat.exists_mem_closure_of_ge`, `Nat.setGcd_dvd_of_mem`, `zero_or_mem_of_mem_closure` |
| `mem_of_consecutive_of_square_le` | If an additively closed set of naturals contains `s` and `s+1`, it contains every `n ≥ s²`, including the cases `s = 0, 1`. | `frobeniusNumber_pair`, `frobeniusNumber_iff`, `AddSubmonoid.closure_mono`, `zero_or_mem_of_mem_closure` |
| `eventual_return_iff_period_dvd` | For any nonnegative matrix, the sufficiently large return lengths at `i` are exactly the multiples of `hᵢ`. | `eventual_mem_iff_gcd_dvd`, `walk_append` |
| `period_attained_by_returns` | Under irreducibility, above any bound there is a return length `k` such that `k+hᵢ` is also a return length and `gcd(k,k+hᵢ) = hᵢ`. | `eventual_return_iff_period_dvd`, `period_pos`, `Nat.dvd_add_right`, `Nat.dvd_gcd` |
| `eventually_positive_power` | Under irreducibility, `hᵢ = 1` at one vertex implies that every sufficiently high power of `M` is positive at every entry. | `eventual_return_iff_period_dvd`, `irreducible_iff_walks`, `Finite.exists_max`, `walk_append` |
| `primitive_iff_irreducible_period_one` | At any chosen vertex, `M.IsPrimitive ↔ M.IsIrreducible ∧ hᵢ = 1`. | `Matrix.IsPrimitive.isIrreducible`, `positive_incoming`, `walk_append`, `period_dvd_return`, `eventually_positive_power`, `primitive_iff_positive_power` |
| `positive_power_iff_only_perron` | Under irreducibility, an entrywise positive power at a positive exponent exists iff every peripheral eigenvalue equals `ρ`. | `primitive_only_one`, `peripheral_spectrum`, `peripheral_spectrum_period`, `peripheral_ncard`, both primitivity equivalences |
| `cyclic_classes` | Under irreducibility, some onto labelling into `ZMod hᵢ` gives each endpoint the residue of every walk length to it from `i`. Every positive edge adds one. | `irreducible_iff_walks`, `walk_append`, `period_dvd_return`, `period_pos`, `positive_incoming` on the transpose, `ZMod.natCast_eq_zero_iff`, `ZMod.natCast_zmod_surjective` |
| `period_one_of_diagonal` | For irreducible `M`, one positive diagonal entry gives period one at every vertex. | `period_eq`, `period_dvd_return`, `Nat.dvd_one` |
| `cycle_period` | At every vertex of the unit shift on `Fin (n+1)`, the period is `n+1`. | `cycle_irreducible`, `cycle_return_iff`, `period_eq`, `period_dvd_return`, `dvd_period_iff` |
| `swap_period` | Both vertices of the stock two-kind swap have period two. | `cycle_period` after identifying `swap2` with the length-two cycle |
| `golden_period` | The stock golden matrix with rows `(2,1)` and `(1,1)` is primitive, has period one at both vertices, and has rate `(3 + √5)/2`. | `primitive_iff_positive_power`, `period_one_of_diagonal`, `Perron.golden_rate` |

Lean also generated `ClosedAt.eq_1`, which unfolds the stage-1 return predicate, and `period.congr_simp`, which transports the period across equal matrices and base vertices. At the stage-2 build, all stage-1 statements and proofs were byte-identical to the saved copy. Fix pass 1 subsequently removed the redundant nonzero-phase premise from `rotated_generalized`, updated its caller `peripheral_line`, and replaced the reducibility proof in `fixed_vertex_wall` with a direct induction. The wall’s statement stayed the same.

## Stage-2 build before the fix passes

**Clean.** The final guarded build with warnings as errors and the final guarded axiom check both exited `0`. The full module has **118 constants and 62 theorems**. Stage 2 added 21 explicitly stated theorems and the two generated declarations above. The module-wide axiom set is exactly `Quot.sound`, `Classical.choice`, and `propext`. Build log (`file-2.log`, in the row's working folder, not kept here) · Axiom log (`axioms-2.log`, in the row's working folder, not kept here)

| Lean file | SHA-256 |
|---|---|
| [Representation/PerronIrreducible.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation/PerronIrreducible.lean) | `e58731e9d48c216df8fa6c2f64660b0bf139da072de00051cf2914925e5bf13a` |
| olean/Ax.lean (`Ax.lean`, in the row's working folder, not kept here), runner-generated checker | `7c7c53483cccdb03991fdc9b635c7d14322e2d3b71e85fb82fd4be7371d64f17` |

## Frozen targets

| Target | Verdict |
|---|---|
| A · Period | **Proved and strengthened.** The period is positive under irreducibility and satisfies both gcd divisibility properties. Two actual return lengths attain that gcd arbitrarily far out. |
| B · Peripheral roots | **Proved.** The phase and eigenvalue equivalences use the stage-1 return criterion. |
| C · Base vertex | **Proved.** Inserting a return at one vertex between fixed outward and return walks from another gives divisibility in both directions. |
| D · Count | **Proved.** The set of distinct peripheral eigenvalues has natural cardinality exactly the period. Multiplication by the positive rate is injective on the finite set of roots. |
| E · Primitivity | **Proved.** Period one gives a common threshold for positivity of all entries at every larger exponent. Primitivity uses `eventual_return_iff_period_dvd` through `eventual_mem_iff_gcd_dvd`. The standalone consecutive-length bound was outside that proof and was removed in fix pass 2. The equivalence with a sole peripheral eigenvalue is retained. |
| F · Cyclic classes | **Proved.** Walk lengths from the base determine the labels modulo the period. Following positive edges reaches every residue. |
| G · Instances | **Proved.** The swap has period two, a cycle has its length as period, and the golden matrix has period one. The positive-diagonal lemma applies at every vertex of an irreducible matrix with one self-loop. |

## Existing stock

At the pin, Mathlib already provides the gcd of an arbitrary set of naturals, eventual membership of its large multiples in the additive monoid closure, the two-generator Frobenius theorem, and the count of distinct complex roots of unity. Stage 1 supplied the one-vertex spectral criterion, walk concatenation, primitive dominance in phase form, and the cycle’s return lengths. The golden matrix’s rate comes from the stock Perron theorem by proof term.

## Remaining scope

All seven stage-2 targets are proved. The module leaves open simplicity as a root of the characteristic polynomial, explicit block form after permuting the vertices, the general reducible spectral classification, and Gelfand’s formula for a matrix without a positive eigenvector.
