# MP6 · perron3 · Fix pass 1

All six review items are complete. The final guarded build and axiom check both exited `0`. Only one theorem signature changed.

## Changed statement

`rotated_generalized` — For a finite nonempty irreducible real matrix with positive right eigenvector `v` at its rate `ρ` and unit vertex phases `φ` satisfying `φ j = ω * φ i` on every positive entry `M i j`, every complex vector killed by `(A − ρωI)^m` is a complex multiple of the coordinatewise product `φv`, for every natural `m`, where `A` is the complexification of `M`.

## Review fixes

1. **Primitive phase.** The `primitive_only_one` docstring states both equivalences for a finite nonempty nonnegative matrix with an entrywise positive power at positive exponent. The return equations hold exactly at `ω = 1`, and `ω` has norm one with `ρω` an eigenvalue exactly at `ω = 1`. The corollary supplies no quantitative gap. For a nonzero eigenvector at `λ ≠ ρ` under those matrix premises, the stock `PerronGap.primitive_dominance` gives `‖λ‖ < ρ` through `PerronGap.primitive_strict`.
2. **Redundant premise.** `rotated_generalized` now derives `ω ≠ 0` internally. On an incoming edge `j → i`, setting `ω = 0` would give `φ i = 0`, contradicting `‖φ i‖ = 1`. Its sole working caller, `peripheral_line`, uses the strengthened signature.
3. **Independent wall.** In `fixed_vertex_wall`, induction proves `(swapFixed ^ k) 2 0 = 0` for every natural `k`. Left multiplication by the matrix preserves this entry because its third row is `(0,0,1)`. This rules out the positive-power entry required by irreducibility. The wall’s proof no longer calls `peripheral_iff_closed`.
4. **Imports.** The module builds with three direct imports, `Representation.PerronPrimitive`, `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`, and `Mathlib.NumberTheory.FrobeniusNumber`. Removed six redundant direct imports, including both flagged by the reader.
5. **Row RS.** The `cycle_peripheral` docstring identifies the single-cycle agreement with `ResidueSpectrum.compEigen_iff` as a recognition. Row RS’s `ResidueSpectrum.lean.txt` is stored outside the build, so the proof makes no call to it.
6. **Documentation.** All 60 source-level theorems, definitions, and structures now have docstrings, including every stage-2 declaration. The wall docstrings identify the missing premises. `peripheral_spectrum` cites `Perron.eigen_abs_le_rate` for the outer-circle bound. `primitive_iff_positive_power` and `two_return_gcd` identify their Mathlib sources, `Matrix.isPrimitive_iff` and `pow_gcd_eq_one`.

## Verification

**Clean with warnings treated as errors.** The final module has **118 constants and 62 theorems**. Its complete axiom set is `Quot.sound`, `Classical.choice`, and `propext`. Build log (`file-fix-1.log`, in the row's working folder, not kept here) · Axiom log (`axioms-fix-1.log`, in the row's working folder, not kept here)

| Lean file | SHA-256 |
|---|---|
| [Representation/PerronIrreducible.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation/PerronIrreducible.lean) | `2b627033202e29a953493e55451f042d53c3a2da9c9b88c05b04f36304c28379` |
| olean/Ax.lean (`Ax.lean`, in the row's working folder, not kept here), runner-generated checker | `7c7c53483cccdb03991fdc9b635c7d14322e2d3b71e85fb82fd4be7371d64f17` |
