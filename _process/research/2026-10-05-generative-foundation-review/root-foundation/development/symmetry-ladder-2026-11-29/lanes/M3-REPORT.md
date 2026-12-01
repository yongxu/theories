# Lane M3 (fix-and-push round, BRIEF-8): report

AI-written, 30 November 2026. Saved by the coordinating session from the lane's final message (the harness refuses report files from subagents). Work copy `lanes/M3/joined/` (a copy of `joined-5`); edited only `symmetry-ladder/{MarkovConserved,LocksAndSpread,TwoStateFlow}.lean`; `OpennessStorage.lean` rebuilt unchanged; the copy's `run-mathlib.sh` points at the copy.

Counts: 8 findings: 4 fixed (1, 3, 4, 5), 2 derived (2, 6), 2 pushed (7, 8), 5 new walls (under 3 and 7), 0 recorded. No public name changed; no statement weakened.

## Per finding (READ-5-M)

1. **Fixed.** `conserved_eq_sum_classes` and the module head: "Known as a standard result (search snippets of lecture notes, S13; source not pinned down). Its absorbing case is Kemeny and Snell's `B = NR`, as stated in the secondary pages at S11; the book was not opened." The head also says the correspondence is proved and its dimension is not stated.
2. **Derived.** `gaps_sum_tendsto_spread` keeps its statement and is a call of `gaps_sum_tendsto_absorbed`, `conserved_eq_sum` and `sum_absorbLimit_eq_one`, through the new `two_valued_variance` (if weights `B` sum to one, have mean `μ = ∑ x·B`, and every `x a` is `m` or `M`, then `∑ B (x − μ)² = (M − μ)(μ − m)`). So "the two-valued premise only names the limit" holds as a proof term.
3. **Fixed, with walls.** The head lists exactly which premises have walls and says premises not named may have none. New walls: `swap_mass_wall` (reachability in `mass_off_tendsto_zero`); `swap_spread_wall` (reachability in `gaps_sum_tendsto_spread`: swap chain, `f = 1`, `m = 0`, `M = 2`, summed gaps 0, `V = 1`); `unreached_absorbed_wall` (reachability in `gaps_sum_tendsto_absorbed`, the reader's four-state witness: summed gaps tend to 1/4, the absorbing-only sum is 1/8); `signed_telescope_wall` (nonnegativity in `telescope_le`, which lane M had recorded: rows `(2, −2, 1)`, `f = (0, 1, 2)`, gap 2 against spread 0).
4. **Fixed.** The head: "with no premise beyond a transition matrix, a set of representatives `R` and `P f = f`"; new `classLimit_nonneg`, so the variance reading rests on proved statements (nonnegative weights, total mass one, mean `f i`).
5. **Fixed.** S12 in the head carries "(search snippets only)".
6. **Derived.** `telescope_sq` is a call of `SymmetryLadderG.telescope` at `m = M = 0`, through `avgPow_sub`, `avgPow_const`.
7. **Pushed, with a wall.** `SymmetryLadderD.const_along_nonzero_iff_commute`: for any real matrix, no premise, `(∀ i j, P i j ≠ 0 → f j = f i) ↔ diagonal f * of P = of P * diagonal f`; `const_along_iff_commute` is a call. Wall `signed_commute_wall` (`signedW`, `f = (0, 0, 1)`).
8. **Pushed and fixed.** `det_gen_sub : det (gen a b − t•1) = (t − 1)(t − (1 − a − b))`; `gen_eigen_iff` (some `v ≠ 0` has `gen a b *ᵥ v = t • v` exactly where `t = 1` or `t = 1 − a − b`); `P_eigen_iff` (`t = 1` or `t = l`); `gen_rows_eq_iff` (the rows are equal exactly where `a + b = 1`). `coarsen_fixed_iff_gen` retitled "the identity or the two rows equal" (rank not claimed). `swap_square_wall` says "changes along a step"; new `alt_changes_along_every_step` proves "along every step".

The reader's two "Notes" walls (`signed_absorbing_wall`, `closed_not_connected_wall`) are left as they were.

## Builds

10 Lean runs through `leanq.sh` (one failed on `norm_num … at h ⊢` closing the goal early, fixed; one intermediate warning gone). Last run of each file: exit 0, no warnings, no errors.

| File | Theorems | Axiom lines |
|---|---|---|
| `MarkovConserved` | 17 → 18 | 8 |
| `OpennessStorage` | 28 (rebuilt) | 13 |
| `LocksAndSpread` | 91 → 100 | 40 |
| `TwoStateFlow` | 28 → 32 | 12 |

Every printed theorem depends only on `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`; a comments-stripped scan finds no `sorry` or `axiom`. Lane Q3's importers `KrausConserved` and `SchwarzGap` (unchanged from `joined-5`) compile against the new oleans with exit 0 and no warnings. A signature script finds no declaration removed or changed and 19 new. New names in `SymmetryLadderD`: only `const_along_nonzero_iff_commute`. `TwoStateFlow` now imports `Mathlib.LinearAlgebra.Matrix.ToLinearEquiv` (for `exists_mulVec_eq_zero_iff`).
