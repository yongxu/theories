# MP4 · perron2

Let `M` be a nonnegative real matrix on `n > 0` kinds, with `M ^ k` entrywise positive for `k > 0`. There exist a positive eigenvalue `ρ` and positive right and left eigenvectors `v, w` at `ρ`. For any such eigenvectors and any real profile with `lo ≤ x / v ≤ hi`, every coordinate ratio `(M ^ t x) i / (ρ ^ t * v i)` converges to `(w · x) / (w · v)`, with error at most `(1 − nδ) ^ ⌊t/k⌋ * (hi − lo)`, where `δ` is the least entry of the divided power. Every complex vector killed by some power of `M − ρI` is a multiple of `v`.

## Theorems

The nine theorems are in `Becoming.Representation.PerronPrimitive`.

| Theorem | Statement | Proof calls |
|---|---|---|
| `range_preserved` | If a finite nonnegative matrix has row sums one and `lo ≤ f ≤ hi`, then `lo ≤ (P f) i ≤ hi` at every coordinate. | `Perron.mulVec_mono'` applied to each constant bound, with `Finset.sum_mul`. |
| `spread_nonincreasing` | For finite row-stochastic `P` and `lo ≤ f ≤ hi`, every difference `(P f) i − (P f) j` is at most `hi − lo`. | `PerronGap.spread_step` at `δ = 0`. |
| `primitive_left_eigen` | On a finite nonempty index set, if `M ≥ 0`, `k > 0`, `M ^ k > 0` entrywise, `v > 0` and `M v = ρ v`, some `w > 0` satisfies `Mᵀ w = ρ w`. | `Perron.primitive_rate_is_root` on the transpose, `Perron.rate_transpose`, `Perron.rate_eq_of_eigen`. |
| `primitive_settles` | For nonnegative `M` with entrywise positive `M ^ k` at `k > 0` and given positive right and left eigenvectors at a common `ρ` on a finite nonempty index set, the divided power has an attained positive minimum and the stated bound and limit hold for every bounded initial ratio profile. | `spread_nonincreasing` on the divided remainder power. On the block power, `PerronGap.settling`, `tendsto_of_geometric` and `limit_is_left_ratio`. Positivity of `ρ` follows by `Perron.rate_eq_of_eigen` and `primitive_rate_is_root`. Supporting calls are `Perron.pow_mulVec_eigen`, `pow_entry_nonneg`, and `PerronGap.exists_least_entry`, `card_mul_le_one`, `divided_rowsum`, `gap_factor_lt_one`, `ratio_eq`, `divided_nonneg`, `dot_pos`. |
| `exists_primitive_settling` | On a finite nonempty index set, `M ≥ 0`, `k > 0` and entrywise positivity of `M ^ k` give `ρ > 0`, positive right and left eigenvectors, an attained positive minimum of the divided power, and the stated error bound and convergence. | `Perron.primitive_rate_is_root`, `primitive_left_eigen`, `primitive_settles`. |
| `primitive_generalized` | On a finite nonempty index set, if `M ^ k > 0` entrywise, `v > 0` and `M v = ρ v`, then for every natural `m`, `(M − ρI) ^ m u = 0` implies `u = c v` over the complex numbers. | `PerronGap.positive_simple` on `M ^ k`, `Perron.pow_mulVec_eigen`, and Mathlib’s `Commute.geom_sum₂_mul`, `Commute.mul_geom_sum₂` and `Commute.mul_pow`. |
| `swap_settling_wall` | The nonnegative two-kind swap fixes the positive ones on both sides and lacks a positive power. For `x = (1, −1)` the initial ratios lie in `[−1, 1]`, and the first ratio equals `(−1)^t` and has no real limit. | `PerronGap.swap_wall`, `Perron.pow_mulVec_eigen`, Mathlib’s `Metric.tendsto_atTop`. |
| `identity_generalized_wall` | The two-kind identity fixes the positive ones, lacks a positive power, and fixes every complex vector. The vector `(1, 0)` is killed by the shifted matrix at index one and lies outside the complex line through the ones. | `PerronGap.identity_wall`, Mathlib’s `Matrix.map_one` and `Matrix.one_mulVec`. |
| `triangular_left_eigen_wall` | The nonnegative matrix with rows `(2, 0)` and `(1, 1)` doubles the positive ones. Every power has a zero upper-right entry, and every left eigenvector at two has second coordinate zero. | Mathlib’s `Matrix.mul_apply` and `Fin.sum_univ_two`, with induction on the power and evaluation of the left eigenvector equation. |

## Last build

**Clean.** The guarded Lean 4.30.0-rc2 build exited 0 with warnings treated as errors, using lane-local oleans for both Perron dependencies. The module contains nine theorems. Lean reported exactly `propext`, `Classical.choice` and `Quot.sound` for each.

SHA-256 of [PerronPrimitive.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation/PerronPrimitive.lean) is `84cd1606537c76046d0fcecb57202ec1dffa3d9c3cb0b66551ccb4cfc31b4b43`.

## Frozen targets

1. **Positive left eigenvector — proved.** The transpose has the same rate.
2. **Spread never grows — proved.** The zero lower bound on entries gives contraction factor one. Each coordinate also stays in the original interval.
3. **Whole-sequence settling — proved.** The first `t % k` steps preserve the normalized left total and cannot increase spread. The remaining `t / k` complete blocks give the stated exponent. Positivity of the root is derived, and the existential form supplies both eigenvectors.
4. **One line — proved with fewer premises.** Positivity of `M ^ k`, positivity of `v`, and the right eigenvector equation suffice. The commuting factorization transfers annihilation at the same index `m`.
5. **Walls — proved.** Each example satisfies the other premises of its respective theorem. Every power in each example has a zero entry. The swap witnesses failure of settling alone among the three conclusions. The identity witnesses failure of the generalized Perron line. The triangular matrix witnesses failure of existence of a positive left eigenvector.

## Existing stock

`Perron` supplies the primitive positive right eigenvector and identifies its eigenvalue with the rate. `PerronGap` supplies settling and the generalized Perron line for entrywise positive matrices, strict dominance for primitive matrices, and the swap and identity witnesses. The proof of `stoch_settles` also uses the two interval bounds locally.

## Remaining scope

All five frozen targets are accounted for. Simplicity as a characteristic-polynomial root and the general irreducible but imprimitive case remain outside this result.
