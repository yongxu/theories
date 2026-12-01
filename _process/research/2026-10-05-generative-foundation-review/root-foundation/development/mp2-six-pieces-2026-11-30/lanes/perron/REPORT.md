The blocking point and both cleanups are done. "Of every index" is now proved as a theorem, so no sentence had to be narrowed. The file compiles clean through `mpq.sh`, and the axiom print was rerun on the final bytes. The updated report follows; you save it as `REPORT.md`.

---

# Lane `perron`: dominance of the Perron root and the settling of n kinds (row MP2, 30 November 2026)

*AI-written. File: `/Users/ren/theories/tmp/mp-round2-2026-11-30/lanes/perron/PerronGap.lean`. It is on the Mathlib side: 892 lines, namespace `Becoming.Representation.PerronGap`, sha256 `dc324e5e…69635f`. It imports the unlanded `Representation.Perron`, compiled to a private olean under `olean/`, and the built `ObservationalFidelity`. Third round, after two independent readings.*

## 1. What the lane proves

**The contraction.** Let `ι` be finite with `n` members, and let `P` be a stochastic matrix whose entries are all at least `δ`. Then `P` shrinks the spread of every reading, real or complex, by the factor `1 - nδ`.

**Division by the eigenvector.** Let `M` be any real matrix with a positive eigenvector `v` at `ρ > 0`. Dividing by `v` turns `M` into such a `P`, with `δ` its least entry. With `v > 0` and `ρ > 0`, some `δ > 0` exists exactly when every entry of `M` is positive.

**What the contraction gives:**
- **Settling:** the ratios `(Mᵗx)ᵢ/(ρᵗvᵢ)` settle to one limit at the rate `(1 - nδ)ᵗ`. That limit is `(w⬝x)/(w⬝v)` for a positive left eigenvector `w`.
- **Gap:** every other complex eigenvalue has `‖λ‖ ≤ (1 - nδ)ρ`.
- **Simplicity:** the generalized eigenspace at `ρ`, at every index, is the line through `v`.
- **Primitive matrices:** where every entry of the divided `Mᵏ` is at least `δ`, `‖λ‖ᵏ ≤ (1 - nδ)ρᵏ`. Where `Mᵏ` is positive, that least entry is positive, so `‖λ‖ < ρ`.

**Walls.** The 2×2 identity and the 2×2 swap each keep the other premises and break exactly one: `δ > 0` for the identity, `Mᵏ > 0` for the swap.

**Forward form.** The same `δ` contracts total variation forward, through `ObservationalFidelity`'s Dobrushin law.

## 2. Theorems

Throughout, `n = card ι`, `P = divided M v ρ`, and `A = M.map ofReal - ρ•1` (the complex `M - ρ`).

**Spread contraction**
- `card_mul_le_one`: if every entry of `P` is at least `δ` and every row sums to one, then `nδ ≤ 1`.
- `sum_excess` and `mulVec_split` are helpers.
- `spread_step`: if `m ≤ f ≤ M'`, then `(Pf)ᵢ - (Pf)ₖ ≤ (1 - nδ)(M' - m)`. No sign is asked of `δ` or of `P`.
- `spread_pow`: the same after `t` steps, with factor `(1 - nδ)ᵗ`. It has no `Nonempty` premise. It calls `spread_step`.
- `complex_spread_step`: if `‖zⱼ - zₗ‖ ≤ D` for all `j`, `l`, then `‖(Pz)ᵢ - (Pz)ₖ‖ ≤ (1 - nδ)D`. It turns the difference onto the real axis and calls `spread_step`.

**Division by the eigenvector**
- `divided`, `divided_apply`: the divided matrix `Mᵢⱼvⱼ/(ρvᵢ)`.
- `divided_rowsum`: its rows sum to one.
- `divided_nonneg`: it is nonnegative when `M` is.
- `divided_entry_ge`: if `μ ≤ M` with `μ ≥ 0`, and `0 < a ≤ v ≤ b`, every entry is at least `μa/(ρb)`.
- `exists_least_entry`: for positive `M`, the least entry is positive and is attained at some `(a, b)`.
- `exists_gap_iff_pos`: with `v > 0` and `ρ > 0`, some `δ > 0` bounds every entry of the divided matrix exactly when every entry of `M` is positive.
- `root_pos_of_pos`: if `M > 0`, `v > 0` and `Mv = ρv`, then `ρ > 0`. It calls `Perron.mulVec_pos_of_pos`.
- `divided_pow_apply`: `(Pᵗ)ᵢⱼ = (Mᵗ)ᵢⱼvⱼ/(ρᵗvᵢ)`.
- `pow_mulVec_div`: `(Mᵗx)ᵢ/ρᵗ = vᵢ(Pᵗ(x/v))ᵢ`.
- `ratio_eq`: `(Mᵗx)ᵢ/(ρᵗvᵢ) = (Pᵗ(x/v))ᵢ`.

**Settling**
- `stoch_settles`: let `P` be stochastic with entries at least `δ ≥ 0`, and `m ≤ g ≤ M'`. Then some `c ∈ [m, M']` has `|(Pᵗg)ᵢ - c| ≤ (1 - nδ)ᵗ(M' - m)`.
  - `c` is a supremum, so the proof is classical.
  - It calls `spread_pow`.
- `settling`: let `v > 0`, `ρ > 0` and `δ ≥ 0`, and `m ≤ x/v ≤ M'`. Then a common `c` has `|ratio - c| ≤ (1 - nδ)ᵗ(M' - m)`.
- `tendsto_of_geometric` and `gap_factor_lt_one` are helpers.
- `settling_tendsto`: if `δ > 0`, every ratio converges to one common `c`.
- `limit_is_left_ratio`: if `Mᵀw = ρw` and `w⬝v ≠ 0`, the limit is `c = (w⬝x)/(w⬝v)`. It calls `Perron.pow_mulVec_eigen` at `Mᵀ`.
- `exists_left_eigen`: a positive `M` has `w > 0` with `Mᵀw = ρw`. It calls:
  - `Perron.exists_pos_eigen_of_pos`;
  - `Perron.rate_eq_of_eigen`, twice;
  - `Perron.rate_transpose`.
- `dot_pos`: positive `v` and `w` have `w⬝v > 0`.
- `positive_settles`: for positive `M` there are `ρ`, `v`, `w` and a least entry `δ > 0` such that, for every `x`:
  - the bound `|ratio - (w⬝x)/(w⬝v)| ≤ (1 - nδ)ᵗ(M' - m)` holds;
  - and the ratios converge to `(w⬝x)/(w⬝v)`.

**Dominance with a gap, and simplicity**
- `eigen_gap`: let `v > 0`, `ρ > 0`, and every entry of `P` at least `δ`. Then every complex eigenpair `(λ, u ≠ 0)` has either `λ = ρ` with `u = c·v`, or `‖λ‖ ≤ (1 - nδ)ρ`.
  - No sign of `M` and no `Nonempty` are asked.
  - It calls `complex_spread_step`.
- `positive_gap`: for positive `M`, `δ > 0`, `1 - nδ < 1`, and the dichotomy holds. It asks for no `hρ0`.
- `root_eigenvectors`: if `δ > 0`, every complex eigenvector at `ρ` is `c·v`. It calls `eigen_gap`.
- `no_chain`: if `Mᵀw = ρw` with `w > 0`, there is no real `u` with `Mu - ρu = v`.
- `no_chain_complex`: the same, with no complex `u`.
- `mulVec_ofReal_eigen`: a real eigenvector, read in ℂ.
- `sub_root_mulVec`: `A x = M_ℂx - ρx`.
- `root_generalized`: let `v`, `w > 0`, `ρ > 0`, `δ > 0` and `Mᵀw = ρw`. Then `A²u = 0` implies `u = c·v`. This is the index-two space.
  - It calls `root_eigenvectors` and `no_chain_complex`.
- `root_generalized_pow` (new): under the same premises, `Aᵏu = 0` for any `k` implies `u = c·v`.
  - It lowers the index: `A^(j+2)u = 0` puts `A^j u` in the index-two space, so `A^j u = c·v`, and `A v = 0` then gives `A^(j+1)u = 0`.
  - It calls `root_generalized`, `sub_root_mulVec` and `mulVec_ofReal_eigen`.
- `positive_simple`: for positive `M`, four statements hold:
  - every eigenvector at `ρ` is a multiple of `v`;
  - there is no real chain;
  - there is no complex chain;
  - for every `k`, `Aᵏu = 0` implies `u = c·v`. This clause now goes through `root_generalized_pow`.

**Primitive matrices**
- `primitive_gap`: let `v > 0`, `ρ > 0`, and `hδ : ∀ i j, δ ≤ divided (Mᵏ) v (ρᵏ) i j`. Then every complex `λ ≠ ρ` with `u ≠ 0` has `‖λ‖ᵏ ≤ (1 - nδ)ρᵏ`.
  - No sign of `M` and no positivity of `Mᵏ` is asked.
  - It calls `Perron.pow_mulVec_eigen`, `Perron.complex_pow_mulVec_eigen`, `Matrix.map_pow` and `eigen_gap` at `Mᵏ`.
- `primitive_strict`: if `Mᵏ > 0`, `v > 0` and `ρ > 0`, then `δ` is the least entry of `divided (Mᵏ) v (ρᵏ)`, with the following.
  - `δ > 0`, it bounds every entry, and it is attained at some `(a, b)`.
  - `‖λ‖ᵏ ≤ (1 - nδ)ρᵏ`, and `‖λ‖ < ρ`.
  - It calls `exists_least_entry` and `primitive_gap`.
- `primitive_dominance`: if `M ≥ 0` and `Mᵏ > 0` with `k > 0`, then `‖λ‖ < rate (step M)` for every complex eigenvalue `λ ≠ rate`. It calls `Perron.primitive_rate_is_root`.

**Walls**
- `identity_wall`: the 2×2 identity has all of the following.
  - It is nonnegative, with the ones as a positive eigenvector at `1`, which is its rate.
  - No `δ > 0` bounds its divided matrix.
  - `(1, 0)` is an eigenvector at `1` that is not a multiple of the ones.
  - Every power has a zero entry.
  - Its ratios have no common limit.
- `swap2`, `swap2_mul_self` and `swap2_pow`: the swap matrix squares to `1`.
- `swap_wall`: the swap has all of the following.
  - It is nonnegative, with the ones as a positive eigenvector at `1`, which is its rate.
  - `(1, -1)` is an eigenvector at `-1`, and `‖-1‖` equals the rate.
  - `-1 ≠ 1`.
  - No power of it is positive.

**Forward form**
- `rowKernel`: the rows of `P` read as a kernel.
- `tvDist_eq_one_sub_overlap`: `tvDist μ ν = 1 - ∑ min(μ_y, ν_y)`.
- `doeblin_tv`: kernel weights at least `δ` give row total variation at most `1 - nδ`. It is derived from the overlap identity.
- `doeblin_push_contracts`: `tvDist(Pμ, Pν) ≤ (1 - nδ)·tvDist(μ, ν)`. It calls `ObservationalFidelity.tvDist_pushKernel_dobrushin`.

## 3. Last build

- **Result:** clean. The final run of `PerronGap.lean` through `mpq.sh` exited 0 with an empty log: no errors, no warnings. There is no `sorry`, no `private` and no `axiom` in the file.
- **Size:** 45 theorems and 3 definitions.
- **Axioms:** `#print axioms` for all 48 declarations, run on the final bytes, gives exactly `[propext, Classical.choice, Quot.sound]` for each (`axioms.log`). The check copy `check/PerronGapCheck.lean` is `PerronGap.lean` byte for byte, with the print lines appended.
- **Runs:**
  - 2 this round: one clean build and one axiom print.
  - 12 in all for this lane.
- **Files:**
  - `build.log` is the final build (empty).
  - `axioms.log` is the axiom print.
  - `build-perron.log` is the build of the private olean.
  - `check/PerronGap.round1.lean` is the round-1 file, kept.
- **Recipe** (`run.sh`):
  - `lean --root=… -o olean/Representation/Perron.olean` builds the private olean.
  - `olean/` comes first in `LEAN_PATH`.
  - `olean/` holds symlinks `Representation.olean` and `Representation.ilean` to the built `ML/.lake` copies.
  - Nothing is written into `ML/.lake`.

## 4. Frozen targets

1. **Spread contraction: proved.** It needs no sign on `P` or `δ`. It has a complex form, and `spread_pow` needs no `Nonempty`.
2. **Division by the eigenvector: proved.** `exists_gap_iff_pos` makes the condition for a positive `δ` exact.
3. **Settling: proved.** The bound is `(1 - nδ)ᵗ(M' - m)` and the limit is `(w⬝x)/(w⬝v)`.
   - The left eigenvector is constructed for positive `M`.
   - `settling` asks only for a positive eigenvector and `δ ≥ 0`.
4. **Strict dominance with a gap: proved.** It is stated for any `M` with a positive eigenvector.
   - `δ > 0` holds exactly when `M` is positive.
   - The gap is computable from the least entry or from `divided_entry_ge`.
   - It bounds the modulus; it does not give the exact second modulus.
5. **Simplicity: proved, pushed to its end.**
   - Every eigenvector at `ρ` is a multiple of `v`.
   - There is no chain `(M - ρ)u = v`, neither real nor complex.
   - The generalized eigenspace at `ρ`, at every index, is the line through `v` (`root_generalized_pow`).
   - The characteristic-polynomial form is not proved.
6. **Primitive matrices: proved, with the gap computable.** `primitive_gap` takes `δ` as an input. `primitive_strict` names `δ` as the least entry of `divided (Mᵏ) v (ρᵏ)`, attained at some `(a, b)`.
7. **Walls: proved.** Each wall shows the premises it keeps and names the lane premise it breaks.
8. **ShareMixing link: a recognition, not a theorem.** `pool_gap` measures cross gap over spread in `Nat`, a projective measure; `spread_step` measures the spread of `x/v`. Relating the two would need a comparison of the measures.

## 5. Already in the stock

- **`Representation.Perron`:** all of its listed theorems are called, not reproved.
- **`DualityLifting.osc_stepOp_le_dobrushin` and `osc_iterStepOp_le`:** the backward oscillation law with a total-variation premise. The module is not built, so these are cited, not called.
- **`ObservationalFidelity.tvDist_pushKernel_dobrushin`:** called.
- **`ObservationalFidelity.tvDist_le_one_sub_min`:** the one-point form. It is cited; its proof is followed for the full overlap identity.
- **`ShareMixing.uniform_forgetting` and `bracketed`:** the two-kind form. It is cited as a reading.
- **Mathlib at the pin:** no Perron–Frobenius and no stochastic contraction, in what was read.

## 6. What stays unproved, and doubts

**Not proved:**
- The imprimitive irreducible case.
- The exact second-eigenvalue modulus; `1 - nδ` is a bound that is usually loose.
- Algebraic simplicity through `Matrix.charpoly`; no link to it is stated.
- The bridges to Mathlib's `Matrix.IsPrimitive` and `linftyOpNormedRing`, still owed as `Perron.lean` says.

**Doubts:**
- `stoch_settles` is classical, because `c` is a supremum.
- `root_generalized` and `root_generalized_pow` assume `δ > 0` and a positive left eigenvector. For positive `M` both are supplied in `positive_simple`.
- At landing the file needs a `lean_lib` next to `Representation`, and `ObservationalFidelity` as a dependency.

## The three points of the second reading: what was done

1. **"Of every index" (blocking): proved.** `root_generalized_pow` states `∀ k u, Aᵏu = 0 → ∃ c, u = c•v`, under `root_generalized`'s premises, by the reader's induction. It is the last clause of `positive_simple`. `root_generalized`'s title now says "of index two". The header claims every index through `root_generalized_pow`; nothing is left argued but unproved.
2. **`primitive_strict` docstring: reworded.** The `μa'/(ρᵏb')` bound is gone; the docstring now says `divided_entry_ge` gives a lower bound a reader can compute.
3. **Duplicated doubt: removed.** "`stoch_settles` is classical" now appears once.
