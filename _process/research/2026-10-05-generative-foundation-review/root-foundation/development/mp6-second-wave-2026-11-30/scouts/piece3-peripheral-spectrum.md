# Row MP6, piece 3: the peripheral spectrum of an irreducible nonnegative web (scout's report)

*AI-written, 30 November 2026. Read-only scout. No Lean, no build and no git command were run, and nothing in the repository was edited.*

`L` = `experiments/integrated-correction/general-framework/generative-basis/lean`.

## Verdict first

**This is new Lean, not a join.** Rows RS and RS2 cannot be called by proof term from `L/representation/`. The two results meet only at a single-cycle permutation, and today that meeting can only be recognized, not proved.

The new law sits on top of the stock Perron files. It calls them in four places:
- `exists_pos_eigen_of_primitive` and `pos_eigen_unique_of_primitive`, applied to `1 + M`;
- `primitive_left_eigen`, applied to `1 + M`;
- `primitive_generalized`, applied to `1 + M`.

The new mathematics is two things: Wielandt's phase lemma, and the exact closed-walk condition.

One finding changes how the premise should be written. **Mathlib's `LinearAlgebra.Matrix.Irreducible.Defs` (`Matrix.IsIrreducible`, `Matrix.IsPrimitive`) and `Analysis.Matrix.Normed` now have `.olean` files at the pin.** They are dated 30 Nov 18:58, from the shared-Mathlib repair. The headers of `Perron.lean` and the records still say these modules are not compiled. That is out of date. Mathlib's definition of irreducibility also settles the `k = 0` question (see P1).

## 1. What exists already

### Stock Perron files (statements read)

**`L/representation/Representation/Perron.lean`**, namespace `Becoming.Representation.Perron`.
- File-level variables: `{ι : Type*} [Fintype ι] [DecidableEq ι]`. Section `Positive` (lines 678–885) adds `[Nonempty ι]`.
- `step M := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)`. Rates are written `rate (step M)`.
- **Over ℂ, the stock always writes** `M.map ((↑) : ℝ → ℂ) *ᵥ z = μ • z`. Powers go through `Matrix.map_pow M Complex.ofRealHom k`. Complex scalars are `(ρ : ℂ)`, and a real vector is read in ℂ as `fun i => (v i : ℂ)`. Real eigenvectors are written `M *ᵥ v = ρ • v`, and positivity as `∀ i, 0 < v i`.

| Line | Declaration | Statement |
|---|---|---|
| 136 | `pow_entry_nonneg` | `(hM : ∀ i j, 0 ≤ M i j) : ∀ n i j, 0 ≤ (M ^ n) i j` |
| 181 | `pow_mulVec_eigen` | `(hρ : M *ᵥ v = ρ • v) : ∀ n : ℕ, M ^ n *ᵥ v = ρ ^ n • v` |
| 257 | `le_rate_of_profile` | `[Nonempty ι] (hM) {v} (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0) {lo} (hlo : ∀ i, lo * v i ≤ (M *ᵥ v) i) : lo ≤ rate (step M)` |
| 316 | `rate_eq_of_eigen` | `[Nonempty ι] (hM : ∀ i j, 0 ≤ M i j) {v} (hv : ∀ i, 0 < v i) {ρ} (hρ : M *ᵥ v = ρ • v) : rate (step M) = ρ` |
| 455 | `rate_transpose` | `rate (step Mᵀ) = rate (step M)` |
| 631 | `complex_pow_mulVec_eigen` | `{A : Matrix ι ι ℂ} (h : A *ᵥ z = μ • z) : ∀ n, A ^ n *ᵥ z = μ ^ n • z` |
| 642 | `eigen_abs_le_rate` | `(M : Matrix ι ι ℝ) {μ : ℂ} {z : ι → ℂ} (hz : z ≠ 0) (h : M.map ((↑) : ℝ → ℂ) *ᵥ z = μ • z) : ‖μ‖ ≤ rate (step M)` (no `Nonempty`, no sign premise) |
| 711 | `exists_pos_eigen_of_pos` | `(hB : ∀ i j, 0 < B i j) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ B *ᵥ v = ρ • v` |
| 822 | `exists_pos_eigen_of_primitive` | `[Nonempty ι] [DecidableEq ι] {M} (hM : ∀ i j, 0 ≤ M i j) {k : ℕ} (hk : 0 < k) (hpos : ∀ i j, 0 < (M ^ k) i j) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = ρ • v`. **Needs `0 < k` and a nonempty `ι`.** |
| 844 | `pos_eigen_unique_of_primitive` | `(hM) {k} (hpos : ∀ i j, 0 < (M ^ k) i j) {v w} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {ρ σ} (hρ : M *ᵥ v = ρ • v) (hσ : M *ᵥ w = σ • w) : σ = ρ ∧ ∃ c : ℝ, 0 < c ∧ w = c • v`. No `0 < k` needed. |
| 868 | `primitive_needs_positive_power` | the 1×1 zero matrix at power 0 |
| 878 | `primitive_rate_is_root` | `(hM) (hk : 0 < k) (hpos) : 0 < rate (step M) ∧ ∃ v, (∀ i, 0 < v i) ∧ M *ᵥ v = rate (step M) • v` |

**`L/representation/Representation/PerronGap.lean`**, namespace `…PerronGap`.

| Line | Declaration | Statement |
|---|---|---|
| 208 | `divided` | `divided M v ρ`; its rows sum to one by `divided_rowsum` |
| 494 | `eigen_gap` | `(hv) (hρ0 : 0 < ρ) (hρ) {δ} (hδ : ∀ i j, δ ≤ divided M v ρ i j) {lam : ℂ} {u} (hu : u ≠ 0) (h : M.map ((↑) : ℝ → ℂ) *ᵥ u = lam • u) : (lam = ρ ∧ ∃ c : ℂ, u = c • fun i => (v i : ℂ)) ∨ ‖lam‖ ≤ (1 - (Fintype.card ι : ℝ) * δ) * ρ` |
| 593 | `mulVec_ofReal_eigen` | `(hρ : M *ᵥ v = ρ • v) : M.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (v i : ℂ)) = (ρ : ℂ) • fun i => (v i : ℂ)` |
| 690 | `positive_simple` | four conjuncts, needs entries positive |
| 738 | `primitive_strict` | `‖lam‖ ^ k ≤ (1 - n δ) ρ ^ k ∧ ‖lam‖ < ρ`, needs `0 < (M ^ k) i j` |
| 759 | `primitive_dominance` | `[Nonempty ι] (hM) (hk : 0 < k) (hpos) {lam : ℂ} {u} (hu : u ≠ 0) (h : …) (hne : lam ≠ rate (step M)) : ‖lam‖ < rate (step M)` |
| 775 | `identity_wall` | the 2×2 identity: nonnegative; the ones at 1; rate 1; no `δ > 0`; `(1,0)` an eigenvector at 1 that is not a multiple of the ones; `∀ k, (1 ^ k) 0 1 = 0`; ratios with no common limit |
| 808, 814 | `swap2`, `swap2_pow` | `swap2 := !![0, 1; 1, 0]`; `swap2_pow : ∀ k, swap2 ^ k = 1 ∨ swap2 ^ k = swap2` (parity not recorded) |
| 825 | `swap_wall` | nonnegative; the ones at 1; rate 1; `swap2.map ((↑) : ℝ → ℂ) *ᵥ ![1, -1] = (-1 : ℂ) • ![1, -1]`; `‖(-1 : ℂ)‖ = rate (step swap2)`; `(-1 : ℂ) ≠ 1`; `∀ k, ¬ ∀ i j, 0 < (swap2 ^ k) i j` |

Header lines 74–77 of `PerronGap.lean` list as not proved: "Perron–Frobenius for irreducible but imprimitive matrices (the cyclic structure of the peripheral spectrum)".

**`L/representation/Representation/PerronPrimitive.lean`**, namespace `…PerronPrimitive`. Its variables are `[Fintype ι]`, and from line 55 also `[DecidableEq ι] [Nonempty ι]`.

| Line | Declaration | Statement |
|---|---|---|
| 59 | `primitive_left_eigen` | `(hM) (hk : 0 < k) (hpos) {v} (hv : ∀ i, 0 < v i) {ρ} (hρ : M *ᵥ v = ρ • v) : ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ Mᵀ *ᵥ w = ρ • w` |
| 156 | `primitive_generalized` | `{M} {k} (hpos : ∀ i j, 0 < (M ^ k) i j) {v} (hv : ∀ i, 0 < v i) {ρ} (hρ : M *ᵥ v = ρ • v) (m : ℕ) (u : ι → ℂ) (hu : (M.map ((↑) : ℝ → ℂ) - (ρ : ℂ) • (1 : Matrix ι ι ℂ)) ^ m *ᵥ u = 0) : ∃ c : ℂ, u = c • fun i => (v i : ℂ)`. No sign premise and no `0 < k`. |

All three files are in `lakefile.toml` (line 204, roots `Representation.Perron`, `.PerronGap`, `.PerronPrimitive`) and in `periphery-manifest.json`, each with its own receipt, checker and record. **None of the three has an `.olean` in `L/.lake/build/lib/lean/`** (only `Representation.olean`). The only `PerronPrimitive.olean` files I found are under `tmp/mp-round3-2026-11-30/` (lane `perron2` and `assembly/mathlib-olean`). An implementer's overlay must take them from there or compile the chain, `PerronGap` → `ObservationalFidelity` included.

### Rows RS and RS2: where their Lean lives, and whether it can be called

- **Where it lives.** It is stored as `.lean.txt` in `_process/research/…/symmetry-ladder-2026-11-29/joined-9/symmetry-ladder/`: `ResidueSpectrum.lean.txt` (831 lines), `PeripheralSpectrum.lean.txt` (3395), `ResiduePeriod.lean.txt` (469), `SchwarzGap.lean.txt` (1730) and `KrausConserved.lean.txt` (946). The overlay core files are in `joined-9/overlay/Becoming/*.lean.txt`: `RecurrentCore`, `CoarserSteps`, `SymmetryLadder` and others.
- **What they import.** `ResidueSpectrum` imports `ResiduePeriod` and `PeripheralSpectrum`. `ResiduePeriod` imports `Becoming.RecurrentCore`, which is **not** in `L/becoming/Becoming/`; it exists only as an overlay file. `PeripheralSpectrum` imports `SchwarzGap`, which imports `KrausConserved`, `OpennessStorage` and `Becoming.Kernel.Enriched`.
- **Build status.** None of these names appears in `lakefile.toml`, in `periphery-manifest.json` or in `check_becoming.py`. No `.lean` file in `L` outside `.lake` mentions them. Their `.olean` files exist only in git-ignored lanes: `tmp/symmetry-ladder-2026-11-29/joined-9/oleanpath/` (including `Becoming/RecurrentCore.olean`) and `tmp/…/lanes/rs-residue-spectrum/oleanpath/ResidueSpectrum.olean`. They were compiled by `run.sh` with a hand-built `LEAN_PATH`. The landed clauses (`queue/20261130T105059Z-RS.md`, `…121122Z-RS2.md`) say "no `.lean` … nothing is registered".
- **Consequence.** A new module in `L/representation/` cannot import them under the lake build. A proof-term call to `compEigen_iff`, `classical_spectrum_iff` or any other RS/RS2 theorem is **not available** until row SY's tree lands as packages. That landing includes the non-core overlay `Becoming.RecurrentCore`.
- **The statements a join would meet** (read):
  - `ResidueSpectrum.lean.txt:253`: `theorem compEigen_iff [Finite S] (T : S → S) (c : ℂ) : (c ≠ 0 ∧ CompEigen T c) ↔ ∃ x, Law.Returns T x ∧ c ^ minimalPeriod T x = 1`, where `CompEigen T c := ∃ f : S → ℂ, f ≠ 0 ∧ ∀ s, f (T s) = c * f s`.
  - `:460`: `classical_spectrum_iff (T : S → S) (μ : ℂ) : (μ ≠ 0 ∧ μ ∈ spectrum ℂ (adjointLin (classicalChannel T))) ↔ ∃ x, Law.Returns T x ∧ μ ^ minimalPeriod T x = 1`.
  - Their header lists as a reading, not a theorem, that "the group the spectrum generates is cyclic of that order". This is the same gap as the gcd form below.
- **Register.** In `review/REGISTER-SIX.md`, J6 is marked built (rows RS, RS2) and is about classical channels of laws. No entry there concerns general nonnegative matrices.
- **Records.** I found no record for RS, RS2 or SY in `theories/becoming/results/records/`.

**Attack on your reading.** The main point holds: RS is about a deterministic law, and a general irreducible web is a different generalization, so new Lean is needed. One detail is off. RS's composition operator `f ↦ f ∘ T` is the matrix `P s t = [T s = t]`, which has **one 1 in each row**. The transfer (push-forward) form would have one 1 in each column. RS's laws may merge points or have several cycles, so their matrices are generally reducible. A deterministic law gives an irreducible matrix exactly when `T` is one cycle through every point. The two results meet only there, and at that point P3 gives the `n`-th roots of unity, which is RS's `compEigen_iff` with `minimalPeriod = n`.

### Mathlib at the pin (rev `ea11ccc0…`, `lake-manifest.json`; source read, `.olean` checked under `L/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/`)

| Module (all have an `.olean`) | Lemma read |
|---|---|
| `LinearAlgebra.Matrix.Irreducible.Defs` | `structure IsIrreducible (A) : Prop where nonneg (i j) : 0 ≤ A i j; connected : IsSStronglyConnected (toQuiver A)`, where `IsSStronglyConnected := ∀ i j, ∃ p : Path i j, 0 < p.length`. Also `isIrreducible_iff_exists_pow_pos [Fintype n] [IsOrderedRing R] [PosMulStrictMono R] [Nontrivial R] [DecidableEq n] (hA : ∀ i j, 0 ≤ A i j) : IsIrreducible A ↔ ∀ i j, ∃ k > 0, 0 < (A ^ k) i j`; `IsPrimitive` with fields `nonneg` and `exists_pos_pow : ∃ k > 0, ∀ i j, 0 < (A ^ k) i j` (`@[mk_iff]`); `IsPrimitive.isIrreducible`; `isIrreducible_transpose_iff`; `pow_apply_pos_iff_nonempty_path`. |
| `Analysis.Matrix.Normed` | `linfty_opNorm_def` (284), `Matrix.linftyOpNormedRing` (393), `linfty_opNorm_eq_opNorm` (453) |
| `Analysis.Complex.Norm` | `Complex.re_le_norm (z : ℂ) : z.re ≤ ‖z‖`; `abs_re_eq_norm : \|z.re\| = ‖z‖ ↔ z.im = 0` |
| `Analysis.Complex.Order` | `Complex.re_eq_norm {z : ℂ} : z.re = ‖z‖ ↔ 0 ≤ z` |
| `Analysis.Complex.Arg` | `Complex.sameRay_iff`; `Complex.norm_add_eq_iff : ‖x + y‖ = ‖x‖ + ‖y‖ ↔ x = 0 ∨ y = 0 ∨ x.arg = y.arg` (two terms only) |
| `Analysis.Convex.StrictConvexSpace`, `Analysis.Normed.Module.Ray` | `sameRay_iff_norm_add`, `sameRay_iff_norm_smul_eq` (two terms only) |
| `Algebra.Order.BigOperators.Group.Finset` | `Finset.sum_eq_zero_iff_of_nonneg`; `Finset.sum_pos_iff_of_nonneg : 0 < ∑ x ∈ s, f x ↔ ∃ x ∈ s, 0 < f x` |
| `Data.Matrix.Basic` | `Matrix.map_pow (M) (f : α →+* β) (a) : (M ^ a).map f = (M.map f) ^ a` |
| `Data.Matrix.Mul` | `diagonal_mul`, `mul_diagonal`, `diagonal_mul_diagonal`, `mulVec_diagonal : (diagonal v *ᵥ w) x = v x * w x`, `Matrix.map_mul` |
| `Data.Int.GCD` | `pow_gcd_eq_one [Monoid M] : a ^ m.gcd n = 1 ↔ a ^ m = 1 ∧ a ^ n = 1` |
| `RingTheory.RootsOfUnity.Complex`, `Data.Matrix.Diagonal`, `Combinatorics.Quiver.ConnectedComponent` | present; not needed beyond the above |

**I found no finite-sum form of the equality case of the triangle inequality** ("`‖∑ a_j z_j‖ = ∑ a_j ‖z_j‖` with `a_j ≥ 0` ⇒ common phase"). I searched for `norm_sum_eq*`, `sum_norm_eq*`, `sameRay` with sums, and `abs_sum_eq*`. The only finds were `nnnorm_sum_eq_sup` lemmas, which are unrelated, and the two-term `Complex.norm_add_eq_iff`. I found no Perron–Frobenius development in Mathlib beyond `Irreducible/Defs`.

I also swept `L` outside `.lake` for `imprimitiv`, `peripheral`, `Wielandt` and `irreducib` in a matrix sense. The only hit is the "not proved" line in the `PerronGap` header.

## 2. The candidate targets

Throughout, the premises are `[Fintype ι] [DecidableEq ι] [Nonempty ι]`, `hM : ∀ i j, 0 ≤ M i j`, and irreducibility as below. Edge `i → j` means `0 < M i j`, as in Mathlib's `toQuiver`.

**On the irreducibility premise: spell it as Mathlib does, `hirr : ∀ i j, ∃ k, 0 < k ∧ 0 < (M ^ k) i j`.** Then `Matrix.IsIrreducible M ↔ hM ∧ hirr` is one rewrite by `isIrreducible_iff_exists_pow_pos`, and the bridge theorem can take `M.IsIrreducible` directly. Your spelling, `∃ k, 0 < (M^k) i j`, agrees with Mathlib's whenever `card ι ≥ 2`: a closed walk at `i` comes from `i → j → i`. At `card ι = 1` it admits exactly one more matrix, the 1×1 zero. That matrix has rate 0, so `ρ > 0` fails. P3 holds there vacuously, but P2 and P4 lose their meaning. With Mathlib's spelling, `ρ > 0` follows (below) and no wall is needed. The 1×1 zero is then the witness that `0 < k` is needed for `ρ > 0`, alongside the stock `primitive_needs_positive_power`.

**P1. True. Proof by calls, with one new lemma.**
- *New lemma:* `(1 + M) ^ N` is entrywise positive. Take `N` = the maximum over all pairs of a chosen `k`; then `N ≥ 1`. By induction on `a`, `(M ^ r) i j ≤ ((1 + M) ^ a) i j` for every `r ≤ a`, using `(1+M)^(a+1) = (1+M)^a + (1+M)^a * M` and nonnegativity. This avoids the binomial theorem and any path-shortening bound; the bound `N = n − 1` is not needed. (Lemma used along the way: `0 < (M^a) i j → 0 < (M^b) j l → 0 < (M^(a+b)) i l`, from `pow_add` and single term ≤ sum.)
- *Calls:*
  - `exists_pos_eigen_of_primitive` at `1 + M` gives `(1+M) v = σ v` with `v > 0`, so `M v = (σ − 1) v`. Its premises are exactly `0 < N` and `[Nonempty ι]`, both supplied.
  - `rate_eq_of_eigen` gives `rate (step M) = σ − 1`.
  - `0 < ρ`: irreducibility gives some `k > 0` with `0 < (M^k) i i`, so row `i` has a positive entry, so `0 < (M v) i = ρ v i`.
  - Uniqueness: `pos_eigen_unique_of_primitive` at `1 + M`, using `M w = σ w ⇒ (1+M) w = (1+σ) w`.
  - Left eigenvector: `primitive_left_eigen` at `1 + M`, then subtract the identity (`(1+M)ᵀ = 1 + Mᵀ`).
- *Further joins, each a call:*
  - **The generalized eigenspace at `ρ` is the line through `v`.** Call `primitive_generalized` at `1 + M` with `ρ + 1`, after the matrix identity `(1+M).map ↑ − ((ρ+1 : ℝ) : ℂ) • 1 = M.map ↑ − (ρ : ℂ) • 1`. This is the irreducible form of `positive_simple`'s fourth conjunct, and it is not new mathematics.
  - **The bridge.** `Matrix.IsPrimitive M ↔ (hM ∧ ∃ k > 0, …)` is one `isPrimitive_iff`. This answers the `next_delta` of three records: "the primitivity premise as Mathlib's `Matrix.IsPrimitive`".
- *Not already proved:* I found no irreducible-premise version of any of these.

**P2 (Wielandt's phase lemma). True as stated, with `ρ = rate (step M) > 0`.**
- *Proof, step 1.* Let `a i = ‖u i‖`. Then `ρ a ≤ M a` entrywise, by the triangle inequality: the computation of `norm_complex_mulVec_le`, kept entrywise.
- *Step 2.* Pair with the positive left eigenvector `w` from P1: `w ⬝ᵥ (M a − ρ a) = (Mᵀ w − ρ w) ⬝ᵥ a = 0`. The terms are nonnegative, so `M a = ρ a`. This replaces the usual max-modulus argument and needs no new compactness.
- *Step 3.* By P1's uniqueness, `a = c v` with `c > 0`, so `u i ≠ 0` for every `i`.
- *Step 4 (new).* Equality in `‖∑_j M i j u j‖ = ∑_j M i j ‖u j‖` forces `u j = θ ‖u j‖` for every `j` with `0 < M i j`, where `θ = s / ‖s‖` and `s = λ u i ≠ 0`. Proof: `∑_j M i j (‖u j‖ − re (conj θ * u j)) = ‖s‖ − re (conj θ * s) = 0`, every term is `≥ 0` (`re_le_norm`), so each term with `M i j > 0` vanishes (`sum_eq_zero_iff_of_nonneg`), and `re_eq_norm` gives `0 ≤ conj θ * u j`. This is the "turn onto the real axis" device that `complex_spread_step` already uses.
- *Cleaner statement.* Let `ω := λ / ρ` and `φ i := u i / (‖u i‖ : ℂ)`. Then `u = fun i => φ i * (c * v i)`, `‖φ i‖ = 1`, and `0 < M i j → φ j = ω * φ i`.
- *Not already proved* (the stock `eigen_gap` handles the positive case through `δ > 0`).

**P3 (exact condition). True.** It is also true in a stronger form: one vertex suffices, and the modulus premise can go.
- *Statement.* Fix any `i₀`. For `ω : ℂ`: `(∃ u ≠ 0, M.map ↑ *ᵥ u = ((ρ : ℂ) * ω) • u) ∧ ‖ω‖ = 1 ↔ ∀ ℓ, 0 < (M ^ ℓ) i₀ i₀ → ω ^ ℓ = 1`.
- `ℓ = 0` is harmless, so no `0 < ℓ` is needed.
- The right side already forces `‖ω‖ = 1`, because some closed walk has positive length.
- The every-vertex form is equivalent: a closed walk at `i` of length `ℓ`, joined to `i₀` by walks of lengths `a` and `b`, gives closed walks at `i₀` of lengths `a + b` and `ℓ + a + b`.
- *⇒:* by P2, `0 < (M^ℓ) i j → φ j = ω ^ ℓ * φ i`, by induction on `ℓ` using `Finset.sum_pos_iff_of_nonneg` on `(M^(ℓ+1)) i j = ∑_l (M^ℓ) i l * M l j`. No quiver paths are needed. Then `φ i₀ ≠ 0` gives `ω ^ ℓ = 1`.
- *⇐:* choose `k_j > 0` with `0 < (M^{k_j}) i₀ j` and set `φ j := ω ^ k_j`. On an edge `i → j`, let `m` be the length of a walk `j → i₀`. Both `k_j + m` and `k_i + 1 + m` are closed at `i₀`, so `ω^{k_j} = ω^{k_i + 1}` (`ω ≠ 0`). Then `u = φ · v` satisfies `M u = ρ ω u` by direct computation. The construction is classical (choice of the `k_j`), which is fine on the Mathlib side.
- *The peripheral spectrum* is then: every eigenvalue `λ` with `‖λ‖ = ρ` (the maximum, by `eigen_abs_le_rate`) is `ρ ω` with `ω` as above.
- *gcd form:*
  - **In reach, cheaply:** any two closed lengths `a, b` give `ω ^ Nat.gcd a b = 1` (`pow_gcd_eq_one`).
  - **Not cheap:** `ω ^ h = 1 ↔ (closed-walk condition)` with `h` the gcd of *all* closed-walk lengths. You need a definition of the gcd of an infinite set. One route is the least positive element of `AddSubgroup.closure` in `ℤ`. Another is to prove the gcd is attained by finitely many lengths (Bezout over a finite generating set). I estimate 100–200 more lines, and the "exactly `h` peripheral eigenvalues" count on top of that. I recommend registering it, not freezing it.

**P4. True, and stronger than stated.**
- With `D = diagonal φ` from P2/P3: `M.map ↑ = ω • (D * M.map ↑ * D⁻¹)`. Entrywise `ω φ i M i j / φ j = M i j` on edges, and both sides are `0` off edges.
- Hence `M (D z) = ω D (M z)`: an eigenvector `z` at `μ` gives one at `ω μ`, and `D⁻¹` gives the way back. So the spectrum is invariant under multiplication by `ω`.
- Since `D⁻¹ (M − ρω) D = ω (M − ρ)`, the **generalized eigenspace at `ρ ω` (any index `m`) is the line through `D v`**: the generalized eigenspace at `ρ` (the P1 join through `primitive_generalized` at `1 + M`) carried over by `D`. So every peripheral eigenvalue has a generalized eigenspace that is one line. That is semisimplicity together with geometric simplicity, without `charpoly`.
- The set of peripheral `ω` is closed under products and inverses, which is immediate from P3's condition.

**P5. True. It is a corollary of P3.**
- `M^k` positive with `k > 0` gives irreducibility (as Mathlib's `IsPrimitive.isIrreducible`).
- `(M^k) i i > 0`; and `(M^(k+1)) i i = ∑_l (M^k) i l * M l i > 0`, because column `i` has a positive entry under irreducibility. So `ω^k = ω^(k+1) = 1`, hence `ω = 1`.
- With `eigen_abs_le_rate` this gives `λ ≠ ρ → ‖λ‖ < ρ`, the qualitative content of `primitive_dominance`.
- *Comparison:* the stock `primitive_strict` gives a computable gap `(1 − n δ)^(1/k)`, which P5 does not. The stock proof needs none of the phase machinery.
- *Recommendation:* **neither re-routes the other.** State P5 as a call of P3 and say in its docstring that it recovers `primitive_dominance` without the gap.
- The converse (irreducible with peripheral spectrum `{ρ}` ⇒ primitive) needs that coprime closed lengths eventually generate all large lengths: the Frobenius coin problem plus walks through every pair. It is out (see §4).

**P6. True, with one correction to the swap wall.**
- `swap2` is irreducible: `(swap2^1) 0 1 = 1` and `(swap2^2) i i = 1`. P3 gives `ω ∈ {1, −1}`.
- `swap2_pow` does not record parity. A new lemma `swap2 ^ (2m) = 1 ∧ swap2 ^ (2m+1) = swap2` (~15 lines) is needed, so that closed lengths are even. The stock `swap_wall` stays as it is: it is a landed module, and editing it needs its owner's yes. The new wall calls P3 and shows `−1` is peripheral through the closed-walk condition.
- Identity: the stock `identity_wall` already gives `∀ k, (1^k) 0 1 = 0` (so it is not irreducible) and the second eigenvector `(1,0)` at the rate. A new wall can call it to show P1's uniqueness and P4's one line need irreducibility.
- **A sharper wall for P3:** the 3×3 matrix `!![0,1,0; 1,0,0; 0,0,1]`. It is the swap beside a fixed kind, so it is reducible. It has rate 1 (the ones), the eigenvector `(1, −1, 0)` at `−1`, and `(M^1) 2 2 = 1 > 0` while `(−1)^1 ≠ 1`. So P3's ⇒ direction fails without irreducibility. About 30 lines with `fin_cases`.

**P7 (join with RS/RS2 by proof term). Not possible now.** The files are not importable (see §1). What is in reach is a self-contained instance: the cyclic shift on `Fin (n+1)` (matrix `[finRotate s = t]`, the composition form). It is irreducible, its closed lengths are the multiples of `n+1`, and its peripheral eigenvalues are the `(n+1)`-th roots of unity, by a call of P3. That it is RS's `compEigen_iff` at a single cycle can only be stated as a recognition, citing the stored file. If row SY's tree lands as packages, a bridge `compEigen T c ↔ eigen of the composition matrix` becomes a short proof (~40 lines).

## 3. Better forms (summary)

- **Premise.** Use `M.IsIrreducible` (Mathlib), with the spelled-out `hM ∧ ∀ i j, ∃ k, 0 < k ∧ 0 < (M^k) i j` reached by `isIrreducible_iff_exists_pow_pos`.
- **P3 as a one-vertex iff,** with no modulus premise on the right.
- **P1 plus the generalized eigenspace at `ρ`,** both by calls at `1 + M`. This is a join that makes the stock primitive laws do the irreducible work.
- **P4 for generalized eigenspaces,** carried by the diagonal similarity.
- **Two optional owed bridges, now in reach because the modules are compiled:** `Matrix.IsPrimitive M ↔ (hM ∧ ∃ k > 0, …)` (one line), and `rate (step M) = rate M` in `Matrix.linftyOpNormedRing` via `linfty_opNorm_eq_opNorm`. Both are owed in `Perron.lean`'s header and in the `next_delta` of `rate-of-a-nonnegative-web-read-off-positive-profiles`. The second is a separate small lane and should not be folded into this piece.

## 4. Out of reach (to be said plainly by the row)

- **The gcd/period form and the count.** The peripheral eigenvalues are exactly the `h` `h`-th roots of unity times `ρ`, with `h` the gcd of the closed-walk lengths. The obstacle is defining the gcd of an infinite set and proving it is attained. The nearest form in reach is P3 together with the two-length `pow_gcd_eq_one` corollary.
- **The cyclic block form** (Frobenius normal form: a permutation to `h` cyclic classes with blocks only from class `r` to class `r+1`). P2's phases give the classes as the level sets of `φ`, but the permutation to block form, and proving there are exactly `h` classes, are not in reach without the gcd. The nearest form: **"the phases `φ` take values among the peripheral `ω`-powers and every edge raises the phase by `ω`"** (from P2/P3).
- **Algebraic simplicity** as a root of `Matrix.charpoly`. No link from generalized eigenspaces to `charpoly` multiplicity exists in the stock. In Mathlib it would go through `Module.End.maxGenEigenspace` and `LinearMap.charpoly` finrank lemmas; that is a separate lane. The nearest form is P4's one-line generalized eigenspaces.
- **The reducible case** (a nonnegative eigenvector at the rate for every nonnegative matrix), **Gelfand's formula** for matrices without a positive eigenvector, and **the converse of P5** (aperiodic irreducible ⇒ primitive; Frobenius coin problem).
- **The RS/RS2 join by proof term,** until row SY's tree lands as packages.

## 5. Size and risk

- **Estimate:** about 450–550 lines on the Mathlib side.
  - P1 with the `(1+M)^N` lemma, the generalized-eigenspace join and the Mathlib bridge: ~100.
  - P2: ~120.
  - P3: ~100.
  - P4: ~100.
  - P5: ~25.
  - P6 (swap parity, the 3×3 wall, the identity wall call): ~70.
  - Optional cyclic shift instance: ~50.
- **Hardest step:** P2's equality case of the triangle inequality for a finite complex sum, which is not in Mathlib as far as I read. It comes with the coercion bookkeeping for the phases `u i / (‖u i‖ : ℂ)` and `λ / ρ`. Second hardest: the similarity `M.map ↑ = ω • D * M.map ↑ * D⁻¹`, and pushing `(M − ρω)^m` through it. Using `Matrix.diagonal` with `φ⁻¹` explicitly (`diagonal_mul_diagonal`, with `φ i * φ i⁻¹ = 1` since `‖φ i‖ = 1`) avoids `Matrix.inv` and `NonsingularInverse`.
- **What could make the lane fail:**
  1. The Perron chain's `.olean` files are not in `L/.lake/build`. The overlay must use `tmp/mp-round3-2026-11-30/` artifacts or recompile `Perron`, `PerronGap` (with `ObservationalFidelity`) and `PerronPrimitive` first. Under load these are slow.
  2. The `(1+M)` matrix identities over `ℂ` (`Matrix.map_add`, `Matrix.map_one` with `Complex.ofReal`) can be fiddly. `primitive_generalized` has a working pattern (`Commute`, `smul_pow`).
  3. A freeze that asks for the gcd form would at least double the lane.

## 6. Imports and the ring rule

Proposed file: `L/representation/Representation/PerronIrreducible.lean`, namespace `Becoming.Representation.PerronIrreducible`.

Imports:
- `Representation.PerronPrimitive`, which brings `PerronGap` and `Perron`. It is in the lakefile; its `.olean` exists only in tmp lanes.
- `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs` (`.olean` present).
- `Mathlib.Analysis.Complex.Order` (`.olean` present), for `Complex.re_eq_norm`.
- `Mathlib.Data.Int.GCD` (`.olean` present), for `pow_gcd_eq_one`, only if the two-length corollary is kept.

`Complex.re_le_norm`, `Matrix.map_pow`, `mulVec_diagonal` and the `Finset` lemmas come in through the Perron chain's imports (`Analysis.Complex.Norm`, `Data.Matrix.Basic`, `Data.Matrix.Mul`). All of these have `.olean` files.

**Ring rule:** this is a Mathlib-side periphery module, not a core module, so `CORE`, `INSTANCES` and `APPLICATIONS` do not constrain it. None of the `Representation.*` modules appears in those lists in `check_becoming.py`. Landing needs:
- a `roots` entry in `lakefile.toml` line 204;
- a `periphery-manifest.json` entry modelled on `Representation.PerronPrimitive` (region `method`, layer `bridges-domain`, `axiom_policy: standard-mathlib`);
- a receipt `representation/perron-irreducible-verification.json`;
- a checker `check_perron_irreducible.py`;
- a record.

## 7. Records and homes touched

- **Home:** `theories/becoming/chapters/08-METHOD.md` §4. The last Perron paragraph on main is now `#r-every-kind-breeding-into-every-kind-in-k-steps-settles-at-every-step` (line 309, row MP4's `PerronPrimitive` paragraph), not the gap paragraph at line 298. The new paragraph goes **after that anchor**, and its closing sentence "the general cycle structure of irreducible imprimitive matrices remain open here" (line 318) is answered in part. The comparison row in `08-METHOD.md` (line 561, "Loops … Perron–Frobenius") would gain a clause.
- **Records with an item this piece answers:**
  - `every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root`: `does_not_show` item 5 ("irreducible webs no power of which is positive are not treated"); `next_delta` ("the primitivity premise as Mathlib's Matrix.IsPrimitive; an irreducible web no power of which is positive").
  - `every-kind-breeding-into-every-kind-in-k-steps-settles-at-every-step`: `next_delta` ("the primitivity premise as Mathlib's Matrix.IsPrimitive; the cycle of an irreducible web no power of which is positive").
  - `rate-of-a-nonnegative-web-read-off-positive-profiles`: `does_not_show` item 3 ("the irreducible but imprimitive case, are not shown there either"); `next_delta` ("… the primitivity premise with Matrix.IsPrimitive, once those modules are compiled at the pin"). The modules are now compiled.
  - The `charpoly` simplicity item in all three stays unanswered.
- **Stale headers to report to their owner, not to edit:** `Perron.lean` lines 19–21 and 83–86 ("not compiled at the pin") no longer hold at the current shared build.
- Row SY's register J6 and RS's front are not touched. At most a cross-reference to the cyclic-shift instance as a recognition.

## What I read

- `SCOUT-COMMON.md`.
- `Perron.lean` (lines 1–339 and 610–909).
- `PerronGap.lean`: header, and the statements at 165, 494, 553, 566, 593, 603, 630, 690, 710, 738, 759, 775, 825.
- `PerronPrimitive.lean`: header, and the statements at 59, 75, 156.
- `_process/board/closed/RS.md`, `closed/RS2.md`, `queue/20261130T105059Z-RS.md`, `queue/20261130T121122Z-RS2.md`, `rows/MP6.md`.
- `ResidueSpectrum.lean.txt` (header to line 120, and the statements at 237, 253, 460), `PeripheralSpectrum.lean.txt` (header), and the import lines of `ResiduePeriod`, `SchwarzGap` and `KrausConserved`.
- `joined-9/run-mathlib.sh`, `lanes/rs-residue-spectrum/run.sh`, and the listings of the tmp `oleanpath` folders.
- `review/REGISTER-SIX.md` J6.
- `lakefile.toml` line 204, `periphery-manifest.json` (the Perron entries), and the lists in `check_becoming.py`.
- The three records' `does_not_show` and `next_delta`.
- `08-METHOD.md` lines 288–318 and 561.
- Mathlib source: `Irreducible/Defs.lean` (lines 1–225), `Complex/Arg.lean`, `Complex/Order.lean` (110–118), `Complex/Norm.lean` (43, 203), `Data/Int/GCD.lean` (255–275), `Data/Matrix/Basic.lean` (600–612), `Data/Matrix/Mul.lean` (370–390, 738–745), `BigOperators/Group/Finset.lean` (164–182, 640–652), `Analysis/Matrix/Normed.lean` (grep).
- `.olean` presence checked for every Mathlib module named above.
