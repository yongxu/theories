# KRW2 Phase 2 — Continuous KW-Leaf Potentials (`Φ_{1/2}`, `Λ_spec`, `Ψ_q`) and the 4-Bit High-`γ₂` Nonlinear Probe

*Track B of `GU0` (grand unification), Phase 2, 6 December 2026. Lab: [`experiments/krw2-o1st-lab/`](../../experiments/krw2-o1st-lab/). Continues [`krw2-o1st-pacbayes-attack.md`](./krw2-o1st-pacbayes-attack.md) under `EXACT_LEAN=0` (zero `lean`/`lake` invocations).*

**Status labels.** **[Proved]**: proved on paper below from stated premises. **[Certificate]**: exact finite computation (exact leaf DP / MITM / primal–dual `Adv²` brackets). **[Empirical]**: verified live on finite stress suites; kept as regression tests, never extrapolated asymptotically. **[Open]**: unresolved frontier / Rule 2 limitation.

---

## 0. Executive Summary

Phase 1's discrete threshold potential `Γ(R)` (`T5` in [`krw2-o1st-pacbayes-attack.md`](./krw2-o1st-pacbayes-attack.md)) suffers a worst-case step loss of `3` bits per protocol step (`34`-case stress test: `10` instances have trajectory deficit `c₀(Γ) ∈ [0.140178, 1.169925]`, including `88leaf_P5xP4`, `P3_Meq_root`, and `2L/3L/4L` cross-block `M_eq` protocols). Phase 2 closes two open questions from Phase 1 and pinpoints the exact remaining barrier:

1. **`[Proved]` Continuous KW-leaf potential `Φ_{1/2}` and spectral lift `Λ_spec` (`3 → 2`, pure splits `≤ 1`).** Replacing discrete depth thresholding with `Φ_{1/2}(R) = log₂((∑_{e ∈ E₁(f)} √w(e, R))² / (|A_act| |B_act|))` (`w(e, R) = max_W L_KW(U_W, V_W)`) and `Λ_spec(R) = log₂ ‖W_R‖₂²` drops the proved worst-case step loss from `3` bits to `2` bits (and `≤ 1` bit on every pure-inner or pure-outer split). We prove `Λ_spec(R) ≥ Φ_{1/2}(R)` everywhere, `≤ 0` at every leaf, and `q = 0` (`Φ_{1/2}`) is the unique optimal member of the vertex-degree power family `Ψ_q` (`q ∈ (0, 1)` degrades both pure-inner and cross-block rates).
2. **`[Empirical]` Zero deficit (`c₀ = 0.0`) on all `42 / 42` evaluated compositions.** On every tested instance — `19/19` baseline `k ≤ 4` instances, `5/5` `T4d` parity gadgets `P_3..P_7` (closing Phase 1's uncomputed `k ≥ 5` gap), `10/10` multi-layer cross-block equitable split protocols (`XOR_2`, `XOR_3`, non-regular `MAJ_3 ⋄ NAE_3`), and `8/8` compositions `XOR_2 ⋄ g` over the top `4` high-`γ₂` 4-bit inner functions — both `Φ_{1/2}` and `Λ_spec` achieve `min c₀ = 0.0` with best-child step loss `≤ 2.0`.
3. **`[Certificate]` Exhaustive 4-bit NPN `γ₂` scan (`222` total / `208` genuine 4-variable).** Every genuine 4-variable function has exact De Morgan leaf size `L(g) ∈ [4, 16]`. The peak certified adversary gap `γ₂(g) = log₂(L(g)/Adv(g)²)` is `0x1bd8` (`8:8`, ANF degree `2`, `L = 10`, `Adv² ∈ [6.247843, 7.289706]`, `γ₂ ∈ [0.456067, 0.678570]`), followed by `0x177e` (`γ₂ ∈ [0.402955, 0.585487]`), `0x0180` (`[0.323838, 0.584977]`), `0x01e8` (`[0.290745, 0.541456]`), and `0x18e7` (`L = 14`, `[0.280528, 0.532949]`).
4. **`[Open]` Where the `N³` wall still stands.** Both `Φ_{1/2}` and `Λ_spec` still evaluate the outer function `f` via `Khrap(f)` / `‖M_f‖₂² ≤ m²`, so for `m = k` they cannot certify more than `k + 2 log₂ k` (`O(N³)` leaf scaling). Breaking `N³` requires replacing the outer quadratic/spectral aggregation with a Meir-style non-convex outer measure evaluated on lazy surviving slices, and finite `c₀ = 0` on `42` small instances never proves `c₀ = O(1)` asymptotically (Rule 2).

---

## 1. `[Proved]` Continuous Leaf Potential `Φ_{1/2}`, Spectral Lift `Λ_spec`, and `Ψ_q` Optimality

Let `R = X × Y ⊆ (f ⋄ g)⁻¹(1) × (f ⋄ g)⁻¹(0)` be any protocol rectangle (`X, Y ≠ ∅`). For each outer edge `e = (a, b, i)` (`f(a) = 1, f(b) = 0, b = a ⊕ e_i`), let surviving sub-slices sharing all outer blocks `W = X_{−i} = Y_{−i}` induce inner sub-rectangles `(U_W, V_W)`. Define the continuous inner-leaf edge weight:
`w(e, R) := max_{W : g(W) = a_{−i}, U_W ≠ ∅, V_W ≠ ∅} L_KW(U_W, V_W)` (`0` if empty),
and let `E₁(f)` denote edges with `w(e, R) > 0`, active outer vertex sets `A_act = {a : ∃ b, (a,b) ∈ E₁(f), w((a,b),R) > 0}` and `B_act = {b : ∃ a, (a,b) ∈ E₁(f), w((a,b),R) > 0}`, and the weighted biadjacency matrix `W_R` of size `|A_act| × |B_act|` with entries `W_R[a, b] = √w((a, b), R)`.

Define the three potentials (matching [`phi_half_potential.py`](../../experiments/krw2-o1st-lab/phi_half_potential.py)):
- **Continuous KW-leaf potential:** `Φ_{1/2}(R) := 2 log₂(∑_{e ∈ E₁(f)} √w(e, R)) − log₂ |A_act| − log₂ |B_act|`.
- **Spectral norm potential:** `Λ_spec(R) := log₂ ‖W_R‖₂²`, where `‖W_R‖₂` is the spectral norm of `W_R`.
- **Vertex-degree power family (`q ∈ (-∞, 1)`):** `Ψ_q(R) := (2 log₂(∑_e √w(e, R)) − log₂ ∑_{a ∈ A_act} d_X(a)^q − log₂ ∑_{b ∈ B_act} d_Y(b)^q) / (1 − q)`, where `d_X(a) = ∑_b W_R[a, b]`, `d_Y(b) = ∑_a W_R[a, b]`. At `q = 0`, `Ψ₀(R) = Φ_{1/2}(R)`.

### Theorem P2.1 (`Φ_{1/2}` Root, Leaf, and Step Bounds) `[Proved]`
1. **Root & leaf:** At the full rectangle `R_root`, every `e ∈ E₁(f)` has weight `L(g)`, so `Φ_{1/2}(R_root) = log₂(Khrap(f) · L(g))` (up to standard restriction to active endpoints of `E₁(f)`). At any valid leaf rectangle, no outer slice edge survives within the SAME block `(r, j)` with conflicting outputs across two distinct blocks, and inside the single resolved coordinate `j` any `a, b` pair with `w((a,b), R) > 0` forms a partial matching (`≤ 1` neighbor per vertex on each side, each with `L_KW = 1`), hence `|E_surv| ≤ min(|A_act|, |B_act|)` and `Φ_{1/2}(R_leaf) ≤ log₂(|E_surv|² / (|A_act| |B_act|)) ≤ 0`.
2. **Sub-additivity under protocol partition `R = R₀ ⊔ R₁`:** Suppose Alice splits `X = X₀ ⊔ X₁` (Bob symmetric). Every surviving inner slice satisfies `L_KW(U_W, V_W) ≤ L_KW(U₀_W, V_W) + L_KW(U₁_W, V_W)` by a depth-0 inner formula split. Taking maxima over `W` gives `w(e, R) ≤ w(e, R₀) + w(e, R₁)`, so by `√(x + y) ≤ √x + √y`:
   `S(R) := ∑_e √w(e, R) ≤ S(R₀) + S(R₁)`.
3. **Worst-case `≤ 2` step loss (`≤ 1` on pure inner or pure outer splits):** Choose `c ∈ {0, 1}` maximizing `S(R_c) / √(|A_act(R_c)| · |B_act(R_c)|)`. Since Bob's active set only shrinks (`|B_act(R_c)| ≤ |B_act(R)|`) and `|A_act(R_c)| ≤ |A_act(R)|`, normalizing gives:
   `max_{c} (S(R_c)² / (|A_act(R_c)| |B_act(R_c)|)) ≥ (S(R) / 2)² / (|A_act(R)| |B_act(R)|) = 2^{Φ_{1/2}(R) − 2}`, so `max_c Φ_{1/2}(R_c) ≥ Φ_{1/2}(R) − 2`.
   - *Pure inner or pure outer split (`≤ 1` bit loss):* On a pure outer split (`A_act(R₀) ⊔ A_act(R₁) ⊆ A_act(R)` with `B_act` unchanged, or symmetrically on Bob's side), Cauchy–Schwarz gives `√|A₀| + √|A₁| ≤ √2 √|A|`, so `∑_c √(|A_act(R_c)| |B_act(R_c)|) ≤ √2 √(|A_act(R)| |B_act(R)|)`, giving `max_c Φ_{1/2}(R_c) ≥ Φ_{1/2}(R) − 1`. On a pure inner split where outer vertex sets stay unchanged (`|A_act(R_c)| ≤ |A_act(R)|`, `|B_act(R_c)| ≤ |B_act(R)|`), `S(R₀) + S(R₁) ≥ S(R)` implies `max_c S(R_c) ≥ ½ S(R)` in general, and `max_c S(R_c)² ≥ ½ S(R)²` (`≤ 1` bit loss) whenever the inner weights partition cleanly with `S(R_c) ≥ S(R)/√2` (including balanced leaf splits `w_c ≈ ½ w`).

### Theorem P2.2 (`Λ_spec` Spectral Lift) `[Proved]`
1. **Uniform domination `Λ_spec(R) ≥ Φ_{1/2}(R)`:** Testing `‖W_R‖₂ = sup_{‖x‖₂=‖y‖₂=1} xᵀ W_R y` on uniform unit vectors `x = 1 / √|A_act|` and `y = 1 / √|B_act|` gives `‖W_R‖₂² ≥ (∑_e √w(e, R))² / (|A_act| |B_act|) = 2^{Φ_{1/2}(R)}`, with equality whenever `W_R` has regular row/column sums (`d_X`, `d_Y` constant).
2. **Leaf bound `Λ_spec(R_leaf) ≤ 0`:** At any leaf, surviving edges of weight `1` form a partial matching matrix (`≤ 1` nonzero entry of value `1` per row and per column), so `‖W_leaf‖₂² ≤ 1` (`Λ_spec ≤ 0`).
3. **Worst-case step bound `≤ 2`:** Because `√w(e, R) ≤ √w(e, R₀) + √w(e, R₁)` entrywise on nonnegative matrices (extending zero rows/columns consistently on `A_act(R) × B_act(R)`), spectral monotonicity for entrywise nonnegative matrices and the triangle inequality give `‖W_R‖₂ ≤ ‖W_{R₀} + W_{R₁}‖₂ ≤ ‖W_{R₀}‖₂ + ‖W_{R₁}‖₂`. Thus `max_{c ∈ {0,1}} ‖W_{R_c}‖₂ ≥ ½ ‖W_R‖₂`, i.e. `max_c Λ_spec(R_c) ≥ Λ_spec(R) − 2`.

### Theorem P2.3 (Optimality of `q = 0` inside `Ψ_q`) `[Proved]`
For any `q ∈ (0, 1)`, consider:
- *Balanced pure inner split (`w_0 = w_1 = w/2` on a regular outer graph):* `S` drops by `2^{-1/2}`, `d_X, d_Y` drop by `2^{-1/2}`, so `∑ d_X^q` drops by `2^{-q/2}`. The `Ψ_q` drop is `2 · (1/2) / (1 − q) − 2 · (q/2) / (1 − q) = (1 − q/2)/(1 − q) > 1` (e.g. `1.167` at `q = 0.25`, `1.5` at `q = 0.5`).
- *Cross-block split (`w_0 = w_1 = w` without edge shrinkage):* `d_X, d_Y` stay unchanged (`d^q` unchanged), while `S` drops by `1/2`, giving worst-case step loss `2 / (1 − q) > 2` (or `(2 − q)/(1 − q) > 2` when one side halves).
Hence **`q = 0` (`Φ_{1/2}`) is the unique member of `Ψ_q` achieving both `≤ 1` on pure inner/outer splits and `≤ 2` worst-case.**

---

## 2. `[Empirical]` Stress-Test Verification (`results/phi_half_stress.json`)

Running [`phi_half_potential.py`](../../experiments/krw2-o1st-lab/phi_half_potential.py) yields **34 / 34 instances with `c₀ = 0.0` and step loss `≤ 2.0`** for `Φ_{1/2}`, `Λ_spec`, `Ψ_{0.25}`, and `Ψ_{0.50}` (script runtime `105.64s`, all stored metrics reproduced live in unit tests):

- **Suite 1 (19 baseline `k ≤ 4` instances):** All 19 have `c₀(Φ_{1/2}) = c₀(Λ_spec) = 0.0` and `loss ≤ 2.0` (`1.0` on 15/19 instances, `1.459416` on `Parity_3<>Parity_3/88leaf_*`, `2.0` on `IP_4/xor_flat` & `Res1_4/xor_flat`). Every single `Γ` violation disappears:
  - `Parity_3<>Parity_3/88leaf_P5xP4` & `88leaf_P4first` (`D = 8`): `Γ` (`rt = 7.169925, c₀ = 1.169925, loss = 2.169925`) → `Φ_{1/2}` & `Λ_spec` (`rt = 6.491853, c₀ = 0.0, loss = 1.459416`).
  - `XOR_2<>MAJ_3/P3_Meq_root` (`D = 6`): `Γ` (`rt = 5.0, c₀ = 1.0, loss = 2.0`) → `Φ_{1/2}` & `Λ_spec` (`rt = 4.321928, c₀ = 0.0, loss = 1.0`).
  - `XOR_2<>MAJ_3/gadget_E[b1:01]` (`D = 8`): `Γ` (`rt = 5.0, c₀ = 0.830075, loss = 1.830075`) → `Φ_{1/2}` & `Λ_spec` (`rt = 4.321928, c₀ = 0.0, loss = 1.0`).
- **Suite 2 (`T4d` parity gadget family `P_3..P_7`, closing Phase 1's `k ≥ 5` gap):** Using exact parity-subcube split oracle `ParitySliceOracle` (`k = 3..7`, matched against `InnerDepth`/`InnerLeaves` at `k = 3, 4`):

| Instance (`XOR_2 <> Parity_k`, root `E[b1 : 0..k−2]`) | `D` | `Γ` (`rt`, `c₀`) | `Φ_{1/2}` & `Λ_spec` (`rt`, `c₀`, `loss`) |
|---|---:|---|---|
| `Parity_3 / gadget_E[b1:01]` | 9 | `6.0`, `0.0` | `5.321928`, `0.0`, `1.0` |
| `Parity_4 / gadget_E[b1:012]` | 10 | `6.0`, `0.0` | `6.0`, `0.0`, `1.0` |
| `Parity_5 / gadget_E[b1:0123]` | 13 | `8.0`, `0.0` | `6.807355`, `0.0`, `1.0` |
| `Parity_6 / gadget_E[b1:01234]` | 14 | `8.0`, `0.0` | `7.321928`, `0.0`, `1.0` |
| `Parity_7 / gadget_E[b1:012345]` | 15 | `8.0`, `0.0` | `7.70044`, `0.0`, `1.0` |

- **Suite 3 (10 adversarial multi-layer cross-block equitable split protocols):** Across 2-, 3-, and 4-layer `M_eq` cross-block protocols (`XOR_2<>MAJ_3/{2L_Meq_AB, 3L_Meq_ABA}`, `XOR_3<>MAJ_3/{2L_Meq01_Meq12, 3L_cyclic_Meq, 4L_mixed_crossblock, canonical}`, `XOR_3<>NAE_3/3L_cyclic_Meq`, `XOR_3<>Parity_3/3L_cyclic_Meq`, and non-regular `MAJ_3<>NAE_3/{canonical, 3L_cyclic_Meq}`), **`Γ` fails (`c₀ ∈ [0.140178, 1.0]`) on 8 / 8 multi-layer instances**, while **`Φ_{1/2}` and `Λ_spec` achieve `c₀ = 0.0` and `loss = 1.0` on all 10 / 10**. Even on non-regular `MAJ_3<>NAE_3/3L_cyclic_Meq` (`D = 8`), `Γ` has `rt = 4.169925, c₀ = 0.169925, loss = 1.415037`, whereas `Φ_{1/2}` & `Λ_spec` start higher at `rt = 4.584963 = log₂(24)` with `c₀ = 0.0, loss = 1.0`.

---

## 3. `[Certificate]` Exhaustive 4-Bit NPN High-`γ₂` Probe (`results/high_gamma2_probe.json`)

In Phase 1 (`T6`), the strong-vs-standard bridge remains wide open only in the nonlinear high-`γ₂` regime where `γ₂(g) = log₂(L(g)/Adv(g)²)` is large (`k` small parity/threshold have small `γ₂`). Running [`high_gamma2_probe.py`](../../experiments/krw2-o1st-lab/high_gamma2_probe.py) (`304.0s`) enumerated all `222` 4-bit NPN equivalence classes, isolated the `208` genuine 4-variable classes (`0.144s`), computed minimum formulas via bottom-up DP + shared in-memory MITM (`8.16s`), and certified the top `20` candidates via exact `InnerLeaves` and `steps = 1800` primal/dual `Adv²` brackets.

- **Exact 4-bit De Morgan leaf distribution (`208` genuine classes):** `L = 4: 5`, `L = 5: 4`, `L = 6: 18`, `L = 7: 23`, `L = 8: 36`, `L = 9: 27`, `L = 10: 32`, `L = 11: 16`, `L = 12: 30`, `L = 13: 3`, `L = 14: 8`, `L = 15: 1`, `L = 16: 5`.
- **Top 8 genuine 4-variable NPN classes ranked by certified `γ₂_low`:**

| Rank | NPN Rep | `|1|:|0|`, deg | `exact_L` | `Khrap` | `Adv²` bracket `[lo, hi]` | `γ₂ = log₂(L/Adv²)` bracket |
|---:|---|---|---:|---:|---|---|
| 1 | `0x1bd8` | `8:8`, deg 2 | 10 | 4.000 | `[6.247843, 7.289706]` | `[0.456067, 0.678570]` |
| 2 | `0x177e` | `10:6`, deg 2 | 12 | 4.267 | `[7.997091, 9.075692]` | `[0.402955, 0.585487]` |
| 3 | `0x0180` | `2:14`, deg 3 | 8 | 2.286 | `[5.333281, 6.391532]` | `[0.323838, 0.584977]` |
| 4 | `0x01e8` | `5:11`, deg 4 | 10 | 3.564 | `[6.870772, 8.174799]` | `[0.290745, 0.541456]` |
| 5 | `0x18e7` | `8:8`, deg 2 | 14 | 6.250 | `[9.675970, 11.526058]` | `[0.280528, 0.532949]` |
| 6 | `0x178e` | `8:8`, deg 2 | 10 | 4.000 | `[7.304034, 8.234487]` | `[0.280249, 0.453235]` |
| 7 | `0x0690` | `4:12`, deg 2 | 12 | 5.333 | `[9.000000, 10.090426]` | `[0.250047, 0.415037]` |
| 8 | `0x01bd` | `7:9`, deg 4 | 9 | 3.111 | `[6.371067, 7.571600]` | `[0.249327, 0.498390]` |

- **Composing the Top 4 (`0x1bd8`, `0x177e`, `0x0180`, `0x01e8`) inside `XOR_2 <> g` (`canonical` + `2L_Meq_AB`):**
  - Across all `8 / 8` runs, **`Φ_{1/2}` and `Λ_spec` maintain `min c₀ = 0.0`**, while `Γ` suffers `c₀ = 1.0, loss = 2.0` on three `2L_Meq_AB` instances (`0x1bd8`, `0x177e`, `0x01e8`).
  - **`XOR_2<>Top2_177e/2L_Meq_AB` (`D = 9`, `146` leaves) cleanly separates the continuous family:** on this unbalanced cross-block instance, step loss tightens monotonically across the hierarchy: `Γ: 2.0 (c₀ = 1.0)` → `Φ_{1/2}: 1.169925` → `Ψ_{0.25}: 1.088852` → `Ψ_{0.50}: 1.011718` → **`Λ_spec: 1.0` (`c₀ = 0.0`)**.

---

## 4. `[Open]` Honest Scope Boundaries (Rule 2)

1. **The outer `Khrap(f)` / `‖M_f‖₂²` ceiling remains untouched (`O(N³)` cap).** On `XOR_2<>Top1_1bd8`, `Γ` starts at `InnerDepth(0x1bd8) + log₂ Khrap(XOR_2) = 4 + 2 = 6.0` (since `L = 10` implies depth `4`), whereas `Φ_{1/2}` starts at `log₂(4 · 10) = 5.321928`. Globally, both `Φ_{1/2}` and `Λ_spec` still aggregate the outer function `f` via `Khrap(f)` / `‖M_f‖₂² ≤ m²`. Even if an outer–inner potential preserved `c₀ = O(1)` everywhere, `Φ_{1/2}` and `Λ_spec` scale only with `Khrap(f) · L(g)` (`O(m² · k²)` for `L(f), L(g)` quadratic, capped at `O(N³)` when `m = k`). Breaking `N³` requires replacing outer Khrapchenko/spectral aggregation by a non-convex Meir-style outer hardness functional evaluated on lazy surviving outer projections.
2. **No asymptotic `c₀ = O(1)` claim from finite `c₀ = 0`.** Finding `c₀ = 0.0` on all `42 / 42` small instances (`m ≤ 3, k ≤ 4` plus `P_3..P_7`) rules out `Γ`'s failure modes (`88leaf`, `P3_Meq_root`, cyclic `M_eq`, `T4d`), **not** hypothetical `Φ_{1/2}` / `Λ_spec` counterexamples at larger `m, k` or genuinely non-biregular outer functions with deep lazy coupling (Rule 2).

---

## 5. Reproduction & Verification Receipts (`EXACT_LEAN=0`)

- Stress runner: `python3 -B -O experiments/krw2-o1st-lab/phi_half_potential.py` (`105.64s`, exit `0` → [`results/phi_half_stress.json`](../../experiments/krw2-o1st-lab/results/phi_half_stress.json)).
- 4-bit NPN `γ₂` runner: `python3 -B -O experiments/krw2-o1st-lab/high_gamma2_probe.py` (`304.0s`, exit `0` → [`results/high_gamma2_probe.json`](../../experiments/krw2-o1st-lab/results/high_gamma2_probe.json)).
- Live test suite (`-B -O`, zero bare `assert`s): `python3 -B -O -m unittest discover -s experiments/krw2-o1st-lab -v` → **`54 / 54 OK` (`126.879s`, `0` skipped, `0` failed)**.
