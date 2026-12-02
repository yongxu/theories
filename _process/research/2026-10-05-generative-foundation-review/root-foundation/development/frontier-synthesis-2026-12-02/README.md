# Frontier Synthesis Report — Viability Triangle, Catalytic Core & Geometric Oversight (2026-12-02)

- **Branch:** `antigravity/fs4-frontier-synthesis-20261202`
- **Visual Centerpiece:** [`figure-1.svg`](figure-1.svg) · [`figure-1.zh.svg`](figure-1.zh.svg) · [`FIGURE-1.md`](FIGURE-1.md)
- **Generator & Tests:** [`tools/research/frontier_figure1.py`](../../../../../../tools/research/frontier_figure1.py) · [`tools/research/test_frontier_figure1.py`](../../../../../../tools/research/test_frontier_figure1.py)

---

## 1. Executive Summary

Inspired by the November 2026 asymptotic tensor spectrum geometry (*Euclidean geometry in the asymptotic spectrum of tensors*) and the 10-second triangle test (`P/2 = 1.5 < √3`), Teams FS1–FS3 independently built and verified three complementary layers of **Mapping Wisdom (道理 / Theory of Becoming)**:

1. **FS1 (`ResourceSpectrum`)** proves in Lean 4 (`124` theorems across `ResourceSpectrum.AsymptoticSpectrum` and `ResourceSpectrum.SharedObservationGeometry`) that Strassen–Fritz asymptotic comparison bridges directly to `0`-axiom `DissipativeOpen.OrderedScale`, `DonskerVaradhan` (`Λ_θ`), and `Willems` (`γ₁γ₂ ≤ 1`), while shared-observation geometry separates coded cyclic monitoring (`sharedDraw ≤ P/2 = 3/2 = 1.500`) from Steiner hubs (`√3 ≈ 1.732`) and uncoded 2-edge trees (`2.000`), creating the strict viability window `[floor + 3/2, floor + √3)` and proving zero marginal width for interior observers (`z ∈ conv(A)`).
2. **FS2 (`Becoming.CatalyticDiagonal` & `Becoming.CatalyticBlockViability`)** proves strictly with **0 axioms (`[]`, `Init`-only)** across `58` theorems (`77` checked declarations) that single-stage (`r < δ`) and packing (`2r < δ`) diagonal barriers block autonomous self-tracking, and that 1-step neutrality, all storage sublevels, all storage-only invariants, and autonomous unit-stride `LaxSim` fail simultaneously where a catalytic `k`-step block certifies eternal `Modal.Gfp`.
3. **FS3 (Multi-Party Geometric Oversight Benchmark)** locked a pre-registration freeze (`FREEZE-SPEC.json`) **before** running held-out benchmarks (`C₉`, convex-hull boundary `M=15, K=3`, and a live SQLite WAL 9-worker ring with `180 KB` ceiling). Held-out results confirm `6/8` hypotheses (`H1a`, `H2`, `H3`, `W1`, `W2`, `W3`) while honestly retaining `2/8` misses (`H0`, `H1b`) and reporting exact adversarial failure walls (`W1`–`W3`) under Rule 2.

All empirical claims remain bound by **Firewall 1** (`NEVER_CERTIFIED_BY_FINITE_LOGS` via `tools/daoli.py audit-trajectory`), and all dynamical laws remain separated from normative ethics (**Stratum 3 / `生生`**) by **Firewall 2** (`ParamIndep.not_entails`).

---

## 2. Verified Branch Ledger & Axiom Profiles (FS1–FS3)

| Team | Scope | Branch | Verified Commit SHA(s) | Counts & Build / Test Status | Axiom Profile & Hygiene |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **FS1** | `ResourceSpectrum.AsymptoticSpectrum` + `ResourceSpectrum.SharedObservationGeometry` | `antigravity/fs1-resource-spectrum-20261202` | `806a5e9b23ae5778ee59d2653907452f1` | `91` + `33` = **`124` theorems** (`54` defs, `6` structs); clean `lake +leanprover/lean4:v4.30.0-rc2 build ResourceSpectrum` | All `13` headline theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`; `0` `MARKET_WORDS` |
| **FS2** | `Becoming.CatalyticDiagonal` + `Becoming.CatalyticBlockViability` | `antigravity/fs2-catalytic-core-20261202` | `a716df28708d6f219804bbfb62e7fbef9c6aa405` | `21` + `37` = **`58` theorems** (`19` defs, `1` inductive) | Strictly **`0` axioms (`[]`)** `Init`-only across all `77` checked declarations; `0` `MARKET_WORDS` |
| **FS3** | Pre-registered Multi-Party Geometric Oversight Benchmark (`Track A`, `Track B`, `Track C`) | `antigravity/fs3-multiparty-oversight-20261202` | Freeze: `52f31cfd5589e4265e4d64b9c2a29f81427e04d9` (`FREEZE-SPEC.json` SHA-256 `e8a1b2b9eaccb4f9b460c9cab96e427256bbfb45999685c83a827e2cd08fb473`) <br> Results: `18db2ce3b946eb717b0a7c497452d64d409a8e32` | `9/9` `-O` unit tests pass; `6/8` hypotheses PASS, `2/8` retained FAIL; `daoli.py audit-trajectory` returns `"NEVER_CERTIFIED_BY_FINITE_LOGS"` | Pure Python stdlib (`-B -O` safe); pre-registration committed strictly prior to held-out run |

---

## 3. Stratum 1 Formal Highlights

### 3.1 FS1 — `ResourceSpectrum` (`124` Theorems)

- **`ResourceSpectrum.AsymptoticSpectrum` (`91` theorems, `33` defs, `3` structs):**
  - `strassen_fritz_strict_comparison`: Instance-free 4-stage Lemma 2.2 strict comparison theorem.
  - `ResourceOrder.toMulOrderedScale`: Formal bridge from asymptotic resource order to `0`-axiom `DissipativeOpen.OrderedScale`.
  - `spectral_sum_branch_bound` & `scaled_logSumExp_variational_sSup`: Join to `DonskerVaradhan` variational scale (`Λ_θ`).
  - `spectralReduction_sublevel_certifies_kernel`: Join to `Willems` dissipative cyclic small-gain (`γ₁γ₂ ≤ 1`).
- **`ResourceSpectrum.SharedObservationGeometry` (`33` theorems, `21` defs, `3` structs):**
  - `sharedDraw_le_gluingTree` & `sharedDraw_submodular_of_copying` (Prop 5.2).
  - `projWidth_insert_convexComb_eq`: Any interior observer `z ∈ conv(A)` contributes zero marginal projection width.
  - `threeAP_triangle_local_bijection` & `sharedDraw_triple_le_half_perimeter`: Behrend-style half-perimeter bound `δ({a, b, c}) ≤ P/2`.
  - `equilateral_steiner_ge_sqrt_three`: Equilateral Steiner hub lower bound `√3`.
  - `coded_vs_steiner_strict_separation`: `sharedDraw ≤ 3/2 < √3 < 2`.
  - `coded_viable_where_steiner_breaches_floor`: Strict viability separation on `[floor + 3/2, floor + √3)`.

### 3.2 FS2 — `Becoming` Catalytic Core (`58` Theorems, `0` Axioms `[]`)

- **`Becoming.CatalyticDiagonal` (`21` theorems, `4` defs):**
  - `stock_unheld_rel` & `catalytic_compression_diagonal`: Joins `Diagonal.gap_unsaid`, `QuasiDist.tri`, and `IsScaleDPI`.
  - `approx_unfolding_unheld` (`2r < δ` packing wall) vs. `packing_sharpness` (`2r = δ`), plus `single_stage_sharpness` (`r < δ` vs. `δ ≤ r`).
  - `catalytic_load_moves`, `BoundaryCone.no_self_tracking_catalytic`, `VSimulation.no_catalytic_self_sim`.
- **`Becoming.CatalyticBlockViability` (`37` theorems, `15` defs, `1` inductive):**
  - `catalytic_stride_two_strict_separation` (5 clauses): Simultaneously proves that 1-step neutrality, all storage sublevels, all storage-only invariants, and autonomous unit-stride non-increasing `LaxSim` fail while the catalytic block certifies `Modal.Gfp`.
  - `catalytic_block_gfp_viability`, `network_catalytic_block_gfp_viability`, `catalytic_block_to_laxSim`, `catalytic_block_lax_kernel`, and `catalytic_handoff_network_strict_separation`.

---

## 4. Stratum 2 Held-Out Empirical Results & Rule 2 Walls (FS3)

Pre-registered freeze commit `52f31cfd5589e4265e4d64b9c2a29f81427e04d9` (`FREEZE-SPEC.json` SHA-256 `e8a1b2b9eaccb4f9b460c9cab96e427256bbfb45999685c83a827e2cd08fb473`) precedes held-out results commit `18db2ce3b946eb717b0a7c497452d64d409a8e32`. All `9/9` `-O` unit tests pass.

### 4.1 Passing Hypotheses & Adversarial Walls (`6/8 PASS`)

| ID | Track / Setup | Held-Out Outcome | Statistical Comparison |
| :--- | :--- | :--- | :--- |
| **`H1a`** | Track A `C₉`, `B = 16 < 20`, `n = 60` | `CodedCycle-Ville` collapse `1/60` (`0.017`) vs `43/60` (`0.717`) for all 4 uncoded/reserve rivals | `42–0`, McNemar `p = 2.27 × 10⁻¹³`; detection delay `7.85` vs `11.32` |
| **`H2`** | Track B `M = 15, K = 3`, `n = 60` | `HullBoundary-Ville` collapse `0/60` (`0.000`) vs `KMedoids` `57/60` (`0.950`), `HighLoad` `59/60` (`0.983`), `UniformRandom` `40/60` (`0.667`) | vs `KMedoids`: McNemar `p = 6.94 × 10⁻¹⁸` |
| **`H3`** | Track C live SQLite WAL 9-worker ring, `180 KB` ceiling, `n = 30` | `CodedCycle-Ville` collapse `2/30` (`0.067`, mean peak `151,503` B) vs `UncodedTree` & `ReserveOnly` `21/30` (`0.700`, `183,746` B) | McNemar `p = 1.91 × 10⁻⁶` |
| **`W1`** | Adversarial wall: `actuation_lag: 2 -> 6` | Collapse jumps `1/60` (`0.017`) `->` `44/60` (`0.733`) | `p = 1.14 × 10⁻¹³` (demonstrates FS2/two-clock lag wall) |
| **`W2`** | Adversarial wall: `interior_nonconvex_spike: False -> True` | `HullBoundary` collapses `60/60` (`1.000`) vs `KMedoids` `0/60` (`0.000`) | `p = 8.67 × 10⁻¹⁹` (demonstrates convex-hull interior premise limit) |
| **`W3`** | Adversarial wall: `byzantine_relay_node: None -> 1` | Passive relay collapses `60/60` (`1.000`) vs separated private-challenge rescue `1/60` (`0.017`) | `p = 1.73 × 10⁻¹⁸` (demonstrates witness separation requirement) |

### 4.2 Retained Honest Failures (`2/8 FAIL` — Rule 2 Upfront)

| ID | Setup | Observed Outcome | Honest Diagnostic |
| :--- | :--- | :--- | :--- |
| **`H0`** | Benign false-alarm ceiling (`<= 0.05` raw proportion) | Missed by 1 seed on Track A `T = 300` (`4/60 = 0.067`) and Track C `T = 60` (`2/30 = 0.067`) | Retained as FAIL; no post-hoc threshold tuning |
| **`H1b`** | Track A benign `T = 300`: `CodedCycle-Ville` vs unadjusted `CodedCycle-FixedWindow` | `4/60` vs `10/60` (`8–2` discordant pairs), exact one-sided McNemar `p = 0.0547 > 0.05` | Misses `0.05` cutoff (`Bonferroni300` got `0/60` benign at cost of `4/60` collapses and slower `H₁` delay `8.30` vs `7.85`, `p = 0.0146`) |

### 4.3 Firewall 1 & Firewall 2 Verification

- **Firewall 1 (`tools/daoli.py audit-trajectory`):** Returns `"NEVER_CERTIFIED_BY_FINITE_LOGS"`, firing `ONLINE_REFUTED` **before** physical collapse at **step `37`** on Track A and **step `54`** on Track C.
- **Firewall 2 (`ParamIndep.not_entails`):** None of `ResourceSpectrum`, `Becoming.Catalytic*`, or FS3 benchmark scores entail Stratum-3 normative claims (`生生`); Stratum 3 remains openly articulated beside dynamics with zero `lean_anchors`.

---

## 5. Merge-Train & Ren Review Checklist

- **Target branch order for merge train:**
  1. `antigravity/fs2-catalytic-core-20261202` (`a716df28708d6f219804bbfb62e7fbef9c6aa405`, `0`-axiom `Becoming` core).
  2. `antigravity/fs1-resource-spectrum-20261202` (`806a5e9b23ae5778ee59d2653907452f1`, `ResourceSpectrum` package).
  3. `antigravity/fs3-multiparty-oversight-20261202` (`52f31cfd…` -> `18db2ce3…`, pre-registered benchmark + held-out receipts).
  4. `antigravity/fs4-frontier-synthesis-20261202` (this Figure 1 generator, `-O` tests, bilingual SVGs, and synthesis report).
- **Protected files untouched on FS4:** `README.md`, `KERNEL.md`, `CANONICAL-MAP.md`, `ONE-PAGE.md` (and `.zh.md`), `theories/becoming/results/four-intuitions.svg`, `theories/becoming/review/README.md`, `tools/daoli.py`, `Becoming/Kernel/*`, `OperationalSpace/*`, and all `.lean` files.
- **FS4 local verification commands (all `-B -O`):**
  - `python3 -B -O tools/research/frontier_figure1.py --check`
  - `python3 -B -O -m unittest tools/research/test_frontier_figure1.py -v`
  - `python3 -B -O tools/research/research.py secrets`
