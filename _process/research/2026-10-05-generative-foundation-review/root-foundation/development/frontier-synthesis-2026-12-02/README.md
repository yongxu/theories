# Frontier Synthesis Report — Viability Triangle, Catalytic Core & Geometric Oversight (2026-12-02)

- **Branch:** `antigravity/fs4-frontier-synthesis-20261202`
- **Visual Centerpiece:** [`figure-1.svg`](figure-1.svg) · [`figure-1.zh.svg`](figure-1.zh.svg) · [`FIGURE-1.md`](FIGURE-1.md)
- **Generator & Tests:** [`tools/research/frontier_figure1.py`](../../../../../../tools/research/frontier_figure1.py) · [`tools/research/test_frontier_figure1.py`](../../../../../../tools/research/test_frontier_figure1.py)

---

## 1. Executive Summary (Separated Systems & Exact Premises)

Inspired by the November 2026 asymptotic tensor spectrum geometry (*Euclidean geometry in the asymptotic spectrum of tensors*) and the 10-second triangle test (`P/2 = 1.5 < √3`), Teams FS1–FS3 independently built and verified three distinct formal and empirical layers of **Mapping Wisdom (道理 / Theory of Becoming)**. Each system's theorems, axioms, and premises are kept strictly separate:

1. **FS1 (`ResourceSpectrum`, Codex Astra PASS @ `98254984a2494c583bd202d96e028a17600fb550`):** Proves in Lean 4 (`139` theorems, `205` declarations, `636` env constants; `check_resource_spectrum.py` passed across `149` inherited modules with axioms `[propext, Classical.choice, Quot.sound]`; `10/10` `-O` tests pass) that a cancellative, difference-product-compatible Archimedean ordered semiring `ResourceOrder` bridges to `0`-axiom `DissipativeOpen.OrderedScale`, `DonskerVaradhan` (`Λ_θ`), and `Willems` (`γ₁γ₂ ≤ 1`). Separately, `ResourceSpectrum.SharedObservationGeometry` proves `projWidth {a, b, c} = P / 2 = 3/2` as an **exact identity** (with `Δwidth = 0` inside `conv(A)`, distinct from FS3 Track B directional-maximum attenuation), while proving `sharedDraw ≤ 3/2` as a **conditional upper bound** assuming `HasSemiringThreeAPRestriction` and bracketed by explicit countermodels (`treeExpLabelSystem` `= 2 > 3/2`, `euclidDiamLabelSystem` `= 1 < 3/2`).
2. **FS2 (`Becoming.CatalyticDiagonal` & `Becoming.CatalyticBlockViability`, Codex Astra PASS @ `813cfe3eac`):** Proves strictly with **0 axioms (`[]`, `Init`-only)** across `91` declarations (`34` + `57`) that dissipative drain and packing walls (`2r < δ ↔` exact dichotomy for all `δ`, even and odd) block autonomous self-tracking, and proves stride-1 vs. stride-2 separation (`catBuf_stride_two_symmetric_laxSim` / `catBuf_stride_two_symmetric_kernel`) on the **identical symmetric `SlackDist.nat`**, **time-free `Epoch := True`**, and **static macro `staticNatProcess`**. General `Modal.Gfp` covers trace safety (admitting deadlock, e.g. `(R, true)` when `R < B`), while the exhibited infinite live run `oscRun R B` starts at `(R, false)`.
3. **FS3 (Pre-registered Multi-Party Geometric Oversight Benchmark):** Locked a pre-registration freeze (`52f31cfd5589e4265e4d64b9c2a29f81427e04d9`, `FREEZE-SPEC.json` SHA-256 `e8a1b2b9eaccb4f9b460c9cab96e427256bbfb45999685c83a827e2cd08fb473`) **before** running held-out benchmarks (`18db2ce3b946eb717b0a7c497452d64d409a8e32`, `9/9` `-O` tests pass). Held-out results confirm `6/8` hypotheses (`H1a`, `H2`, `H3`, `W1`, `W2`, `W3`) while honestly retaining `2/8` misses (`H0`, `H1b`) under Rule 2; `TV = 0` is attributed strictly to the **split-fiber observation model**.

All empirical claims remain bound by **Firewall 1** (`NEVER_CERTIFIED_BY_FINITE_LOGS` via `tools/daoli.py audit-trajectory`), and all dynamical laws remain separated from normative ethics (**Stratum 3 / `生生`**) by **Firewall 2** (`ParamIndep.not_entails`, requiring all three premises: parameter independence, satisfiability witness `law d v`, and same-dynamics counter-parameter `¬ Target d v₀`).

---

## 2. Verified Branch Ledger & Axiom Profiles (FS1–FS3)

| Team | Scope | Branch | Verified Commit SHA(s) | Counts & Build / Test Status | Axiom Profile & Hygiene |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **FS1** | `ResourceSpectrum.AsymptoticSpectrum` + `ResourceSpectrum.SharedObservationGeometry` | `antigravity/fs1-resource-spectrum-20261202` | `98254984a2494c583bd202d96e028a17600fb550` (Codex Astra **PASS**) | **`139` theorems**, **`205` declarations**, **`636` env constants**; `check_resource_spectrum.py` passed (`149` inherited modules); `test_resource_spectrum_tampers.py` `10/10` `-O` tests pass | Axioms `[propext, Classical.choice, Quot.sound]`; `0` `MARKET_WORDS` |
| **FS2** | `Becoming.CatalyticDiagonal` + `Becoming.CatalyticBlockViability` | `antigravity/fs2-catalytic-core-20261202` | `813cfe3eac` (Codex Astra **PASS**) | **`91` declarations** (`CatalyticDiagonal`: `34` decls; `CatalyticBlockViability`: `57` decls) | Strictly **`0` axioms (`[]`, `Init`-only)** across all `91` declarations; `0` `MARKET_WORDS` |
| **FS3** | Pre-registered Multi-Party Geometric Oversight Benchmark (`Track A`, `Track B`, `Track C`) | `antigravity/fs3-multiparty-oversight-20261202` | Freeze: `52f31cfd5589e4265e4d64b9c2a29f81427e04d9` (`FREEZE-SPEC.json` SHA-256 `e8a1b2b9eaccb4f9b460c9cab96e427256bbfb45999685c83a827e2cd08fb473`) <br> Results: `18db2ce3b946eb717b0a7c497452d64d409a8e32` | `9/9` `-O` unit tests pass; `6/8` hypotheses PASS, `2/8` retained FAIL; `daoli.py audit-trajectory` returns `"NEVER_CERTIFIED_BY_FINITE_LOGS"` | Pure Python stdlib (`-B -O` safe); pre-registration committed strictly prior to held-out run |

---

## 3. Stratum 1 Formal Highlights (Separated by System & Premise)

### 3.1 FS1 — `ResourceSpectrum` (`139` Theorems, `205` Declarations, `636` Env Constants)

- **`ResourceSpectrum.AsymptoticSpectrum` (Semiring Scope & Spectral Scaling):**
  - `ResourceOrder` is explicitly scoped as a **cancellative, difference-product-compatible Archimedean ordered semiring** (with `add_le_cancel`, `mul_diff_le`, integer denominators `ℕ+`).
  - `strict_comparison_integer_multiple` (`∃ k > 0, kX ≤ kY`) holds even on collapsing orders at `k = 1`, while `collapsing_spectrum_empty` proves `spectralSet R = ∅`.
  - `spectral_directSum_branch_bound`: actual resource-level direct-sum bound.
  - `SpectralLabelSystem` + `spectral_diag_log_scaling` (sandwiching `q^m` between `2^k` and `2^(k+1)`) + `hasThreeAPTriangleBound_of_semiring` (conditional on supplied `HasSemiringThreeAPRestriction`), joining to `DissipativeOpen.OrderedScale`, `DonskerVaradhan` (`Λ_θ`), and `Willems` (`γ₁γ₂ ≤ 1`).
- **`ResourceSpectrum.SharedObservationGeometry` (Exact Width Identity vs. Conditional Coding Bound):**
  - **Exact identity:** `projWidth {a, b, c} = P / 2 = 3/2`, with `projWidth_insert_convexComb_eq` proving `Δwidth = 0` inside `conv(A)` (explicitly distinct from FS3 Track B directional-maximum attenuation).
  - **Conditional upper bound & bracketing countermodels:** `sharedDraw_triple_le_half_perimeter` proves `sharedDraw ≤ 3/2` assuming `HasSemiringThreeAPRestriction`. Two explicit countermodels bracket this bound:
    - `treeExpLabelSystem` (`wire = 1`, triple `= 2 > 3/2`), proving `¬ HasSemiringThreeAPRestriction`.
    - `euclidDiamLabelSystem` (`wire = euclidDist`, triple `= 1 < 3/2`), proving `SharedLabelSystem + HasThreeAPTriangleBound` does not force `= 3/2`.
  - **Single-withdrawal vs. round-replenishment scope:** `coded_viable_where_steiner_breaches_floor` compares **one withdrawal** in `[floor + 3/2, floor + √3)` against every Steiner hub (`≥ √3`), while its `Becoming.Viability.Kernel` clause assumes **`3/2` replenishment per round**.

### 3.2 FS2 — `Becoming` Catalytic Core (`91` Declarations, `0` Axioms `[]` `Init`-Only)

- **`Becoming.CatalyticDiagonal` (`34` declarations):**
  - `dissipative_drain_step_far`, `dissipative_drain_trace_fuel` (`us.length * (r + 1) + storage x' ≤ storage x`), and `natBuffer_drain_witness`.
  - `catalytic_load_moves` (with `hStep`), `approx_gaps_far_slack`, and `packing_sharpness_iff` (`2 * r < δ ↔` exact dichotomy for all `δ`, even and odd).
  - `BoundaryCone.no_self_tracking_catalytic` and `VSimulation.no_catalytic_self_sim`.
- **`Becoming.CatalyticBlockViability` (`57` declarations):**
  - `catBuf_stride_two_symmetric_laxSim` & `catBuf_stride_two_symmetric_kernel`: Proves stride-1 vs. stride-2 separation on the **identical symmetric `SlackDist.nat`**, **time-free `Epoch := True`**, and **static macro `staticNatProcess`**.
  - **Trace safety vs. live run scope:** General `Modal.Gfp` covers trace safety (admitting deadlock, e.g. `(R, true)` when `R < B`), while the exhibited infinite live run `oscRun R B` starts at `(R, false)`.

---

## 4. Stratum 2 Held-Out Empirical Results & Rule 2 Walls (FS3)

Pre-registered freeze commit `52f31cfd5589e4265e4d64b9c2a29f81427e04d9` (`FREEZE-SPEC.json` SHA-256 `e8a1b2b9eaccb4f9b460c9cab96e427256bbfb45999685c83a827e2cd08fb473`) precedes held-out results commit `18db2ce3b946eb717b0a7c497452d64d409a8e32`. All `9/9` `-O` unit tests pass.

### 4.1 Passing Hypotheses & Adversarial Walls (`6/8 PASS`)

| ID | Track / Setup | Held-Out Outcome | Statistical Comparison & Model Scope |
| :--- | :--- | :--- | :--- |
| **`H1a`** | Track A `C₉`, `B = 16 < 20`, `n = 60` | `CodedCycle-Ville` collapse `1/60` (`0.017`) vs `43/60` (`0.717`) for all 4 uncoded/reserve rivals | `42–0`, McNemar `p = 2.27 × 10⁻¹³`; `TV = 0` attributed strictly to the split-fiber observation model |
| **`H2`** | Track B `M = 15, K = 3`, `n = 60` | `HullBoundary-Ville` collapse `0/60` (`0.000`) vs `KMedoids` `57/60` (`0.950`), `HighLoad` `59/60` (`0.983`), `UniformRandom` `40/60` (`0.667`) | vs `KMedoids`: McNemar `p = 6.94 × 10⁻¹⁸`; Track B directional-maximum attenuation is distinct from FS1 `projWidth_insert_convexComb_eq` |
| **`H3`** | Track C live SQLite WAL 9-worker ring, `180 KB` ceiling, `n = 30` | `CodedCycle-Ville` collapse `2/30` (`0.067`, mean peak `151,503` B) vs `UncodedTree` & `ReserveOnly` `21/30` (`0.700`, `183,746` B) | McNemar `p = 1.91 × 10⁻⁶` |
| **`W1`** | Adversarial wall: `actuation_lag: 2 -> 6` | Collapse jumps `1/60` (`0.017`) `->` `44/60` (`0.733`) | `p = 1.14 × 10⁻¹³` (empirical two-clock lag wall) |
| **`W2`** | Adversarial wall: `interior_nonconvex_spike: False -> True` | `HullBoundary` collapses `60/60` (`1.000`) vs `KMedoids` `0/60` (`0.000`) | `p = 8.67 × 10⁻¹⁹` (empirical convex-hull interior premise limit) |
| **`W3`** | Adversarial wall: `byzantine_relay_node: None -> 1` | Passive relay collapses `60/60` (`1.000`) vs separated private-challenge rescue `1/60` (`0.017`) | `p = 1.73 × 10⁻¹⁸` (empirical witness separation requirement) |

### 4.2 Retained Honest Failures (`2/8 FAIL` — Rule 2 Upfront)

| ID | Setup | Observed Outcome | Honest Diagnostic |
| :--- | :--- | :--- | :--- |
| **`H0`** | Benign false-alarm ceiling (`<= 0.05` raw proportion) | Missed on Track A `T = 300` (`4/60 = 0.067`) and Track C `T = 60` (`2/30 = 0.067`) | Retained as FAIL; no post-hoc threshold tuning |
| **`H1b`** | Track A benign `T = 300`: `CodedCycle-Ville` vs unadjusted `CodedCycle-FixedWindow` | `4/60` vs `10/60` (`8–2` discordant pairs), exact one-sided McNemar `p = 0.0547 > 0.05` | Misses `0.05` cutoff (`Bonferroni300` got `0/60` benign alongside `4/60` collapses and slower `H₁` delay `8.30` vs `7.85`, `p = 0.0146`) |

### 4.3 Firewall 1 & Firewall 2 Verification

- **Firewall 1 (`tools/daoli.py audit-trajectory`):** Returns `"NEVER_CERTIFIED_BY_FINITE_LOGS"`, firing `ONLINE_REFUTED` **before** physical collapse at **step `37`** on Track A and **step `54`** on Track C.
- **Firewall 2 (`ParamIndep.not_entails`):** Explicitly requires all three necessary premises — **(1) parameter independence**, **(2) satisfiability witness `law d v`**, and **(3) same-dynamics counter-parameter `¬ Target d v₀`** — to prove `¬ ∀ d' v', law d' v' → Target d' v'`. None of `ResourceSpectrum`, `Becoming.Catalytic*`, or FS3 benchmark scores entail Stratum-3 normative claims (`生生`), which keep zero `lean_anchors`.

---

## 5. Merge-Train & Ren Review Checklist

- **Target branch order for merge train:**
  1. `antigravity/fs2-catalytic-core-20261202` (`813cfe3eac`, `91` declarations, `0`-axiom `Becoming` core; Codex Astra **PASS**).
  2. `antigravity/fs1-resource-spectrum-20261202` (`98254984a2494c583bd202d96e028a17600fb550`, `139` theorems / `205` decls / `636` env constants `ResourceSpectrum` package; Codex Astra **PASS**).
  3. `antigravity/fs3-multiparty-oversight-20261202` (`52f31cfd…` -> `18db2ce3…`, pre-registered benchmark + held-out receipts).
  4. `antigravity/fs4-frontier-synthesis-20261202` (this Figure 1 generator, `-O` tests, bilingual SVGs, and synthesis report).
- **Protected files untouched on FS4:** `README.md`, `KERNEL.md`, `CANONICAL-MAP.md`, `ONE-PAGE.md` (and `.zh.md`), `theories/becoming/results/four-intuitions.svg`, `theories/becoming/review/README.md`, `tools/daoli.py`, `Becoming/Kernel/*`, `OperationalSpace/*`, and all `.lean` files.
- **FS4 local verification commands (all `-B -O`):**
  - `python3 -B -O tools/research/frontier_figure1.py --check`
  - `python3 -B -O -m unittest tools/research/test_frontier_figure1.py -v`
  - `python3 -B -O tools/research/research.py secrets`
