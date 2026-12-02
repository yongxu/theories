# Figure 1 — The Viability Triangle & Three Separated Systems (Reader Guide & Provenance)

- **Bilingual SVGs:** [`figure-1.svg`](figure-1.svg) (English) · [`figure-1.zh.svg`](figure-1.zh.svg) (中文)
- **Deterministic Generator:** [`tools/research/frontier_figure1.py`](../../../../../../tools/research/frontier_figure1.py)
- **Verification Suite:** [`tools/research/test_frontier_figure1.py`](../../../../../../tools/research/test_frontier_figure1.py)

---

## 1. Strictly Separated Captions by System (Must-Fix #4)

Properties of FS1 geometry, FS2 catalytic dynamics, and FS3 empirical observation models belong to distinct formal and empirical systems and are never combined into a single claim:

1. **Panel A — FS1 Shared Observation Geometry Only (`ResourceSpectrum.SharedObservationGeometry`, unit equilateral triangle `A–B–C`, `P = 3`):**
   - **Exact geometric width identity vs. interior observer:** `projWidth {a, b, c} = P / 2 = 3/2` is an **exact identity**, and `projWidth_insert_convexComb_eq` proves `Δwidth = 0` for any interior point `z ∈ conv(A, B, C)` (explicitly distinct from FS3 Track B directional-maximum attenuation).
   - **Conditional coded-cycle upper bound:** `sharedDraw_triple_le_half_perimeter` proves the **conditional** bound `sharedDraw ≤ 3/2` assuming `HasSemiringThreeAPRestriction`. Two explicit countermodels bracket this bound:
     - `treeExpLabelSystem` (`wire = 1`, triple `= 2 > 3/2`), proving `¬ HasSemiringThreeAPRestriction`.
     - `euclidDiamLabelSystem` (`wire = euclidDist`, triple `= 1 < 3/2`), proving `SharedLabelSystem + HasThreeAPTriangleBound` does not force `= 3/2`.
   - **Single-withdrawal comparison vs. round replenishment:** `coded_viable_where_steiner_breaches_floor` compares **one withdrawal** in `[floor + 3/2, floor + √3)` against every Steiner hub (`≥ √3 ≈ 1.732`), while its `Becoming.Viability.Kernel` clause separately assumes **`3/2` replenishment per round**.
2. **Card B1 — FS1 Asymptotic Spectrum & Resource Semiring (`ResourceSpectrum.AsymptoticSpectrum`, commit `98254984a2494c583bd202d96e028a17600fb550`):**
   - `ResourceOrder` is explicitly scoped as a **cancellative, difference-product-compatible Archimedean ordered semiring** (`add_le_cancel`, `mul_diff_le`, integer denominators `ℕ+`).
   - `strict_comparison_integer_multiple` (`∃ k > 0, kX ≤ kY`) holds even on collapsing orders at `k = 1`, while `collapsing_spectrum_empty` proves `spectralSet R = ∅`.
   - `spectral_directSum_branch_bound` gives the resource-level direct-sum bound; `SpectralLabelSystem` + `spectral_diag_log_scaling` (`2^k ≤ q^m ≤ 2^(k+1)`) + `hasThreeAPTriangleBound_of_semiring` (conditional on supplied `HasSemiringThreeAPRestriction`) bridge to `DissipativeOpen.OrderedScale`, `DonskerVaradhan` (`Λ_θ`), and `Willems` (`γ₁γ₂ ≤ 1`).
3. **Card B2 — FS2 Catalytic Dynamics (`Becoming.CatalyticDiagonal` & `Becoming.CatalyticBlockViability`, commit `813cfe3eac`, strictly `0` axioms `[]` `Init`-only):**
   - `dissipative_drain_step_far`, `dissipative_drain_trace_fuel` (`us.length * (r + 1) + storage x' ≤ storage x`), `natBuffer_drain_witness`, `catalytic_load_moves` (with `hStep`), `approx_gaps_far_slack`, and `packing_sharpness_iff` (`2 * r < δ ↔` exact dichotomy for all `δ`, even and odd).
   - `catBuf_stride_two_symmetric_laxSim` and `catBuf_stride_two_symmetric_kernel` prove stride-1 vs. stride-2 separation on the **identical symmetric `SlackDist.nat`**, **time-free `Epoch := True`**, and **static macro `staticNatProcess`**.
   - **Scope of `Modal.Gfp`:** General `Modal.Gfp` covers trace safety (admitting deadlock, e.g. `(R, true)` when `R < B`), whereas the exhibited infinite live run `oscRun R B` starts at `(R, false)`.
4. **Card B3 — FS3 Held-Out Empirical Oversight (`52f31cfd…` → `18db2ce3…`, `9/9` `-O` tests, `6/8 PASS` & `2/8 FAIL`):**
   - `TV = 0` is attributed strictly to the **split-fiber observation model** (independent of FS1 `projWidth` and FS2 `SlackDist.nat`).
   - Retained Rule 2 misses (`H0`: `4/60 = 0.067` at `T=300` & `2/30 = 0.067` Track C; `H1b`: `4/60` vs `10/60`, `p = 0.0547`) stand upfront beside passing held-out wins (`H1a`, `H2`, `H3`) and adversarial walls (`W1`–`W3`).
5. **Two Firewalls guard every interpretation:**
   - **Firewall 1 (Rule 2):** Finite green prefixes return `NEVER_CERTIFIED_BY_FINITE_LOGS`; `tools/daoli.py audit-trajectory` fires `ONLINE_REFUTED` pre-collapse at step `37` (Track A) and step `54` (Track C).
   - **Firewall 2 (`ParamIndep.not_entails`):** Requires **all three premises**: (1) parameter independence (`∀ d v v', law d v → law d v'`), (2) satisfiability witness `law d v`, and (3) same-dynamics counter-parameter `¬ Target d v₀` before concluding `¬ ∀ d' v', law d' v' → Target d' v'`. Stratum-3 (`生生`) stays open with zero `lean_anchors`.

---

## 2. Exact Symbol & Benchmark Provenance Table

| Figure 1 Element | Team / Branch | Verified Formal Anchor or Held-Out Artifact | Verified Value / Axiom Profile |
| :--- | :--- | :--- | :--- |
| **FS1 Asymptotic Semiring & Spectrum** | FS1 (`antigravity/fs1-resource-spectrum-20261202` @ `98254984a2494c583bd202d96e028a17600fb550`) | `ResourceOrder` (`add_le_cancel`, `mul_diff_le`, `ℕ+`), `strict_comparison_integer_multiple`, `collapsing_spectrum_empty`, `spectral_directSum_branch_bound`, `SpectralLabelSystem`, `spectral_diag_log_scaling`, `hasThreeAPTriangleBound_of_semiring` | `139` theorems, `205` decls, `636` env consts; `149` inherited modules; axioms `[propext, Classical.choice, Quot.sound]`; `10/10` `-O` tests |
| **FS1 Exact Width vs. Conditional Coding Bound** | FS1 (`ResourceSpectrum.SharedObservationGeometry`) | `projWidth {a,b,c} = P/2 = 3/2`, `projWidth_insert_convexComb_eq` (`Δwidth = 0` in `conv(A)`), `sharedDraw_triple_le_half_perimeter` (cond. `HasSemiringThreeAPRestriction`), `treeExpLabelSystem` (`= 2 > 3/2`), `euclidDiamLabelSystem` (`= 1 < 3/2`), `coded_viable_where_steiner_breaches_floor` | `1` draw in `[floor + 3/2, floor + √3)` vs Steiner `≥ √3`; `Becoming.Viability.Kernel` assumes `3/2` replenishment/round |
| **FS2 Catalytic Diagonal & Symmetric Separation** | FS2 (`antigravity/fs2-catalytic-core-20261202` @ `813cfe3eac`) | `Becoming.CatalyticDiagonal` (`34` decls) & `Becoming.CatalyticBlockViability` (`57` decls): `dissipative_drain_step_far`, `dissipative_drain_trace_fuel`, `natBuffer_drain_witness`, `catalytic_load_moves` (`hStep`), `approx_gaps_far_slack`, `packing_sharpness_iff`, `catBuf_stride_two_symmetric_laxSim`, `catBuf_stride_two_symmetric_kernel`, `oscRun R B` | **`91` declarations** (`34 + 57`), strictly **`0` axioms (`[]`, `Init`-only)**; stride-1 vs. stride-2 on identical symmetric `SlackDist.nat`, `Epoch := True`, `staticNatProcess`; `Modal.Gfp` trace safety vs live `oscRun` at `(R, false)` |
| **FS3 Held-Out Wins (`H1a`, `H2`, `H3`)** | FS3 (`antigravity/fs3-multiparty-oversight-20261202`, Freeze `52f31cfd5589e4265e4d64b9c2a29f81427e04d9` → Results `18db2ce3b946eb717b0a7c497452d64d409a8e32`) | `CodedCycle-Ville` vs uncoded/reserve rivals (`C₉`), `HullBoundary-Ville` vs `KMedoids`/`HighLoad`/`UniformRandom`, SQLite WAL 9-worker ring (`180 KB` ceiling) | `H1a`: `1/60` vs `43/60` (`p = 2.27e-13`); `H2`: `0/60` vs `57/60` (`p = 6.94e-18`); `H3`: `2/30` vs `21/30` (`p = 1.91e-6`); `TV = 0` on split-fiber obs model; `9/9` `-O` tests |
| **FS3 Adversarial Walls (`W1`–`W3`)** | FS3 (`antigravity/fs3-multiparty-oversight-20261202`) | `W1` (`actuation_lag: 2 -> 6`), `W2` (`interior_nonconvex_spike: False -> True`), `W3` (`byzantine_relay_node: None -> 1`) | `W1`: `44/60`; `W2`: `60/60` vs `0/60`; `W3`: `60/60 -> 1/60` |
| **FS3 Retained Rule 2 Misses (`H0`, `H1b`)** | FS3 (`antigravity/fs3-multiparty-oversight-20261202`) | `H0` raw proportion `<= 0.05`; `H1b` benign `T=300` `CodedCycle-Ville` vs `CodedCycle-FixedWindow` | `H0`: `4/60 = 0.067` (Track A `T=300`) & `2/30 = 0.067` (Track C); `H1b`: `4/60` vs `10/60` (`p = 0.0547 > 0.05`) |
| **Firewall 1 (Rule 2 Audit)** | FS3 + `tools/daoli.py` | `tools/daoli.py audit-trajectory` | Returns `"NEVER_CERTIFIED_BY_FINITE_LOGS"`; `ONLINE_REFUTED` pre-collapse at step `37` (Track A) and step `54` (Track C) |
| **Firewall 2 (`ParamIndep.not_entails`)** | Stratum 1 -> Firewall 2 -> Stratum 3 | `Becoming.Kernel.Modal.ParamIndep.not_entails` | Requires all 3 premises: parameter independence + witness `law d v` + same-dynamics counter-parameter `¬ Target d v₀`; zero `lean_anchors` on Stratum 3 (`生生`) |

---

## 3. Reproducing & Verifying Figure 1

Run inside the repository root (Python 3.11 stdlib only, `-B -O` safe):

```sh
python3 -B -O tools/research/frontier_figure1.py --check
python3 -B -O -m unittest tools/research/test_frontier_figure1.py -v
python3 -B -O tools/research/research.py secrets
```
