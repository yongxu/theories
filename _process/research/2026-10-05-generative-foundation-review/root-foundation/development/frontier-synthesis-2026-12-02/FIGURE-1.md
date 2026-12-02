# Figure 1 — The Viability Triangle (10-Second Reader Guide & Provenance)

- **Bilingual SVGs:** [`figure-1.svg`](figure-1.svg) (English) · [`figure-1.zh.svg`](figure-1.zh.svg) (中文)
- **Deterministic Generator:** [`tools/research/frontier_figure1.py`](../../../../../../tools/research/frontier_figure1.py)
- **Verification Suite:** [`tools/research/test_frontier_figure1.py`](../../../../../../tools/research/test_frontier_figure1.py)

---

## 1. The 10-Second Read

Imagine three agents `A`, `B`, `C` forming a unit equilateral triangle (`side = 1`, `perimeter P = 3`) coupled through a shared reserve `R`, plus a fourth interior observer `z ∈ conv(A, B, C)`:

1. **Every local and 1-step check passes green.** Each vertex (`A ✓`, `B ✓`, `C ✓`), each pairwise check, and every storage-only sublevel looks healthy (`TV = 0`).
2. **An interior observer `z ∈ conv(A, B, C)` adds zero marginal width** (`projWidth_insert_convexComb_eq`), so screening inside the convex hull misses boundary exposure.
3. **Global composition separates three exact regimes on the unit triangle:**
   - **Coded cycle (`P/2 = 3/2 = 1.500`):** `sharedDraw ≤ P/2` stays inside the viable band `[floor + 1.5, floor + √3)`.
   - **Steiner hub (`√3 ≈ 1.732`):** Three spokes meeting at `S` breach the reserve floor inside `[floor + 1.5, floor + √3)`.
   - **Uncoded 2-edge tree (`2.000`):** Breaches the floor even further.
4. **Why 1-step storage checks fail while catalytic blocks certify survival (`0`-axiom `Becoming`):** Unit-stride storage sublevels and autonomous `LaxSim` fail (`catalytic_stride_two_strict_separation`), whereas a catalytic `k`-step block certifies eternal `Modal.Gfp` (`catalytic_block_gfp_viability`).
5. **Two Firewalls guard every interpretation:**
   - **Firewall 1 (Rule 2):** Finite green prefixes return `NEVER_CERTIFIED_BY_FINITE_LOGS`; online monitors refute observed violations (`ONLINE_REFUTED` at step 37 Track A, step 54 Track C) without certifying infinite safety.
   - **Firewall 2 (`ParamIndep.not_entails`):** Parameter-independent dynamics never entail Stratum-3 normative targets (`生生` remains open, zero `lean_anchors`).

---

## 2. Exact Symbol & Benchmark Provenance Table

| Figure 1 Element | Team / Branch | Verified Formal Anchor or Held-Out Artifact | Verified Value / Axiom Profile |
| :--- | :--- | :--- | :--- |
| **Coded vs. Steiner Gap (`3/2 < √3 < 2`)** | FS1 (`antigravity/fs1-resource-spectrum-20261202`) | `ResourceSpectrum.SharedObservationGeometry`: `sharedDraw_triple_le_half_perimeter`, `equilateral_steiner_ge_sqrt_three`, `coded_vs_steiner_strict_separation`, `coded_viable_where_steiner_breaches_floor` | `1.500 < 1.732… < 2.000`; viable window `[floor + 3/2, floor + √3)`; axioms `[propext, Classical.choice, Quot.sound]` |
| **Free Interior Observer (`z ∈ conv(A,B,C)`)** | FS1 (`ResourceSpectrum.SharedObservationGeometry`) | `projWidth_insert_convexComb_eq`, `sharedDraw_le_gluingTree`, `sharedDraw_submodular_of_copying` | `Δwidth = 0` inside `conv(A, B, C)` |
| **Asymptotics & Coupled Bounds** | FS1 (`ResourceSpectrum.AsymptoticSpectrum`) | `strassen_fritz_strict_comparison`, `ResourceOrder.toMulOrderedScale`, `spectral_sum_branch_bound`, `scaled_logSumExp_variational_sSup`, `spectralReduction_sublevel_certifies_kernel` | Joins to `DissipativeOpen.OrderedScale`, `DonskerVaradhan`, `Willems`; `124` theorems total |
| **Diagonal & Packing Walls (`r < δ`, `2r < δ`)** | FS2 (`antigravity/fs2-catalytic-core-20261202`) | `Becoming.CatalyticDiagonal`: `stock_unheld_rel`, `catalytic_compression_diagonal`, `approx_unfolding_unheld`, `packing_sharpness`, `single_stage_sharpness`, `catalytic_load_moves`, `BoundaryCone.no_self_tracking_catalytic`, `VSimulation.no_catalytic_self_sim` | Strictly `0` axioms (`[]`, `Init`-only); `21` theorems, `4` defs |
| **1-Step Failure vs. Catalytic `Gfp`** | FS2 (`Becoming.CatalyticBlockViability`) | `catalytic_stride_two_strict_separation` (all 5 clauses), `catalytic_block_gfp_viability`, `network_catalytic_block_gfp_viability`, `catalytic_block_to_laxSim`, `catalytic_block_lax_kernel`, `catalytic_handoff_network_strict_separation` | Strictly `0` axioms (`[]`, `Init`-only); `37` theorems, `15` defs, `1` inductive |
| **Held-Out Wins (`H1a`, `H2`, `H3`)** | FS3 (`antigravity/fs3-multiparty-oversight-20261202`) | `CodedCycle-Ville` vs uncoded/reserve rivals (`C₉`), `HullBoundary-Ville` vs `KMedoids`/`HighLoad`/`UniformRandom`, SQLite WAL 9-worker ring (`180 KB` ceiling) | `H1a`: `1/60` vs `43/60` (`p = 2.27e-13`); `H2`: `0/60` vs `57/60` (`p = 6.94e-18`); `H3`: `2/30` vs `21/30` (`p = 1.91e-6`) |
| **Adversarial Walls (`W1`–`W3`)** | FS3 (`antigravity/fs3-multiparty-oversight-20261202`) | `W1` (`actuation_lag: 2 -> 6`), `W2` (`interior_nonconvex_spike: False -> True`), `W3` (`byzantine_relay_node: None -> 1`) | `W1`: `1/60 -> 44/60` (`p = 1.14e-13`); `W2`: `60/60` vs `0/60` (`p = 8.67e-19`); `W3`: `60/60 -> 1/60` (`p = 1.73e-18`) |
| **Retained Rule 2 Misses (`H0`, `H1b`)** | FS3 (`antigravity/fs3-multiparty-oversight-20261202`) | `H0` raw proportion `<= 0.05`; `H1b` benign `T=300` `CodedCycle-Ville` vs `CodedCycle-FixedWindow` | `H0`: `4/60 = 0.067` (Track A `T=300`) & `2/30 = 0.067` (Track C `T=60`); `H1b`: `4/60` vs `10/60` (`8-2`, `p = 0.0547 > 0.05`) |
| **Firewall 1 (Rule 2 Audit)** | FS3 + `tools/daoli.py` | `tools/daoli.py audit-trajectory` | Returns `"NEVER_CERTIFIED_BY_FINITE_LOGS"`; `ONLINE_REFUTED` pre-collapse at step `37` (Track A) and step `54` (Track C) |
| **Firewall 2 (`ParamIndep.not_entails`)** | Stratum 1 -> Firewall 2 -> Stratum 3 | `Becoming.Kernel.Modal.ParamIndep` / `not_entails` | Zero `lean_anchors` permitted on Stratum-3 (`生生`) commitments |

---

## 3. Reproducing & Verifying Figure 1

Run inside the repository root (Python 3.11 stdlib only, `-B -O` safe):

```sh
python3 -B -O tools/research/frontier_figure1.py --check
python3 -B -O -m unittest tools/research/test_frontier_figure1.py -v
```
