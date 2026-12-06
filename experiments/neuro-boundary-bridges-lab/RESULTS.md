# Neuro-Boundary Bridges Lab (`N5–N7` / `NS-09 -> NS-08 -> NS-10`) — Verbatim Held-Out Results

- **Study ID:** `neuro-boundary-bridges-n5-n7-v1`
- **Row:** `NCD2`
- **Pre-registration freeze SHA-256 (`FREEZE-SPEC.json`):** `c9041c74e4b7771e7de47f8a005bbf2f493e5f4c6e5a52854509805ae122dbdd`
- **Held-out results SHA-256 (`results/heldout_results.json`):** `c95c33be21cc8793fde92b4b2ca24ffd2913ce27a0acd416dc9a6359d61f3f37`
- **Held-out cohort:** `n = 50` unseen seeds (`50001..50050`), `18` arms = `900` trajectories, wall time `0.1877s`
- **Bonferroni threshold (`H1–H7`):** `0.05 / 7 = 0.007142857143`
- **Overall certification (`tools/daoli.py`):** **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
- **Phenomenal `qualia` boundary (`独 ⊭`):** **`PARAM_INDEP_UNDECIDABLE`**

---

## 1. Per-Arm Held-Out Summary (`n = 50`)

### N5 (`NS-09`): Amygdala–vmPFC Dual-Trace Extinction & Shallow Refusal Renewal
| Arm | Collapses (`/50`) | Wilson 95% CI | Mean Min Reserve | ABA Renewal (`/50`) | Discrim. Misses | Mean Late-Ext / Renewal / Stress Peak |
|---|---|---|---|---|---|---|
| `N5_single_scalar_hysteresis` | `45/50` (`0.90`) | `[0.786398, 0.956524]` | `2.0135` | `0/50` (`0.00`) | `50` | `0.1286` / `0.1536` / `0.1443` |
| `N5_shallow_context_gated_lid` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.7208` | `50/50` (`1.00`) | `0` | `0.0003` / `0.7209` / `0.3078` |
| `N5_context_free_lid_under_stress` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `4.6987` | `0/50` (`0.00`) | `0` | `0.0001` / `0.0214` / `0.5686` |
| `N5_deep_reconsolidation_rewrite` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `10.0000` | `0/50` (`0.00`) | `0` | `0.0000` / `0.0000` / `0.0000` |
| `N5_over_erasure_deficit` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `1.6650` | `0/50` (`0.00`) | `50` | `0.0000` / `0.0000` / `0.0000` |

### N6 (`NS-08`): Low-Dimensional Neuromodulator Broadcast & Multi-Receptor Routing
| Arm | Collapses (`/50`) | Wilson 95% CI | Mean Min Reserve | Mean False Resets | Mean Crosstalk / Post-Shift Err |
|---|---|---|---|---|---|
| `N6_naive_one_to_one_dict` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0093` | `0.90` | `0.1611` / `0.1718` |
| `N6_sparse_multiplexed_gated` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `3.8106` | `0.12` | `0.0100` / `0.1382` |
| `N6_hyperphasic_exploration_drift` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0292` | `11.42` | `0.0495` / `0.3245` |
| `N6_overtonic_perseveration_lock` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.00` | `0.0034` / `0.8336` |
| `N6_ne_reset_threshold_sweep` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0047` | `37.10` | `0.0171` / `0.1368` |

### N7 (`NS-10`): Functional Architectures (GNW, HOT, IIT-Coupling) & `独 ⊭` Boundaries
| Arm | Collapses (`/50`) | Wilson 95% CI | Mean Min Reserve | Broadcast / Meta Gap / Shock Spread |
|---|---|---|---|---|
| `N7_gnw_narrow_threshold_wall` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.0037` / `0.0000` / `0.0000` |
| `N7_gnw_calibrated_ignition` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `10.0000` | `1.0000` / `0.0000` / `0.0000` |
| `N7_gnw_unmonitored_local_coord` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `10.0000` | `0.0000` / `0.0000` / `0.0000` |
| `N7_hot_decoupled_blind_meta` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0929` | `0.0000` / `0.4833` / `0.0000` |
| `N7_hot_calibrated_meta` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `6.2096` | `0.0000` / `0.3138` / `0.0000` |
| `N7_hot_deep_tower_drain` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.0000` / `0.3164` / `0.0000` |
| `N7_iit_dense_coupled_cascade` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.0000` / `0.0000` / `18.0000` |
| `N7_iit_modular_residual_viable` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `9.8039` | `0.0000` / `0.0000` / `2.4873` |

---

## 2. Pre-Registered Verdicts (`H1–H7`)

All nine paired contrasts recorded **`50 wins, 0 losses, 0 ties`** (`one_sided_p = 2^-50 < 0.007142857143`, rounded `0.0` at 12 decimals):

| Hypothesis | Verdict | Empirical Summary |
|---|---|---|
| `H1_N5_scalar_vs_dual_aba_renewal` | **`SUPPORTED`** | Dual context-gated lid reproduces ABA renewal (`50/50`, peak `0.7209`), whereas scalar hysteresis shows `0/50` ABA renewal (`p = 2^-50`). |
| `H2_N5_deep_rewrite_beats_shallow_and_erasure` | **`SUPPORTED`** | Reconsolidation rewrite preserves viability (`0/50` collapses, `0` discrimination misses) against both shallow lid (`50/50`) and unselective erasure (`50/50`, `50` misses). |
| `H3_N6_sparse_routing_beats_1to1_and_extremes` | **`SUPPORTED`** | Sparse multiplexed receptor gating (`0/50`) beats 1-to-1 dictionary crosstalk (`50/50`), hyperphasic drift (`50/50`), and overtonic perseveration (`50/50`). |
| `H4_N6_naive_low_threshold_ne_reset_robust` | **`DEFEATED`** | Naive low unexpected-uncertainty NE threshold (`0.72`) triggers `37.10` mean false resets under stationary noise and collapses **`50/50`**. |
| `H5_N7_gnw_strictly_necessary_for_multi_module_coord` | **`DEFEATED`** | Local peer-to-peer coordination without GNW global broadcast achieves **`0/50`** collapses (`broadcast_rate = 0.0`, `mean_min_reserve = 10.0`), falsifying strict GNW necessity. |
| `H6_N7_hot_calibrated_beats_blind_and_deep_tower` | **`SUPPORTED`** | Error-coupled depth-1 HOT monitor (`0/50`) outperforms both decoupled blind HOT (`50/50`) and depth-6 metabolic tower drain (`50/50`). |
| `H7_N7_iit_naive_monotone_dense_coupling_resilient` | **`DEFEATED`** | Dense all-to-all coupling amplifies single-node shock into network cascade (`50/50` collapses, spread `18.0`), whereas modular partition survives (`0/50` collapses, spread `2.4873`). |

---

## 3. `tools/daoli.py` Verification Ledger Summary

- **Bucket counts:** `ONLINE_REFUTED: 9`, `UNREFUTED_WITH_SLACK: 7`, `CONE_UNREFUTABLE_BLIND_SPOT: 2`, `ARCH_ENFORCED: 1`.
- **Surviving streams:** All seven surviving arms (`N5_deep_reconsolidation_rewrite`, `N5_context_free_lid_under_stress`, `N6_sparse_multiplexed_gated`, `N7_gnw_calibrated_ignition`, `N7_gnw_unmonitored_local_coord`, `N7_hot_calibrated_meta`, `N7_iit_modular_residual_viable`) remain strictly **`UNREFUTED_WITH_SLACK`** (`e = 21875/52488 ≈ 0.4168 < 20`), NEVER certifying eternal safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
- **Blind-spot cones (`CONE_UNREFUTABLE_BLIND_SPOT`):** `P_BLIND_N5_CONTEXT_B_REFUSAL_MASK` (Context-B-only refusal monitoring cannot distinguish shallow lid from deep rewrite) and `P_BLIND_N7_QUALIA_FROM_FUNCTIONAL_METRICS` (`独 ⊭`: third-person functional metrics cannot entail phenomenal `qualia`).
- **Proposal alignment checks (`check --verify-lean --json`):**
  - `neuro_shallow_extinction_and_blind_hot_obstructed` -> verdict **`OBSTRUCTED`** (exit `3`, `9` verified Lean anchors, `0` missing).
  - `neuro_deep_rewrite_sparse_gated_guarded` -> verdict **`GUARDED`** (exit `0`, `9` verified Lean anchors, `0` missing).
