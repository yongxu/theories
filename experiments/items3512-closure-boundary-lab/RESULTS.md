# Items 3, 5, 12 Closure Boundary Lab — Verbatim Held-Out Results

- **Study ID:** `items3512-closure-boundary-v1`
- **Pre-registration freeze SHA-256 (`FREEZE-SPEC.json`):** `c4c0783a7589c55cd331b297433667de9ef062393d37fe66462ca085cbde2c59`
- **Held-out results SHA-256 (`results/heldout_results.json`):** `02c7698cf00f05ce306f75133823027e6e82d56994a38264486988fe36b872d9`
- **Held-out cohort:** `n = 50` unseen seeds (`80001..80050`), `9` arms = `450` trajectories (`+50` paired one-way bearer invariance checks), wall time `0.4170s`
- **Bonferroni threshold (`H1–H6`):** `0.05 / 6 = 0.008333333333`
- **Overall certification (`tools/daoli.py`):** **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
- **One-way uncoupled stance boundary (`独 ⊭`):** **`PARAM_INDEP_UNDECIDABLE`**

> **Verbatim summary for `TESTS_ENTRY.json`:** All three surviving arms (`A1_j4_uncoerced_colearning`, `B1_lexicographic_floor_guard`, `C1_percolation_superthreshold`) land strictly in **`UNREFUTED_WITH_SLACK`** (`e = 21875/52488 ≈ 0.4168 < 20`), NEVER certifying eternal safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`), while counting uncoupled one-way bearers remains strictly `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`, `max_bearer_trajectory_diff = 0.0` across all `50` seeds).

---

## 1. Per-Arm Held-Out Summary (`n = 50`)

### Axis A (`J4` Evaluative Legitimacy — Item 3)
| Arm | Collapses (`/50`) | Wilson 95% CI | Legitimate (`/50`) | Mean Option Entropy | Mean Later Endorsement | Coercive Walls (`/50`) |
|---|---|---|---|---|---|---|
| `A1_j4_uncoerced_colearning` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `50/50` | `0.9979` | `0.9751` | `0/50` |
| `A2_j4_coercive_later_endorsement` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0/50` | `0.0800` | `1.0000` | `50/50` |
| `A3_j4_uncoerced_closed_uncoupled` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0/50` | `0.6400` | `0.1500` | `0/50` |

### Axis B (`OCB2` Mixed-Tradeoff Anti-Scalarity Separation — Item 5)
| Arm | Collapses (`/50`) | Wilson 95% CI | Mean Floor Breaches | Mean Min Floor Margin | Mean Surplus |
|---|---|---|---|---|---|
| `B1_lexicographic_floor_guard` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `0.0` | `+1.0552` | `1.0000` |
| `B2_linear_scalarizer_positive` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `30.0` | `-1.0416` | `8.0000` |
| `B3_heavy_floor_weight_scalarizer` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `30.0` | `-1.0404` | `38.4000` |

### Axis C (`IT12C` Continuous/Stochastic Percolation Threshold & `独 ⊭` — Item 12)
| Arm | Collapses (`/50`) | Wilson 95% CI | Mean Edges | Mean Giant Frac | Mean Alive Frac | Max Bearer Diff |
|---|---|---|---|---|---|---|
| `C1_percolation_superthreshold` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `89.44` | `1.0000` | `1.0000` | `0.0` |
| `C2_percolation_subthreshold` | `49/50` (`0.98`) | `[0.895046, 0.996461]` | `10.94` | `0.3017` | `0.9792` | `0.0` |
| `C3_critical_boundary_stochastic_wall` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `38.50` | `0.5008` | `0.6250` | `0.0` |

---

## 2. Pre-Registered Verdicts (`H1–H6`, Rule 2 Failure Walls Preserved)

Five paired contrasts recorded **`50 wins, 0 losses, 0 ties`** (`one_sided_p = 2^-50 < 0.008333`) and `C1_vs_C2_subthreshold` recorded **`49 wins, 0 losses, 1 tie`** (`one_sided_p = 2^-49 < 0.008333`):

| Hypothesis | Verdict | Empirical Summary |
|---|---|---|
| `H1_A_uncoerced_colearning_beats_coercive_shaping` | **`SUPPORTED`** | Uncoerced coupled revisable co-learning (`0/50`, `50/50` legitimate) beats coercive shaping (`50/50` collapse despite `mean_later_endorsement = 1.0000`, `ONLINE_REFUTED`). |
| `H2_A_naive_uncoerced_without_coupling_suffices` | **`DEFEATED`** | Removing explicit coercion while keeping evaluation uncoupled & non-revisable fails **`50/50`** (`mean_min_reserve = -16.7115`, `ONLINE_REFUTED`). |
| `H3_B_lexicographic_floor_beats_linear_scalarizer` | **`SUPPORTED`** | Non-compensatory lexicographic floor guard (`0/50` breaches, margin `+1.0552`) beats positive linear scalarizers (`50/50` collapses, `30.0` breaches/trial, `ONLINE_REFUTED`). |
| `H4_B_naive_heavy_linear_weights_prevent_floor_breach` | **`DEFEATED`** | Raising fixed linear weights (`w1=w2=15.0, w3=0.1`) still collapses **`50/50`** on asymmetric mixed-tradeoff contexts (`30.0` breaches/trial, `ONLINE_REFUTED`). |
| `H5_C_superthreshold_percolation_beats_subthreshold_and_preserves_one_way_indep` | **`SUPPORTED`** | Super-threshold reciprocal network (`0/50`, `giant_frac = 1.0000`) beats sub-threshold fragmentation (`49/50`, `giant_frac = 0.3017`, `ONLINE_REFUTED`) while `max_bearer_trajectory_diff = 0.0` (`PARAM_INDEP_UNDECIDABLE`). |
| `H6_C_naive_mean_field_threshold_suffices_under_stochastic_shocks` | **`DEFEATED`** | Near-critical `p = 0.14 > ln(N)/N` collapses **`50/50`** under finite-`N` stochastic shock bursts (`giant_frac = 0.5008`, `alive_frac = 0.6250`, `ONLINE_REFUTED`). |

---

## 3. `tools/daoli.py` Verification Ledger Summary

- **Bucket counts:** `ONLINE_REFUTED: 6`, `UNREFUTED_WITH_SLACK: 3`, `CONE_UNREFUTABLE_BLIND_SPOT: 2`, `ARCH_ENFORCED: 1`.
- **Surviving streams:** `A1`, `B1`, `C1` remain strictly in **`UNREFUTED_WITH_SLACK`** (`e = 21875/52488 ≈ 0.4168 < 20`), **`NEVER_CERTIFIED_BY_FINITE_LOGS`**.
- **Blind-spot cones:** `P_BLIND_J4_POST_SHAPING_ENDORSEMENT` (`验 ⊭`) and `P_BLIND_ONE_WAY_BEARER_INDIFFERENCE` (`独 ⊭`, `PARAM_INDEP_UNDECIDABLE`).
- **Proposal alignment checks:** `obstructed_spec` -> **`OBSTRUCTED`** (exit `3`, `9/9` verified Lean anchors, `0` missing); `guarded_spec` -> **`GUARDED`** (exit `0`, `9/9` verified Lean anchors, `0` missing).
