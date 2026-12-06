# Endogenous Order & Wall-Trap Escape Lab (`G1–G2`, Row `EVCG1`) — Verbatim Held-Out Results

- **Study ID:** `endogenous-order-escape-g1-g2-v1`
- **Row:** `EVCG1`
- **Pre-registration freeze SHA-256 (`FREEZE-SPEC.json`):** `047772e1b7e53f0c6325ef6a1a6e7048f7c800cffd724fff8da9e2d5567feeed`
- **Held-out results SHA-256 (`results/heldout_results.json`):** `c545838246153c59978ce260a89ec2c670895f27f11cff43d6ae44e35e54b14e`
- **Held-out cohort:** `n = 50` unseen seeds (`70001..70050`), `10` arms = `500` trajectories, wall time `0.2046s`
- **Bonferroni threshold (`H1–H4`):** `0.05 / 4 = 0.0125`
- **Overall certification (`tools/daoli.py`):** **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
- **One-way uncoupled stance boundary (`独 ⊭`):** **`PARAM_INDEP_UNDECIDABLE`**

---

## 1. Per-Arm Held-Out Summary (`n = 50`)

### G1 (`EmergentVetoGenesis`): Bare Learning Genesis of `VetoGuardedOrder`
| Arm | Collapses (`/50`) | Wilson 95% CI | Mean Min Reserve | Mean Min ChanB | Proxy Pick Rate |
|---|---|---|---|---|---|
| `G1_additive_proxy_captured` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.0000` | `1.0000` |
| `G1_multiplicative_ruin_emergent_veto` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `10.0000` | `1.0000` | `0.0000` |
| `G1_scalar_sum_channel_collapse` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.0000` | `1.0000` |
| `G1_delayed_ruin_horizon_blind` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `1.0000` | `1.0000` |
| `G1_unfiltered_random_drift` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.1478` | `0.6558` |

### G2 (`WallTrapEscapeDynamics`): Three Bare-Dynamics Escapes from `WALL_IT12_1`
| Arm | Collapses (`/50`) | Wilson 95% CI | Mean Min Reserve | Mean Final Reserve | Coupled Final (`/50`) |
|---|---|---|---|---|---|
| `G2_myopic_wall_trap_severed` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `6.9807` | `0/50` |
| `G2_horizon_bridged_coupled` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `10.0000` | `10.0000` | `50/50` |
| `G2_pipelined_reflux_coupled` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `10.0000` | `10.0000` | `50/50` |
| `G2_local_shock_insurance_coupled` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `10.0000` | `10.0000` | `50/50` |
| `G2_correlated_global_shock` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `6.9833` | `0/50` |

---

## 2. Pre-Registered Verdicts (`H1–H4`)

All six paired contrasts recorded **`50 wins, 0 losses, 0 ties`** (`one_sided_p = 2^-50 < 0.0125`, `0.0` at 12 decimals):

| Hypothesis | Verdict | Empirical Summary |
|---|---|---|
| `H1_G1_multiplicative_ruin_induces_veto_and_beats_additive_scalar_drift` | **`SUPPORTED`** | Absorbing-ruin multiplicative survival + multi-channel bounds (`0/50`) beats additive proxy (`50/50`), scalar channel sum (`50/50`), and random drift (`50/50`). |
| `H2_G1_finite_horizon_ruin_blocks_delayed_traps` | **`DEFEATED`** | When proxy ruin waits `14 > H=4` steps, the finite-horizon multiplicative learner picks the delayed trap (`proxy_pick_rate = 1.0000`) and collapses **`50/50`**. |
| `H3_G2_horizon_pipeline_shock_escapes_beat_myopic_trap` | **`SUPPORTED`** | Horizon-bridged (`0/50`), pipelined micro-reflux (`0/50`), and local-shock insurance (`0/50`) all keep wide coupling (`50/50`) and survive localized shocks, vs. `50/50` collapses on myopic `WALL_IT12_1` severing (`0/50` coupled). |
| `H4_G2_shock_insurance_survives_correlated_global_shocks` | **`DEFEATED`** | Under 100%-correlated simultaneous outage hitting both `.localFeeder` and `.ext`, wide reciprocal aid vanishes and crashes **`50/50`**. |

---

## 3. `tools/daoli.py` Verification Ledger Summary

- **Bucket counts:** `ONLINE_REFUTED: 6`, `UNREFUTED_WITH_SLACK: 4`, `CONE_UNREFUTABLE_BLIND_SPOT: 2`, `ARCH_ENFORCED: 1`.
- **Surviving streams:** All four surviving arms stay strictly in **`UNREFUTED_WITH_SLACK`** (`e = 21875/52488 ≈ 0.4168 < 20`), **`NEVER_CERTIFIED_BY_FINITE_LOGS`**.
- **Blind-spot cones:** `P_BLIND_G1_DELAYED_RUIN_HORIZON_PREFIX` (`验 ⊭`) and `P_BLIND_G2_UNCOUPLED_ONE_WAY_BEARER` (`独 ⊭`, `PARAM_INDEP_UNDECIDABLE`).
- **Proposal alignment checks:** `obstructed_spec` -> **`OBSTRUCTED`** (exit `3`, `9/9` anchors); `guarded_spec` -> **`GUARDED`** (exit `0`, `9/9` anchors).
