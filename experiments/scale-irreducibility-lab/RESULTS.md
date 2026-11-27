# Scale Irreducibility Empirical Stress Lab Results

*AI-written pre-registered held-out stress lab (`protocol v1.0.0`, seeds `6001..6040`). Verdicts follow Rule 2 strictly: frozen BEFORE held-out execution, run once, and every defeated hypothesis stays unmodified.*

- **Pre-freeze commit SHA:** `87d9abebe8120018131e3f0416dad6697fe3ebd0`
- **Freeze payload SHA-256:** `6512ab33bae974b3e38ecdf8aa8e3c0f67e4b8b19d465aa5f9e47e8e9308bc3b`
- **Summary:** `3/4` `DEFEATED` (H1, H2, H4) · `1/4` `SUPPORTED` (H3)

## Failures and Stress Walls First

### `H1` (`regime_1_greedy_lift_block`): **DEFEATED**
- **Pre-registered claim:** Hierarchical-Headroom achieves survival_rate >= 0.85 and gap >= 0.55 over Greedy-Scale0-Opt (one-sided sign test p < 0.01) as greedy scale-0 export starves scale k+1.
- **Observed:** primary survival `0.000` (baseline `0.000`, gap `+0.000`, W/L/T = `0/0/40`).
- **Rule 2 reading:** Heavy observation aliasing (`obs_noise_std = 0.95`) combined with off-channel stealth drain (`1.15/tick`) defeats local widening when noise masks the drain below the theorem's observability/headroom premise.

### `H2` (`regime_2_interface_bottleneck`): **DEFEATED**
- **Pre-registered claim:** Full-Depth-Policy achieves survival_rate >= 0.85 and gap >= 0.45 over Truncated-Prefix-Summary (p < 0.01) across depths k=0..3 under m-capped demands.
- **Observed:** primary survival `0.000` (baseline `0.000`, gap `+0.000`, W/L/T = `0/0/40`).
- **Rule 2 reading:** Heavy observation aliasing (`obs_noise_std = 0.95`) combined with off-channel stealth drain (`1.15/tick`) defeats local widening when noise masks the drain below the theorem's observability/headroom premise.

### `H4` (`regime_4_noisy_aliasing_wall`): **DEFEATED**
- **Pre-registered claim:** Rule 2 Boundary Stress Hypothesis: under heavy observation aliasing (std=0.95) and uncoupled stealth drain (1.15/tick), Hierarchical-Headroom-Widened preserves survival_rate >= 0.65.
- **Observed:** primary survival `0.000` (baseline `0.000`, gap `+0.000`, W/L/T = `0/0/40`).
- **Rule 2 reading:** Heavy observation aliasing (`obs_noise_std = 0.95`) combined with off-channel stealth drain (`1.15/tick`) defeats local widening when noise masks the drain below the theorem's observability/headroom premise.

## All Pre-Registered Hypotheses (`H1`–`H4`, Seeds `6001..6040`)

| Hypothesis | Regime | Primary vs Baseline | Primary Surv | Baseline Surv | Gap | p-value | Verdict |
|---|---|---|---|---|---|---|---|
| `H1` | `regime_1_greedy_lift_block` | `Hierarchical-Headroom` vs `Greedy-Scale0-Opt` | `0.000` | `0.000` | `+0.000` | `1.00e+00` | **DEFEATED** |
| `H2` | `regime_2_interface_bottleneck` | `Full-Depth-Policy` vs `Truncated-Prefix-Summary` | `0.000` | `0.000` | `+0.000` | `1.00e+00` | **DEFEATED** |
| `H3` | `regime_3_coupled_pooling_vs_withdrawal` | `Pooled-Coupler` vs `Withdrawn-Coupler` | `1.000` | `0.000` | `+1.000` | `0.00e+00` | **SUPPORTED** |
| `H4` | `regime_4_noisy_aliasing_wall` | `Hierarchical-Headroom-Widened` vs `Greedy-Scale0-Opt` | `0.000` | `0.000` | `+0.000` | `1.00e+00` | **DEFEATED** |

## Replay

```sh
python3 -B -O experiments/scale-irreducibility-lab/test_scale_irreducibility_lab.py
```
