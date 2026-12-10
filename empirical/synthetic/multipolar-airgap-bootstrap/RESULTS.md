# Multi-Polar Cold-Start Bootstrap & Hard Walls (`MAB1`) — Held-Out Results

- **Certification Lock:** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Normative Boundary (`独 ⊭`):** `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` — these finite-population dynamics say which regimes bootstrap or collapse; they do not say which regime ought to be chosen. *(Label added by hand on 2026-12-10, after the held-out run; the frozen runner does not emit it. `PROTOCOL.md` already names this boundary by its glyph `独 ⊭` and is left byte-identical, because its SHA-256 is locked in `FREEZE-SPEC.json`. No verdict, number or threshold changed.)*
- **`PROTOCOL.md` SHA-256:** `214a21c6e7008bc87a77e0a043d84d9f39029f71dfaf9226c850c4088c26ade2`
- **`run_bootstrap_phase_lab.py` SHA-256:** `dde23f7ed6828a7b7ac50ea84ffa820b5ea8c4c76e0a99cd6e877a41f6eeb92c`
- **All Pre-Registered Hypotheses Passed:** `True`

## Held-Out Arm Summary (`N = 80`, seeds `86101..86180`)

| Arm | Mean Final Guard | Mean Final Def | Mean Final Reserve | Bootstrap Rate (`>=0.70 & R>0`) |
|---|---|---|---|---|
| `Arm0_WellMixed_CostlyPunisher` | `0.0031` | `0.9576` | `0.00` | `0.0000` (`0/80`) |
| `Arm1_Assortative_AirGap_ColdStart` | `0.9944` | `0.0021` | `100.00` | `1.0000` (`80/80`) |
| `Arm2_Assortative_LowR_HighCost_Wall` | `0.0048` | `0.9916` | `0.00` | `0.0000` (`0/80`) |
| `Arm3_WTA_Monopoly_Wall` | `0.0018` | `0.9963` | `0.00` | `0.0000` (`0/80`) |
| `Arm4_VerificationLag_Breach_Wall` | `0.0029` | `0.9947` | `0.00` | `0.0000` (`0/80`) |

## Pre-Registered Verdicts

| Hypothesis | Verdict | Evidence |
|---|---|---|
| `H1_assortative_airgap_coldstart_bootstrap` | **`PASS`** | `arm1_bootstrap_rate=1, arm0_collapse_05_rate=1, sign_test_wins=80, sign_test_losses=0, sign_test_p=1.654e-24` |
| `H2_wellmixed_second_order_freeriding` | **`PASS`** | `arm0_second_order_growth_rate=1` |
| `H3_cost_threshold_defeat_wall` | **`PASS`** | `arm2_fail_10_rate=1, arm2_mean_final_guard=0.00475` |
| `H4_wta_monopoly_defeat_wall` | **`PASS`** | `arm3_wta_fail_rate=1, arm3_mean_final_reserve=0` |
| `H5_verification_lag_defeat_wall` | **`PASS`** | `arm4_lag_fail_rate=1, arm4_mean_final_guard=0.002875` |

## Phase Slice `(r × c_ver)` (`N = 10` sweep seeds)

| `r` | `c_ver` | Algebraic Margin `r*(b-c)-c_ver` | Bootstrap Rate |
|---|---|---|---|
| `0.10` | `0.05` | `+0.0700` | `1.00` |
| `0.10` | `0.25` | `-0.1300` | `0.50` |
| `0.10` | `0.45` | `-0.3300` | `0.00` |
| `0.10` | `0.65` | `-0.5300` | `0.00` |
| `0.20` | `0.05` | `+0.1900` | `1.00` |
| `0.20` | `0.25` | `-0.0100` | `0.90` |
| `0.20` | `0.45` | `-0.2100` | `0.00` |
| `0.20` | `0.65` | `-0.4100` | `0.00` |
| `0.30` | `0.05` | `+0.3100` | `1.00` |
| `0.30` | `0.25` | `+0.1100` | `1.00` |
| `0.30` | `0.45` | `-0.0900` | `0.60` |
| `0.30` | `0.65` | `-0.2900` | `0.00` |
| `0.45` | `0.05` | `+0.4900` | `1.00` |
| `0.45` | `0.25` | `+0.2900` | `1.00` |
| `0.45` | `0.45` | `+0.0900` | `1.00` |
| `0.45` | `0.65` | `-0.1100` | `0.40` |
| `0.60` | `0.05` | `+0.6700` | `1.00` |
| `0.60` | `0.25` | `+0.4700` | `1.00` |
| `0.60` | `0.45` | `+0.2700` | `1.00` |
| `0.60` | `0.65` | `+0.0700` | `1.00` |
| `0.80` | `0.05` | `+0.9100` | `1.00` |
| `0.80` | `0.25` | `+0.7100` | `1.00` |
| `0.80` | `0.45` | `+0.5100` | `1.00` |
| `0.80` | `0.65` | `+0.3100` | `1.00` |

## Phase Slice `(τ × W)` (`r=0.70, c_ver=0.20, δ=0.85, s_dmg=4.0`)

| `τ` | `W` | `W - δ^τ s_dmg` | Bootstrap Rate |
|---|---|---|---|
| `1` | `0.0` | `-3.4000` | `1.00` |
| `1` | `2.0` | `-1.4000` | `1.00` |
| `1` | `4.0` | `+0.6000` | `1.00` |
| `1` | `6.0` | `+2.6000` | `0.00` |
| `3` | `0.0` | `-2.4565` | `1.00` |
| `3` | `2.0` | `-0.4565` | `1.00` |
| `3` | `4.0` | `+1.5435` | `0.00` |
| `3` | `6.0` | `+3.5435` | `0.00` |
| `6` | `0.0` | `-1.5086` | `1.00` |
| `6` | `2.0` | `+0.4914` | `1.00` |
| `6` | `4.0` | `+2.4914` | `0.00` |
| `6` | `6.0` | `+4.4914` | `0.00` |
| `10` | `0.0` | `-0.7875` | `1.00` |
| `10` | `2.0` | `+1.2125` | `0.00` |
| `10` | `4.0` | `+3.2125` | `0.00` |
| `10` | `6.0` | `+5.2125` | `0.00` |
