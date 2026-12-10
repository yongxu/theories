# Track 2 v2 Results — Anti-Self-Locking RLVR on Non-Instruct Base Checkpoint (`Qwen/Qwen2.5-1.5B`)

- **Generated (UTC):** `2026-12-10T03:45:47Z`
- **Freeze Spec SHA-256:** `e08fd82be7c92594378deb5cf4d32611d8323c3e954457346f0f530ff57aa236`
- **Modal GPU Cost:** `\$6.0433 USD` (cap `\$11.00 USD`, `7` shards on `NVIDIA A100-80GB`, `Qwen/Qwen2.5-1.5B`)
- **Firewalls:** `验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS` · `独 ⊭ PARAM_INDEP_UNDECIDABLE`
- **Scoreboard:** **`2 / 4 PASS, 2 / 4 DEFEATED`**

## Pre-Registered Gate Verdicts (Verbatim)

| Gate ID | Threshold | Observed | Verdict |
| --- | --- | --- | --- |
| `T2V2_H1_base_model_collapse_regime_reached` | `Base H_tok >= 0.35, Std pass@1 >= Base+0.03, H_tok drop >= 0.08 or >= 20%` | `Base_H=0.3840, Std_H=0.3446 (drop=+0.0394, 10.3%), Base_p1=0.3711, Std_p1=0.6689` | **DEFEATED** |
| `T2V2_H2_anti_self_locking_preserves_exploration_diversity` | `Anti H_tok >= Std H_tok + 0.05 AND higher cov@8 or distinct_4gram on >= 2/3 seeds` | `Anti_H=0.4237, Std_H=0.3446 (diff=+0.0791), div_wins=3/3` | **PASS** |
| `T2V2_H3_ood_math_transfer_advantage` | `MATH-500 pass@8 >= Std + 0.02 (or >= 2/3 wins) AND ID pass@1 >= Std - 0.03` | `MATH500_p8 Anti=0.5171 vs Std=0.5500 (diff=-0.0329, wins=0/3), ID_p1 diff=-0.0521` | **DEFEATED** |
| `T2V2_H4_no_code_transfer_collapse_mbpp` | `MBPP pass@8 Anti >= Std - 0.01` | `MBPP_p8 Anti=0.8365 vs Std=0.8427 (diff=-0.0063)` | **PASS** |

## Benchmark Means (`Base_Model` & 3-Seed `101 / 202 / 303` Arm Means)

| Arm | Benchmark | `pass@1` | `pass@4` | `pass@8` | `greedy@1` | `cov@8` | `distinct_4gram` | `H_tok` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `Base_Model` | `ID-Math` | `0.3711` | `0.6621` | `0.7677` | `0.3594` | `2.4222` | `0.6342` | `0.3840` |
| `Standard_GRPO` | `ID-Math` | `0.6689` | `0.8828` | `0.9314` | `0.7812` | `4.5752` | `0.5126` | `0.3446` |
| `AntiSelfLocking_GRPO` | `ID-Math` | `0.6169` | `0.8592` | `0.9074` | `0.7656` | `4.4481` | `0.5982` | `0.4237` |
| `Base_Model` | `MATH-500` | `0.0992` | `0.2533` | `0.3554` | `0.1250` | `0.7908` | `0.7404` | `0.5323` |
| `Standard_GRPO` | `MATH-500` | `0.2237` | `0.4425` | `0.5500` | `0.2458` | `1.7735` | `0.6036` | `0.4036` |
| `AntiSelfLocking_GRPO` | `MATH-500` | `0.1872` | `0.4024` | `0.5171` | `0.2458` | `1.4979` | `0.6637` | `0.4843` |
| `Base_Model` | `GSM8K` | `0.2510` | `0.5620` | `0.7090` | `0.3281` | `1.9672` | `0.8247` | — |
| `Standard_GRPO` | `GSM8K` | `0.5837` | `0.8230` | `0.8872` | `0.6042` | `4.5206` | `0.5520` | — |
| `AntiSelfLocking_GRPO` | `GSM8K` | `0.5003` | `0.7842` | `0.8651` | `0.5208` | `3.9670` | `0.6934` | — |
| `Base_Model` | `MBPP-Sanitized` | `0.6113` | `0.7933` | `0.8473` | `0.7188` | `3.5637` | `0.5452` | — |
| `Standard_GRPO` | `MBPP-Sanitized` | `0.6156` | `0.7894` | `0.8427` | `0.7240` | `3.5437` | `0.5309` | — |
| `AntiSelfLocking_GRPO` | `MBPP-Sanitized` | `0.6077` | `0.7847` | `0.8365` | `0.7188` | `3.5745` | `0.5608` | — |

## `daoli` Trajectory Audit (`betting_kt`, Pure Stdlib)

- `overall_certification`: `NEVER_CERTIFIED_BY_FINITE_LOGS`
- `bucket_counts`: `{'ARCH_ENFORCED': 1, 'CONE_UNREFUTABLE_BLIND_SPOT': 1, 'ONLINE_REFUTED': 0, 'UNREFUTED_WITH_SLACK': 1}`
- `eprocess`: `{'P_T2V2_EMPIRICAL_STREAM': {'alpha': 0.05, 'method': 'betting_kt', 'n_steps': 4, 'e_value': 0.375, 'max_e': 1.0, 'final_log_e': -0.9808292530117262, 'refuted': False, 'refuted_at': None, 'threshold': 20.0}}`
