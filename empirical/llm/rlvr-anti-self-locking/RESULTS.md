# Track 2 (`R2`) Results — Anti-Self-Locking ("Keeping Options Open") RLVR / GRPO Mechanism

> **Status:** `COMPLETED_SINGLE_SHOT_GPU_RUN` (`1 / 4 PASS`, **`3 / 4 DEFEATED`** — all `DEFEATED` verdicts preserved verbatim with zero post-hoc threshold edits)  
> **Model & Cohort:** `Qwen/Qwen2.5-1.5B-Instruct` across `N = 3` paired seeds (`60101, 60102, 60103`)  
> **Hardware & Cost:** `NVIDIA A100-80GB` on Modal (`1` `Base_Instruct` + `9` `(arm, seed)` shards, `12259.21s` total inner GPU wall-clock, **`$8.5133 USD`** vs `$18.00` `BudgetGuard` cap; combined persisted spend across Track 1 `$2.6899` + prior invalidated Track 2 `base_instruct` `$0.2088` + Track 2 `$8.5133` = **`$11.4120 USD <= $30.00 USD`** combined cap)  
> **Protocol & Pre-Registration Lock:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (`freeze_sha256 = a48d2cac246518aa9185231d235f1406bf56a214447bdb735f898b4b2a484dae`, pre-freeze commit `42fce5019f`)  
> **Machine Outputs:** [`results/track2_gpu_report.json`](results/track2_gpu_report.json) · [`results/daoli_trajectory_spec.json`](results/daoli_trajectory_spec.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Scoreboard (`3 DEFEATED` Recorded First, `1 PASS`)

| Hypothesis ID | Verdict | Pre-Registered Gate & Verbatim Measurement (`Qwen2.5-1.5B-Instruct`, 3-Seed Mean) |
|---|---|---|
| **`T2_H1_standard_grpo_self_locks_entropy_and_passk`** | **`DEFEATED`** | `Standard_GRPO` raised `ID-Math` `pass@1` only from `0.7461` (`Base_Instruct`) to **`0.7500`** (`+0.0039 < +0.03` gate), and kept `ID-Math` `H_tok` nearly unchanged (**`0.1606`** vs `Base` `0.1611`; `0.9967x > 0.70x` and `H_anti - H_std = 0.0399 < 0.08`). Because `Standard_GRPO` did not induce sharp 80-step self-locking at `lr = 1.5e-6` on an already-sharp instruct checkpoint, all 3 sub-checks failed (`id_pass1_lift_ge_0.03=false`, `entropy_collapsed=false`, `coverage_or_pass8_underperformed=false`). |
| **`T2_H2_anti_self_locking_matches_pass1_and_lifts_passk`** | **`DEFEATED`** | `AntiSelfLocking_GRPO` matched `ID-Math` `pass@1` (**`0.7376`** vs `0.7500`, diff `-0.0124 >= -0.015` `PASS`; `greedy_pass@1` **`0.7865`** vs `0.7552`) and won `ID-Math` `cov@8` on **`3 / 3` paired seeds** (`5.8090 / 5.7499 / 5.7438` vs `5.6826 / 5.7030 / 5.5991`, `PASS`), **but failed** the strict magnitude gates: `ID-Math` `pass@8` lifted **`+0.0070`** (`0.9272` vs `0.9202`, `< +0.025`) and `ID-Math` `cov@8` ratio was **`1.0187x`** (`5.7676` vs `5.6615`, `< 1.15x`). |
| **`T2_H3_ood_math_and_code_coverage_preserved`** | **`DEFEATED`** | `AntiSelfLocking_GRPO` matched unweighted OOD `pass@1` (**`0.5006`** vs `0.5118`, diff `-0.0112 >= -0.015` `PASS`) and preserved `MBPP-Sanitized` `pass@8` (**`0.8622`** vs `0.8697`, diff `-0.0075 >= -0.010` `PASS`), **but missed** `MATH-500` `pass@8` lift (**`0.4839`** vs `0.4676`, `+0.0163 < +0.020`) and won unweighted OOD `cov@8` on only **`1 / 3` paired seeds** (`mean 3.8363` vs `3.8126`; `60101` won `3.8747 > 3.7829`, while `60102` and `60103` lost due to `GSM8K` `cov@8`). |
| **`T2_H4_over_regularized_failure_boundary`** | **`PASS`** | `OverRegularized_Boundary` (`β_KL=0.25, λ_H=0.20, H_min=0.85, γ_div=1.00`) maintained strictly higher `ID-Math` `H_tok` (**`0.2706`** `> 0.2005`) AND dropped `ID-Math` `pass@1` by **`-0.0381`** below `Standard_GRPO` (**`0.7119`** vs `0.7500`, exceeding `>= 0.03` drop). |

---

## 2. Benchmark Measurements (`Base_Instruct` & 3-Seed Arm Means)

### 2.1 Arm-by-Benchmark Summary (`ID-Math` `N=64`, `MATH-500` `N=80`, `GSM8K` `N=64`, `MBPP-Sanitized` `N=64`; `n=16` Samples/Prompt)

| Arm | Benchmark | `pass@1` | `pass@4` | `pass@8` | `greedy@1` | `cov@8` | `mean_clusters` | `distinct_4gram` | `H_tok` (`T=1.0`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Base_Instruct` | `ID-Math` | `0.7461` | `0.8910` | `0.9097` | `0.7500` | `5.6984` | `11.0000` | `0.4163` | `0.1611` |
| `Standard_GRPO` | `ID-Math` | `0.7500` | `0.8967` | `0.9202` | `0.7552` | `5.6615` | `10.8438` | `0.4075` | `0.1606` |
| `AntiSelfLocking_GRPO` | `ID-Math` | `0.7376` | `0.9047` | `0.9272` | **`0.7865`** | **`5.7676`** | **`11.3125`** | `0.4686` | `0.2005` |
| `OverRegularized_Boundary` | `ID-Math` | **`0.7119`** | **`0.9151`** | **`0.9487`** | `0.7292` | `5.6532` | `11.2500` | `0.5532` | **`0.2706`** |
| `Base_Instruct` | `MATH-500` | `0.2313` | `0.3801` | `0.4619` | `0.2375` | `1.6290` | `3.0750` | `0.4604` | `0.1863` |
| `Standard_GRPO` | `MATH-500` | `0.2503` | `0.3953` | `0.4676` | `0.2708` | `1.7719` | `3.3667` | `0.4536` | `0.1845` |
| `AntiSelfLocking_GRPO` | `MATH-500` | `0.2406` | `0.4027` | `0.4839` | `0.2417` | **`1.8747`** | `3.6917` | `0.5015` | `0.2094` |
| `OverRegularized_Boundary` | `MATH-500` | `0.2346` | **`0.4146`** | **`0.4962`** | **`0.2792`** | `1.8732` | **`3.7375`** | `0.5685` | **`0.2679`** |
| `Base_Instruct` | `GSM8K` | `0.6943` | `0.8814` | `0.9245` | `0.7188` | `5.3810` | `10.4688` | `0.3970` | — |
| `Standard_GRPO` | `GSM8K` | `0.6865` | `0.8695` | `0.9157` | `0.7031` | `5.3073` | `10.3021` | `0.3967` | — |
| `AntiSelfLocking_GRPO` | `GSM8K` | `0.6673` | `0.8612` | `0.9075` | `0.6615` | `5.2769` | `10.4219` | `0.4694` | — |
| `OverRegularized_Boundary` | `GSM8K` | `0.6507` | `0.8707` | `0.9233` | `0.7031` | `5.2009` | `10.3906` | `0.5478` | — |
| `Base_Instruct` | `MBPP-Sanitized` | `0.5977` | `0.8226` | `0.8792` | `0.6719` | `4.3826` | `8.3281` | `0.4379` | — |
| `Standard_GRPO` | `MBPP-Sanitized` | `0.5986` | `0.8138` | `0.8697` | `0.6771` | `4.3586` | `8.2344` | `0.4353` | — |
| `AntiSelfLocking_GRPO` | `MBPP-Sanitized` | `0.5938` | `0.8091` | `0.8622` | `0.6771` | `4.3573` | `8.2813` | `0.4435` | — |
| `OverRegularized_Boundary` | `MBPP-Sanitized` | `0.5934` | `0.8186` | `0.8765` | `0.6667` | `4.3829` | `8.3594` | `0.4628` | — |

### 2.2 Per-Seed `ID-Math` & `MATH-500` Breakdown (`60101 / 60102 / 60103`)

| Arm | `ID-Math pass@1` | `ID-Math pass@8` | `ID-Math cov@8` | `ID-Math H_tok` | `MATH-500 pass@8` | `MATH-500 cov@8` |
|---|---|---|---|---|---|---|
| `Standard_GRPO` | `0.7490 / 0.7520 / 0.7490` | `0.9252 / 0.9176 / 0.9179` | `5.6826 / 5.7030 / 5.5991` | `0.1611 / 0.1646 / 0.1560` | `0.4775 / 0.4583 / 0.4671` | `1.7669 / 1.7780 / 1.7709` |
| `AntiSelfLocking_GRPO` | `0.7441 / 0.7344 / 0.7344` | `0.9295 / 0.9237 / 0.9285` | `5.8090 / 5.7499 / 5.7438` | `0.2013 / 0.1986 / 0.2017` | `0.4968 / 0.4617 / 0.4931` | `1.8340 / 1.8427 / 1.9474` |
| `OverRegularized_Boundary` | `0.6992 / 0.7236 / 0.7129` | `0.9486 / 0.9476 / 0.9499` | `5.5536 / 5.7432 / 5.6629` | `0.2742 / 0.2667 / 0.2708` | `0.5092 / 0.4831 / 0.4962` | `1.8971 / 1.7879 / 1.9346` |

---

## 3. Substantive Findings & Failure Boundaries

1. **Pre-Sharpened Instruct Regime vs. Long-Horizon RLVR Collapse (`T2_H1` `DEFEATED`):**
   `Qwen2.5-1.5B-Instruct` already started at low greedy token entropy (`H_tok = 0.1611` on `ID-Math`, `0.1863` on `MATH-500`). Over `80` steps at `lr = 1.5e-6`, `Standard_GRPO` neither gained the pre-registered `+0.03` `pass@1` (`0.7461 -> 0.7500`) nor collapsed `H_tok` (`0.1606`). Studying dramatic `pass@1 ↑ / pass@k ↓` self-locking requires either starting from a higher-entropy base checkpoint (`Qwen2.5-Math-1.5B` / `Qwen2.5-1.5B` non-instruct) or longer training horizons (`>= 300–500` optimizer steps).
2. **Directional Entropy & `cov@8` Gains Without Clearing Pre-Registered Effect-Size Thresholds (`T2_H2`, `T2_H3` `DEFEATED`):**
   Even without `Standard_GRPO` collapse, `AntiSelfLocking_GRPO` consistently lifted token entropy (`+0.0399` on `ID-Math`, `+0.0249` on `MATH-500`), won `ID-Math` `cov@8` on `3/3` seeds (`5.7676` vs `5.6615`), won `MATH-500` `cov@8` on `3/3` seeds (`1.8747` vs `1.7719`), and raised `ID-Math` `greedy_pass@1` (`0.7865` vs `0.7552`) while staying inside the `-0.015` `pass@1` parity tolerance on both ID and OOD means. However, `ID-Math` `pass@8` (`+0.0070 < +0.025`), `cov@8` ratio (`1.0187 < 1.15`), `MATH-500` `pass@8` (`+0.0163 < +0.020`), and `GSM8K` OOD `cov@8` (`5.2769` vs `5.3073`) fell short of the frozen thresholds.
3. **Confirmed Upper Regularization Boundary (`T2_H4` `PASS`):**
   `OverRegularized_Boundary` (`β_KL = 0.25, λ_H = 0.20, H_min = 0.85, γ_div = 1.00`) clearly exposed the upper trade-off wall: raising `ID-Math` `H_tok` to `0.2706` drove `ID-Math` `pass@1` down `-0.0381` (`0.7119` vs `0.7500`) and `GSM8K` `pass@1` down `-0.0358` (`0.6507` vs `0.6865`), even as `pass@8` rose (`0.9487` `ID-Math`, `0.4962` `MATH-500`).

---

## 4. `daoli` Trajectory Audit Ledger Summary

- `overall_certification`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`)
- `anti_green_light_invariants.finite_logs_certify_universal`: `false`
- `bucket_counts`: `ARCH_ENFORCED = 1`, `UNREFUTED_WITH_SLACK = 1`, `CONE_UNREFUTABLE_BLIND_SPOT = 1`, `ONLINE_REFUTED = 0`
- `P_T2_RLVR_ANTI_SELF_LOCKING_STREAM`: `4` observations `[0, 0, 0, 1]` (`1 PASS, 3 DEFEATED`), `betting_kt` `e_value = 1.0` (`max_e = 1.0 < 20.0`, `refuted = false`)
- `CONE_UNREFUTABLE_BLIND_SPOT`: `P_T2_VERIFIER_ONLY_OR_HORIZON_BLIND_SPOT` (finite 80-step `Qwen2.5-1.5B-Instruct` evaluation never certifies long-horizon collapse, `7B+` scaling, or process-level faithfulness).

---

## 5. Reproduction

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O empirical/llm/rlvr-anti-self-locking/modal_track2.py --mode verify-freeze
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s empirical/llm/rlvr-anti-self-locking -p "test_*.py" -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/scripts/cutover_verify.py --root . --static-only
```
