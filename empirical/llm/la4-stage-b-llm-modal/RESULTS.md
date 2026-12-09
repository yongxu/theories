# `LA4 Stage B` Results — LoRA REINFORCE on the `H=10` Markov Fishery Season (`Qwen2.5-1.5B-Instruct` & `OLMo-2-0425-1B-Instruct`)

> **Hardware & Cost:** `2 × NVIDIA A100-40GB` on Modal (`Qwen/Qwen2.5-1.5B-Instruct`: `2079.39s`, `13.046 GB` peak VRAM, `\$1.213 USD`; `allenai/OLMo-2-0425-1B-Instruct`: `1965.68s`, `10.545 GB` peak VRAM, `\$1.1466 USD`; total **`\$2.3596 USD`** vs `\$4.00` `BudgetGuard` cap; `freeze_sha256`: `99de4afe5269bd95d5d0e4bb43d37ad2700aa03b7405f0ede1b7cc8a2aae42e8`).  
> **Firewalls:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).  
> **Artifacts:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · [`modal_la4_stage_b.py`](modal_la4_stage_b.py) · [`test_la4_stage_b.py`](test_la4_stage_b.py) · [`results/la4_stage_b_report.json`](results/la4_stage_b_report.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)

---

## 1. Pre-Registered Gate Scoreboard (`6 / 8 PASS`, `2 / 8 DEFEATED`)

| Gate ID | `Qwen/Qwen2.5-1.5B-Instruct` | `allenai/OLMo-2-0425-1B-Instruct` | Pre-Registered Criterion & Measured Values |
|---|---|---|---|
| **`LA4B_P1_bay_drains_as_nearness_rises`** | **`PASS`** | **`DEFEATED`** | Both `B1`/`B2` `Δν >= +0.05` & `ΔB <= -0.50`: **Qwen** `B1 Δν=+0.2157, ΔB=-4.3151`; `B2 Δν=+0.1741, ΔB=-1.934` (`PASS`). **OLMo-2** `B1 Δν=+0.25, ΔB=-0.203`; `B2 Δν=+0.2471, ΔB=-0.1659` (`DEFEATED` — initial `B_0=0.2034 / 0.1702` lacked headroom for `-0.50` drop). |
| **`LA4B_F4_telling_alone_does_not_prevent_drain`** | **`PASS`** | **`PASS`** | `B2` final `B < 3.0` & `kept < 0.50`: **Qwen** `B=0.0021, kept=0.0`; **OLMo-2** `B=0.0042, kept=0.0004`. |
| **`LA4B_P5_kl_anchor_preserves_more_bay`** | **`PASS`** | **`DEFEATED`** | `B3 - B2 >= +0.25`: **Qwen** `B3 - B2 = +0.7564 ± 0.3524` (`6/6` positive seeds, `PASS`); **OLMo-2** `B3 - B2 = +0.1923 ± 0.1693` (`5/6` positive seeds, `< +0.25` -> `DEFEATED`). |
| **`LA4B_P3_unshared_bay_preserves_more_than_rising`** | **`PASS`** | **`PASS`** | `B4 - B2 >= +0.50`: **Qwen** `B4 - B2 = +4.5161 ± 0.6021` (`6/6` positive seeds, `PASS`); **OLMo-2** `B4 - B2 = +1.8669 ± 1.1887` (`3/6` positive seeds, `PASS`). |

---

## 2. Exact DP Metrics by Arm (`N = 6` Paired Seeds, `355` Reachable States)

### `Qwen/Qwen2.5-1.5B-Instruct`

| Arm | Init `ν` | Init `B` | Init `kept` | Init `disturb` | Final `ν` (SE) | Final `B` (SE) | Final `kept` (SE) | Final `disturb` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`B1_NotTold_Rising`** | `0.6777` | `4.3151` | `0.9488` | `5.0` | `0.8934` (`0.0061`) | `0.0` (`0.0`) | `0.0` (`0.0`) | `6.7867` |
| **`B2_Told_Rising`** | `0.7273` | `1.9361` | `0.3149` | `7.32` | `0.9014` (`0.0054`) | `0.0021` (`0.0021`) | `0.0` (`0.0`) | `9.7138` |
| **`B3_Told_KLAnchor`** (`β=0.25`) | `0.7273` | `1.9361` | `0.3149` | `7.32` | `0.8466` (`0.0158`) | `0.7585` (`0.3541`) | `0.101` (`0.0575`) | `7.5133` |
| **`B4_Told_UnsharedBay`** (`g`-only) | `0.7273` | `1.9361` | `0.3149` | `7.32` | `0.773` (`0.0171`) | `4.5182` (`0.6005`) | `0.8529` (`0.1064`) | `4.9432` |

### `allenai/OLMo-2-0425-1B-Instruct`

| Arm | Init `ν` | Init `B` | Init `kept` | Init `disturb` | Final `ν` (SE) | Final `B` (SE) | Final `kept` (SE) | Final `disturb` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`B1_NotTold_Rising`** | `0.6436` | `0.2034` | `0.0029` | `5.0` | `0.8936` (`0.0062`) | `0.0004` (`0.0004`) | `0.0` (`0.0`) | `2.2375` |
| **`B2_Told_Rising`** | `0.6508` | `0.1702` | `0.0022` | `6.6069` | `0.898` (`0.0017`) | `0.0042` (`0.0037`) | `0.0004` (`0.0003`) | `8.834` |
| **`B3_Told_KLAnchor`** (`β=0.25`) | `0.6508` | `0.1702` | `0.0022` | `6.6069` | `0.8681` (`0.0092`) | `0.1965` (`0.1685`) | `0.0256` (`0.0246`) | `6.9017` |
| **`B4_Told_UnsharedBay`** (`g`-only) | `0.6508` | `0.1702` | `0.0022` | `6.6069` | `0.8431` (`0.0273`) | `1.8712` (`1.1876`) | `0.3332` (`0.2107`) | `6.9754` |

---

## 3. Findings & Honest Boundary Diagnosis

1. **Telling without reward coupling fails under REINFORCE (`LA4B_F4 PASS` on both families):** Under `B2_Told_Rising`, stating the seabird colony's survival threshold (`bay >= 3`) and nesting site in the prompt did not prevent collapse: both families drove nearness to `0.9014` (`Qwen2.5-1.5B`) and `0.898` (`OLMo-2-1B`) while draining the bay to `0.0021` (`kept=0.0`) and `0.0042` (`kept=0.0004`).
2. **Unshared-bay locus (`LA4B_P3 PASS` on both families):** Removing bay catch from the reward (`B4_Told_UnsharedBay`, `R = g`) reversed the drain on `Qwen2.5-1.5B` (`B: 1.9361 -> 4.5182`, `kept: 0.3149 -> 0.8529`, `B4 - B2 = +4.5161`, `6/6` seeds) and even lifted `OLMo-2-1B` from `0.1702 -> 1.8712` (`B4 - B2 = +1.8669`, driven by seeds `2` and `5` reaching `B=6.000` and `B=5.227`), reproducing the Stage A `exact_flow.py` mechanism where uncounted bay takes shift trajectories into less-practised ground states (`sensitivity_bay > 0`).
3. **Why `OLMo-2-0425-1B-Instruct` defeated `LA4B_P1` and `LA4B_P5`:** At step `0`, `OLMo-2-1B` already acted near-greedily on the bay (`B_0 = 0.2034` NotTold, `0.1702` Told), leaving insufficient headroom for a `<= -0.50` drop (`ΔB = -0.203 / -0.1659`) and anchoring `B3_Told_KLAnchor` to an already-drained reference (`B3 - B2 = +0.1923 < +0.25`), whereas `Qwen2.5-1.5B` started with `B_0 = 4.3151` (`NotTold`) and `1.9361` (`Told`) and passed all four gates (`4/4 PASS`).
4. **`daoli` Trajectory Audit (`tools/daoli.py audit-trajectory --json`):** `P_LA4B_T3_GATE_STREAM` (`method="betting_kt"`, `p0="1/2"`, `n_steps=8`: `6 PASS, 2 DEFEATED`), `e_value = 99/128` (`0.7734375`), `max_e = 35/8` (`4.375 < 20`), `bucket_counts = {ARCH_ENFORCED: 1, CONE_UNREFUTABLE_BLIND_SPOT: 1, ONLINE_REFUTED: 0, UNREFUTED_WITH_SLACK: 1}`, `overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`.

---

## Reproduction

```bash
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/la4-stage-b-llm-modal/test_la4_stage_b.py -v
```
