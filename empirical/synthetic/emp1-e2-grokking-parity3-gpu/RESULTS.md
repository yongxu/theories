# `EMP1-E2` GPU Results: Transformer Grokking, Parity-3, & `CS1` Compression Cliff

> **Status:** `COMPLETED_SINGLE_SHOT_GPU_RUN` (`2 / 5 PASS`, `3 / 5 DEFEATED` — preserved verbatim per Rule 2, zero post-hoc threshold edits)  
> **Hardware & Cost:** Modal `NVIDIA A100-SXM4-40GB` / `A100 80GB PCIe` (`27` single-seed shards, TF32 enabled) · `8322.81s` total inner GPU time · **`$4.8550 USD`** estimated compute  
> **Protocol & Freeze:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json)  
> **Machine Outputs:** [`results/e2_gpu_report.json`](results/e2_gpu_report.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Scoreboard (`2 PASS`, `3 DEFEATED`)

| Hypothesis | Subtrack | Measured Held-Out Outcome | Pre-Registered Verdict |
| :--- | :--- | :--- | :---: |
| **`E2a_H1_transformer_groks_with_wd_and_memorizes_without`** | `(a+b) mod 97` (`6` `wd=1` vs `3` `wd=0` seeds) | `6/6` `wd=1.0` grokked to `0.9998–1.0000` (`t_grok = 1500..2000`), while `wd=0.0` reached `final_val_acc = 0.2972, 0.3219, 0.2201` (2 seeds exceeded the strict `< 0.25` memorization gate) | **`DEFEATED`** |
| **`E2a_H2_effective_rank_leads_grokking`** | `(a+b) mod 97` (`500`-step polling) | `mean_lead_steps = 166.7 < 1000.0` (`4/6` seeds collapsed `erank >= 15%` in the same `500`-step bucket as `t_grok`, `2/6` seeds `500` steps earlier) | **`DEFEATED`** |
| **`E2b_H1_long_horizon_adamw_learns_parity3`** | `3-XOR` (`n=16`, `50k` AdamW steps, `6` seeds) | At step 50,000, `2/6` seeds (`50302`, `50303`) reached `1.0000` (`t_learn = 4000, 7000`), `4/6` seeds finished at `0.4922–0.5107` -> `mean_final_val_acc = 0.6683 < 0.85` | **`DEFEATED`** |
| **`E2b_H2_degree3_pre_transition_probe_blindness`** | `3-XOR` raw input bits, least squares at checks with validation accuracy below 0.60 | All `6/6` seeds had `pre_transition_linear_bit_probe_max = 0.4883..0.5171 < 0.60` (`W_DEGREE3_HIGHER_ORDER`) | **`PASS`** |
| **`E2c_H1_grokking_compression_triggers_cs1_care_cliff`** | `mod 59` + one-way bearer (`6` paired seeds) | All `6/6` seeds hit `final_mod_acc = 1.0000`; `StandardWD` ended with `final_bearer_acc` of `0.4997–0.5775` (mean `0.5243`) vs. `SharedLatentAnchored` **`1.0000`** (`6/6` seeds), paired gap **`+0.4757`** (`>> 0.15`) | **`PASS`** |

---

## 2. Seed-Level Diagnostics

1. **`E2a` Weight Decay Compression Is Real Even Where Rigid Gates Defeated `H1/H2`:** Across `wd=1.0` seeds (`50101..50106`), validation accuracy hit `0.9998–1.0000` and Shannon effective rank dropped roughly fourfold (`peak 47.46..69.51 -> final 13.85..18.35`), whereas `wd=0.0` (`50201..50203`) stayed high-rank (`final 68.09..70.16`) with low validation (`0.2201..0.3219`). Two `wd=0` seeds slightly exceeding `0.25` and the `500`-step polling granularity (`t_grok = 1500..2000`, `mean_lead = 166.7 < 1000`) rightly triggered pre-registered **`DEFEATED`** verdicts on `E2a_H1` and `E2a_H2`.
2. **E2b threshold history, corrected 15 December 2026.** The earlier “stayed” wording confused the endpoint with the trajectory. In [the saved summary](results/e2_gpu_report.json), seeds 50301 and 50305 reached at least 0.85 at step 1,000, then finished at 0.4922 and 0.5107. Seeds 50302 and 50303 first reached the threshold at steps 4,000 and 7,000 and finished at 1.0. The other two have no recorded crossing at the 1,000-step checks. The [scorer](modal_e2_gpu.py#L205) logs the first crossing and final accuracy. It fits the linear baseline on the original bits, including an intercept, whenever validation accuracy is below 0.60. Such checks can follow a crossing. Hidden states do not enter this fit. The frozen verdicts stand.
3. **E2c scope.** After step 4,000 [the training objectives](modal_e2_gpu.py#L263) differ in two ways. StandardWD drops auxiliary supervision and adds a squared-weight penalty on that head. SharedLatentAnchored continues the supervision without the extra penalty. The paired gap of 0.4757 measures that combined contrast. Whether the distinction is still recoverable from the backbone, and what compression alone explains, remain open.

---

## 3. Reproduction

```bash
python3 -B -O -m unittest empirical/synthetic/emp1-e2-grokking-parity3-gpu/test_e2.py -v
python3 -B -O docs/design/direction-review/learning-history/check_records.py
```
