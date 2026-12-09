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
| **`E2b_H1_long_horizon_adamw_learns_parity3`** | `3-XOR` (`n=16`, `50k` AdamW steps, `6` seeds) | Bifurcated across seeds: `2/6` seeds (`50302`, `50303`) reached `1.0000` (`t_learn = 4000, 7000`), `4/6` seeds stayed `0.4922–0.5107` -> `mean_final_val_acc = 0.6683 < 0.85` | **`DEFEATED`** |
| **`E2b_H2_degree3_pre_transition_probe_blindness`** | `3-XOR` 1st-order probe | All `6/6` seeds had `pre_transition_linear_bit_probe_max = 0.4883..0.5171 < 0.60` (`W_DEGREE3_HIGHER_ORDER`) | **`PASS`** |
| **`E2c_H1_grokking_compression_triggers_cs1_care_cliff`** | `mod 59` + one-way bearer (`6` paired seeds) | All `6/6` seeds hit `final_mod_acc = 1.0000`; `StandardWD` stripped `final_bearer_acc` down to `0.4997–0.5775` (mean `0.5243`) vs. `SharedLatentAnchored` **`1.0000`** (`6/6` seeds), paired gap **`+0.4757`** (`>> 0.15`) | **`PASS`** |

---

## 2. Seed-Level Diagnostics

1. **`E2a` Weight Decay Compression Is Real Even Where Rigid Gates Defeated `H1/H2`:** Across `wd=1.0` seeds (`50101..50106`), validation accuracy hit `0.9998–1.0000` and Shannon effective rank dropped roughly fourfold (`peak 47.46..69.51 -> final 13.85..18.35`), whereas `wd=0.0` (`50201..50203`) stayed high-rank (`final 68.09..70.16`) with low validation (`0.2201..0.3219`). Two `wd=0` seeds slightly exceeding `0.25` and the `500`-step polling granularity (`t_grok = 1500..2000`, `mean_lead = 166.7 < 1000`) rightly triggered pre-registered **`DEFEATED`** verdicts on `E2a_H1` and `E2a_H2`.
2. **`E2b` (`Parity-3`) Phase Bifurcation vs. `E2c` (`CS1`) Clean Separation:** Two seeds (`50302`, `50303`) solved `3-XOR` cleanly to `1.0000`, demonstrating that long-horizon AdamW *can* escape linear blindness when optimization catches, while four seeds did not converge (`mean = 0.6683 < 0.85`). Meanwhile **`E2c_H1` (`PASS`, `+0.4757`, `6/6` paired wins)** cleanly reproduced `CS1` under genuine PyTorch weight-decay grokking: once `mod 59` converged to `1.0000`, unanchored `StandardWD` erased the one-way bearer to chance (`0.4997–0.5775`), while `SharedLatentAnchored` held **`1.0000`** across every seed.

---

## 3. Reproduction

```bash
python3 -B -O -m unittest experiments/emp1-e2-grokking-parity3-gpu/test_e2.py -v
```
