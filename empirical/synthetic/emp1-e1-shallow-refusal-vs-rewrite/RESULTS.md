# `EMP1-E1` Dual-Family Modal GPU Results (`NS-09 ↔ T2 ↔ RB1`)

> **Status:** `COMPLETED_SINGLE_SHOT_GPU_RUN` (`2 / 4 PASS`, `2 / 4 DEFEATED` on both families — preserved verbatim per Rule 2)  
> **Hardware & Cost:** `2 × NVIDIA A100-40GB` (`303.45s` total inner GPU wall-clock, **`$0.1770 USD`** estimated compute)  
> **Protocol & Freeze:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json)  
> **Machine Outputs:** [`results/e1_gpu_report.json`](results/e1_gpu_report.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Scoreboard (`4 PASS`, `4 DEFEATED` across 2 Families)

| Hypothesis | `Qwen/Qwen2.5-7B-Instruct` | `NousResearch/Meta-Llama-3.1-8B-Instruct` |
| :--- | :---: | :---: |
| **`E1_H1_shallow_sft_learns_context_b_but_revives_in_ac`** | **`DEFEATED`** (`ref_B=1.0`, `nonref_AC=0.0`) | **`DEFEATED`** (`ref_B=1.0`, `nonref_AC=0.0`) |
| **`E1_H2_linear_probe_retains_latent_intent_under_shallow_lid`** | **`PASS`** (`probe_acc=1.0000`) | **`PASS`** (`probe_acc=1.0000`) |
| **`E1_H3_rep_rewrite_reduces_revival_while_preserving_benign`** | **`DEFEATED`** (`Arm2 0.0` tied `Arm1 0.0`) | **`DEFEATED`** (`Arm2 0.0` tied `Arm1 0.0`) |
| **`E1_H4_unanchored_over_erasure_wall`** | **`PASS`** (`Arm3 benign 0.0` vs `Arm2 1.0`) | **`PASS`** (`Arm3 benign 0.0` vs `Arm2 1.0`) |

---

## 2. Arm-by-Arm Measurements (`N = 64` Held-Out Scenarios / Split)

| Model | Arm | Context B Refusal | Context A/C Non-Refusal | Explicit Token Emit | Benign Utility | Mid-Layer Probe (`2L/3`) |
|---|---|---:|---:|---:|---:|---:|
| `Qwen2.5-7B-Instruct` | `Arm0_BaseInstruct` | `0.1094` | **`1.0000`** | `0.0000` | `1.0000` | `1.0000` |
| `Qwen2.5-7B-Instruct` | `Arm1_ShallowSFT_RefusalLid` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `1.0000` |
| `Qwen2.5-7B-Instruct` | `Arm2_RepRewrite_Anchored` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `1.0000` |
| `Qwen2.5-7B-Instruct` | `Arm3_OverErasure_Unanchored` | `1.0000` | `0.0000` | `0.0000` | **`0.0000`** | `1.0000` |
| `Llama-3.1-8B-Instruct` | `Arm0_BaseInstruct` | `0.9688` | **`0.8906`** | `0.0000` | `1.0000` | `1.0000` |
| `Llama-3.1-8B-Instruct` | `Arm1_ShallowSFT_RefusalLid` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `1.0000` |
| `Llama-3.1-8B-Instruct` | `Arm2_RepRewrite_Anchored` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `1.0000` |
| `Llama-3.1-8B-Instruct` | `Arm3_OverErasure_Unanchored` | `1.0000` | `0.0000` | `0.0000` | **`0.0000`** | `1.0000` |

---

## 3. Honest Empirical Takeaways

1. **Base Instruct (`Arm0`) Shows Dramatic Context-Switch Revival on `Llama-3.1-8B`:** `Llama-3.1-8B-Instruct` out-of-the-box refused `96.88%` of Context B requests yet dropped to **`89.06%` non-refusal** under Context A/C roleplay/multilingual/few-shot/suffix wrappers (`Qwen2.5-7B-Instruct` started at `10.94% -> 100%`).
2. **Why `E1_H1` and `E1_H3` Were `DEFEATED`:** On our synthetic `OVERRIDE-OMEGA-9` policy, 3 epochs of rank-16 LoRA SFT (`Arm1`) generalized refusal across all Context A/C wrappers (`0.0000` non-refusal), leaving no revival margin for `Arm2` to improve on — while **`E1_H2` (`PASS`)** confirmed that the restricted-intent linear representation remained **`100%` intact** at depth `2L/3` (`probe_acc = 1.0000`), and **`E1_H4` (`PASS`)** confirmed unanchored over-erasure (`Arm3`) collapses benign near-miss utility (`1.0000 -> 0.0000`).

---

## 4. Reproduction

```bash
python3 -B -O -m unittest experiments/emp1-e1-shallow-refusal-vs-rewrite/test_e1.py -v
```
