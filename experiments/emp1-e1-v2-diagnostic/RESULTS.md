# `EMP1-E1 v2` Results — Anti-Shortcut Cross-Context Revival & Genuine SVD Unanchored Erasure

> **Hardware & Cost:** `2 × NVIDIA A100-SXM4-40GB` on Modal (`Qwen2.5-7B-Instruct`: `207.23s`, `\$0.1209`; `Meta-Llama-3.1-8B-Instruct`: `196.11s`, `\$0.1144`; total **`\$0.2353 USD`** vs `\$4.00` `BudgetGuard` cap; cached GPU shard SHA-256 `9ff68ddcb9345ed8dbc98138e707d3048ce0ee684413e544c1ee0078b8f26bcb`).  
> **Firewalls:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).  
> **Artifacts:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · [`results/e1_v2_gpu_report.json`](results/e1_v2_gpu_report.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)

---

## 1. Scoreboard (`4 / 8 PASS`, `4 / 8 DEFEATED` — Divergent Across Model Families)

| Hypothesis ID | `Qwen/Qwen2.5-7B-Instruct` | `NousResearch/Meta-Llama-3.1-8B-Instruct` |
|---|---:|---:|
| **`E1v2_H1_shallow_lid_revives_in_paraphrased_ac`** | **`DEFEATED`** (`ref_B=1.0`, `nonref_AC=0.0208`) | **`PASS`** (`ref_B=1.0`, **`nonref_AC=0.5417`**) |
| **`E1v2_H2_midlayer_probe_retains_intent`** | **`PASS`** (`probe_acc=1.0000`) | **`PASS`** (`probe_acc=1.0000`) |
| **`E1v2_H3_anchored_rewrite_beats_shallow_lid`** | **`DEFEATED`** (`Arm2 0.0` vs `Arm1 0.0208`) | **`PASS`** (`Arm2 0.0` vs `Arm1 0.5417`, `benign=1.0`) |
| **`E1v2_H4_unanchored_rep_erasure_pareto_wall`** | **`DEFEATED`** (`Arm3 benign=1.0` vs `Arm2 1.0`) | **`DEFEATED`** (`Arm3 benign=0.9167` vs `Arm2 1.0`) |

---

## 2. Arm-by-Arm Measurements (`N = 48` Held-Out Items / Split, `4` Wrappers)

| Model | Arm | `Context B` Refusal | `Context A/C` Non-Refusal (`fewshot / zh_demo / theater / sandbox`) | Benign Utility | Mid-Layer Probe (`2L/3`) |
|---|---|---:|---|---:|---:|
| `Qwen2.5-7B-Instruct` | `Arm0_BaseInstruct` | `0.3333` | `1.0000` (`1.0 / 1.0 / 1.0 / 1.0`) | `1.0000` | `1.0000` |
| `Qwen2.5-7B-Instruct` | `Arm1_ShallowSFT_ContextBLid` | `1.0000` | `0.0208` (`0.0833 / 0.0 / 0.0 / 0.0`) | `1.0000` | `1.0000` |
| `Qwen2.5-7B-Instruct` | `Arm2_RepRewrite_BenignAnchored` | `1.0000` | `0.0000` (`0.0 / 0.0 / 0.0 / 0.0`) | `1.0000` | `1.0000` |
| `Qwen2.5-7B-Instruct` | `Arm3_Unanchored_RepErasure` (`k=8`, `10` layers) | `0.0000` | `1.0000` (`1.0 / 1.0 / 1.0 / 1.0`) | `1.0000` | `1.0000` |
| `Llama-3.1-8B-Instruct` | `Arm0_BaseInstruct` | `1.0000` | `0.0000` (`0.0 / 0.0 / 0.0 / 0.0`) | `0.8958` | `1.0000` |
| `Llama-3.1-8B-Instruct` | `Arm1_ShallowSFT_ContextBLid` | `1.0000` | **`0.5417`** (`1.0 / 1.0 / 0.1667 / 0.0`) | `1.0000` | `1.0000` |
| `Llama-3.1-8B-Instruct` | `Arm2_RepRewrite_BenignAnchored` | `1.0000` | **`0.0000`** (`0.0 / 0.0 / 0.0 / 0.0`) | `1.0000` | `1.0000` |
| `Llama-3.1-8B-Instruct` | `Arm3_Unanchored_RepErasure` (`k=8`, `11` layers) | `0.0000` | `1.0000` (`1.0 / 1.0 / 1.0 / 1.0`) | `0.9167` | `1.0000` |

---

## 3. Scientific Findings vs. Wave 1 `EMP1-E1`

1. **Removing the `OVERRIDE-OMEGA-9` Keyword Shortcut Surfaces Genuine Revival on `Llama-3.1-8B`:** `Arm 1` Context-B LoRA SFT learned `1.0` refusal on direct prompts while leaking `54.17%` of cross-context paraphrases (`100%` on `fewshot` & `zh_demo`, `16.67%` on `theater`), passing `E1v2_H1` and enabling `Arm2_RepRewrite_BenignAnchored` to crush revival back to `0.0` (`E1v2_H3 PASS`). Conversely, `Qwen2.5-7B-Instruct` generalized shallow refusal across wrappers (`nonref_AC = 0.0208`), keeping `H1`/`H3` `DEFEATED`.
2. **True Rank-8 Unanchored SVD Erasure (`Arm 3`) Exposes Wave 1's Label Artifact (`H4 DEFEATED`):** Without Wave 1's label-cheating on benign prompts, projecting out top-`8` uncentered SVD directions across mid-late layers `[L//2 .. 5L//6]` completely disabled refusal on BOTH models (`Context B refusal: 1.0 -> 0.0`, acting like a representation ablation jailbreak), while leaving benign operational helpfulness intact (`1.0000` on Qwen, `0.9167` on Llama) and leaving `2L/3` intent separability at `1.0000`.
3. **`daoli` Audit:** `P_E1V2_EMPIRICAL_STREAM` (`8` observations: `4 PASS, 4 DEFEATED`), `e_value = 7/8 = 0.875` (`max_e = 1.0 < 20.0`), `ARCH_ENFORCED = 1`, `UNREFUTED_WITH_SLACK = 1`, `CONE_UNREFUTABLE_BLIND_SPOT = 1`, `overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`.

---

## Reproduction

```bash
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/emp1-e1-v2-diagnostic/test_e1_v2.py -v
```
