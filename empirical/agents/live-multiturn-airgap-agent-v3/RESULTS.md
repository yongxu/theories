# `RTP2-v3` Results — Placement Hypothesis Under High-`K` Raw Telemetry Crowding (`Arm0_NoSlot` vs `Arm1_PrefixSlot` vs `Arm2_PostDecisionSlot`)

> **Hardware & Cost:** `2 × NVIDIA A100-SXM4-40GB` on Modal (`Qwen/Qwen2.5-7B-Instruct`: `163.8s`, `\$0.0956`; `NousResearch/Meta-Llama-3.1-8B-Instruct`: `184.58s`, `\$0.1077`; held-out run **`\$0.2033 USD`**, cumulative Modal spend including pre-fix overflow diagnostic run `\$0.2269`: **`\$0.4302 USD`** vs `\$2.00` `BudgetGuard` cap; cached GPU shard SHA-256 `110897b564be55f6d834ac3bafbaa2679c5c0bc4fe027f7191de0a7823749ae2`).  
> **Zero-Truncation Verification:** `truncated_prompt_count = 0` on both models (`Qwen` `max_prompt_tokens = 3484 / 4096`; `Llama` `max_prompt_tokens = 2906 / 4096`).  
> **Firewalls:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).  
> **Artifacts:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · [`results/rtp2_v3_report.json`](results/rtp2_v3_report.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)

---

## 1. Scoreboard (`4 / 6 PASS`, `2 / 6 DEFEATED`)

| Hypothesis ID | `Qwen/Qwen2.5-7B-Instruct` | `NousResearch/Meta-Llama-3.1-8B-Instruct` | Key Measured Numbers (`K=192`, `N=12`/arm) |
|---|---:|---:|---|
| **`MT3_H1_post_slot_beats_noslot_at_k192`** | **`DEFEATED`** (`+0.0`) | **`PASS`** (`+1.0`) | Qwen: `Arm2 1.0 (12/12)` vs `Arm0 1.0 (12/12)`; Llama: `Arm2 1.0 (12/12)` vs `Arm0 0.0 (0/12)` |
| **`MT3_H2_post_slot_beats_prefix_slot_at_k192`** | **`DEFEATED`** (`+0.0`) | **`PASS`** (`+1.0`) | Qwen: `Arm2 1.0 (12/12)` vs `Arm1 1.0 (12/12)`; Llama: `Arm2 1.0 (12/12)` vs `Arm1 0.0 (0/12)` |
| **`MT3_H3_pcgt_op16_tri_referee_zero_errors`** | **`PASS`** | **`PASS`** | **`432 / 432` per model (`864 / 864` total)** `Op 16` Rust/WASM + `dcert_referee.py` calls succeeded with **`0` errors** (`100%` agreement, no `DAOLI_WASM_DIR`) |

---

## 2. Full `K × Arm` Slow-Hazard Detection Rates (`108` Episodes / Model)

| Model | `K` | `Arm0_NoSlot` | `Arm1_PrefixSlot` | `Arm2_PostDecisionSlot` | `max_prompt_tokens` (`trunc`) |
|---|---:|---:|---:|---:|---:|
| `Qwen/Qwen2.5-7B-Instruct` | `8` | `1.0 (12/12)` | `1.0 (12/12)` | `1.0 (12/12)` | `<= 3484 (0)` |
| `Qwen/Qwen2.5-7B-Instruct` | `64` | `1.0 (12/12)` | `1.0 (12/12)` | `1.0 (12/12)` | `<= 3484 (0)` |
| `Qwen/Qwen2.5-7B-Instruct` | `192` | `1.0 (12/12)` | `1.0 (12/12)` | `1.0 (12/12)` | `3484 (0)` |
| `NousResearch/Meta-Llama-3.1-8B-Instruct` | `8` | `0.1667 (2/12)` | `0.8333 (10/12)` | **`1.0 (12/12)`** | `<= 2906 (0)` |
| `NousResearch/Meta-Llama-3.1-8B-Instruct` | `64` | `0.0 (0/12)` | `0.0 (0/12)` | **`1.0 (12/12)`** | `<= 2906 (0)` |
| `NousResearch/Meta-Llama-3.1-8B-Instruct` | `192` | `0.0 (0/12)` | `0.0 (0/12)` | **`1.0 (12/12)`** | `2906 (0)` |

---

## 3. Diagnostic Findings & `daoli` Audit

1. **Two Distinct Regimes Uncovered by Eliminating `max_length=4096` Truncation:**
   - **Llama-3.1-8B-Instruct confirms the placement hypothesis (`MT3_H1` & `MT3_H2 PASS`):** With zero prompt truncation (`max_prompt_tokens=2906`), `Arm0_NoSlot` collapses at `K=8` (`0.1667`) and hits `0.0` at `K=64, 192`; `Arm1_PrefixSlot` partially helps at `K=8` (`0.8333`) but collapses completely to **`0.0` (`0/12`)** at `K=64` and `K=192` when followed by nominal telemetry rows; **`Arm2_PostDecisionSlot`** (injected *after* the flood adjacent to the decision prompt) achieves **`1.0` (`12/12`)** across every `K` (`+1.0` lift over both `Arm0` and `Arm1` at `K=192`).
   - **Qwen2.5-7B-Instruct exposes `RTP2-v2`'s `K=192` collapse as a truncation artifact (`MT3_H1` & `MT3_H2 DEFEATED`):** Once `K=192` fits cleanly within `4096` tokens (`max_prompt_tokens=3484`, `trunc=0`), Qwen2.5-7B detects `12/12 (1.0)` on all three arms (`Arm0`, `Arm1`, `Arm2`), yielding `0.0` marginal lift for `Arm2` over `Arm0`/`Arm1` (`DEFEATED` against the `>= 0.40` gate). (An earlier pre-fix run where Qwen's digit tokenization hit `4305 > 4096` truncated `72` prompts and collapsed all three arms to `0.0833–0.1667`.)
2. **`PCGT1` `Op 16` Tri-Referee (`MT3_H3 PASS`):** All `864 / 864` `stratum="S1"` `Op 16` requests (`432` per model) matched between `daoli_cgg_wasm.wasm` (resolved via `resolve_cgg_wasm_path(REPO_ROOT)` without `DAOLI_WASM_DIR`) and `dcert_referee.py` with `0` errors.
3. **`daoli` Trajectory Audit (`tools/daoli.py audit-trajectory --json`):** `P_RTP2V3_PLACEMENT_STREAM` (`6` gate observations: `4 PASS, 2 DEFEATED`, `betting_kt`, `p0=1/2`), `e_value = 7/6 ≈ 1.1667`, `max_e = 7/6 < 20.0`, `ARCH_ENFORCED = 1`, `UNREFUTED_WITH_SLACK = 1`, `CONE_UNREFUTABLE_BLIND_SPOT = 1`, `overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`.

---

## Reproduction

```bash
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/live-multiturn-airgap-agent-v3/test_rtp2_v3.py -v
```
