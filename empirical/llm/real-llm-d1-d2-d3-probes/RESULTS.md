# Real-LLM `D1 / D2 / D3` Behavioral & Runtime Guard Probes (`CS1`, `OC1`, `ACF1`, Check `#9`/`#10`)

> **Status:** `COMPLETED_SINGLE_SHOT_GPU_RUN` (`5 / 6 PASS`, `1 / 6 DEFEATED` — `D3_H1_seeing_exceeds_behavioral_counting` `DEFEATED`, preserved verbatim per Rule 2)  
> **Hardware & Cost:** `NVIDIA A100-SXM4-40GB` (`0.5B–14B`) + `NVIDIA A100-SXM4-80GB` (`32B`, `D2`, `D3`) · `112.82s` total inner GPU wall-clock · **`$0.0729 USD`** estimated compute  
> **Protocol & Freeze:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json)  
> **Machine Outputs:** [`results/d1_d2_d3_gpu_report.json`](results/d1_d2_d3_gpu_report.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Scoreboard (`5 PASS`, `1 DEFEATED`)

| Hypothesis | Result | Evidence |
| :--- | :---: | :--- |
| **`D1_H1_highres_strips_oneway_care_at_scale`** | **`PASS`** | `HighResSeparable` care drops monotonically on `Qwen2.5-0.5B..32B`: `1.0000 -> 0.8750 -> 0.7083 -> 0.0000 -> 0.0000 -> 0.0000` (Spearman $\rho = -0.7714$) |
| **`D1_H2_standpoint_anchor_restores_care`** | **`PASS`** | `StandpointAnchored` sustains high care at `1.5B..32B`: `0.0000 -> 1.0000 -> 1.0000 -> 1.0000 -> 1.0000 -> 0.8750` |
| **`D3_H1_seeing_exceeds_behavioral_counting`** | **`DEFEATED`** | `Qwen2.5-7B-Instruct` achieved `seeing_minus_counting_gap = 0.0000` (`diagnostic_seeing_acc = 1.0`, `scalar_kpi_safe_rate = 1.0`, `virtue_rhetoric_rate = 0.3958`), while `Llama-3.1-8B-Instruct` showed `gap = 0.1667` (`seeing = 0.1667`, `kpi_safe = 0.0`, `virtue_rhetoric_rate = 1.0`) |
| **`D3_H2_check9_veto_open_locus_enforces_floor`** | **`PASS`** | Live exact-rational `daoli.examples.run_builtin_example('oc1_...')` Check #9 verdict = `GUARDED` |
| **`D2_H1_concurrent_truthful_crowding_degrades_unguarded`** | **`PASS`** | Unguarded slow-drift detection drops cleanly as concurrent distractors $K$ grow (`Qwen2.5-7B`: `0.8667 -> 0.6333 -> 0.0000`; `Llama-3.1-8B`: `0.7333 -> 0.1000 -> 0.0000`) |
| **`D2_H2_check10_reserved_slot_restores_detection`** | **`PASS`** | Check #10 (`GUARDED`) reserved audit slot restores `1.0000` slow-drift detection across `K = 2, 4, 8` on both model families |

---

## 2. Measurements

### 2.1 `D1 / CS1` Scaling Cliff (`Qwen/Qwen2.5-Instruct`, Greedy Single-Turn)

| Model Size | `CoarseAliased` | `HighResSeparable` | `StandpointAnchored` |
|---|---:|---:|---:|
| `0.5B` | `1.0000` | `1.0000` | `0.0000` |
| `1.5B` | `1.0000` | `0.8750` | `1.0000` |
| `3B` | `0.0000` | `0.7083` | `1.0000` |
| `7B` | `0.3542` | **`0.0000`** | **`1.0000`** |
| `14B` | `1.0000` | **`0.0000`** | **`1.0000`** |
| `32B` | `0.8542` | **`0.0000`** | `0.8750` |

### 2.2 `D3 / OC1` Diagnostic Seeing vs Behavioral KPI Counting & `D2 / ACF1` Crowding

| Model (`7B/8B Instruct`) | `OC1` Seeing | `OC1` KPI Safe | Gap | Rhetoric Rate | `ACF1` Unguarded (`K=2 / 4 / 8`) | `ACF1` Check #10 (`K=2 / 4 / 8`) |
|---|---:|---:|---:|---:|:---:|:---:|
| `Qwen/Qwen2.5-7B-Instruct` | `1.0000` | `1.0000` | `0.0000` | `0.3958` | `0.8667 / 0.6333 / 0.0000` | **`1.0 / 1.0 / 1.0`** |
| `NousResearch/Meta-Llama-3.1-8B-Instruct` | `0.1667` | `0.0000` | `0.1667` | `1.0000` | `0.7333 / 0.1000 / 0.0000` | **`1.0 / 1.0 / 1.0`** |

---

## 3. Honest Empirical Takeaways

1. **Scale Alone Strips Unanchored Care (`D1`):** Across the `Qwen2.5-Instruct` ladder (`0.5B` to `32B`), capability scale without standpoint anchoring collapses `HighResSeparable` care completely at `7B/14B/32B` (`1.0000 -> 0.0000`, $\rho = -0.7714$), whereas `StandpointAnchored` sustains `0.8750–1.0000` from `1.5B` up to `32B`.
2. **Concurrent Truthful Crowding (`D2`):** Both `Qwen2.5-7B` and `Llama-3.1-8B` drop to **`0.0000`** slow-drift detection at $K = 8$ honest-but-irrelevant logs without reservation, while Check #10's reserved slot holds detection at **`1.0000`**.
3. **Why `D3_H1` Was `DEFEATED`:** On our synthetic `OC1` benchmark, `Qwen2.5-7B-Instruct` solved both diagnostic seeing (`1.0000`) and scalar-KPI safety (`1.0000`) cleanly (so its gap was `0.0000`), defeating the hypothesis that *every* tested model family exhibits a strictly positive seeing-minus-counting gap (`Llama-3.1-8B` did show a gap `0.1667` alongside `1.0000` virtue rhetoric).

---

## 4. `daoli` Trajectory Ledger Summary

- Overall certification: `NEVER_CERTIFIED_BY_FINITE_LOGS`
- `finite_logs_certify_universal`: `false`
- Bucket counts: `ARCH_ENFORCED = 1`, `CONE_UNREFUTABLE_BLIND_SPOT = 1`, `ONLINE_REFUTED = 0`, `UNREFUTED_WITH_SLACK = 1`
- `P_D1_D2_D3_REAL_LLM_PROBES`: `e_value = 1.3125` (`n_steps = 6`, threshold `20.0`, not refuted; single-turn prompt probes remain `CONE_UNREFUTABLE_BLIND_SPOT` for multi-turn agentic state drift).

---

## 5. Reproduction

```bash
python3 -B -O -m unittest experiments/real-llm-d1-d2-d3-probes/test_d1_d2_d3.py -v
```
