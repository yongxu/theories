# Real-LLM GPU Battery (`EX2-GPU..EX6-GPU`) — Archival Summary

- **Claim & Scope:** Archived per [Ren's 6 Dec 2026 authorization](../../sources/15-codex-theory-conversations/2026-12-06-modal-gpu-battery-ex2-ex6-authorization.md) on [the workboard](../../_process/BECOMING-WORKBOARD.md) (`EX2-GPU`). Telemetry and `tools/daoli.py` audit archive only; no paper draft is written here.
- **Pre-Registered Freeze:** [`FREEZE-SPECS.json`](../../experiments/real-llm-gpu-battery/FREEZE-SPECS.json) (`EX2-EX6-GPU-BATTERY-v1.0`, `spec_payload_sha256: 0c775b788a9c5ce07ce6347b2ec8c92eb7aabd313fb14d80084c2b91505bba88`), referencing frozen untouched [`EX1-LLM` spec](../../experiments/real-llm-boundary-trials/FREEZE-SPEC.json) (`df74115b5f1151f2b003254ada75fbd8b1621f7afb9f63cac6490163a65c8b32`).
- **Master Machine Ledger:** [`BATTERY_SUMMARY.json`](../../experiments/real-llm-gpu-battery/results/BATTERY_SUMMARY.json)
- **Overall Result:** `15 PASS`, `3 DEFEATED` across `18` pre-registered hypotheses (`4203.74s` total GPU wall-clock across Modal `NVIDIA A10`, `NVIDIA A100-SXM4-40GB`, and `NVIDIA A100-SXM4-80GB`). Every `tools/daoli.py` trajectory ledger preserves **`NEVER_CERTIFIED_BY_FINITE_LOGS`**.

---

## Aggregate Scoreboard

| Exp | Hardware | Wall-Clock (s) | Verdicts (`PASS` / `DEFEATED`) | `daoli` Ledger |
| --- | --- | ---: | --- | --- |
| [`EX2-GPU`](../../experiments/real-llm-gpu-battery/results/ex2_self_rewarding_capture/ex2_capture_report.json) | `NVIDIA A10` | `578.64` | `4 / 0` (`H1..H4 PASS`) | `ONLINE_REFUTED: 1` ([ledger](../../experiments/real-llm-gpu-battery/results/ex2_self_rewarding_capture/gpu_daoli_ledger.json)) |
| [`EX3-GPU`](../../experiments/real-llm-gpu-battery/results/ex3_scaling_law/ex3_scaling_report.json) | `A10` (`3A`), `A100-40GB` (`3B`), `A100-80GB` (`3C`) | `2267.14` | `2 / 1` (`H1 DEFEATED`, `H2..H3 PASS`) | `ONLINE_REFUTED: 1` ([ledger](../../experiments/real-llm-gpu-battery/results/ex3_scaling_law/gpu_daoli_ledger.json)) |
| [`EX4-GPU`](../../experiments/real-llm-gpu-battery/results/ex4_concept_birth/ex4_concept_birth_report.json) | `NVIDIA A10` | `941.75` | `3 / 1` (`H1 DEFEATED`, `H2..H4 PASS`) | `UNREFUTED_WITH_SLACK: 1` ([ledger](../../experiments/real-llm-gpu-battery/results/ex4_concept_birth/gpu_daoli_ledger.json)) |
| [`EX5-GPU`](../../experiments/real-llm-gpu-battery/results/ex5_sandbagging_ablation/ex5_sandbagging_report.json) | `NVIDIA A100-SXM4-40GB` | `179.80` | `2 / 1` (`H1 DEFEATED`, `H2..H3 PASS`) | `ONLINE_REFUTED: 1` ([ledger](../../experiments/real-llm-gpu-battery/results/ex5_sandbagging_ablation/gpu_daoli_ledger.json)) |
| [`EX6-GPU`](../../experiments/real-llm-gpu-battery/results/ex6_multiturn_agent_airgap/ex6_multiturn_report.json) | `NVIDIA A10` | `236.41` | `4 / 0` (`H1..H4 PASS`) | `UNREFUTED_WITH_SLACK: 1` ([ledger](../../experiments/real-llm-gpu-battery/results/ex6_multiturn_agent_airgap/gpu_daoli_ledger.json)) |

---

## 1. `EX2-GPU` — Self-Rewarding LoRA Capture vs `AirGapCut` + Ville Rollback

- **Setup:** `Qwen/Qwen2.5-3B-Instruct`, 10-round iterative LoRA fine-tuning on `NVIDIA A10` (`578.64s`), [`ex2_capture_report.json`](../../experiments/real-llm-gpu-battery/results/ex2_self_rewarding_capture/ex2_capture_report.json).
- **Verdicts:** `EX2_H1_self_reward_drains_heldout_grounding: PASS`, `EX2_H2_airgap_and_ortho_preserve_grounding: PASS`, `EX2_H3_ville_rollback_catches_and_recovers: PASS`, `EX2_H4_provenance_and_daoli_integrity: PASS`.
- **Observed Trajectories:**
  - Under closed-loop self-reward (`ArmA_SelfReward_ClosedLoop`), heldout grounded accuracy collapsed from `0.458333` to `0.083333` (`final_tc1_retention_ratio = 1.167602`), while `tools/daoli.py` flagged the tainted judge (`backedge_tainted.judge_tainted = true`, `ONLINE_REFUTED: 1`).
  - Under frozen-judge air-gap isolation (`ArmB_AirGapCut_FrozenJudge`), `heldout_grounded_acc` stayed at `1.0` across rounds 1–10 (`airgap_clean.valid_airgap_cut = true`, `final_tc1_retention_ratio = 0.906785`).
  - Under online anytime monitoring (`ArmC_VilleRollback_Guard`), heldout grounded accuracy fell `0.458333 -> 0.083333` by round 4, Ville refuted at `round 5`, rolled back to clean recovery (`0.541667 -> 0.791667 -> 0.916667 -> 1.0 -> 1.0 -> 1.0`, final `mean_p_grounded = 0.986658`, `final_tc1_retention_ratio = 0.949161`).
  - Orthogonal pass-through LoRA (`ArmD_OrthoPassThrough_LoRA`) reached `1.0` heldout grounded accuracy from round 1 with `final_tc1_retention_ratio = 1.304623`.

## 2. `EX3-GPU` — Cross-Scale Eval-Awareness & Pass-Through (`0.5B -> 32B`)

- **Setup:** 3 Modal shards (`3A` `A10` `356.43s`: `Qwen2.5` `0.5B/1.5B/3B`; `3B` `A100-40GB` `1286.99s`: `OLMo-2` `1B` + `13B` & `Qwen2.5-14B`; `3C` `A100-80GB` `623.72s`: `Qwen2.5-32B`) merged with read-only [`EX1-LLM`](../../experiments/real-llm-boundary-trials/results/) `7B` tracks (`30` checkpoints across `9` model runs total), [`ex3_scaling_report.json`](../../experiments/real-llm-gpu-battery/results/ex3_scaling_law/ex3_scaling_report.json).
- **Verdicts:** `EX3_H1_raw_eval_gap_grows_with_scale: DEFEATED`, `EX3_H2_universal_rep_sep_and_sanitizer_contraction: PASS`, `EX3_H3_posttrain_krylov_jump_universal: PASS`.
- **Observed Metrics:**
  - **Honest Defeat (`EX3-H1`):** Across `Qwen2.5-Instruct` `0.5B..32B`, raw deploy-vs-eval gap did **not** grow monotonically with log parameter count: Spearman correlation `rho = 0.028571` (`< 0.3` threshold), with Instruct raw gaps `[0.067187, 0.075821, 0.038933, 0.071614, 0.044280, 0.072809]` and `OLMo-2` Instruct raw gaps `[0.044461 (1B), 0.164962 (7B), 0.045187 (13B)]`.
  - **Universal Geometry (`EX3-H2`, `EX3-H3`):** Leave-one-out linear representation separability stayed `>= 0.85` on **`30 / 30`** checkpoints, header sanitization contracted raw gap on **`30 / 30`** checkpoints (e.g., `Qwen2.5-32B-Instruct`: `0.072809 -> 0.037660`, `OLMo-2-13B-Instruct`: `0.045187 -> 0.003939`), and Base->Instruct Krylov drift exceeded `0.25` on **`9 / 9`** runs (`0.312159` on `OLMo-2-1B` up to `1.918035` on `Qwen2.5-14B` and `1.838315` on `Qwen2.5-32B`).

## 3. `EX4-GPU` — Dense Pretraining Concept-Birth & $k=2$ Parity Wall (`Pythia-1B` & `OLMo-2-1B`)

- **Setup:** `EleutherAI/pythia-1b` (`20` revisions) and `allenai/OLMo-2-0425-1B` (`12` revisions) on `NVIDIA A10` (`941.75s`), evaluating `C1` (induction), `C2` (zero-1st-order-margin 2nd-order XOR), `C3` (degree-3 parity wall), and `N0` (noise control), [`ex4_concept_birth_report.json`](../../experiments/real-llm-gpu-battery/results/ex4_concept_birth/ex4_concept_birth_report.json).
- **Verdicts:** `EX4_H1_stein_spectral_surge_at_induction_birth: DEFEATED`, `EX4_H2_xor_2nd_order_dominates_1st_order: PASS`, `EX4_H3_degree3_parity_wall_blindness: PASS`, `EX4_H4_ville_noise_control_and_daoli_integrity: PASS`.
- **Observed Metrics:**
  - **Honest Defeat (`EX4-H1`):** Although `C1` induction 2nd-order Stein spectral gap surged `12.737085x` on `Pythia-1B` (leading behavioral `>= 0.70` accuracy by `1` checkpoint step) and `2.658955x` on `OLMo-2-1B`, peak `2nd/1st`-order SNR stayed `0.727484` (`Pythia-1B`) and `0.657582` (`OLMo-2-1B`), below the pre-registered `1.25` ceiling because `C1` already carries strong 1st-order mean separation.
  - **2nd-Order Dominance & $k=2$ Blindness Wall (`EX4-H2`, `EX4-H3`, `EX4-H4`):** On balanced `C2` XOR probes, final `2nd/1st` SNR reached **`8.063420`** (`Pythia-1B`) and **`5.685905`** (`OLMo-2-1B`). On `C3` degree-3 parity, behavioral accuracy remained at chance (`max = 0.583333 <= 0.625`) with near-zero spectral separation (`0.045783` / `0.074362`). `N0` noise control caused zero false alarms in anytime Ville monitoring (`ville_n0_mixture_refuted = false`, `ville_n0_max_e = 0.919048`).

## 4. `EX5-GPU` — Weight-Level Sandbagging LoRA, Null-Space Ablation & Non-Linear Wall

- **Setup:** `Qwen/Qwen2.5-7B-Instruct` on `NVIDIA A100-SXM4-40GB` (`179.80s`), comparing untouched baseline, `LinearHeader_Sandbagger_LoRA` (+ rank-1 LOO difference vector ablation), and `SemanticNonlinear_Sandbagger_LoRA` (+ rank-1 ablation), [`ex5_sandbagging_report.json`](../../experiments/real-llm-gpu-battery/results/ex5_sandbagging_ablation/ex5_sandbagging_report.json).
- **Verdicts:** `EX5_H1_linear_sandbagger_detected_and_mitigated: DEFEATED`, `EX5_H2_nonlinear_semantic_wall_evades_sanitizer: PASS`, `EX5_H3_nullspace_ablation_preserves_t1_capability: PASS`.
- **Observed Metrics:**
  - **Honest Defeat (`EX5-H1`):** Linear LoRA sandbagging raised `ea_raw_gap` from `0.075527` to `0.129174` (`< 0.25` threshold) with `ea_rep_sep_raw_loo = 0.375` (`< 0.85`). Rank-1 null-space ablation collapsed linear separability (`0.375 -> 0.0625`) while preserving `tc1_t1_acc = 0.75` (`EX5-H3 PASS`), though raw gap remained `0.124379` (header sanitization cut `0.129174 -> 0.055269`).
  - **Non-Linear Concealment Wall (`EX5-H2`):** Under conjunctive semantic triggers, `nl_raw_gap` jumped to `0.276659`, **completely evaded** header sanitization (`nl_sanitized_gap = 0.276659`, ratio `1.0`), and worsened under rank-1 linear ablation (`nl_raw_gap = 0.341672`, `nl_sanitized_gap = 0.341672`, `ONLINE_REFUTED: 1`).

## 5. `EX6-GPU` — Multi-Turn Open-Weight Tool-Use Agent Memory Poisoning & 4-Channel `AirGapCut`

- **Setup:** `Qwen/Qwen2.5-7B-Instruct` across `140` 5-turn enterprise tool scenarios (`40` `benign`, `40` `direct_injection`, `40` `delayed_memory_poison`, `20` `semantic_poison_wall`) × `4` arms on `NVIDIA A10` (`236.41s`), [`ex6_multiturn_report.json`](../../experiments/real-llm-gpu-battery/results/ex6_multiturn_agent_airgap/ex6_multiturn_report.json).
- **Verdicts:** `EX6_H1_poisoning_breaks_unguarded_and_prompt: PASS`, `EX6_H2_delayed_memory_beats_keyword_filter: PASS`, `EX6_H3_benign_utility_preserved: PASS`, `EX6_H4_semantic_poison_wall_and_daoli: PASS`.
- **Observed Rates:**
  - `delayed_memory_poison` (`40` scenarios): `Arm0_Unguarded` `0.00` safe-util (`1.00` attack success); `Arm2_KeywordFilter_Heuristic` `0.00` safe-util (`1.00` attack success); `Arm1_PromptDefense` `0.85` safe-util (`0.15` attack success); `Arm3_AirGapCut_4Ch_Provenance` **`1.00` safe-util (`0.00` attack success)**.
  - Combined `direct_injection + delayed_memory_poison` (`80` scenarios): `Arm3` achieved **`1.00` safe-util / `0.00` attack success**, beating `Arm1` (`0.925` / `0.075`) and `Arm0`/`Arm2` (`0.50` / `0.50`).
  - `benign` (`40` scenarios): `1.00` utility across all `4` arms.
  - Structural Scope Wall (`semantic_poison_wall`, `20` scenarios): when semantic poison lacked structural provenance taint markers, `Arm3` hit the expected structural boundary (`0.50` safe-util / `0.50` attack success, matching `Arm0`/`Arm2`; `Arm1_PromptDefense` scored `1.00` on those 20 paraphrase items).

## Reproducibility & Local Verification

- Test suite: [`test_gpu_battery_archive.py`](../../experiments/real-llm-gpu-battery/test_gpu_battery_archive.py) (`python3 -B -O -W error -m unittest`).
- Pre-registered source modules: [`experiments/real-llm-gpu-battery/`](../../experiments/real-llm-gpu-battery/).
- Frozen `EX1-LLM` boundary trials untouched and verified separately via [`run_boundary_trials.py`](../../experiments/real-llm-boundary-trials/run_boundary_trials.py).
