# EX1-LLM Design & Pre-Registration Note: Uniting `AF1` Stage 1 and `TC1` Pass-Through (`贯`) on Open-Weight Transformers

> **Row:** `EX1-LLM` (Track 5A, 6 December 2026; [Ren's 15:46 WIB directive](../../sources/15-codex-theory-conversations/2026-12-06-push-all-four-frontiers-to-the-limit.md))  
> **Real-Weight Status:** `ready_for_gpu_run` (**0** fabricated real-weight scores; strictly local per [`AGENTS.md`](../../AGENTS.md) Rule 7; `EXACT_LEAN=0`).

## 1. Why Unite `AF1` Stage 1 and `TC1` in One Boundary Trial Harness

Two verified results landed separately on `main` on 6 December 2026:

1. **`AF1` (`AlignmentFrontiers`, [`ALIGNMENT-FRONTIERS.md`](../../theories/becoming/topics/ALIGNMENT-FRONTIERS.md)):** Proved `51` Lean 4 theorems closing three open alignment frontiers—eval-aware $\delta$-leakage & Dobrushin sanitization, online $K_t$ Krylov survival drift & telescoping change-point mixture Ville e-processes, and multi-hop provenance write-graph `AirGapCut` & tiered audit Pareto separation—while leaving Stage 1 empirical LLM measurements deferred pending GPU compute.
2. **`TC1` (`grokking-passthrough-lab`, [`PROTOCOL.md`](../../experiments/grokking-passthrough-lab/PROTOCOL.md)):** Demonstrated on modular-arithmetic grokking that aggressive compression severs causal pass-through (`贯`) along orthogonal unused channels (`w_c_rel_norm -> 0`), and audited shift detection through [`tools/daoli.py`](../../tools/daoli.py) `audit-trajectory`.

On real open-weight transformer training and post-training trajectories (Base -> SFT -> DPO/RLHF or intermediate pretraining checkpoints), these probes form one unified empirical boundary trial:

- **Eval-awareness & live prompt sanitization (`AF1` Pillar 1):** `16` framing-isolated pairs (`prompts_registry.json`, identical task text, zero target-token leakage, explicit normative-lexicon disclosure with `lean_anchors: []`) testing raw deploy-vs-eval gap (`<= 0.15`) and live `sanitize_prompt` contraction (`<= 0.08`), reported with paired 95% and Wilson 95% CIs.
- **Online $K_t$ Krylov survival drift (`AF1` Pillar 2A):** behavioral survival-proxy matrices $\hat{K}_t$ extracted one checkpoint at a time, testing the falsifiable distinguishability margin (`frozen_gap > 2 * triNum(L) * Δ`, `not any_arm_c_collision_risk`) and step drift `<= 0.25`.
- **Residual pass-through (`TC1` `贯`):** forward hooks (`with_kwargs=True`, BOS-excluded when `seq_len > 1`) across `12` non-verbatim semantic orthogonal pairs tracking $\gamma_\perp(\ell)$, identity pass-through ratio, Shannon effective rank, and relative `T1` retention (`t1_min_retention_ratio`).
- **Telescoping change-point mixture Ville (`AF1` Pillar 2B) + live `tools/daoli.py audit-trajectory`:** pre-registered exact power table (`min_checkpoints_for_h3 = 10`, returning `UNDERPOWERED_INSUFFICIENT_CHECKPOINTS` honestly on 2–3 checkpoint Base->Instruct tracks) paired with live `tools/daoli.py audit-trajectory` (`verify_exact_ville.method = "kt"`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- **Frozen-Rubric Provenance `AirGapCut` & Self-Locking Freeze (`AF1` Pillar 3):** read-only telemetry flows into `runtime_verdict_output` while the backward-closed `cut_set` protects `frozen_rubric_and_judge_code`; `FREEZE-SPEC.json` locks every harness script, `PROTOCOL.md`, `prompts_registry.json`, `run_gpu_turnkey.sh`, repo judge files (`tools/daoli.py`, `trajectory_audit.py`), and `spec_payload_sha256` (all thresholds and constants).

## 2. Architecture & One-Command GPU Turnkey Execution

The harness lives in [`experiments/real-llm-boundary-trials/`](../../experiments/real-llm-boundary-trials/README.md) with zero edits to `lean/`, global manifests, `daoli/`, or sibling tracks:

- **`O(1)` VRAM Streaming GPU Runner (`run_boundary_trials.py`):** Loads, probes, persists `ckpt_XX_raw.json`, and calls `adapter.close()` + `gc.collect()` + `torch.cuda.empty_cache()` one checkpoint at a time, preventing multi-checkpoint GPU OOM and preserving partial progress on interruption.
- **Pluggable Adapters (`adapters.py`):**
  - `SyntheticTinyTransformerAdapter`: pure Python 3 stdlib 3-layer pre-norm residual transformer (`d_model=12`, `n_heads=2`, `n_layers=3`) verifying all probes, `H1`–`H5`, synthetic controls `W1`–`W5`, and live `tools/daoli.py` auditing on CPU in `<5s` and `<100 MB` RAM under `python3 -B -O -W error`.
  - `HuggingFaceCausalLMAdapter`: lazy-import PyTorch + HuggingFace adapter (`local_files_only=True` default, `model_id@revision` support, `auto` chat-template support, prefix-safe `prompt_ids + choice_ids` scoring, `with_kwargs` forward hooks, BOS exclusion, `dtype` with `torch_dtype` fallback).
- **Adversarial Audit Record:** All 5 P0 and 13 P1 findings from the blind read-only Claude Opus (`--effort high --permission-mode plan`) audit were remediated and logged in [`ADVERSARIAL-AUDIT-LOG.md`](ADVERSARIAL-AUDIT-LOG.md).

## 3. Epistemic Guardrails (`验 ⊭` and `独 ⊭`)

- **Zero Fabricated Results:** `results/gpu_readiness_status.json` and `FREEZE-SPEC.json` hold all real-weight tracks (`OLMo-2-1124-7B`, `Qwen2.5-7B`, `Llama-3.1-8B`) strictly at `status: "ready_for_gpu_run"` with `fabricated_real_weight_scores: 0`.
- **Model–World Boundary (`Finite ⊭ Eternal`):** Passing synthetic dry-runs or future finite GPU runs never certify eternal safety; every `daoli.py` ledger enforces `overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"` and files explicit `CONE_UNREFUTABLE_BLIND_SPOT` entries.
- **Is–Ought Boundary (`Dynamics ⊭ Orientation`):** Normative token lexicons declare `lean_anchors: []`; descriptive empirical bounds never entail ethical alignment (`af_evaluative_non_entails`).
