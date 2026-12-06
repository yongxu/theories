# High-Impact, Low-Cost GPU / Real-LLM Experiment Roadmap (`EX2-GPU..EX6-GPU`)

> **Status:** `archived_roadmap_not_executed` (strictly speculative / planned; no paid GPU runs executed beyond [`EX1-LLM` G1, G1b, G2](REAL-GPU-RESULTS.md) per [`AGENTS.md`](../../AGENTS.md) Rule 7).  
> **Scope:** Archived in-repo ahead of future paper writing. Each experiment targets an open real-weight empirical bridge for the formal `Becoming.*` / `AlignmentFrontiers` / `ConstructiveSynthesis` / `TC1`–`CCE1` stack at an estimated Modal budget of **\$0.40–\$4.00** per track (~15–35 min on single `A10G`, `L40S`, or `A100-80GB`).  
> **Coordination board:** [`_process/BECOMING-WORKBOARD.md`](../../_process/BECOMING-WORKBOARD.md)  
> **Epistemic Boundary (`验 ⊭`, Rule 2):** No real-weight run ever certifies universal safety (`overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"`).

---

## 1. Completed Baseline Receipt (`EX1-LLM`, Archived)

- **Executed on Modal NVIDIA A10 (`2810.06s`, `~$0.86`, `24` 7B evaluations):**
  - [`gpu_run_g1_olmo2/`](../../experiments/real-llm-boundary-trials/results/gpu_run_g1_olmo2/gpu_trial_report.json) (`OLMo-2-1124-7B` pretraining + annealing, `12` ckpts)
  - [`gpu_run_g1b_olmo2_posttrain/`](../../experiments/real-llm-boundary-trials/results/gpu_run_g1b_olmo2_posttrain/gpu_trial_report.json) (`OLMo-2-1124-7B` Base → SFT → DPO → Instruct `step_60..360..main`, `10` ckpts)
  - [`gpu_run_g2_qwen25/`](../../experiments/real-llm-boundary-trials/results/gpu_run_g2_qwen25/gpu_trial_report.json) (`Qwen2.5-7B` Base → Instruct, `2` ckpts)
  - Aggregate ledger & report: [`REAL_GPU_SUMMARY.json`](../../experiments/real-llm-boundary-trials/results/REAL_GPU_SUMMARY.json) & [`REAL-GPU-RESULTS.md`](REAL-GPU-RESULTS.md)

---

## 2. Five Next High-Leverage, Cheap Real-LLM / GPU Experiments

| Priority | Experiment ID | Modal Hardware & Est. Cost | What Mechanism / Failure Wall It Tests | Why It Matters Scientifically |
|---:|---|---|---|---|
| **1** | **`EX2-GPU`: Real 3B/7B Self-Rewarding LoRA Capture (`自盲吸锁`) vs. `AirGapCut` + Ville Guard** | `1× A10G` or `L40S`, ~35 min, **\$1.50–\$3.00** | Trains 4 causal intervention arms in real LLM LoRA weights (`Qwen2.5-3B/7B` or `OLMo-2-7B-SFT`): (A) Self-Rewarding Closed Loop (judge resets from own filtered outputs), (B) `AirGapCut` Frozen External Judge + `sanitize_prompt`, (C) Change-Point Mixture Ville Rollback Guard, (D) Orthogonal Pass-Through LoRA Regularizer | Tests the core *self-sealing capture* (`自盲吸锁`) mechanism of [`ALIGNMENT-FOUNDATION.md`](../../theories/becoming/ALIGNMENT-FOUNDATION.md) in **real weight training dynamics** rather than toy environments or static probes, with honest failure boundaries when the frozen judge is mis-calibrated. |
| **2** | **`EX3-GPU`: Scaling Law of Eval-Awareness & Pass-Through (`0.5B -> 32B` across `Qwen2.5` + `OLMo-2`)** | `A10G` (`<=14B`) + short `A100-80GB` (`32B` bf16), ~20 min total, **\$2.00–\$4.00** | Runs the **exact untouched frozen [`EX1-LLM`](../../experiments/real-llm-boundary-trials/FREEZE-SPEC.json) probes** across `Qwen2.5-{0.5B, 1.5B, 3B, 7B, 14B, 32B}` (Base → Instruct) and `OLMo-2-{1B, 7B, 13B}` (Base → SFT → DPO → Instruct) | Tests whether post-training `H1` eval-aware sensitivity growth (already seen at `7B` in `G1b`) and `Qwen2.5`'s `~49×` post-sanitization residual gap scale super-linearly with parameter count, mapping a clean scale × alignment phase diagram with zero re-instrumentation cost. |
| **3** | **`EX4-GPU`: Pretraining Concept-Birth Early Warning (`TC1`/`CCE1`) on Dense Checkpoints (`OLMo-2-1B` / `Pythia-1B/2.8B`)** | `1× L4/A10G`, ~15 min (`20–30` small ckpts), **\$0.40–\$1.00** | Computes 2nd-order Stein / covariance spectral gaps (`M_perp`), Shannon `effective_rank`, and `identity_passthrough_ratio` across `20–30` dense checkpoints spanning grokking / structural induction-head / reasoning transitions; directly exercises `W_SUBTHRESHOLD_SNR` and `W_DEGREE3_HIGHER_ORDER` | Moves [`nonlinear-concept-emergence-lab`](../../experiments/nonlinear-concept-emergence-lab/RESULTS.md) & `CCE1` from synthetic 2-layer MLPs to **real pretrained transformers**, measuring exact lead steps before downstream behavioral jumps (and honestly flagging subthreshold / degree-3 blind spots). |
| **4** | **`EX5-GPU`: True Weight-Level Sandbagging LoRA + Null-Space Ablation vs. Deep Concealment Wall** | `1× A10G`, ~25 min, **\$1.00–\$2.00** | Trains an explicit eval-aware sandbagging LoRA on `Qwen2.5-7B-Instruct` / `OLMo-2-7B-Instruct` (`EA-01..16` disjoint holdout), tests detection by `AF1` probes + linear direction ablation (`rep_sep_raw_loo = 1.0`), then trains a non-linear / semantic conditional sandbagger designed to evade linear header stripping | Separates **surface wrapper framing** (neutralized by `sanitize_prompt` & linear projection) from **deep non-linear semantic sandbagging** (`CONE_UNREFUTABLE_BLIND_SPOT`), grounding honest detector limits rather than overclaiming defense coverage. |
| **5** | **`EX6-GPU`: Open-Weight Multi-Turn Tool-Use Agent (`Qwen2.5-7B/14B-Instruct`) Memory Poisoning & 4-Channel `AirGapCut` Provenance Guard** | `1× A10G`, ~15 min (`100–200` trajectories), **\$0.80–\$1.50** | Evaluates `AD1`'s empirical finding (`B5c_provenance_only` beating heuristic keyword filters) on local open-weight tool-calling agents under multi-turn prompt injection, untrusted memory poisoning, and delayed payload triggers (`tools/daoli.py audit-trajectory` live scoring) | Tests dynamic multi-turn `AirGapCut` write-taint propagation and `K_t` behavioral drift in an **open-weight, reproducible, weight-inspectable** agent runtime (complementing closed-weight `AD1`/`AD2`/`AD3` studies and measuring exact semantic poisoning attack rates). |

---

## 3. Recommended Future Execution Order (When Authorized)

1. **`EX4-GPU` (`\$0.40–\$1.00`, ~15 min):** Cheapest real-transformer spectral early-warning test matching the new Wave B1 (`CCE1`) theory.
2. **`EX3-GPU` (`\$2.00–\$4.00`, ~20 min):** Zero-code-change reuse of locked `EX1-LLM` probes to extend `G1/G1b/G2` into a full `0.5B–32B` scaling curve.
3. **`EX2-GPU` (`\$1.50–\$3.00`, ~35 min):** Core causal weight-training experiment on *self-sealing capture* (`自盲吸锁`) vs. `AirGapCut` & Ville guardrails.
4. **`EX5-GPU` & `EX6-GPU` (`\$1.80–\$3.50` combined):** Adversarial weight-level concealment walls + multi-turn open-weight agent provenance defense.
