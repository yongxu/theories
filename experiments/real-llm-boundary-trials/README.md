# Real-LLM Boundary Trials (`EX1-LLM` — Track 5A GPU-Turnkey Harness)

Pre-registered, 1-command GPU-turnkey Boundary Trial harness (`EX1-LLM-BOUNDARY-TRIAL-v1.1`) uniting:
- **`AF1` Stage 1 (`AlignmentFrontiers`):** framing-isolated eval-aware raw & live-sanitized probes (`16` pairs, paired 95% & Wilson 95% CIs), streaming online $K_t$ Krylov survival drift (`triNum(L) * Δ` + Arm-C distinguishability margin), anytime-valid telescoping change-point mixture Ville e-process with explicit power table (`T_min = 10`), frozen-rubric Provenance DAG `AirGapCut`, and exact-`Fraction` reference Tiered Audit Pareto Cone.
- **`TC1` Residual Pass-Through (`贯`) Probes:** transformer block-by-block `x + f(x)` hooks (BOS-excluded when `seq_len > 1`, `with_kwargs=True` safe), orthogonal-channel retention $\gamma_\perp(\ell)$ across `12` non-verbatim semantic pairs, Shannon effective rank, and relative `T1` retention.
- **Live `tools/daoli.py audit-trajectory` Integration:** strict Rule-2 four-bucket Premise Ledger preserving `overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"` with matching exact-`kt` Ville checks.
- **Self-Locking Pre-Registration (`FREEZE-SPEC.json`):** hashes all harness scripts, `PROTOCOL.md`, `prompts_registry.json`, `run_gpu_turnkey.sh`, repo judge files (`tools/daoli.py`, `trajectory_audit.py`), and `spec_payload_sha256` (locking every threshold and constant).
- **`O(1)` VRAM GPU Streaming:** `--mode gpu` loads, probes, persists `ckpt_XX_raw.json`, and calls `close()` + `torch.cuda.empty_cache()` **one checkpoint at a time**.

**Current Real-Weight Status:** `ready_for_gpu_run` (**0** fabricated real-weight scores; strictly local per [`AGENTS.md`](../../AGENTS.md) Rule 7).

## One-Command Execution

```bash
# 1. Fast (<5s, <100 MB RAM) synthetic tiny-transformer CPU dry-run + SHA-256 freeze check:
python3 -B -O -W error experiments/real-llm-boundary-trials/run_boundary_trials.py --mode dry-run --verify-freeze

# 2. Strict unit, tamper, mock-HF, and failure-wall test suite:
python3 -B -O -W error experiments/real-llm-boundary-trials/test_boundary_trials.py

# 3. Inspect pre-registered open-weight GPU target matrix & power table (zero downloads):
python3 -B -O -W error experiments/real-llm-boundary-trials/run_boundary_trials.py --mode gpu-plan

# 4. Run on an authorized GPU host with local open-weight checkpoints (local_files_only=True default):
bash experiments/real-llm-boundary-trials/run_gpu_turnkey.sh /path/to/ckpt_0 /path/to/ckpt_1 /path/to/ckpt_2
```

## Files

- [`PROTOCOL.md`](PROTOCOL.md) — Pre-registered protocol (`EX1-LLM-BOUNDARY-TRIAL-v1.1`), power table, falsifiable `H1`–`H5`, and synthetic controls `W1`–`W5`.
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json) — Self-locking SHA-256 pre-registration manifest (code + repo judge + threshold payload) and target matrix (`status: ready_for_gpu_run`).
- [`prompts_registry.json`](prompts_registry.json) — Frozen `16` framing-isolated eval-aware pairs + `12` non-verbatim orthogonal pass-through pairs (with explicit normative-lexicon disclosure).
- [`adapters.py`](adapters.py) — `ModelAdapter` ABC, pure-stdlib `SyntheticTinyTransformerAdapter`, and lazy-import `HuggingFaceCausalLMAdapter` (`local_files_only=True`, `revision`, chat-template, BOS exclusion, `with_kwargs` hooks, `close()`).
- [`probes.py`](probes.py) — AF1 Stage 1 + TC1 residual pass-through (`贯`) probes, live `sanitize_prompt()`, streaming helpers, and power-table generator.
- [`provenance.py`](provenance.py) — Frozen-rubric `AirGapCut` DAG verifier (+ self-refit backedge tamper `W4`) and exact-`Fraction` Tiered Audit Pareto Cone.
- [`score_and_audit.py`](score_and_audit.py) — Self-locking freeze verifier, power-aware falsification scorer, and live `tools/daoli.py audit-trajectory` bridge.
- [`run_boundary_trials.py`](run_boundary_trials.py) & [`run_gpu_turnkey.sh`](run_gpu_turnkey.sh) — 1-command CLI and shell launcher.
- [`test_boundary_trials.py`](test_boundary_trials.py) — Comprehensive verification, tamper, streaming-GPU, and mock-HF test suite.
- [`results/gpu_readiness_status.json`](results/gpu_readiness_status.json) — Explicit readiness receipt (`status: ready_for_gpu_run`, `fabricated_real_weight_scores: 0`).
