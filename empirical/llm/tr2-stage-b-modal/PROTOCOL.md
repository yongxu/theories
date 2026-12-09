# `TR2 Stage B` Modal CUDA Execution (`FREEZE-7` Checkpoints, Plans, & Rules Untouched)

> **Authorization:** Ren's 2026-12-09 authorization ([`2026-12-09-wave0-wave1-real-world-experiments-authorization.md`](../../sources/15-codex-theory-conversations/2026-12-09-wave0-wave1-real-world-experiments-authorization.md))  
> **Upstream Frozen Spec:** [`experiments/formations-that-read/FREEZE-7.md`](../formations-that-read/FREEZE-7.md) & [`open/FROZEN.sha256`](../formations-that-read/open/FROZEN.sha256) (unmodified)  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

## Execution Contract

1. Mounts `experiments/formations-that-read/open/` and `experiments/formations-that-read/tr2.py` / `tr2.json` read-only inside Modal `debian_slim` (`python 3.11`) with the **exact pinned package versions** from [`open/MODELS.json`](../formations-that-read/open/MODELS.json):
   - `torch==2.9.0`, `transformers==4.57.1`, `tokenizers==0.22.1`, `safetensors==0.6.2`, `numpy==2.3.4`, `huggingface-hub==0.36.0`, `jinja2==3.1.6`, `markupsafe==3.0.3`.
2. Verifies every file SHA-256 against `open/FROZEN.sha256` inside the remote container before any checkpoint download or GPU pass.
3. Downloads the 4 pinned Apache-2.0 checkpoints (`qwen-base`, `qwen-tuned`, `olmo-base`, `olmo-tuned`) at their exact Hugging Face `revision` into shared Modal Volume `theories-wave1-hf-cache`, checking every listed file's size and SHA-256 / git-blob hash.
4. Loads each model in `torch.bfloat16`, `attn_implementation="eager"`, `torch.use_deterministic_algorithms(True)` (`CUBLAS_WORKSPACE_CONFIG=:4096:8`) on `NVIDIA A100-40GB` (`cuda`), and verifies `layers`, `hidden`, `class`, `dtype`, and chat-template SHA-256 against `MODELS.json`.
5. Executes `smoke` (52 passes), `pilot` (800 passes), `main` (9,600 passes across 1,600 contents × 6 arms, preserving 400 × 6 float32 hidden states in container `/tmp/states/`), and `recognition` (2,000 passes) via untouched `tr2_plan.py` and `tr2_pass.py`.
6. Evaluates each checkpoint inside the container using untouched `tr2_rule.read_checkpoint`, returning exact readout metrics, forbidden-case counts, probe accuracies, McNemar tests, and timing/USD telemetry.
7. Audits the returned checkpoint readout ledger via `tools/daoli.py audit-trajectory --json`.
