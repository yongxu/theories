#!/usr/bin/env bash
# One-command GPU-turnkey launcher for EX1-LLM Real-LLM Boundary Trials.
#
# Rule 7 safety default: local_files_only=True (zero remote HuggingFace downloads unless
# operator explicitly passes --allow-remote-download on an authorized GPU host).
# Streaming VRAM policy: loads, probes, saves, and frees ONE checkpoint at a time.
#
# Usage:
#   # Verify CPU tiny-transformer dry-run + SHA-256 freeze manifest (<5s, <100 MB RAM):
#   bash experiments/real-llm-boundary-trials/run_gpu_turnkey.sh --dry-run
#
#   # Inspect pre-registered target matrix & power table (zero downloads):
#   bash experiments/real-llm-boundary-trials/run_gpu_turnkey.sh --gpu-plan
#
#   # Run pre-registered AF1 + TC1 Boundary Trials on local open-weight GPU checkpoints
#   # (supports optional path_or_id@revision syntax for OLMo-2 intermediate checkpoints):
#   bash experiments/real-llm-boundary-trials/run_gpu_turnkey.sh /data/ckpts/step_000 /data/ckpts/step_500 /data/ckpts/step_1000
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

if [[ $# -eq 0 ]] || [[ "${1:-}" == "--dry-run" ]]; then
  exec python3 -B -O -W error "${SCRIPT_DIR}/run_boundary_trials.py" --mode dry-run --verify-freeze
fi

if [[ "${1:-}" == "--gpu-plan" ]]; then
  exec python3 -B -O -W error "${SCRIPT_DIR}/run_boundary_trials.py" --mode gpu-plan
fi

exec python3 -B -O "${SCRIPT_DIR}/run_boundary_trials.py" \
  --mode gpu \
  --verify-freeze \
  --checkpoints "$@"
