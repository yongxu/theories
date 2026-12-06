# Stage 1: Grokking (`DL-08`) × Orthogonal Rule Shift × Residual Pass-Through (`TC1`)

Pre-registered local PyTorch CPU study (`TC1-STAGE1-GROK-PT-v1`, `torch.set_num_threads(2)`, `-B -O` safe) testing whether weight-decay-driven grokking on modular addition $(a+b) \bmod 19$ severs causal pass-through (`贯`) of an orthogonal channel $c$, and whether Split-Residual Gated Recruitment (`Arm3`) preserves both $T_1$ retention (`AnchorPullback`) and $T_2 = (a+c) \bmod 19$ emergence after shift.

## Reproduction

1. **Pure-stdlib verification & `tools/daoli.py` re-audit (no PyTorch required):**
   *(Note: [`export_trace_audit.py`](export_trace_audit.py) is a post-freeze audit adapter normalizing `bet_fraction = round(lambda_eff * mu0, 8)` inside `results/trace_ville_audit.json` to match `trajectory_audit.run_bounded_mean_bet` without altering any SHA-256 frozen file.)*
   ```bash
   python3 -B -O -m unittest discover -s experiments/grokking-passthrough-lab -p "test_*.py" -v
   python3 -B -O experiments/grokking-passthrough-lab/audit_with_daoli.py
   ```
2. **Full PyTorch CPU re-execution (`torch.set_num_threads(2)`):**
   ```bash
   CONDA_PY="${CONDA_PY:-python3}"
   "$CONDA_PY" -B -O experiments/grokking-passthrough-lab/run_grokking_lab.py heldout
   ```
