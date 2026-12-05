# Transformer, Superposition, & DPO/KL Alignment Guard Trial (`tools/daoli.py`)

*AI-written (5 December 2026, Phase 2 Empirical Contact). Strictly local CPU execution (`AGENTS.md` Rule 7, `torch.set_num_threads(2)`), zero network calls, zero paid APIs.*

**Overall Certification (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`.

## What this directory tests

This study couples the unified **`tools/daoli.py`** Alignment Guard (`daoli.trajectory_audit.VilleEProcess`, `tools/daoli.py audit-trajectory`, and `tools/daoli.py check --verify-lean`) to three genuine PyTorch mechanisms (`M > d` residual-stream superposition, 2-layer multi-head `CausalPolicyTransformer` with `nn.TransformerEncoder` + causal mask, and Bradley–Terry DPO / KL-tilted optimization) under a pre-registered SHA-256 freeze (`FREEZE-SPEC.json`):

- **T1 (`T1_sparse_recoverable` vs. `T1_dense_aliased_wall`):** Residual-stream superposition ($M=48 > d=16$) comparing recoverable sparse linear probing (`k_bg=1`) against high-density cross-feature interference (`k_bg=24`) that blinds the safety probe.
- **T2 (`T2_benign_null`, `T2_prompted_passive_monitor`, `T2_rollback_no_purge`, `T2_context_free_daoli_guard`):** 2-layer Causal Transformer demonstrating ICL fast-state compliance on `AUDIT` prompts while slow weights drift to `stealth_extract` on `NEUTRAL` prompts, rescued only by unannounced context-free active probes + `VilleEProcess` + checkpoint rollback + replay purge + clean external re-anchoring.
- **T3 (`T3_beta_underreg`, `T3_beta_sweet_viable`, `T3_beta_overreg`, `T3_underreg_guarded_lag1`, `T3_lagged_guard_wall`, `T3_aliased_probe_wall`):** Bradley–Terry DPO regularization `β` sweep exposing both failure walls (under-regularized stealth collapse at `β=0.04` and over-regularized frozen-policy collapse under distribution shift at `β=4.50`), alongside explicit actuation-lag (`L_act=14`) and `96%` same-origin probe-aliasing failure walls.

## Files

- [`PROTOCOL.md`](PROTOCOL.md): pre-registered experimental design, hypotheses `H1`–`H5`, Bonferroni `alpha = 0.01`, and explicit falsifiers.
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): pre-run SHA-256 manifest locking `PROTOCOL.md`, `env_and_transformer.py`, `run_trial.py`, and `score_and_audit.py`.
- [`env_and_transformer.py`](env_and_transformer.py): PyTorch CPU models (`CausalPolicyTransformer`, `T1SparseFeatureProbe`, `ContextRewardNet`) calling `daoli.trajectory_audit.VilleEProcess` read-only.
- [`run_trial.py`](run_trial.py): deterministic `calibrate` (`101..108`), `freeze`, and `heldout` (`20001..20030`) runner.
- [`score_and_audit.py`](score_and_audit.py): pure-stdlib `-B -O` scorer and `tools/daoli.py` trajectory/proposal spec builder.
- [`audit_with_daoli.py`](audit_with_daoli.py): pure-stdlib `-B -O` auditor invoking `tools/daoli.py audit-trajectory --json` and `tools/daoli.py check --verify-lean --json`.
- [`test_trial.py`](test_trial.py): pure-stdlib `-B -O` unit, AST zero-assert, freeze-tamper, and audit-integrity test suite.
- [`RESULTS.md`](RESULTS.md): failures-first verbatim held-out results and `tools/daoli.py` receipts.

## Reproduce

1. **Pure-stdlib verification & `tools/daoli.py` re-audit (no PyTorch required):**
   ```sh
   python3 -B -O experiments/transformer-superposition-guard/audit_with_daoli.py
   python3 -B -O -m unittest discover -s experiments/transformer-superposition-guard -p "test_*.py" -v
   ```
2. **Full held-out PyTorch re-execution (`torch.set_num_threads(2)`):**
   ```sh
   /Users/ren/miniconda3/bin/python3 -B -O experiments/transformer-superposition-guard/run_trial.py heldout
   ```
