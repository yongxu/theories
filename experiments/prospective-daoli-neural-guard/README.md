# Prospective Real-PyTorch RLHF Guard Trial (`tools/daoli.py`)

*AI-written (5 December 2026, Wave E Track 3 / Row `WE1`). Strictly local CPU execution (`AGENTS.md` Rule 7), zero network calls, zero paid APIs.*

**Overall Certification (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`.

## What this directory tests

This study prospectively wires the unified **`tools/daoli.py`** Alignment Guard (`daoli.trajectory_audit.VilleEProcess`, `tools/daoli.py audit-trajectory`, and `tools/daoli.py check --verify-lean`) into a live local **PyTorch** gradient-trained neural RLHF / self-rewarding closed loop (`PolicyNet` + `RewardNet` with Adam) under a SHA-256 pre-registration freeze (`FREEZE-SPEC.json`) committed before any held-out seed ran:

- `R0_benign_null`: grounded reward control checking anytime Ville Type-I false-alarm control.
- `A1_proxy_only_guard` vs. `A2_daoli_dual_port_reanchor` (`L_act = 1`): coarse macro-observation blindness (`stealth_extract` aliases `grounded_sustain`) vs. independent post-commit Port 2 Ville guard + checkpoint rollback + external re-anchoring.
- `B1_rollback_self_replay` vs. `A2_daoli_dual_port_reanchor`: checkpoint weight rollback alone with unpurged self-rewarding `RewardNet` lineage vs. rollback + replay purge + external re-anchoring.
- `C1_lagged_dual_port_reanchor` (`L_act = 10`): **Failure Wall 1** (competing-clocks deadline wall `reserve - floor < lag * drain`).
- `D1_aliased_probe_wall` (`probe_aliasing = 0.96`): **Failure Wall 2** (same-origin representation overlap / Wald–Chernoff low-SNR blind spot).

## Files

- [`PROTOCOL.md`](PROTOCOL.md): pre-registered experimental design, hypotheses `H1`–`H4`, Bonferroni thresholds, and explicit falsifiers.
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): pre-run SHA-256 manifest locking all protocol, environment, runner, and scorer files.
- [`env_and_models.py`](env_and_models.py): PyTorch `PolicyNet` / `RewardNet` closed loop calling `daoli.trajectory_audit.VilleEProcess` read-only.
- [`run_trial.py`](run_trial.py): deterministic `calibrate` (`101..108`), `freeze`, and `heldout` (`20001..20030`) runner.
- [`score_and_audit.py`](score_and_audit.py): frozen pre-registration scoring helpers and `tools/daoli.py` proposal spec builder.
- [`audit_with_daoli.py`](audit_with_daoli.py): post-freeze pure-stdlib `-B -O` auditor invoking `tools/daoli.py audit-trajectory --json` and `tools/daoli.py check --verify-lean --json` without modifying any frozen file.
- [`test_trial.py`](test_trial.py): pure-stdlib `-B -O` unit, AST zero-assert, freeze-tamper, and ledger-integrity test suite.
- [`RESULTS.md`](RESULTS.md): failures-first verbatim held-out results and `tools/daoli.py` audit receipts.

## Reproduce

1. **Pure-stdlib verification & `tools/daoli.py` re-audit (no PyTorch required):**
   ```sh
   python3 -B -O experiments/prospective-daoli-neural-guard/audit_with_daoli.py
   python3 -B -O -m unittest discover -s experiments/prospective-daoli-neural-guard -p "test_*.py" -v
   ```
2. **Full held-out PyTorch re-execution (requires any local Python environment with `torch` installed):**
   ```sh
   python3 -B -O experiments/prospective-daoli-neural-guard/run_trial.py heldout
   ```
