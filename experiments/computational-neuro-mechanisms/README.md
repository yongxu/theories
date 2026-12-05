# Computational Neuroscience Mechanisms & Falsification Walls (`N1`–`N4`)

*AI-written (5 December 2026, Phase 3 Empirical Contact). Pure Python 3 stdlib, strictly local CPU (`AGENTS.md` Rule 7), zero network calls, zero paid APIs.*

**Overall Certification (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`.

## What this directory tests

A pre-registered, SHA-256 frozen computational neuroscience boundary trial (`N = 50` held-out seeds `30001..30050`, disjoint from `n = 10` calibration seeds `201..210`) spanning four mechanisms and explicit falsification walls:

- **N1 (`STDP / Hebbian Positive Feedback + Homeostatic Synaptic Scaling`):** compares `N1_unstabilized_stdp` (runaway excitation wall), `N1_overdamped_silence` (frozen silence wall), and `N1_dual_timescale_viable` (fast STDP + slow multiplicative scaling, Turrigiano 2008).
- **N2 (`Basal Ganglia 習-止-観 / STN Conflict Pause + Human Devaluation Wall`):** compares `N2_rat_overtraining_lock`, `N2_impulsive_no_stn_pause`, `N2_stn_pause_viable`, and **`N2_human_deval_falsification_wall`** (2.5× overtraining under flexible human MB-MF arbitration, mirroring **de Wit et al. 2018** where rat-style overtraining lock fails to describe human flexibility).
- **N3 (`Cortical E/I Balance, Branching Ratio & Critical Slowing Down`):** compares `N3_subcritical_dead` ($\sigma = 0.55$), `N3_reverberating_near_critical` ($\sigma = 0.955$, **Wilting & Priesemann 2018**), `N3_strict_critical_sigma1` ($\sigma = 1.00$), and `N3_supercritical_runaway` ($\sigma = 1.12$) on dynamic range, lag-1 autocorrelation / variance (critical slowing down), and finite-reserve survival.
- **N4 (`Hierarchical 3-Level Precision-Weighted Predictive Coding`):** compares `N4_calibrated_precision` vs. `N4_overprecision_delusion_lock` (top-down prior lock ignoring sensory prediction errors) vs. `N4_underprecision_collapse` across an abrupt latent world shift.

## Files

- [`PROTOCOL.md`](PROTOCOL.md): pre-registered experimental design, equations, hypotheses `H1`–`H6`, Bonferroni thresholds, and explicit falsifiers.
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): pre-run SHA-256 manifest locking `PROTOCOL.md`, `neuro_models.py`, `run_trial.py`, and `score_and_audit.py`.
- [`neuro_models.py`](neuro_models.py): pure-stdlib implementations of all 14 arms (`N1`–`N4`).
- [`run_trial.py`](run_trial.py): deterministic `calibrate` (`201..210`), `freeze`, and `heldout` (`30001..30050`) runner.
- [`score_and_audit.py`](score_and_audit.py): frozen scorer computing exact paired one-sided binomial sign tests, Wilson 95% CIs, and invoking `tools/daoli.py`.
- [`audit_with_daoli.py`](audit_with_daoli.py): post-freeze `-B -O` auditor calling `tools/daoli.py audit-trajectory --json` and `tools/daoli.py check --verify-lean --json`.
- [`test_trial.py`](test_trial.py): pure-stdlib `-B -O` unit, AST zero-assert, freeze-tamper, and ledger-integrity tests.
- [`RESULTS.md`](RESULTS.md): failures-first verbatim held-out results and `tools/daoli.py` audit receipts.

## Reproduce

```sh
python3 -B -O experiments/computational-neuro-mechanisms/audit_with_daoli.py
python3 -B -O -m unittest discover -s experiments/computational-neuro-mechanisms -p "test_*.py" -v
```
