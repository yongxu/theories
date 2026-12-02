# EL1 Pre-Registration Protocol (`evolutionary-liangzhi-lab`)

## 1. Purpose & Rule 2 Boundary
Tests Paper 7 §6 computational hypotheses (`E3` multi-scale evolutionary simulation for `H1` vs. `H2`, and `E4` self-blinding *maya* stress lab) under strict two-commit pre-registration:
- **Commit 1 (Freeze):** Lock `PROTOCOL.md`, `sim_e3.py`, `sim_e4.py`, `run_lab.py`, `tests/test_el1.py`, `README.md`, and `FREEZE-SPEC.json` SHA-256 digests BEFORE running held-out seeds.
- **Commit 2 (Single-Shot Held-Out Run):** Execute `python3 -B -O experiments/evolutionary-liangzhi-lab/run_lab.py --verify-freeze` ONCE on locked held-out cohorts and commit `results.json`, `RESULTS.md`, `trajectory_audit_spec.json`, and `daoli_audit.json` unmodified.

This is a **synthetic computational stress lab** (Stratum 2). It tests mechanism consistency, competitive regime flips, and non-confounded somatic detection against a rate-matched random control; it does NOT substitute for human developmental or neuroimaging experiments (`E1`/`E2`).

## 2. Locked Held-Out Cohorts
- **Experiment E3:** Paired CRN seeds `30001..30060` ($N = 60$), $M = 24$ agents in $G = 4$ groups of $6$, $T = 120$ generations, regimes `R_LOCAL`, `R_SLOW_COUPLED`, `R_HIGH_GATE_COST`, `R_PARASITE_FLOOD`.
- **Experiment E4:** Paired CRN seeds `40001..40060` ($N = 60$), horizon $H = 40$ steps (`~70%` draining shocks with onset in `[6, 18]`, `~30%` benign nulls), arms `SelfBlindingNarrative`, `PassThroughUnblocked`, `RandomAlarmMatched` (matched empirical per-step trigger hazard), `DelayedBlindWall` (lag `12`).

## 3. Pre-Registered Hypotheses & Pass/Fail Gates
### Experiment E3
- **`H-E3-1` (`H1` local Pleistocene baseline):** In `R_LOCAL`, `TribalGated` achieves mean final share $\ge 0.45$ and $\ge$ `OpenResonant`.
- **`H-E3-2` (`H2` cross-scale slow ecological coupling):** In `R_SLOW_COUPLED`, `OpenResonant` achieves strictly higher final share than in `R_LOCAL` (one-sided paired sign test $p < 0.01$), mean final share $> 0.50$, and strictly higher healthy-end reserve rate (`R > 2.0`) than `R_PARASITE_FLOOD`.
- **`H-E3-3` (`H2` boundary-upkeep parsimony):** In `R_HIGH_GATE_COST`, `OpenResonant` beats `TribalGated` (one-sided paired sign test $p < 0.01$) with mean final share $> 0.50$.
- **`H-E3-4` (`NaiveOpen` vulnerability wall):** In `R_PARASITE_FLOOD`, `NaiveOpen` collapses to mean final share $< 0.10$.

### Experiment E4
- **`H-E4-1` (*去蔽* pass-through beats both *maya* & rate-matched random):** `PassThroughUnblocked` has strictly fewer collapses than both `SelfBlindingNarrative` and `RandomAlarmMatched` (one-sided exact McNemar $p < 0.01$ for both), open-loop Youden's $J \ge 0.50$, and `RandomAlarmMatched` $|J| \le 0.15$.
- **`H-E4-2` (Pre-linguistic somatic lead time):** On draining trajectories in `SelfBlindingNarrative` exhibiting a proxy drop, raw somatic exceedance occurs at median lead $\ge 3$ steps before macro proxy drop (one-sided sign test $p < 0.01$).
- **`H-E4-3` (Competing-clocks delay wall):** `DelayedBlindWall` incurs collapse rate $\ge 0.60$ and strictly worse collapse than `PassThroughUnblocked` (McNemar $p < 0.01$).
