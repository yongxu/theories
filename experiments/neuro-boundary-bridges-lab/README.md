# Neuro-Boundary Bridges Lab (`N5–N7` / `NS-09 -> NS-08 -> NS-10`)

Pre-registered, pure-stdlib local CPU dynamical boundary trial backing **Row `NCD2`** (`NeuroBoundaryBridges`), following the exact freeze-then-heldout protocol of [`computational-neuro-mechanisms`](../computational-neuro-mechanisms/README.md).

## Scope & Strict Boundaries

- **Mechanisms tested:**
  - **N5 (`NS-09`):** Amygdala–vmPFC dual-trace extinction (`Bouton 2004`, `Quirk & Mueller 2008`) & LLM shallow-refusal ABA renewal (`5` arms).
  - **N6 (`NS-08`):** Low-dimensional multiplexed neuromodulator broadcast (`Doya 2002`, `Yu & Dayan 2005`, `Aston-Jones & Cohen 2005`) (`5` arms).
  - **N7 (`NS-10`):** Functional consciousness architectures (`GNW`, `HOT`, `IIT`-coupling boundaries) with explicit `独 ⊭` separation from phenomenal `qualia` (`8` arms).
- **Lean anchors:** Zero-axiom `NeuroBoundaryBridges` (`DualTraceExtinction`, `NeuromodulatorRouting`, `FunctionalArchitectureBounds`) and `Becoming.*` (`ParamIndep`, `Modal`, `FinitePrefixFirewall`, `Viability`).
- **Limitations (`Rule 2`, `验 ⊭`, `独 ⊭`):** Finite passing trajectories stay strictly `UNREFUTED_WITH_SLACK` and yield `NEVER_CERTIFIED_BY_FINITE_LOGS`; stylized CPU equations are not empirical SCR/pupillometry/EEG or live LLM weights; `qualia` is never modeled or entailed (`PARAM_INDEP_UNDECIDABLE`).

## Reproduction Commands

```bash
python3 -B -O experiments/neuro-boundary-bridges-lab/run_trial.py calibrate
python3 -B -O experiments/neuro-boundary-bridges-lab/score_and_audit.py --results experiments/neuro-boundary-bridges-lab/results/calibration_results.json --allow-calibration
python3 -B -O experiments/neuro-boundary-bridges-lab/run_trial.py freeze
python3 -B -O experiments/neuro-boundary-bridges-lab/run_trial.py heldout
python3 -B -O experiments/neuro-boundary-bridges-lab/audit_with_daoli.py
python3 -B -O -W error -m unittest discover -s experiments/neuro-boundary-bridges-lab -p "test_*.py" -v
```
