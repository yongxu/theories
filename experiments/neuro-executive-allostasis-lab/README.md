# Neuro-Executive & Allostasis Lab (`N8–N10` / `NS-06 -> NS-05 -> NS-07`)

Pre-registered, pure-stdlib local CPU dynamical boundary trial backing **Row `NCD3`** (`NeuroExecutiveAllostasis`), completing `10/10` empirical-boundary coverage of `crosswalk-neuroscience.md`.

## Reproduction

```bash
python3 -B -O experiments/neuro-executive-allostasis-lab/run_trial.py calibrate
python3 -B -O experiments/neuro-executive-allostasis-lab/score_and_audit.py --results experiments/neuro-executive-allostasis-lab/results/calibration_results.json --allow-calibration
python3 -B -O experiments/neuro-executive-allostasis-lab/run_trial.py freeze
python3 -B -O experiments/neuro-executive-allostasis-lab/run_trial.py heldout
python3 -B -O experiments/neuro-executive-allostasis-lab/audit_with_daoli.py
python3 -B -O -W error -m unittest discover -s experiments/neuro-executive-allostasis-lab -p "test_*.py" -v
```
