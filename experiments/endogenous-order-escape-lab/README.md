# Endogenous Order & Wall-Trap Escape Lab (`G1–G2`, Row `EVCG1`)

Pre-registered pure-stdlib CPU boundary lab backing `EndogenousOrderEscape` (`EmergentVetoGenesis` & `WallTrapEscapeDynamics`).

```bash
python3 -B -O experiments/endogenous-order-escape-lab/run_trial.py calibrate
python3 -B -O experiments/endogenous-order-escape-lab/score_and_audit.py --results experiments/endogenous-order-escape-lab/results/calibration_results.json --allow-calibration
python3 -B -O experiments/endogenous-order-escape-lab/run_trial.py freeze
python3 -B -O experiments/endogenous-order-escape-lab/run_trial.py heldout
python3 -B -O experiments/endogenous-order-escape-lab/audit_with_daoli.py
python3 -B -O -W error -m unittest discover -s experiments/endogenous-order-escape-lab -p "test_*.py" -v
```
