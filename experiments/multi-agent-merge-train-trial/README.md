# Multi-Agent Merge-Train Boundary Trial (`BO9`)

Deterministic, pure-stdlib Python 3 Boundary Trial (`试界场`) for multi-agent merge-train coordination (`R1`–`R3`), structural failure walls (`W1`–`W4`), and retrospective historical telemetry (`BO4`–`BO7`, `HC-TRAIN`).

- **Strict certification boundary (Rule 2 / Firewall 1):** `overall_certification` is permanently locked to `"NEVER_CERTIFIED_BY_FINITE_LOGS"`.
- **Hygiene:** Pure Python 3 stdlib only, `-B -O -W error` clean, zero `assert` statements, zero host-home paths.

## Reproduction

Run from inside `experiments/multi-agent-merge-train-trial/`:

```bash
python3 -B -O -W error sim.py --check
python3 -B -O -W error -m unittest discover -s . -v
```

Optional read-only historical git log inspection (never mutates git):

```bash
python3 -B -O -W error sim.py --replay-git --no-write
```

## Files

- `sim.py` — Part A (`N = 40` seeds × 7 regimes) + Part B (`retrospective_historical` telemetry) + `--check` / `--replay-git` CLI.
- `RESULTS.json` — Deterministic output emitted by `sim.py --check` (includes `sim.py` SHA-256).
- `RESULTS.md` — Report leading with failure walls `W1`–`W4` and Rule 2 limits before `R3` metrics.
- `test_merge_train_trial.py` — Pure-stdlib `unittest` suite verifying determinism, `R3` dominance, all 4 failure walls, and `NEVER_CERTIFIED_BY_FINITE_LOGS`.
