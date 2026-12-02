# Pass-Through vs. Cancellation Stress Lab (`PT2`)

Pre-registered empirical companion to Option A (`PT1`: `Becoming.PassThroughDiscovery` and `PassThrough`). Tests whether residual pass-through (`Σ_k ||W_k||_F <= B < 1`) preserves reserve sensitivity across depth (`L in {2, 4, 8, 12}`), prevents closed-loop shock collapse relative to equal-parameter baselines, and remains necessary rather than sufficient without alarm head alignment.

## Files

- `substrate.py` — homeostatic 6-dim continuous environment (`FLOOR = 0.25`, `RESERVE_CAP = 1.10`, `SWITCH_DRAW = 0.12`, 6-step regime-shift drain shock, single-shot 6-step emergency shield).
- `learners.py` — pure Python stdlib deep `tanh` networks with analytical backpropagation across four equal-parameter (`42*L + 14`) arms: `bottleneck_mlp`, `unconstrained_resnet`, `bounded_passthrough`, `passthrough_unaligned_head`.
- `run_experiment.py` — `-O`-safe deterministic CRN evaluation harness with `--mode dev` / `--mode heldout` and `--jobs` `ProcessPoolExecutor` parity.
- `tests/test_passthrough_lab.py` — 6 `-O`-safe unit tests (parameter parity, finite-difference gradient check, Lean bi-Lipschitz floor check `>= 1 - 0.6`, deterministic replay & `FREEZE-SPEC.json` hash verification, `--jobs` determinism, and oracle/blind physical sanity).
- `PROTOCOL.md` & `FREEZE-SPEC.json` — pre-registered hypotheses, wall definitions (`W1`–`W3`), held-out seeds (`20001..20060`), and locked SHA-256 code hashes (committed at `9e3ade99c8` prior to held-out execution).
- `RESULTS.json` & `RESULTS.md` — full held-out data and verbatim Rule-2 wall verdicts (`W1: SUPPORTED`, `W2: FALSIFIED`, `W3: SUPPORTED`).

## Reproduction (`-O`, Zero External Dependencies)

```bash
python3 -B -O -m unittest discover -s experiments/passthrough-cancellation-lab/tests
python3 -B -O experiments/passthrough-cancellation-lab/run_experiment.py --mode heldout --jobs 4
```
