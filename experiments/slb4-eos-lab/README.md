# SLB4 Non-Homogeneous & Large-Step Edge of Stability Lab

Pure Python stdlib computational counterpart to the Lean 4 `StatisticalLearningBounds` SLB4 formalization (`EdgeOfStabilitySelfStabilization`, `NonHomogeneousDiscreteEoS`, `EdgeOfStabilityWalls`).

## Contents
- [`PREREGISTRATION.md`](PREREGISTRATION.md) — Locked protocol (`SLB4-EOS-LAB-v1`), predictions `P1`–`P6`, and falsification criteria.
- [`run_lab.py`](run_lab.py) — Deterministic pure-stdlib simulator (`--write`, `--check`), zero bare `assert` statements, exact analytical Hessian and Hellmann–Feynman `∇S`.
- [`RESULTS.json`](RESULTS.json) — Recorded empirical results across all six probes.
- [`test_slb4_eos_lab.py`](test_slb4_eos_lab.py) — Unit tests verifying analytical derivatives, eigensolver accuracy, hygiene gates, and deterministic reproduction.

## Verification Commands
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/slb4-eos-lab -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/slb4-eos-lab/run_lab.py --check
```

## Summary of Recorded Findings (`RESULTS.json`)
- **P1 (Cubic Self-Stabilization & Central Flow):**
  - *P1a (3D non-homogeneous cubic `(x, z1, z2)`, `η=0.1`, `2/η=20.0`):* Progressive sharpening from `5.0` to `S_mean_tail = 20.2667` (`1.33%` error), `100%` sign flips, `z2 -> 1.0` (`4.54e-14`), empirical variance `0.2675` matching Central Flow `0.2800` within `4.45%`.
  - *P1b (Biased `tanh` 2-layer MLP, `d=25`, `η=1.25`, `2/η=1.60`):* `2/3` seeds satisfy every strict pre-registered criterion (`S1_post = 1.5972` & `1.6054` within `0.34%` of `2/η`; Central Flow `σ²` match `20.1%` and `9.2%`); seed 2 starts slightly above `0.7*(2/η)` (`1.1215 > 1.1200`) and still stabilizes at `1.5365` with `30.3%` Central Flow agreement.
- **P2 (Softening `L_soft` Exact Bifurcation, `c=1.5`, `η=1.0`):**
  - *Period-2 window (`a ∈ {2.4, 3.0, 3.6}`):* Matches exact radius `r = √(ηa/2 - 1)` and trapped positive loss `(a/2)log(ηa/2)` to `≤ 1.33e-15`.
  - *Above `4/η` (`a ∈ {4.3, 5.2, 5.5}`):* Symmetric period-2 multiplier `(3 - 8/(ηa))² > 1` destabilizes `c ± r` across all cases (`a=4.3` pitchfork into asymmetric 2-cycle, `a=5.2` 4-cycle, `a=5.5` 200-cluster chaotic regime with empirical Lyapunov `+0.2004`).
- **P3 (Wall 1 — Hardening Blowup `L_hard`, `a > 2/η`):** Exact exponential lower bound `|x_t - c| ≥ (ηa - 1)^t |x_0 - c|` verified at every step across `a ∈ {2.2, 2.5, 3.0}` with loss amplification `3.45e11`–`1.06e101`.
- **P4 (Wall 2 — Biased ReLU Kink):** Centered finite-difference curvature at `b=0` diverges as `-1/h` (`-99999.5` at `h=1e-5`, one-sided jump `0 -> 1`), and biased ReLU neuron GD crosses `wx + b = 0` at step 7 with discontinuous sharpness jump `0.1222`.
- **P5 (Open-Frontier Probe — Multi-Eigenvalue Crossing, `d=41`, `η=1.32`, `2/η=1.5152`):** All `3/3` seeds drive `≥ 2` Hessian eigenvalues simultaneously above `2/η`. Outcomes remain genuinely `mixed_or_open`: two seeds stay bounded (`loss_final = 0.0520, 0.0606`; single-mode CF discrepancy `41.3%` and `17.3%`), while seed 3 diverges by step 10 (`loss = 5.55e6`).
- **P6 (Wall 4 — Uncoupled OOD `FiberSplit`):** Two EoS-flat models (`S = 1.0 ≤ 4.0`) with identical training loss (`3.56e-33`), zero Hessian difference (`0.0`), and `100%` training accuracy split `100%` vs `0%` on OOD shift.
