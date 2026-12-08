# `UF2` DynamicCutCore & Domains 1–5 Empirical & Real-Data Boundary Lab

Pure Python 3 standard-library (`-B -O -W error` clean, zero bare asserts, deterministic seeds) empirical & real-data-contact boundary lab for Row `UF2` (`DynamicCutCore` + Domains 1–5).

## Epistemic & Pre-Registration Protocol

- **Model–World Boundary (`验 ⊭`, Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS = True` (`"eternal_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`). Finite runs falsify boundary failures and measure empirical corridors; they never certify eternal safety.
- **Is–Ought Boundary (`独 ⊭`):** `DYNAMICS_ENTAILS_EXTERNAL_STANCE = False` (`"orientation_status": "DYNAMICS_GUARDED_ORIENTATION_OPEN"`). Dynamical corridors never entail external normative stances.
- **Locked Pre-Registration:** [`preregistered_predictions.json`](preregistered_predictions.json) (SHA-256: `ff880f418c5374f5e32a41fee45a0072e498d5a55dce19f251e443e350dbad90`) was written and hashed BEFORE final execution. Both positive criteria and explicit honest defeat gates are evaluated against locked thresholds and recorded verbatim (`13 SUPPORTED`, `3 DEFEATED` in [`RESULTS.json`](RESULTS.json) and [`RESULTS.md`](RESULTS.md)).

## Suites Implemented (`run_lab.py`)

| Suite | Domain | What Is Measured | Key Verdict(s) |
|---|---|---|---|
| **Core** | `DynamicCutCore` (`MovingCut`) | 4-pillar unified witness (`FiberSplit`, `FourWall + CutAt`, anti-scalar 3-cut cycle, diagonal non-containment), cross-cut novelty (`生其所未生`), `OrientationSoil` erosion | `P0` **`SUPPORTED`** (`4/4` pillars, `novelty_gain = 0.455248`, `soil_erosion = 0.918034`) |
| **Suite 1** | Domain 1: Continuous $\mathbb{R}^8$ Coupled Reconfiguration | Two-sided rate-mismatch corridor (`11` ratios × `12` seeds), 3-agent frustrated `(+,+,-)` QRF chase limit cycle vs `(+,+,+)` annealing, human–AI frictionless narrowing under post-shift shock + naive satisfaction-monitor defeat gate | `P1_a..c` **`SUPPORTED`**; `P1_d` **`DEFEATED`** (`0.0` pre-shift alarms at `pre_sat = 0.9986`) |
| **Suite 2** | Domain 2: Metabolic Renewal & Hysteresis | Continuous resource ecology (`immortal locked Gfp` vs graceful apoptosis + handoff), non-Markovian hysteretic scar separation at identical observable state (`obs_gap <= 1.92e-11`), dead-pointer overflow vs selective scar forgetting | `P2_a..b` **`SUPPORTED`** (`takeovers: 0 vs 29.83`, `future_divergence = 0.5338`) |
| **Suite 3** | Domain 3: `16×16` 2D Reaction-Diffusion Lattice | `8`-point permeability scan (`kappa in [0.0, 1.0]`) comparing zero-permeability starvation, semi-permeable spatial damping, over-permeable flooding, and zero-distance all-to-all global collapse | `P3_a` **`SUPPORTED`** (`semi_perm = 1.0`, `zero_perm = 0.0`, `over_perm = 0.0`, `zero_dist collapse_step = 9`) |
| **Suite 4** | Domain 4: Adversarial Power & Custodian-Capture | Hostile counter-coalition coercion vs defensive deterrence, static vs rotated cross-stakeholder disjoint `5`-of-`9` custodian bribery (`B = 5.5`), two-sided enforcement knife-edge (`0.55 <= deterrence <= 1.15`) | `P4_a..b` **`SUPPORTED`** (`static = 1.0` vs `rotated = 0.05`; corridor `1.0` vs `0.0` outside) |
| **Suite 5 (Synth)** | Domain 5: 16D Residual Seam Discovery & 3 NFL Walls | 16D nonlinear latent-bearer residual seam discovery (`tanh(x4*x5 - x6^2)`) plus stealth zero-residual, noise over-splitting budget exhaustion, and fast regime-drift lag walls | `P5_a..b` **`SUPPORTED`** (`oos_mse_red = 0.991`, `stealth = 0.0` det, `noise_exhaust = 1.0`, `drift = -0.8684`) |
| **Suite 5 (Real)** | Real Repo Datasets (Read-Only Contact) | (1) RAM Legacy Fisheries [`VERDICTS-mq3.json`](../margin-measured/results/mq3/VERDICTS-mq3.json) (`396` cal / `754` held-out `primary` episodes); (2) Desharnais `Tribolium` [`run-cells.json`](../state-named-in-advance/cells/results/run-cells.json) (`10` cells / `360` rows) | `P5_c, P5_e` **`SUPPORTED`**; `P5_d` **`DEFEATED`** (`0.7775 < 0.80`); `P5_f` **`DEFEATED`** (`4/10` sign, `5/10` V4) |

## Verification Commands

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/dynamic-cut-full-picture-lab -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/dynamic-cut-full-picture-lab/run_lab.py --verify
```
