# HA2-T5 tiny-MLP stress lab — protocol

**What this lab is.** Empirical contact for the Lean module
`AestheticCognitionMirror/AestheticCognitiveLearningBridge.lean` (HA2 Track 5). Each hypothesis
asks whether real trained networks behave as one bridge theorem says a system meeting its premises
must. That a two-layer MLP meets those premises is a *reading* (Rule 2): a pass is not a proof, and
a failure would be kept here, not erased.

**Network.** 1 input → H tanh hidden units → 1 linear output, trained by per-sample SGD on mean
squared error (H-T5-4 uses mini-batch steps whose update norm is clipped). Pure Python 3 standard
library (`math`, `random`); no external package. Deterministic per seed.

**Seeds.** Calibration seeds `1001–1020` were used to choose every parameter and threshold in
`FREEZE-SPEC.json` (including two corrections made on calibration seeds only: H-T5-3 now gives the
closed and open loops the same label-noise level, so an internal monitor cannot tell them apart
merely by noise; and three thresholds — H2-b, the H3 monitor level, the WALL tube radius — were set
from the calibration distributions). After that file was frozen, the held-out seeds
`75501–75580` (`N = 80` per arm) were run once by `run_lab.py`, which writes `results.json`
together with the SHA-256 of the spec it ran.

## Hypotheses (frozen in `FREEZE-SPEC.json`)

| ID | Lean anchor | Arms | Pre-registered checks |
|---|---|---|---|
| H-T5-1 | `memoryless_loss_confuses_flat_start_and_compression_progress` | `flat` (target 0 + noise 0.3) vs `concept` (sin 2x + noise 0.3), 150 epochs | final-MSE AUC_sym ≤ 0.75; compression-progress AUC ≥ 0.95; median progress ratio ≥ 5 |
| H-T5-2 | `plasticity_slack_sandwich_vs_collapse_and_forgetting`, `plasticity_gain_sharp_sandwich` | after task A (left half), train on task B (right half): `frozen` lr 0; `calibrated` lr 0.05 + elastic anchor 0.05; `unanchored` lr 0.05 (diagnostic); `excessive` lr 1.5 | frozen B-loss = pre-shift B-loss on every seed; on real shifts (pre-shift B-loss ≥ 0.2) calibrated beats frozen and excessive on A+B in ≥ 80%; excessive diverges or forgets ≥ 5× in ≥ 90%; anchor retains A better than unanchored in ≥ 80%; calibrated learns B better than frozen on real shifts in ≥ 90% |
| H-T5-3 | `closed_synthetic_recursion_drifts_into_huan_illusion`, `synthetic_prefix_monitor_passes_closed_echo` | 8 generations: `closed` trains on its predecessor's outputs + noise 0.3; `open` on fresh real data + noise 0.3 | closed ends further from truth than open in ≥ 80%; closed true error grows ≥ 2× (median); closed internal loss flat (median last/first in [0.5, 2]); an internal-loss monitor (alarm above 0.45) passes the closed loop in ≥ 90% and the open loop in ≥ 90%; mean internal loss AUC_sym ≤ 0.8; last-generation true-error AUC ≥ 0.8 |
| H-T5-4 | `rhythmic_interleaved_consolidation_beats_single_shot_update` | per-step update cap 0.1: `single_capped`, `single_uncapped` (lr 6), `blocked_capped` (1200 B steps), `interleaved_capped` (1200 steps, half B, half A replay) | interleaved success (A and B ≤ 0.1) ≥ 80%; blocked ≤ 20%; either single step ≤ 5%; interleaved retains A better than blocked in ≥ 90%; every capped step respects the cap |
| WALL-T5 | Limitations (5); tube premise `|drift| ≤ Δ` fails | calibrated learner, 10 stages, 3 epochs each: `gentle` offset +0.05/stage; `abrupt` adds +0.8 at stages 5, 6, 7 | gentle stays inside tube radius 0.25 in ≥ 90%; abrupt leaves it in ≥ 90%; abrupt's first five stages were clean in ≥ 90%; status `ONLINE_REFUTED` and `NEVER_CERTIFIED_BY_FINITE_LOGS` |

A hypothesis is `SUPPORTED` only if all its checks pass; otherwise `DEFEATED`, and it stays in the
record.

## What would count against the bridge

* H-T5-1: a final-loss reader separating the arms as well as compression progress does.
* H-T5-2: calibrated anchored plasticity losing to frozen or runaway updates on real shifts.
* H-T5-3: the closed loop's own validation loss rising with its drift (an internal reader would
  then catch it), or the closed loop tracking the truth as well as the open port.
* H-T5-4: a single capped step, or blocked capped steps, matching interleaved consolidation.
* WALL-T5 is a wall, not a success claim: its "SUPPORTED" means the boundary showed itself.

## How to run

```sh
python3 -B -O experiments/aesthetic-cognition-mirror-lab/t5_cognitive_learning/run_lab.py
python3 -B -O -m unittest discover -s experiments/aesthetic-cognition-mirror-lab/t5_cognitive_learning -v
```
