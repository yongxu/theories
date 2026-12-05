# HA2-T5 tiny-MLP stress lab — results (held-out seeds 75501–75580, N = 80 per arm)

Run once after `FREEZE-SPEC.json` was frozen (`results.json` records the spec's SHA-256). Real
trained two-layer tanh MLPs, pure Python stdlib. Every number below is a held-out median or
fraction from `results.json`; the checks and thresholds are those in the spec. A pass is empirical
contact with the Lean bridge, not a proof that MLPs meet its premises.

| ID | Verdict | Headline |
|---|---|---|
| H-T5-1 | SUPPORTED | final MSE does not separate plateau from acquisition (AUC_sym 0.55); compression progress does (AUC 0.9995) |
| H-T5-2 | SUPPORTED | frozen: rigid; excessive lr: diverged on 80/80; calibrated anchor: best A+B on 82% of real shifts |
| H-T5-3 | SUPPORTED | closed self-training drifts (true error ×3.56) while its own validation loss stays flat (×0.96) and *lower* than the open port's |
| H-T5-4 | SUPPORTED | under cap 0.1, interleaved replay succeeds on 84%; blocked 2.5%; single step 0% (capped misses, uncapped diverges) |
| WALL-T5 | SUPPORTED · `ONLINE_REFUTED` · `NEVER_CERTIFIED_BY_FINITE_LOGS` | correlated jumps break the tube on 80/80 seeds after a clean prefix on 79/80 |

## H-T5-1 — memoryless loss vs compression progress

Final training MSE: flat 0.0657, concept 0.0694 (both at the 0.3² noise floor); AUC_sym 0.550
(≤ 0.75). Compression progress (initial − final loss): flat 0.045, concept 0.451; AUC 0.9995 (≥
0.95), median ratio 10.1 (≥ 5). As in the Lean witness (`flatPlateau` vs `conceptAcquisition`), a
reader of the end state cannot tell an acquisition from a plateau; a reader of the path can.

## H-T5-2 — plasticity slack sandwich

Medians after training on task B (A = left half, B = right half; loss on noise-free grids):

| arm | A loss (retention) | B loss (plasticity) |
|---|---|---|
| frozen (lr 0) | 0.0020 | 0.437 |
| calibrated (lr 0.05, anchor 0.05) | 0.132 | 0.113 |
| unanchored (lr 0.05) | 0.349 | 0.076 |
| excessive (lr 1.5) | diverged (80/80) | diverged |

Checks: frozen B-loss equals the pre-shift loss on every seed (zero slack never adapts); on the 68
seeds with a real shift (pre-shift B-loss ≥ 0.2) calibrated beats frozen and excessive on A+B in
**82.4%** (threshold 80%, thin margin); excessive diverges on 100%; the anchor retains A better than
unanchored plasticity on **82.5%** (threshold 80%, thin margin); calibrated learns B better than
frozen on 100% of real shifts. Over all 80 seeds calibrated is best on 77.5%: when the shift is
small, rigidity costs little — the Lean wall needs `Δ > 0` to bite, and a near-zero shift is close
to that edge. Calibrated anchoring is a compromise, not lossless retention (A loss 0.13 vs frozen's
0.002).

## H-T5-3 — closed synthetic recursion (`幻`)

| generation | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| closed: internal val | 0.113 | 0.108 | 0.119 | 0.110 | 0.115 | 0.109 | 0.109 | 0.115 |
| closed: true error | 0.144 | 0.167 | 0.204 | 0.234 | 0.265 | 0.283 | 0.322 | 0.364 |
| open: internal val | 0.141 | 0.144 | 0.138 | 0.136 | 0.141 | 0.145 | 0.133 | 0.122 |
| open: true error | 0.085 | 0.079 | 0.072 | 0.071 | 0.055 | 0.057 | 0.063 | 0.061 |

Generation-0 true error 0.098. Closed ends further from the truth than open on 98.75% of seeds;
closed true error grows ×3.56 (median); closed internal loss last/first ×0.96. An internal-loss
alarm at 0.45 passes the closed loop on 100% and the open port on 95% (so it is sound on the good
runs and blind to the drift). Mean internal loss AUC_sym 0.78 (threshold ≤ 0.8, thin margin) — and
the separation runs the **wrong way** for a monitor: the closed loop's internal loss is *lower*
(median 0.121 vs 0.146; P(closed > open) = 0.22), because fitting its own smoother outputs is
easier than fitting the world. True-error AUC 0.979. This is the Lean `closedEcho`: same internal
readout, real error leaving every radius.

## H-T5-4 — interleaved capped consolidation vs single shot

| arm | success (A, B ≤ 0.1) | A loss | B loss |
|---|---|---|---|
| single capped step | 0% | 0.0086 | 0.236 (misses) |
| single uncapped step (lr 6) | 0% | 21.3 | 201 (diverges) |
| blocked capped (1200 B steps) | 2.5% | 1.40 (forgets) | 0.019 |
| interleaved capped (1200 steps, half replay) | **83.75%** (threshold 80%, thin margin) | 0.0067 | 0.038 |

Every capped step respected the cap 0.1; every uncapped single step exceeded it. Interleaving
retains A better than blocking on 100% of seeds. The Lean picture (`1/6 → 1/3` needs a push
`> 1/10`; two capped pulses cross) is the reading: the cap forbids the one-shot jump, and only a
rhythm of small steps that keeps re-touching the old task crosses without losing it.

## WALL-T5 — correlated abrupt drift beyond the tube

Median online (pre-update) tracking error by stage:

| stage | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| gentle | 0.038 | 0.037 | 0.036 | 0.032 | 0.027 | 0.030 | 0.030 | 0.029 | 0.027 | 0.025 |
| abrupt | 0.038 | 0.037 | 0.034 | 0.033 | 0.031 | **0.766** | **0.777** | **0.802** | 0.059 | 0.056 |

Tube radius 0.25: gentle stays inside on 98.75%; abrupt leaves it on 100%; its first five stages
were clean on 98.75%, and 98.75% of seeds had a clean prefix *and then* broke. `ONLINE_REFUTED`:
the online monitor does refute tracking when the jump arrives. `NEVER_CERTIFIED_BY_FINITE_LOGS`: the
clean five-stage log did not and could not certify the next stage (`验 ⊭`). The calibrated learner
recovers once the jumps stop (stage 8): the wall is the loss of tracking during drift faster than
the tube admits, not a permanent collapse.

## What this does not show

These are 1-D toy regressions with eight hidden units. They do not show that large networks,
brains, curricula or art practices meet the bridge's premises; the thresholds were chosen on
calibration seeds 1001–1020, and four held-out checks passed with thin margins (H2-b, H2-d, H3-f,
H4-a). The `独 ⊭` part of the bridge has no lab counterpart: no measurement here says that learning
or compression is good.
