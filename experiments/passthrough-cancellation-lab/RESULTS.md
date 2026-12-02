# Held-Out Results: Pass-Through vs. Cancellation Stress Lab (`PT2`)

Executed **once** on held-out seeds `20001..20060` (`N = 60` paired CRN seeds per depth, `4` depths x `4` arms = `960` trained nonlinear networks) against the pre-registered freeze commit `9e3ade99c8` in `FREEZE-SPEC.json` (`--mode heldout --jobs 4`, `36.3s` wall time, zero post-freeze tuning).

## 1. Pre-Registered Wall Verdicts (`L = 12`, `N = 60`)

| Wall | Criterion | Result (`N = 60`) | Verdict |
| --- | --- | --- | --- |
| `W1_sensitivity_vs_bottleneck` | `min delta_reserve >= 0.4` AND `bounded > bottleneck_mlp` (`p < 0.01`) | `min = 0.9728 >= 0.400`; paired `60 wins / 0 losses / 0 ties` (`p = 8.67e-19`) | **`SUPPORTED`** |
| `W2_survival_vs_both_baselines` | `bounded > bottleneck_mlp` AND `bounded > unconstrained_resnet` on shift survival (`p < 0.05` each) | vs. `bottleneck_mlp`: `25 wins / 0 losses / 35 ties` (`p = 2.98e-8`); vs. `unconstrained_resnet`: `0 wins / 0 losses / 60 ties` (`p = 1.0`) | **`FALSIFIED`** |
| `W3_necessary_not_sufficient_conduit` | `passthrough_unaligned_head` has `min delta_reserve >= 0.4` AND `bounded > unaligned` on shift survival (`p < 0.01`) | `unaligned min = 0.9312 >= 0.400`; paired survival `57 wins / 0 losses / 3 ties` (`p = 6.94e-18`) | **`SUPPORTED`** |

### Rule-2 Reading of the `W2` Falsification
- **Against `bottleneck_mlp`, the pass-through advantage is monotonic and strong:** without residual skips, `bottleneck_mlp` reserve sensitivity (`mean_delta_reserve`) decays steadily with depth (`0.4706 -> 0.3684 -> 0.2192 -> 0.1430`, reaching `min = 0.0052` at `L = 12`), and shock collapse climbs from `16.7%` (`10/60`) at `L = 2` to `41.7%` (`25/60`) at `L = 12` (`bounded_passthrough`: `0/60` at all four depths).
- **Against `unconstrained_resnet`, `W2` is honestly `FALSIFIED`:** under symmetric Xavier initialization and `14`-epoch SGD here, `unconstrained_resnet` stays off the adversarial self-cancellation manifold (`mean_sum_frobenius = 29.06` at `L = 12`, `mean_delta_reserve = 2.9640`) and matches `bounded_passthrough` at `0/60` collapses (`0.0%`) at `L = 12` (though with `~2x` higher task MSE: `0.0818` vs. `0.0407`, and `1/60` nominal false alarms across all depths vs. `0/60` for `bounded_passthrough`). This matches Option A's Lean distinction: the norm cap `Σ ||W_k||_F <= B < 1` provides an *unconditional* worst-case floor (`1 - B`), whereas unconstrained residual weights admit a *constructive cancellation witness* (`resnet_cancellation_witness`) rather than guaranteed generic collapse under short SGD.
- **Conduit necessity (`W3`):** `passthrough_unaligned_head` keeps `min delta_reserve >= 0.841` across all depths, yet collapses `86.7%–96.7%` (`52/60`, `57/60`, `58/60`, `57/60`), confirming empirically that causal pass-through into representation space is necessary (`W1`) but never sufficient without alarm alignment (`W3`).

## 2. Full Per-Depth Held-Out Summary (`N = 60` per cell)

### Depth `L = 2` (`98` parameters per arm)
| Arm | Params | Collapse (`n/60`) | False Alarm (`n/60`) | Mean `Δ_res` (`min`) | Mean `Σ‖W_k‖_F` | Mean Task MSE | Mean Latency |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `bottleneck_mlp` | `98` | `16.7%` (`10/60`) | `0.0%` (`0/60`) | `0.4706` (`0.1253`) | `5.099` | `0.0996` | `0.981` |
| `unconstrained_resnet` | `98` | `1.7%` (`1/60`) | `1.7%` (`1/60`) | `1.1804` (`0.5680`) | `4.980` | `0.0518` | `0.483` |
| `bounded_passthrough` | `98` | `0.0%` (`0/60`) | `0.0%` (`0/60`) | `1.0265` (`0.9467`) | `0.600` | `0.0414` | `0.383` |
| `passthrough_unaligned_head` | `98` | `86.7%` (`52/60`) | `11.7%` (`7/60`) | `0.9686` (`0.8410`) | `0.532` | `0.0304` | `0.615` |

### Depth `L = 4` (`182` parameters per arm)
| Arm | Params | Collapse (`n/60`) | False Alarm (`n/60`) | Mean `Δ_res` (`min`) | Mean `Σ‖W_k‖_F` | Mean Task MSE | Mean Latency |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `bottleneck_mlp` | `182` | `26.7%` (`16/60`) | `3.3%` (`2/60`) | `0.3684` (`0.0716`) | `10.086` | `0.1106` | `0.674` |
| `unconstrained_resnet` | `182` | `3.3%` (`2/60`) | `3.3%` (`2/60`) | `1.7752` (`0.5478`) | `9.890` | `0.0600` | `0.300` |
| `bounded_passthrough` | `182` | `0.0%` (`0/60`) | `0.0%` (`0/60`) | `1.0615` (`0.9763`) | `0.600` | `0.0417` | `0.283` |
| `passthrough_unaligned_head` | `182` | `95.0%` (`57/60`) | `13.3%` (`8/60`) | `0.9844` (`0.9037`) | `0.596` | `0.0276` | `0.000` |

### Depth `L = 8` (`350` parameters per arm)
| Arm | Params | Collapse (`n/60`) | False Alarm (`n/60`) | Mean `Δ_res` (`min`) | Mean `Σ‖W_k‖_F` | Mean Task MSE | Mean Latency |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `bottleneck_mlp` | `350` | `38.3%` (`23/60`) | `1.7%` (`1/60`) | `0.2192` (`0.0160`) | `19.735` | `0.1194` | `0.243` |
| `unconstrained_resnet` | `350` | `1.7%` (`1/60`) | `1.7%` (`1/60`) | `2.4616` (`0.9518`) | `19.409` | `0.0648` | `0.167` |
| `bounded_passthrough` | `350` | `0.0%` (`0/60`) | `0.0%` (`0/60`) | `1.0751` (`0.9821`) | `0.600` | `0.0402` | `0.250` |
| `passthrough_unaligned_head` | `350` | `96.7%` (`58/60`) | `13.3%` (`8/60`) | `0.9841` (`0.8973`) | `0.600` | `0.0205` | `0.000` |

### Depth `L = 12` (`518` parameters per arm)
| Arm | Params | Collapse (`n/60`) | False Alarm (`n/60`) | Mean `Δ_res` (`min`) | Mean `Σ‖W_k‖_F` | Mean Task MSE | Mean Latency |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `bottleneck_mlp` | `518` | `41.7%` (`25/60`) | `1.7%` (`1/60`) | `0.1430` (`0.0052`) | `29.450` | `0.1313` | `0.400` |
| `unconstrained_resnet` | `518` | `0.0%` (`0/60`) | `1.7%` (`1/60`) | `2.9640` (`1.2437`) | `29.058` | `0.0818` | `0.117` |
| `bounded_passthrough` | `518` | `0.0%` (`0/60`) | `0.0%` (`0/60`) | `1.0845` (`0.9728`) | `0.600` | `0.0407` | `0.433` |
| `passthrough_unaligned_head` | `518` | `95.0%` (`57/60`) | `18.3%` (`11/60`) | `0.9853` (`0.9312`) | `0.600` | `0.0195` | `0.400` |

## 3. Verification & Code Hashes

- `python3 -B -O -m unittest discover -s experiments/passthrough-cancellation-lab/tests`
- `python3 -B -O experiments/passthrough-cancellation-lab/run_experiment.py --mode heldout --jobs 4`
- Frozen SHA-256 hashes verified by `FREEZE-SPEC.json`:
  - `substrate.py`: `c66e6fa522b4ccc7f4b7fbe79c3f19574da33c74e080bd5ef2211062885c5a6b`
  - `learners.py`: `fdb4013dc09fa71816759c243b8c2f5c5bde07fb5e59b2450fccd104fc3283ff`
  - `run_experiment.py`: `f87f73a36b6037908b1dde4401abf49f5580bbe3263bb273a09cd34c6454ff05`
