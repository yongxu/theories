# Timing a limited sensor read on a physical heater

29 November 2026. [Project credit](../../README.md)

**A fixed midpoint read issued four fewer false alarms than the map-guided read on this run.** Each policy paid for 19 downstream temperature reads and issued 570 ten-second forecasts. All caught the 106 positive target readings. Those readings come from a single physical trajectory. There was one eligible upward crossing, short of the two required for an event-level conclusion.

The [alignment foundation’s fourth question](../../theories/becoming/ALIGNMENT-FOUNDATION.md#1-eight-questions-every-alignment-engineer-faces-core-diagnostic-table) asks whether a diagnostic arrives in time to change course. Here the choice was when to spend one read of the second temperature sensor in each 30-second block. A warning could change while the recorded heater trajectory stayed fixed. Park and colleagues recorded the heater command and both physical temperatures in a dedicated training run and a separate validation run. During replay every policy could see the heater command and the upstream sensor. The map-guided policy bought a downstream reading when the estimated forecast error could put the temperature on the other side of the warning threshold. Training fixed the threshold at 31.53 °C. The authors logged validation time with a nominal one-second counter. For this experiment, readings have a logical cost and warnings have a recorded-time deadline.

| Policy | Missed positive forecasts | False alarms | Weighted loss | Temperature MAE (°C) |
|---|---:|---:|---:|---:|
| Margin-triggered read | 0 | 71 | 71 | 1.0514 |
| Fixed midpoint, 15 seconds | 0 | 67 | 67 | 1.0512 |
| Fixed early, 0 seconds | 0 | 71 | 71 | 1.0418 |
| Fixed late, 28 seconds | 0 | 71 | 71 | 1.0508 |
| Training-selected fixed phase, 0 seconds | 0 | 71 | 71 | 1.0418 |
| Risk-triggered read | 0 | 71 | 71 | 1.0362 |

The primary comparison charged four units per miss and one per false alarm. The margin policy lost to the strongest prespecified simple control and tied the other four on that score. At the only eligible crossing, at recorded time 474, every policy already had an active warning ten nominal seconds earlier. The three age-dependent uncertainty radii from training all equalled 6.17 °C, so age provided no additional discrimination in this run. Four blocks account for the difference in loss. This application provides no evidence of added warning value from the margin schedule. Hardware intervention, physical action latency, and the effect on the heater would require different measurements.

## Reproduce

From the repository root, run:

```sh
python3 -B -O experiments/limited-sensor-oversight/verify.py
```

The verifier runs the frozen calculation. It checks every read, event time, loss, rounded metric and verdict exactly. The four unrounded calibration values have an absolute tolerance of 1e-10 °C across Python versions. For exact equality of those four values too, run `python3.14 -B -O experiments/limited-sensor-oversight/replay.py --verify` with the original Python 3.14.3 runtime. The calculation also checks the original [archive provenance](../../sources/tclab-benchmark/README.md). The [protocol](PROTOCOL.md), reference [implementation](replay.py), and [hashes](FREEZE.json) were committed at `3c74d6df2` before the first validation run. [Recorded results](result.json) include every scheduled read, individual crossing lead and block loss. The overlapping forecasts and successive blocks do not provide independent replicates.
