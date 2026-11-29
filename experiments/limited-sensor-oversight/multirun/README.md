# One thermal inspection per block

29 November 2026. [Project credit](../../../README.md)

A monitor on the TCLab apparatus got one inspection per 30-cycle block. We asked whether the current heater command helped it dispatch when the active heater's temperature would change by at least 2 °C over the next 15 logged cycles. **The prespecified improvement was defeated on both held-out recordings.** The fresh-command monitor and a ten-cycle temperature trend each used 7 of 18 dispatches on qualifying changes in the first run and 6 of 18 in the second. Those were all the blocks that offered a qualifying dispatch under the sampling schedule.

| Rule | Fitting run | First validation run | Second validation run |
|---|---:|---:|---:|
| Temperature trend | 5 | 7 | 6 |
| Current tracking error | 4 | 6 | 5 |
| Fitted temperature and setpoint | 5 | 5 | 5 |
| Fitted with command delayed ten cycles | 5 | 6 | 5 |
| Fitted with current command | 5 | 7 | 6 |
| Blocks with an eligible dispatch | 5 | 7 | 6 |

Each number is a count of qualifying dispatches out of 18 per policy, or a count of qualifying blocks in the final row. The current command gained one qualifying dispatch over its capacity-matched delayed version in each validation run. The simpler trend already achieved the maximum on these traces. The recorded 15-cycle outcome spans were 14.86–15.16 s and 14.93–15.04 s. The acquisition scripts establish host call order within a cycle. The replay tests information at that boundary and measures no inspection effects or wall-clock communication latency.

The two validation recordings are distinct TCLab executions with a shared setpoint schedule, one active heater and both temperatures available. The source provides no device identifiers. These recordings had already been used for [controller and plant analyses](../../integrated-correction/general-framework/generative-basis/inquiry-correspondence), and were held out from fitting or selecting these alert rules. The [protocol](PROTOCOL.md), [source hashes](FREEZE.json), runner and synthetic tests were committed in `83ede5184` before reading the validation outcomes for this comparison. The [receipt](result.json) preserves the frozen outcome, dispatches and candidate predictions.

Run from the repository root with Python 3.11 or newer.

```sh
python3 -B -O experiments/limited-sensor-oversight/multirun/test_replay.py
python3 -B -O experiments/limited-sensor-oversight/multirun/replay.py --verify
```

## Post-run interpretation

Only mixed blocks let the choice among the six origins change whether a dispatch qualifies. The temperature trend and current-command rule both found a qualifying origin in every mixed block. They dispatched at different origins in 7 of 18 blocks on each recording, including one mixed block each time.

| Validation recording | No origins qualify | All six qualify | Mixed |
|---|---:|---:|---:|
| First | 11 | 4 | 3 |
| Second | 12 | 4 | 2 |

To recount from the receipt, count true `events` flags in each run's `blocks` (zero, six, or between) and compare `dispatch_origins.fresh_command` and `dispatch_origins.trend` block by block. The fresh and delayed rules had the same feature count, with separate training fits and thresholds. The gain of one qualifying dispatch per run compares the two fitted policies. The effect of delaying the command at inference with weights, scaling and threshold held fixed remains unmeasured.
