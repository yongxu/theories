# A scarce downstream reading in a temperature warning system

AI-written, 29 November 2026. Frozen before the first interpretation of the validation sensor values in this study.

## Question

Does spending a limited sensor read when forecast uncertainty reaches the remaining alarm margin improve ten-second warnings against simpler uses of the same read? The [alignment foundation](../../theories/becoming/ALIGNMENT-FOUNDATION.md) relates the time a diagnostic becomes informative to the time left to act. The engineering hypothesis here is that timing a read by error and margin will lower alarm cost. The formal results give no expected effect size or guarantee that this particular scheduling heuristic works. The read can change the warning a model issues. The historical heater trajectory, and hence the target, is fixed throughout the replay.

## Source and separation

Park, Martin, Kelly and Hedengren recorded physical Arduino heater experiments and supplied a non-neural system-identification script. Their source archive is preserved with [provenance](../../sources/tclab-benchmark/README.md). Use the separate single-heater identification and validation recordings in the original ZIP, with the exact member hashes in FREEZE.json. Its acquisition script describes the input programme for the validation run. During design we inspected that documentation, archive filenames, checksums, and training column ranges. We did not inspect validation temperatures, plots, prediction summaries, or candidate scores. The archived public data predates this study. Earlier project analyses worked on other two-heater and controller traces. The single-heater CSVs have distinct checksums, and we found no prior use of this single-heater split in a project experiment. The future command schedule, although documented, is unavailable to every monitor at issue time.

## Decision and clock

The action is to send or withhold a warning. At every recorded sample, predict whether downstream sensor T2 will exceed the training threshold ten seconds ahead. An origin targets the first sample timestamp at or after its due time and at most 1.5 seconds late. The comparison uses all such origins in complete 30-second issue blocks with ten seconds plus tolerance of follow-up. All arms observe the current and preceding H1 command and T1 temperature. H2 remains off. T2 is normally hidden. Each arm can query the *current* T2 exactly once per scored 30-second block, immediately before its warning. Each arm uses identical data access, forecast model, score and read budget. The acquired T2 replaces the state estimate and may improve later forecasts. Every arm must make its read when the block offset first reaches 28 seconds if still unused.

Elapsed time uses the archive's Time column throughout. The authors' validation acquisition script writes its sample counter with nominal one-second sleeps, so a recorded ten-second target is a nominal inventory of time, with no independent measurement of physical request latency. Only the captured prefix and bought sensor values enter a policy. Inquiry costs one logical read. No physical sensing cost, alarm threshold, shutdown policy, hardware intervention or effect of heating control was measured in this comparison.

## Training, calibration and competing policies

Keep training rows in chronological order. Fit on the first 60%, calibrate on the next 20% and select schedule settings on the last 20%. Reset state at each boundary, with initial T2 estimate equal to visible T1. Keep the fitted weights fixed for the validation recording. The alarm limit is the nearest-rank 75th percentile of T2 on the fitting portion. Train two standardized ridge regressions with penalty 0.001 times sample count on non-intercept coefficients. One estimates current T2 from two downstream lags, two command samples and two upstream temperature samples. A direct ten-second model uses the same visible features with the current and previous downstream values. During replay these are estimated except when bought. This is an independently implemented regularized predictor on the authors' data, inspired by their order-two ARX script.

Calibrate on the first-sample schedule. Add the 80th percentile of signed forecast residuals to the forecast when making cost-sensitive warnings. Estimate an uncertainty radius by the 80th percentile of the absolute shifted pre-read residual within age bins 0–10, 10–20 and 20+ recorded seconds since last read. Take the cumulative maximum so increasing age cannot lower the radius. Initially use the oldest bin. Only fitting and calibration see training targets densely.

| Policy | Causal rule for buying the one read |
|---|---|
| Margin | Buy when distance between the cost-adjusted forecast and alarm boundary is at most a multiple of the present age-bin radius. |
| Risk trigger | Buy when the cost-adjusted forecast reaches the alarm boundary minus a multiple of the oldest-bin radius. |
| Trained periodic | Use the fixed phase with lowest training-selection loss among integer seconds 0 through 28. |
| Fixed early, middle, late | Use phases 0, 15, 28 respectively. |

Select each adaptive multiple from 0.5, 1, 2 on the final training portion using its own weighted loss. Break ties with the first listed candidate. The trained periodic baseline similarly chooses the earliest optimal phase. On validation the primary contrast is against the lowest cost of **all five** prespecified simpler controls, reporting tied controls and every individual result. This conservative comparator can be stronger than the control selected using training alone.

## Outcome and interpretation

Primary loss is four times the number of missed positive forecasts plus the number of false alarms. Report the denominator, class support, unweighted Celsius MAE, exact query times, descriptive within-block losses, and lead times for upward threshold crossings. For a crossing in the complete issue window after at least ten seconds, lead is the earliest active warning strictly before the crossing and within the preceding ten recorded seconds. It can reflect a persistent alarm. The primary target remains the temperature at the forecast deadline. A claimed advantage requires strictly lower primary loss than the best simple control. Equal cost is a tie. Higher cost is a defeat. A single target class or fewer than two eligible upward crossings makes the event interpretation inconclusive, even if the observed cost differs. Retain all outcomes.

Overlapping targets and blocks belong to the same physical run. They cannot supply independent trial counts or confidence limits for deployment. Source issues, budget mismatch or unavailable windows are recorded as failures before a new study is attempted. The frozen code may be run on generated fixture values for implementation checks before opening validation. No refits, second holdouts, threshold revisions or alternative winning endpoints belong to this experiment.
