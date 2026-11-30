# Lane N: memory against noise, the timely window (过犹不及 in time)

Folder: `tmp/deeper-themes-2026-11-29/opens/N/`. New core leaf (`Init`-only), for example `Becoming.ReadingNoise`; choose the name by what it proves.

**The wisdom.** 过犹不及: too much is as far off as too little. 中庸's 时中. For a learner, keeping too little lets noise through, and keeping too much falls behind what moves.

**What the stock has.**
- `typicality-by-counting` (`Becoming.Typicality`): with natural weights p and q on two values, the weighted squared deviations of the courses of n steps sum exactly to n·p·q·(p+q)ⁿ. Read the record and the module, and find the exact Lean names.
- Round 1, lane F (`tmp/deeper-themes-2026-11-29/F/overlay/Becoming/`): `ReadingAge.newest_and_weighted_margins` (every rule acting on readings whose newest is a steps old errs ≥ d·a on some noiseless course), `ReadingWeight.lag_eq_weighted_age`, `tracks_all_courses_iff`, `ReadingLag.window_mean_lag` (lag nd/2 for a mean of n+1 readings on a ramp of slope d).
- `laws-with-noise`, `identical-cells-under-noise`.
- Row PL confirms none of its modules has a window mean, a lag/variance split or squared deviations of weighted sums of independent noise; this lane is not theirs. Its pointers:
  - `Becoming.Typicality.typical` / `typical_throughout` already carry a Chebyshev-type second-moment count on Bernoulli courses; check there before writing a new variance lemma.
  - `ConstructiveSynthesis.NonStationarySGDTracking` (stochastic RMS recursion with a drifting optimum) is the reals sibling: tell it beside.
  - PL's unlanded `Becoming.SurvivingDraws` (branch `claude/probabilistic-learning-20261129`) has i.i.d. draws from a weighted list (`drawWeight`, `draws`, `mass_all`). Use it only if you need noise from a general weighted list, and then say so in the report, since it is not on main.

**Target.** Readings are a course moving d per step plus independent noise. Noise takes the values +e and −e with equal natural weights (or a general finite noise law of weighted mean zero, if that costs little more). Counted over noise courses with their weights:
1. **An exact identity.** On the ramp of slope d, the weighted sum of squared errors of the mean of the last w readings equals the total weight times (lag² + v/w): lag = d(w−1)/2 and v the noise variance, in scaled naturals or integers. The cross term vanishes because the noise has mean zero. That is where `Typicality`'s identity should enter, by proof term.
2. **The general weighted form, if it can be stated sharply.** For natural weights wᵢ on readings of ages aᵢ, the squared error is (d·weighted mean age)² plus v·Σwᵢ²/(Σwᵢ)², exactly, on the ramp. The first term is bias from age; the second is noise left by too few readings.
3. **Both extremes fail.**
   - Keeping only the newest reading leaves error v, which does not fall.
   - Keeping everything has error growing without bound on the ramp (F's `whole_mean_eventually_exceeds`, squared).
   - Some finite window does better than both whenever v > 0 and d > 0, at stated sizes.
   - Give the best window (or a sharp bracket for it, such as w³ near 2v/d² up to rounding), proved, not argued.
4. **The worst case over courses** moving at most d per step, if reachable. The ramp attains the bias term (F's laws); say whether the same window bound holds for every such course.

**Tests that could fail.** The identity must use `Typicality`'s theorem by proof term, or it is not this join; report that if so. If (2) or (4) is false as phrased, give the sharpest true statement and the witness. Say plainly what remains outside: noise that is not independent, and noise correlated with the course.
