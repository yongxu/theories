# Lane N — When an older reading helps

**On a ramp of slope $d$, some equally weighted window strictly improves on the newest reading exactly when $d^2<2v$.** Width two then suffices. With unequal weights, a previous reading can help at every positive noise amplitude. These results use a fixed natural-valued course and independent, equally likely noise $+e$ or $-e$ at each observation. The slope and amplitude are natural numbers, and $v=e^2$ is the noise variance.

**One count for both kinds of window.** In `ReadingNoiseWeight`, `counted_block` proves that branching over $k$ consecutive readings of the same natural weight enumerates exactly `Typicality.courses k`, with any remaining readings evaluated from each resulting offset. `loss_eq_countedError` proves the sum of `ReadingSpread.loss` over those histories equals `countedError` on `List.replicate k 1`, before either squared-error sum is evaluated.

In `ReadingSpread`, `balanced` equates the total plus and minus counts. `shifted_spread` uses `Typicality.spread` at length $k$ and `Typicality.square_gap` to give total squared error $2^k((x-y)^2+kv)$ for any fixed displacement $x-y$. `ReadingNoiseWeight.weighted_error` applies this identity to each constant-weight run at its full length. For arbitrary natural weights $b_i$, the mean squared numerator is $(x-y)^2+v\sum b_i^2$. `equal_sign_multiplicity` scales the total of every natural-valued observable by $c^k$ when both signs have weight $c$. For $c>0$, `equal_sign_mean` uses `Typicality.total_weight` to prove positive total weight and equality of the normalized means.

**Error and its worst case.** On $q(t)=B+dt$, `ReadingNoiseCourse.weighted_ramp_error` gives mean squared error

$$
\left(d\frac{\sum b_i a_i}{W}\right)^2+v\frac{\sum b_i^2}{W^2}
$$

for any finite list of past or present observation ages $a_i$ with $W=\sum b_i>0$. The numerator identity includes $W=0$. Repeated dates represent fresh observations. `weighted_error_le_ramp` bounds counted error by the ramp’s when steps from each listed **positive-weight** date to the present have magnitude at most $d$. `window_error_le_ramp` is its unit-weight case on consecutive dates.

For width $w$, divide `ReadingWindow.error` by $2^w w^2$. `ramp_error` gives $R_w=[d(w-1)/2]^2+v/w$ when the $w-1$ increments in that window equal $d$. `sharp_window_bound` gives $R_w$ as an attained upper bound when those increments have magnitude at most $d$. `newest_error` gives $R_1=v$ on every course.

**Choosing by counted error.** For two stretches rising by $d$, `ReadingWindow.ramp_le_iff` and `ramp_lt_iff` equate weak and strict comparisons of normalized counts with comparisons of the closed forms in `ReadingWindowOrder`. For $1\le u<w$, `shorter_window_better_iff` gives $R_u<R_w$ exactly when $4v<d^2(u+w-2)uw$.

Put $T_0=0$ and $T_w=d^2(2w-1)w(w+1)$. Across windows each rising by $d$, `best_window_iff` gives every optimal width, including ties, by $T_{w-1}\le4v\le T_w$. `exists_best_window` gives one with $w\le4v+1$ for $d>0$. `minimax_window_iff` proves the same bracket for worst-case counted error among fixed widths, with steps bounded only inside each window. The admissible ramp attains each maximum.

`improves_newest_iff` gives the strict threshold $d^2<2v$. The conjecture that positive drift and noise suffice fails at $d=2,e=1$, where `newest_best_with_positive_noise` proves width one minimizes error. `whole_error_exceeds` puts whole-history error above $B^2$ once total rise exceeds $2B$. At a common endpoint with whole width $w\ge3$, `two_better_than_both_iff` says width two beats both extremes exactly when $d^2<2v<d^2w^2$.

**How much previous weight helps.** For weights `[m,1]` on the newest and preceding readings, `previous_reading_helps_iff` in `ReadingNoiseWeight` and `ReadingWindow` gives $d^2<2e^2m$. For $e>0$, the previous share $1/(m+1)$ helps exactly when $m>d^2/(2e^2)$. This criterion characterizes only `[m,1]`. `some_memory_helps` supplies $m=d^2+1$. `weighted_pair_beats_newest` verifies that choice on the dated ramp, and `weighted_pair_beats_both` proves its counted error beats both the newest and the whole history at the same endpoint once total rise exceeds $2e$. At $d=2,e=1$, weights $[5,1]$ give mean squared error $5/6$ against the newest reading’s $1$.

**Verification.** Round 1’s `ReadingAge`, `ReadingWeight` and `ReadingLag` were copied unchanged. Direct calls include `newest_error_le`, `lag_eq_weighted_age`, `ramp_gap_eq_weighted_age` and `window_mean_lag`. The former 23-line window-gap proof became a five-line application of the weighted worst-case law. The `sharp_window_bound` proof fell from eight lines to two. Localizing the weighted premise took 21 lines versus five. Including the dated-list conversion, the course module grew from 81 to 113 lines. The encoding and normalization modules grew from 176 to 234 lines. All 11 overlay modules passed the queued scratch build with `unclean: []` and `with_axioms: {}` throughout. Lean entry point (`tmp/deeper-themes-2026-11-29/opens/N/overlay/Becoming/ReadingWindow.lean`) · Before (`tmp/deeper-themes-2026-11-29/opens/N/review-before-build.json`) · Compiled fit (`tmp/deeper-themes-2026-11-29/opens/N/fit-build.json`) · Final build (`tmp/deeper-themes-2026-11-29/opens/N/build.json`)

General centered noise laws, dependent signs and noise correlated with the course remain open here. The real-valued SGD sibling is `ConstructiveSynthesis.SGDTracking.stochastic_rms_tracking_step`.
