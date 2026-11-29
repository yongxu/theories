# Lane N: independent read

Read without building. The receipts show nine modules with `unclean: []` and `with_axioms: {}`. `cmp` finds round 1's three copies identical.

1. **The noise model is defined twice, and no proof joins the two.**
   - Equal windows use `ReadingSpread.loss` over `Typicality.courses`; weighted readings use `countedError` (ReadingNoiseWeight.lean:14).
   - `shifted_spread` is, by value, `weighted_error` with all weights 1, which needs only the one-sign step.
   - The Typicality join is by proof term: `Typicality.spread 1 1 n` at ReadingSpread.lean:88,92 and `square_gap` at :21. But the full-length spread does work only on the equal-window track; the weighted law calls it at n=1 (ReadingNoiseWeight.lean:23).
   - `sharp_window_bound` and `weighted_error_le_ramp` are one worst-case law written twice. That fold is not done (rule 4).

2. **The width results are about the closed form `numerator`, not `ReadingWindow.error`.** `ReadingWindowOrder` and `Extremes` reach counted error only through `ramp_error`'s right side. Two report sentences combine two theorems that no stated theorem joins:
   - "newest … minimizes error over every width"
   - "also minimizes worst-case error among fixed equal-weight windows"

   The whole-history side of `weighted_pair_beats_both` (ReadingWindow.lean:91) is also `numerator`. These hold by substitution, and corollaries over `error` would close them.

3. **Checks that hold.**
   - **`ramp_error`** (ReadingWindow.lean:40): 4·error = 2^w·w·(d²n²w+4e²), so the mean squared error is exactly (dn/2)² + e²/w. The noise is a fair sign times e, one per reading, over all 2^w histories. There is no clipping, and only the window's rising increments are constrained.
   - **Weighted:** `weighted_error` has no premises. `weighted_ramp_error` needs only the global ramp base+dt and gives (dΣbᵢaᵢ/W)² + vΣbᵢ²/W². `weighted_error_le_ramp` constrains every t<now, wider than needed, as the report says.
   - **Width order:**
     - The pairwise criterion 4v ≤ d²(i+j)(i+1)(j+1) checks.
     - `best_window_iff` is exact, ties included. At d=0 and v>0 it correctly has no minimizer.
     - `improves_newest_iff` is exact. The witness d=2, e=1 has 4 ≥ 2 and meets d>0 and e>0. It refutes the positivity-only claim for equal windows, which the report withdraws.
   - **Previous reading:** `previous_reading_helps_iff` is exact: d² < 2e²m. `some_memory_helps` holds for every natural e>0 and every d. Since d/e ranges over the positive rationals, nothing is lost. A previous share 1/(m+1) helps exactly when m > d²/(2e²). That is not every light weight, and only weights [m,1] are characterized.
   - **Worst case:** the noise term is course-free and the bias is bounded by `window_gap_le_ramp` or `tracks_all_courses_iff`. The ramp d·t is in the class, so the bound is attained and sharp.
   - **Fits:** both compile; their line counts cannot be checked here.

4. **Re-packing and sharpness.**
   - No bias-plus-noise identity in `typicality-by-counting`, `laws-with-noise`, `identical-cells-under-noise` or `additive-part-of-offspring-variance`.
   - The results are exact identities and iff characterizations, with worst cases attained, and constructive: they say which width or weight to pick. The content is the classical bias–variance trade-off, counted exactly.
   - `balanced` and `equal_sign_multiplicity` are near-definitional. The latter's "preserving every mean" needs `total_weight` (ReadingSpread.lean:39).

Verdict: stands narrower: the width and extremes results are proved about the closed form and reach counted error only through `ramp_error`'s value. Typicality's full-length spread works only on the equal-window track, and no proof joins the two noise encodings.
