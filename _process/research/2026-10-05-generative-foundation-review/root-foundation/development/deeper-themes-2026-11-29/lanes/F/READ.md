# Lane F: independent read

Read only; the build logs show `unclean: []` and `with_axioms: {}`. RLC means `overlay/Becoming/ReadingLagAndCensus.lean`; CRF means `fit/Becoming/CensusReadingFit.lean`.

1. **The firewall join is thin (RLC:293).** `read_alike_of_inactive_before` proves the levels equal on every condition through D, then weakens that through `coupling_of_levels`. The reader's coupling does no work: any readout fixed by the levels through D would do. It calls neither firewall law, `TimedResponse.answer_alike_before` nor `coupling_alike_before`. It is a recognition; what is proved: an inactive withheld part leaves the levels alike through D.

2. **The census–readout join is only an unnamed `example`** (CRF:28–41). Nothing in the overlay lands it, and it covers T = 0 only.

3. **The triangle union is honest by count, but the reuse is weak** (`fit/Becoming/TriangleFit.lean`). `HandoffOptionEntry.lean`:644–704 is 61 lines, against 23, or 42 with the window proof. The new law enters only as the triangle-number sum (q = id, d = 1, S = 0; line 27); 17 of the 23 lines reindex. Landing it would add `Propagation`, `TimedResponse`, `Response` and `Counterfactual` to `HandoffOptionEntry`'s imports, unless `window_mean_lag` moves to a low module. The report omits this.

4. **The census-reading unions by proof hold.** `Retaining.lean`:392–411 goes from 20 lines to 6, and `Feedback.lean`:370–378 from 9 to 3. The shared lemma (`WithheldReading.lean`:14–24) is 11 lines, for a net saving of 9. There is no cycle; statements match the stock.

5. **Tracking.**
   - `lag_eq_weighted_age` (RLC:67) is an exact scaled identity, needing no division or positivity premise. Reading it as a mean needs positive total weight, said only in prose.
   - `tracks_all_courses_iff` (RLC:82) is a true iff, sharp over the class: the ramp attains it.
   - `whole_mean_eventually_exceeds` (RLC:43) holds for every S and B, with N = 2B+1, and is exact via `window_mean_lag`. But `rise : ∀ t` is wider than used; only steps from S are needed.

6. **The refutation's witness meets every other premise** (RLC:131). Weights positive, dates in range, total n+2. The newest share falls below 1/k for n ≥ k, and the bound d(n+1)/(n+2) holds for every course moving at most d per step. A single bound for all n (error < d) is not stated.

7. **`lag_escapes_of_fading_new_share` (RLC:179) uses every premise** and fits recursive mixing. Open and unlisted: nothing shows `fades` is needed, since no theorem shows a fixed share keeps the lag bounded. The whole mean is also its case (said twice).

8. **`inactive_giver` (CRF:48) drops `Acting` alone.** It meets balance, `Taking`, withholding, inactivity and `through` at D = 2, and gives level 2 ≠ 0.

9. **Sharpness and vocabulary.** Records search: no restatement. `room_after_lasting` is a near-definitional pigeonhole step through `length_le_of_sub`, using only half of `Census`. The tracking half joins no map law by proof term. `budget` (RLC:83) is a market word; `margin` would fit.

Verdict: stands narrower: tell the readout law as "inactive withheld part ⇒ levels alike through D", not as a case of the firewall; the census–readout join is an example, not a result; move `window_mean_lag` low before landing the triangle union.
