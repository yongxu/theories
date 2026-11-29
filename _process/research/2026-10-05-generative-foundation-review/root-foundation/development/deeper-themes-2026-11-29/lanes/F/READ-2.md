# Lane F: second independent read

Read only, against REPORT.md of 23:46. The focus files match the copies built at 23:44 (`cmp`), and the audits are clean.

1. **The SGD sibling goes unnamed** (FixedShareReading.lean:35, 60). LANE-F.md asks for a comparison with `NonStationarySGDTracking.lean`, and cx.out:23 made one, but the revised report drops it. `mix_keeps_margin_iff` and `after_within_margin` are the 1-D, noise-free, μ = L = 1 case of `moving_target_sgd_certifies_kernel` (:502) and its walls (:823, :884), with η = f/(r+f). Here the reading mixes after the move (q(M+d) ≤ M) and works over naturals. The report should say what is new: the exact iff, time-varying weights, the converse, the settling rate. Try `Becoming.Viability` (`certificate_disturbed_iff`, `Certificate.kernel`, `history_reach`) in place of the hand induction, or say why not.

2. **The tree moved during this read.** At 23:53, `ReadingWeight.lean` changed and `WeightedReadingExcess.lean` and `age-fit/` appeared. Neither build.log nor REPORT.md covers them.

3. **The fixed-share bound is said twice** (FixedShareReading.lean:77, ReadingSettling.lean:11). `fixed_share_tracks` follows from `fixed_share_settles` with s = 1 and C = E₀ ∸ pd. Keep one.

4. **The half-share witness joins by recognition** (IntermittentReading.lean:16). It is stated with its own e and x, not as an `after` course or against `lag_escapes_of_fading_new_share`. It meets every premise but `fades` only by hand. Proved: small shares on every tail are necessary, and eventually small shares are sufficient but not necessary. No witness shows small shares on every tail are insufficient. No iff is claimed, so this is open, not wrong.

5. **The firewall join is now by proof** (CensusFirewall.lean:53). The proof term calls `TimedResponse.answer_alike_before` (:79) with the whole part as source and `respondsThroughCoupling_withhold`. `restrict` (:62–78) narrows inputs to the declared source through Taking, Acting and `pos_of_withheld_pos`. No other stock proof calls `respondsThroughCoupling_withhold`. `read_alike_of_inactive_before` is the empty-source case. `read_alike_of_full_after` (:108) composes with `room_after_lasting`. Its `bounded` and `persists` cover all t ≥ T, wider than the T ≤ s < D it uses. `earlier_gift_remains` meets every other premise and drops unreachability alone.

6. **The settling threshold is crude** (ReadingSettling.lean:17). The rate C(p/k)ⁿ is exact. The threshold pC ≤ p+n is linear in C, against about p·ln C for the geometric rate. No sharpness is claimed.

7. **Round 1.** Fixed: #1, #2 (named, any T), #5, #6, #7 and #9. #4 and #8 hold. In #3 the imports are fixed (`ReadingLag` imports only `Prelude`), but the weak reuse stands untold. Seventeen of TriangleFit's 23 lines reindex, and `window_mean_lag` enters only at q = id, d = 1.

Verdict: stands narrower: name `SGDTracking` as the ℝ sibling of `mix_keeps_margin_iff`/`after_within_margin`, say what is new, and try `Viability`; keep one fixed-share bound; rebuild and re-report the tree changed at 23:53 before landing.
