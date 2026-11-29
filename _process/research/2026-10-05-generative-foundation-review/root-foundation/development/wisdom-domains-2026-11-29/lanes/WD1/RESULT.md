With independent win and loss weights p>q>0, staking everything at even money uniquely maximizes mean wealth at every positive horizon. On the grid with denominator S=p+q, the Kelly stake p−q beats each other fixed stake on a share of courses tending to one. It holds back a fraction 2q/S. The all-in stake survives only on all-win courses. Their weight is pⁿ out of Sⁿ. [Lean module](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RuinAndTime.lean)

**Theorems added or revised**

Write a for the amount staked out of c. For c>0 the wealth multipliers are (c+a)/c and (c−a)/c. Write G(u,d)=uᵖdᑫ for the product over p wins and q losses.

- `mean_max` bounds the one-step mean numerator by 2pc for q<p and a≤c, with equality exactly at a=c.
- `mean_max_n` joins `mean_max` to `mean`. At n>0 the weighted endpoint sum is at most (2pc)ⁿ, with the same equality condition.
- `kelly` applies `two_parts` and `proportional_of_two_parts_eq` to give S^S·G(c+a,c−a) ≤ c^S·G(2p,2q) for q≤p and a≤c, with equality exactly when Sa=c(p−q). Both mean and Kelly counts allow c=0. Kelly also allows q=0.
- `bet_hedging` eventually bounds r times the weight of B’s ties and losses strictly below Sⁿ for every natural r when G(A)<G(B). If A has higher one-step mean, it has higher mean at every positive horizon.
- `kelly_ahead` applies Kelly’s strict inequality and `bet_hedging` to each a≤S different from p−q when q≤p. For each positive r, Kelly’s share of ties and losses eventually stays below 1/r.
- `mean_max_tie` shows that at p=q=1, all-in and holding everything back tie at every horizon. `kelly_equality_fails_below_even` shows that at p=1,q=2,c=3,a=0 the stake satisfies the truncated equation while its scaled block falls strictly below the bound.
- `boundaries` checks full supported survival with q=0, ruin after one loss, copied-draw survival 2/3 versus independent survival 4/9, and identical types tying.

**Supporting results**

`mean` gives the weighted endpoint sum (pu+qd)ⁿ through `weight_mul` and `total_weight`. `allIn_indicator` identifies the surviving contribution with the (p,0) course weight, giving `allIn`. `survives` proves positivity for a<c on every finite course. `no_uniform_floor` takes stake 1/3 below any positive floor by repeated losses.

`scale_block` scales G by s^S when both factors scale by s. `shifted_product` gives W^S·dᵗ=Gⁿ·uᵗ for endpoint W with x wins, y losses, n=x+y and qx=py+t. `beyond_gap` gives mᵗaⁿ<bⁿ from a<b, maᵏ≤bᵏ and kt<n. `base_pos` recovers a>0 from aⁿ>0 and n>0. For A=(u,d), B=(v,z), and G(A)<G(B), `reversed_gap` forces n≤kt on a positive-weight course where B ties or loses, given qx=py+t, k>0 and uz·G(A)ᵏ≤G(B)ᵏ. `bracket` places n between successive multiples of k>0. `typical_order` uses `deviates_bound` to bound the share of ties and reversals by C/n for n>0, with C fixed by the weights and factors.

`bet_hedging_witness` checks weights 2:1 and factors (9,1) versus (5,5), with mean numerators 19 and 15 and blocks 81 and 125. `above_start_rises` refutes monotone decay of the strict above-start share for stake 4/5. It rises from 8/27 at step three to 48/81 at step four.

**Verification and scope**

All requested fixes were applied. The 435-line module passed one queued scratch build with 22 theorems, 24 declarations, `"unclean": []` and `"with_axioms": {}`. The enumeration passed all 95,732 frozen cases and 4,572 supported zero-parameter cases. [Build output](scratch-build.json)

The all-win event is recognized in `ConditionalWeights.mass_meetsEach` and PL’s unlanded `SurvivingDraws.mass_all`. EV17’s group-ending theorem is a cited neighbour. The chapter reads finite survival beside 留有余地 (“leave room”) and the warning to Melos in Thucydides V.103. The distinction between time-average growth and ensemble mean is a reading from ergodicity economics of finite-course shares. Applying the independent-draw premise to an actual population remains an empirical question. The draft stays open pending the core receipt. [Chapter paragraph](HOME-draft.txt) · [Draft record](record-draft.json)
