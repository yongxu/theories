# Ruin and time

**`kelly_numeraire`.** At each fixed horizon, a policy staking at most its positive grid size c after every history reaches r times Kelly wealth on at most 1/r of the weight (r>0, S=p+q>0). Kelly wealth is W(2p,2q)/Sⁿ on every grid, where W is the course weight. With adaptive wealth numerator H, the count is r·mass[r·W(2p,2q)·cⁿ≤H·Sⁿ]≤Sⁿ for all natural p,q,r,n. Breiman’s almost-sure optimality concerns infinite courses.

**`below_every_fraction`.** If G(u,d)=uᵖdᑫ<c^S, then for every natural r,f, eventually r·mass[cⁿ≤f·W(u,d)]<Sⁿ at every horizon. For f>0, wealth falls below 1/f of its start on a share tending to one. With p=q=1 and (u,d,c)=(15,6,10), the mean grows as (21/20)ⁿ.

## Proofs and walls

- `stakeWealth_const` gives W(c+a,c−a) for constant stake a. The newest outcome heads the list.
- `adaptive_total` pairs extensions using `total_extend`. Under the cap, their unweighted sum over n steps is (2c)ⁿ.
- `kelly_factors` gives numerators 2p,2q for q≤p on c=S.
- `kelly_wealth` identifies the constant stake p−q there with W(2p,2q).
- `holding_weight` gives W(c,c)=cⁿ.
- `scaled_weight` gives W(su,sd)=sⁿW(u,d) through `weight_mul`. The numeraire proof sums the threshold inequality using `total_le_mem` and cancels the positive adaptive total.
- `numeraire_attained` gives equality for fair all-in, p=q=c=1 and r=2ⁿ, through `allIn`.
- `numeraire_walls` gives one-step violations 4>2 at c=0 and 3>2 at c=1 with stake 2.
- `scaled_holding_gap` uses `FreeEnergyCounting.bernoulli`. For A<cᵐ, m>0, choosing s=m·c^(m−1)+1 gives sc>0 and sᵐA<(sc−1)ᵐ.
- `below_every_fraction` calls `bet_hedging` at (su,sd) against (sc−1,sc−1), then `powers_outgrow` and `mass_mono`. Using f+1 covers f=0. At f=1 the conclusion specializes to the existing holding comparison.
- `fraction_without_gap` gives mass Sⁿ whenever u=d=c and f=1.

## Existing results

- `mean` gives weighted sum (pu+qd)ⁿ through `weight_mul` and `total_weight`. The unweighted constant-stake case uses `total_weight` at (c+a,c−a).
- `allIn_indicator` identifies survival-weighted W(p,q) with W(p,0), giving `allIn` survival mass pⁿ.
- `mean_max` and `mean_max_n` uniquely maximize the mean at a=c for q<p, a≤c, at one and every positive horizon.
- `survives` gives positive wealth for a<c. `no_uniform_floor` takes stake 1/3 below any positive floor.
- `kelly` bounds the scaled block for q≤p, a≤c, with equality iff Sa=c(p−q). `kelly_ahead` gives a winning share tending to one against each other fixed stake on c=S.
- `scale_block` multiplies G by s^S under common scaling. `shifted_product` gives W^S·dᵗ=Gⁿ·uᵗ for x wins, y losses, qx=py+t and n=x+y.
- `beyond_gap` gives mᵗaⁿ<bⁿ if a<b, maᵏ≤bᵏ, kt<n. `base_pos` recovers a>0 from n,aⁿ>0.
- `reversed_gap` forces n≤kt on supported reversed endpoints when A=G(u,d)<B=G(v,z), uzAᵏ≤Bᵏ, k>0, qx=py+t.
- `bracket` places n between successive multiples of k>0. `typical_order` bounds reversal-or-tie share by C/n for A<B, n>0.
- `bet_hedging` gives vanishing reversal-or-tie share for A<B even with higher mean for A. `bet_hedging_witness` exhibits means 19/15 and 1.
- `above_start_rises` gives 8/27<48/81. `mean_max_tie` ties fair all-in with holding.
- `kelly_equality_fails_below_even` refutes truncated equality at (p,q,c,a)=(1,2,3,0). `boundaries` checks zero loss weight, ruin, copied draws and identical factors.

## Verification

At (p,q,c)=(2,1,3), staking 1 initially, then 0 after a win or 2 after a loss, gives numerators 12,12,10,2. Lean and Python agree on event masses 4 and 0 out of 9 at r=1,2, and on half-start counts 11/16 and 42/64 at n=4,6. All 95,732 positive-factor and 4,572 supported zero-parameter cases passed.

The horse-race reading recognizes `FreeEnergyCounting.bound` at any fixed positive odds under full investment. `kelly` calls `two_parts`. [Chapter paragraph](HOME-draft.txt) · [Draft record crediting row MP’s critic](record-draft.json)

One scratch build checked 665 lines, 34 theorems and 37 declarations. All 22 previous theorem signatures match. The core landing receipt is pending. [Lean module](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RuinAndTime.lean) · [Build output](scratch-build.json)

```json
"unclean": [],
"with_axioms": {}
```
