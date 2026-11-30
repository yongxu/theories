FW7 went through in full: parts (i) to (iv) of Candidate 2 are all proved, including the finite-alphabet `typical_order`, so nothing was split into a second stage. The module builds clean: `unclean` is empty and `with_axioms` is `{}`. I could not write `REPORT.md`: the harness blocks subagents from writing report files, so the report is below and needs saving to `tmp/frontier-wave1-1201/FW7/REPORT.md` by whoever lands the row.

The module is `/Users/ren/theories/tmp/frontier-wave1-1201/FW7/Becoming/PooledDraws.lean` (`Becoming.PooledDraws`, 1249 lines, 99 theorems). It imports only `Becoming.RuinAndTime` and `Becoming.SurvivingDraws`. Its import closure has 123 modules, and none of them is on the ring-direction list.

**The setting.** There are `n` bearers.
- **Steps:** a step is the list of the bearers' draws, `tuples n = SurvivingDraws.draws [true,false] n`. Its weight, `stepWeight p q`, is the product of `p` for each win and `q` for each loss.
- **Courses:** a course of `T` steps is `groups n T = draws (tuples n) T`, weighted by `groupWeight p q`, so the steps are independent.
- **Factors read off a step:**
  - `pooled u d t = u·wins + d·losses` is what the group's holdings multiply by when each bearer holds one unit. A pooled member holds the product of these over `n^T`.
  - `lone u d t` is the first bearer's own factor, `u` or `d`.
- **Blocks:** `block f w xs = ∏ f(x)^w(x)` is `FreeEnergyCounting.powerProduct`. For two outcomes it is `RuinAndTime.G`.

## 1. Theorems proved (all compile clean)

**(i) The mean is kept**
- `mean_kept`, with no premise. Take `n = m+1` bearers.
  - The weighted sum of the pooled product over `groups n T` is `n^T` times that of the lone product.
  - The lone sum equals `RuinAndTime.mean`'s total `(pu+qd)^T` times `((p+q)^m)^T`.
  - The whole weight is `((p+q)^n)^T`.
  - So after dividing by its `n^T`, the pooled member's weighted endpoint sum equals the lone bearer's at every horizon.
- Supporting lemmas: `sum_pooled`, `sum_lone`, `sum_wins`, `sum_losses`, and `sum_courses` (sums of products over independent steps factor).

**(ii) Ruin deferred, not escaped**
- `ruin_deferred`, with `d = 0` and `u > 0`.
  - The pooled group keeps a positive holding on weight `((p+q)^n − q^n)^T`. These are exactly the courses in which every step has a win.
  - The first bearer alone keeps one on weight `(p(p+q)^m)^T`.
  - The whole weight is `((p+q)^n)^T`.
  - So the per-step ruin share falls from `q/S` to `(q/S)^n`.
  - Supporting lemmas: `survive_step`, `all_lose` (by `SurvivingDraws.mass_all`), `positive_groups`, `survives_groups` and `lone_step`.
- `ruin_in_time`, with `u > 0` and `q > 0`. For every `r` there is an `N` such that for all `T ≥ N`, `r` times the pooled group's survival weight is below the whole weight.

**Shared draws give nothing**
- `copied_no_gain`, with `u > 0`. Suppose the first bearer draws and the others copy it at each step (`copyWeight`). The pooled group then survives on weight equal to `RuinAndTime.mass p q T (0 < weight 2 0)`, which is `p^T` by `RuinAndTime.allIn`, out of `(p+q)^T`. This is the lone bearer's own survival share. The proof goes through `copied_step`, from `copied_does_not_decay` and `copied_event`.
- `copied_factor`: on a copied step the pooled factor is `n` times the lone factor.

**(iii) Typical growth raised**
- `block_raised`, with premises `p, q, u, d > 0`, `u ≠ d` and `n = m+2`. The pooled block is strictly above the block of `n·lone`. The latter equals `n^N·u^(pS^(n−1))·d^(qS^(n−1))`, which is the reader's `n^N·G(u,d)^(S^(n−1))`.
  - Each step satisfies `n^n·u^wins·d^losses ≤ pooled^n` (`amgm_step`, from `mean_two`).
  - The inequality is strict at the mixed step (`amgm_strict`, from `mean_two_strict`).
- `typical_order_parts` is the finite-alphabet typical order, the main new piece.
  - **Premises:**
    - Steps are drawn independently from any listed alphabet with weights `w`.
    - `f` and `g` are given on the alphabet by `partFactor` over finitely many classes (tests). Each class has a positive factor.
    - `block f < block g`.
  - **Conclusion:** there is a `C` such that for every `T`, `T·mass{∏g ≤ ∏f} ≤ C·W^T`.
  - **Pieces:**
    - `pushforward`: a class's image is a two-outcome `Typicality` course.
    - `deviation_mass`: Chebyshev at a class, through `deviates_bound`.
    - `union_deviation`: a union over the classes, through `mass_any_le`.
    - `close_of_not_deviates` and `close_class`: on a non-deviating course every class count is within `h` of its mean.
    - `below_if_close`: there the larger block wins.
    - `margin_of_block`: the margin holds once `h` is a fixed fraction of `T`, using `bracket` and `powers_outgrow`.
    - `cancel_square`: the final arithmetic.
- `pooled_ahead`, with the premises of `block_raised`. There is a `C` such that for every `T`, the courses with `∏pooled ≤ n^T·∏lone` weigh at most `C/T` of the whole. So the pooled member is ahead on a share tending to one.

**(iv) The sign can turn**
- `sign_turns`, by `decide`:
  - `G 1 1 15 6 = 90 < 100`.
  - Two pooled bearers are still below holding: `12·21·21·30 = 158760 < 20^4`.
  - Three pooled bearers are above: `30^8 < 18·27³·36³·45`.
- `lone_ruined`: a lone bearer at `(15, 6)` falls below every fraction `1/f` of holding 10 on a share tending to one (`RuinAndTime.below_every_fraction`).
- `pooled_grows_witness`: there is a `C` such that for every `T`, the courses on which the three-pooled product is at most `30^T` weigh at most `C/T` of the whole.

## 2. What did not go through
Nothing in (i) to (iv) failed. Not reached:
- a transfer cost per step;
- a member who takes from the pool and does not give;
- "the typical factor rises with n".

The reader's "equality exactly where u = d or pq = 0" is not proved in general. Strictness is proved under the premises, and equality is shown only at instances (the walls below).

## 3. Landed laws used or extended
- **Used:**
  - `SurvivingDraws`: `mass_all` (the constant case of `ConditionalWeights.mass_meetsEach`), `whole_draws`, `draw_sum_succ`, `draw_mass_succ`, `copied_does_not_decay`, `copied_event`, `mass_any_le`, `draw_support`, `sum_*`.
  - `ConditionalWeights`: `deviates_bound`, `mass_split`.
  - `RuinAndTime`: `mean`, `allIn`, `G`, `bracket`, `below_every_fraction`.
  - `FreeEnergyCounting`: `powerProduct`, `mean_two`, `mean_two_strict`, `pow_succ_lt_pow_succ`.
  - Also `powers_outgrow`.
- **Extended:** `RuinAndTime.typical_order` (two outcomes) is extended to `typical_order_parts` (any listed alphabet, factors read through classes). It is not literally a case relation, because `typical_order_parts` needs positive factors and `typical_order` allows zeros. `block_raised` with `pooled_ahead` is the spatial twin of `bet_hedging`.

## 4. Walls proved
- `raised_walls`, by `decide`:
  - The blocks are equal at `u = d`, at `q = 0`, and with one bearer.
  - Both blocks are 0 at `d = 0`.
  - An unlike bearer can lose by pooling: holder `(10, 10)` pooled with `(16, 5)` gives `26·15 = 390 < 400`.
- `ruin_wall`, by `decide`: at `q = 0` the pooled group survives every course.
- `copied_no_gain` and `copied_factor` are general theorems, not instances.

## 5. Build
- **Last `scratch_build` output:** `"ran": ["Becoming.PooledDraws", "BecomingPooledDrawsAxiomAudit"]`, `"unclean": []`, `"theorems": 99`, `"declarations": 119`, `"with_axioms": {}`.
- **Lean runs used:** 10 of 60, each a scratch build of this module only. No full build or test suite was run.

## 6. Sentences in the reader's report or the row that the Lean shows to be overstated
- **Row FW7:** "with u ≠ d positive the pooled geometric block exceeds the lone one" also needs `p, q > 0` and at least two bearers. `raised_walls` shows equality at `q = 0` and with one bearer. The reader's own statement of (iii) has `pq > 0`.
- **Reader's sketch, "weighted AM–GM … FreeEnergyCounting has the allocation bound":** only the two-value per-step `mean_two` and `mean_two_strict` were needed, not `bound`.
- **Reader's sketch, "a generalization of `typical_order` … to finitely many":** the proved generalization requires positive factors, so `typical_order` is not literally a case of it.
- **Numbers that check:** the reader's count-form figures hold (`6·9³·12³·15 = 113,374,080 > 10⁸`, the two-bearer block below holding, `0.975` for unlike bearers). The real-valued rates (0.9487, 0.998, 1.0158) are readings and were not checked.