All six items are done and the rebuild is clean: `unclean: []`, `with_axioms: {}`, 78 theorems. All three medium items went through as proofs, so nothing new is left unproved.

The harness again refused my write of `REPORT.md` (subagents may not write report files). The `REPORT.md` now in `lanes/tree/` is the round-1 text someone else saved, so it is out of date. The updated report text is below; please save it over that file.

---

# Lane `tree`: a critical weight on the binary tree (`Becoming.TreeThreshold`)

Module: `overlay/Becoming/TreeThreshold.lean` (942 lines, core). It imports `Becoming.ConditionalWeights` and `Becoming.SituationTraces`. Last build: `last-build.log`. Test values written before the first build: `TEST-VALUES.md`.

## 1. What the lane proves

Take the binary tree of depth `n`. Each link is kept with natural weight `p` or dropped with weight `q`, independently. `confs n` lists each tree of depth `n` exactly once. `whole n` is the weight of all configurations, `reached n` the weight of those where the root is joined to depth `n` by kept links, and `cut n` the weight of the rest.

- **Recursion.** As theorems about the ensemble: `whole (n+1) = ((p+q)·whole n)²` and `cut (n+1) = (p·cut n + q·whole n)²`. The subtrees' failures multiply.
- **The share never rises**, for every `p`, `q`, `n`.
- **Three regimes, each a finite statement in natural numbers for every `n`.**
  - Below: the share is at most `(2p/(p+q))^n`, by a first-moment count.
  - Above (`q < p`): the share stays at or above `(p−q)(p+q)/p²` and comes down to it. The excess is at most `(q/p)²·(2q/(p+q))^n`.
  - At the threshold: the share lies between `3/(n+3)` and `4/(n+4)`. The upper bound holds for every `p ≤ q` and the lower for every `q ≤ p`.
- **The regimes are exclusive.** With `0 < p+q`, a positive floor holds at every depth exactly when `q < p`.

## 2. Theorems

All 78 theorems are in `Becoming.TreeThreshold`. "Calls" lists the stock theorems the proof term uses.

**Ensemble and listing**
- `whole_zero`, `reached_zero`, `moment_zero`: the depth-0 values are `1`, by `rfl`.
- `reached_add_cut`: `reached + cut = whole`. Calls `ConditionalWeights.mass_split`.
- `reached_le_whole`: `reached ≤ whole`.
- `Full` (definition), `mem_branches`, `mem_confs`, `full_of_mem`, `graft_inj`, `distinct_bools`, `distinct_branches`, **`distinct_confs`**: `confs n` lists every tree of depth `n`, only those, and none twice. Calls:
  - `mem_openSteps`, `ListTests.mem_bools`, `ListTests.mem_map_of`;
  - `preimage_of_mem_map`, `FinerTraces.of_mem_openSteps`;
  - `SituationTraces.distinct_openSteps`, `distinct_map_on`.

**Mass helpers**
- `mul_congr`, `mass_congr_true`, `mass_plus`, `mass_zero_true`.
- `mass_branches_any`, `mass_branches`. Call `mass_append`, `mass_map` and `mass_mul_left`.
- `branch_whole`, `branch_cut`, `mass_succ` (calls `mass_map`), `not_or_and`.

**Target 1: the recursion**
- `whole_succ`. Calls `mass_product`.
- `cut_succ`: failures multiply. Calls `mass_congr` and `mass_product`.
- `left_fails_mass`, `right_fails_mass`, `both_fail_mass`. Call `mass_first` and `mass_product`.
- `subtree_failures_independent`: `mass(L∧R)·whole = mass L·mass R`. Its docstring now says the Harris equality-case reading is a recognition at a remove: Harris is for rising events, these are falling events on disjoint coordinates.
- `sq_gap`, `branch_split`, `reached_succ_eq` (`reached (n+1) = (A+H)·B`; calls `add_right_cancel`), `succ_form`.
- **`reached_succ`**: `S' + (pS)² = pS·2(p+q)T`.

**Target 2: below**
- `lines`, `moment`, `lines_pos`, `entry_le`.
- `reached_le_moment`. Calls `mass_le_of_entries`. Its docstring now cites `Flow.count_le` and `VotedElimination.survivors_first_moment` as stock neighbours and says the weighted form here calls neither.
- `branch_moment`, `spread_lines`, `moment_succ`, `twice_form`, `moment_step`.
- `moment_closed`: `moment·(p+q)^n = (2p)^n·whole`.
- **`share_le_first_moment`**.

**Target 3: above, and the floor as the limit**
- `grow`, `above_core`, `base_floor`.
- **`share_floor`**: if `c + q = p`, then `c(p+q)·whole ≤ p²·reached`. Its docstring now points to `floor_limit`.
- `floor_step`: `p·A ≤ q·A + p·B` for every `p`, `q`. Uses `share_floor` above the threshold.
- `nonrising_core`, **`share_nonrising`**: `reached (n+1)·whole n ≤ reached n·whole (n+1)`, for every `p`, `q`, `n`.
- `gap_identity`, `limit_core`.
- **`floor_limit`**: if `c + q = p`, then `p²·reached n·(p+q)^n ≤ (c(p+q)(p+q)^n + (2q)^n·q²)·whole n`, with equality at `n = 0`. Calls `Naturals.add_left_cancel` and `Naturals.le_of_add_le_add_left`.

**Target 4: at and below the threshold**
- `four_sq`, `four_mul`, `succ_mul'`, `upper_core`, `upper_hyp`.
- **`share_le_four_over`**: if `p ≤ q`, then `(n+4)·reached ≤ 4·whole`.
- `three_mul`, `four_sum`, `key3`, `four_form`, `lower3_core`.
- **`threshold_floor`** (replaced): if `q ≤ p`, then `3·whole n ≤ (n+3)·reached n`.
- **`at_threshold`**: both bounds at `p = q`, so the share is between `3/(n+3)` and `4/(n+4)`.

**Target 5: exclusive regimes**
- `whole_pos`.
- **`share_falls`**: fails at depth `4b`. Its docstring now says `4b` is not claimed to be the least depth.
- **`floor_iff`**.

**Target 7: the reading**
- `persists_iff_mean_above_one`, marked as a reading.

**Witnesses**
- `values_even`, `values_above`, `values_below`: depths 0 to 2 on the ensemble, by `decide`.
- `moments`: the first moment at `(2,1)` and `(1,2)`, depths 1 and 2.
- `three_sharp`: `3·whole 1 1 1 = (1+3)·reached 1 1 1`. Equality at depth 1, so `3` cannot be raised.
- `depth_three_even`, `depth_three_above`, `depth_three_below`: depth 3 through the recursion.
- All values match `TEST-VALUES.md`.

## 3. Last build

`scratch_build.py` through `mpq.sh` reported `unclean: []`, `with_axioms: {}`, 78 theorems and 96 declarations. The output is in `last-build.log`.

Seven runs were used in all, two of them this round. Round 2's first run failed on two parse errors and a missing line break; its second run was clean.

## 4. Frozen targets

1. **Proved.** `whole_succ`, `cut_succ` and `reached_succ`.
2. **Proved and pushed further**: the exact first-moment identity `moment_closed`.
3. **Proved and pushed further.** The floor is now shown to be the limit, at a geometric rate (`floor_limit`).
4. **Proved and pushed further.**
   - The upper bound holds for every `p ≤ q`.
   - The lower bound is sharpened to `3/(n+3)` for every `q ≤ p`, and `3` is the best constant of that shape.
   - New alongside it: the share never rises (`share_nonrising`).
5. **Proved, and joined into the iff `floor_iff`.**
6. **Joins:**
   - Failures multiply: holds by proof term through `mass_product`. Reading it as Harris's equality case is a recognition at a remove (rising events there, falling events on disjoint coordinates here).
   - First moment: holds by proof term through `mass_le_of_entries` and `mass_product`.
   - Tree as a `WebEnsembles` web: not proved, a recognition.
7. **Done as a reading**, with `RuinAndTime.allIn` cited, not called.

**Coordinator's items, one line each:**
1. Done. `threshold_floor` is now `q ≤ p → 3·whole ≤ (n+3)·reached`. `at_threshold` gives `3/(n+3)` to `4/(n+4)`, and `Witness.three_sharp` shows equality at depth 1. I did not use the sketched route: the proof bounds the reciprocal of the share, which grows by at most `1/3` a level, through `grow` and `key3`.
2. Done: `share_nonrising`, for every `p`, `q`, `n`.
3. Done in 2 runs: `floor_limit`. The header and `share_floor`'s docstring now say the floor is the limit. The route is your sketch made exact: `gap_identity` gives `P(V+D) + D² = V(V+U) + UD`, where `D` is the gap above the floor.
4. Done without axioms: `mem_confs`, `full_of_mem` and `distinct_confs`. The header now states that `confs n` lists each tree once.
5. Done. `Flow.count_le` and `VotedElimination.survivors_first_moment` are cited in `reached_le_moment` and in the header as neighbours, not calls. `mass_none` is removed from section 5 and is no longer in the file.
6. Done: the wording of `share_falls` (depth `4b` not the least) and of `subtree_failures_independent` (rising versus falling events, recognition at a remove).

## 5. Already in the stock

- **Nothing on the threshold itself.** No tree threshold, branching criterion or tree first-moment bound was found in what was read.
- `WebEnsembles` lists "a critical probability on a lattice" as not there.
- **Neighbours of the first-moment step:** `Flow.count_le` and `VotedElimination.survivors_first_moment`. They are cited and not called; the weighted tree form here is a call of neither.
- **What I used, and did not reprove:**
  - `ConditionalWeights`: `mass_product`, `mass_first`, `mass_split`, `mass_map`, `mass_append`, `mass_mul_left`, `mass_congr`, `mass_le_of_entries`.
  - For the listing:
    - `SituationTraces.distinct_openSteps`, `FinerTraces.of_mem_openSteps`, `mem_openSteps`;
    - `distinct_map_on`, `preimage_of_mem_map`, `ListTests.mem_map_of`, `ListTests.mem_bools`.
  - Prelude arithmetic:
    - `add_mul_split`, `mul_assoc_nat`, `mul_turn`, `le_dest`, `add_right_cancel`;
    - `Naturals.mul_mul_mul_comm`, `Naturals.mul_right_comm`, `Naturals.add_left_cancel`;
    - `Naturals.le_of_add_le_add_left`, `Naturals.add_lt_add_left_iff`.

## 6. What stays unproved, and doubts

- **Not here:**
  - lattice thresholds;
  - the giant component;
  - the share's limit stated as a real number (the counts bracket it);
  - extinction as the least fixed point of a generating function;
  - the `WebEnsembles` join.
- **Constants not shown sharp beyond what is stated.**
  - At `p = q` the true order is `4/n`. The upper bound `4/(n+4)` has the right order. The lower bound `3/(n+3)` is optimal only among bounds of the shape `c/(n+c)` (equality at depth 1); asymptotically it is off by a factor of 4/3.
  - The depth `4b` in `share_falls` is not the least.
  - The rate `2q/(p+q)` in `floor_limit` is an upper bound on the contraction, not shown to be its exact rate.
- **The reading of target 7 is a recognition.** That an actual lineage meets the premises is not claimed.

---

Files are in /Users/ren/theories/tmp/mp-round2-2026-11-30/lanes/tree:
- overlay/Becoming/TreeThreshold.lean
- last-build.log
- TEST-VALUES.md
