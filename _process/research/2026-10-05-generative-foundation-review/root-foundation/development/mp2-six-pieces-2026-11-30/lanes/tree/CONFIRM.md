The revision is ready to land once one stale docstring is fixed. On `confs` (line 122) it still says "that it lists each tree of depth `n` once is not stated", which the new `mem_confs`, `full_of_mem` and `distinct_confs` now state, and the module header now claims too. I read the file without building. Every new theorem checks by hand and holds numerically, and the report's section 4 is accurate.

**1. The nine findings**

1. Lower bound at the threshold: handled. `threshold_floor` is now `q ≤ p → 3·whole n ≤ (n+3)·reached n`, by a different and sound route (see `threshold_floor` below).
2. Missing companions of `share_floor`: handled. (a) is `share_nonrising`; (b) is covered by the bound `floor_limit`.
3. The "fixed point" sentence: handled. It is removed from the header and from `share_floor`; no sentence now claims it.
4. Each tree listed once: handled in the Lean. The `confs` docstring at line 122 was not updated and now contradicts the header.
5. Sweep missed stock neighbours: handled. `Flow.count_le` and `VotedElimination.survivors_first_moment` are cited as neighbours in the header and the report.
6. Depth `4b` in `share_falls`: handled in wording. The docstring says `4b` is not the least depth; no sharper depth was added, which is acceptable.
7. Harris remove: handled. The docstring now says Harris is for rising events and these two are falling, on disjoint coordinates.
8. Depth-3 tests go through the recursion: not changed. This was low severity and stays disclosed.
9. `mass_none` wrongly listed as used: handled. It is gone from the report and the file.

**2. What is new or changed**

- **`Full`** is the right notion of a tree of depth `n`: a leaf at 0, and a node over two subtrees of depth `n` at `n + 1`.
  - `mem_confs` says every full tree is listed.
  - `full_of_mem` says only full trees are listed.
  - `distinct_confs` says nothing is listed twice, built from `graft_inj`, `distinct_branches` and the stock `SituationTraces.distinct_openSteps` and `distinct_map_on`.
  - Together they say each tree of depth `n` occurs exactly once. `distinct_bools` and `mem_branches` are sound.
- **`threshold_floor`** (with `lower3_core`, `key3`, `four_form`, `three_mul`, `four_sum`, `reached_le_whole`): the route is sound. I traced it in my own symbols (`T = whole n`, `S = reached n`), with `σ = (p+q)·S`, `A = (p+q)·T`, `B = p·S`, `H = A − B`.
  - `q ≤ p` is used only as `σ ≤ 2B`.
  - `grow` (with `σ + (A+e) = 2B + 2H`, `e = A − σ`) gives `σ(3A + e) ≤ 4(A+H)B`.
  - `key3` with `Z = 3A` gives `12A² ≤ (3A+σ)(3A+e)`.
  - The hypothesis `3A ≤ m·σ` gives `3A + σ ≤ (m+1)·σ`. Cancelling `σ > 0` and the factor 4 gives `3A² ≤ (m+1)(A+H)B`.
  - When `σ = 0`, the hypothesis forces `A = 0`.
- **Numerical check.** For every `(p, q)` in `0..4 × 0..4`, plus (7,3), (10,9), (9,10), (3,1) and (100,99), at depths 0 to 8, I found no violation of:
  - `threshold_floor` (for `q ≤ p`);
  - `share_le_four_over` (for `p ≤ q`);
  - `share_nonrising` (all pairs, including `p = 0`, `q = 0` and both zero);
  - `share_floor` and `floor_limit` (for `q ≤ p`).

  I also confirmed that the recursion equals full enumeration at depths 0 to 2 for all 25 pairs.
- **`Witness.three_sharp`**: `3·4 = 4·3` at `(1,1)`, depth 1. That rules out any whole-number constant above 3 in the shape `c·whole ≤ (n+c)·reached`. Its docstring says "cannot be raised", which is right for that shape.
- **`share_nonrising`**, through `floor_step` and `nonrising_core`: sound.
  - `floor_step` gives `p·A ≤ q·A + p·B`: from `share_floor` when `q < p`, and directly when `p ≤ q`.
  - From that, `p·H ≤ q·A`, then `(A+H)·p ≤ A·(p+q)`. So `reached (n+1)·whole n = (A+H)·B·T ≤ S·A² = reached n·whole (n+1)`.
- **`floor_limit`**, through `gap_identity` and `limit_core`: the induction checks line by line.
  - `p·p·S = c·A + D`, where `D` is the gap above the floor.
  - `D + p·H = q·A`, and `p(A+H) + D = cA + 2qA = (p+q)A`.
  - `gap_identity` with `P = p(A+H)`, `V = cA`, `U = 2qA` gives the bound after dropping `D²`. The inductive bound `D·G ≤ K·q²·W` (`G = (p+q)^n`, `K = (2q)^n`, `W = whole n`) then gives the `2q·(p+q)` factor.
  - At `n = 0` it is an equality: `p² = (p+q)(p−q) + q²`.
  - In shares: `p²·(s − s*) ≤ q²·(2q/(p+q))^n`. By hand, the exact step is `δ' = δ·(2q/(p+q) − κ²δ)` with `κ = p/(p+q)` and `δ = s − s*`, so the stated rate is the one the theorem gives.
  - Numerically, gap ÷ bound settles at a positive constant (about 0.65 at (2,1) and 0.51 at (3,2) by depth 9). So `2q/(p+q)` looks like the exact asymptotic rate. That is a numerical observation, not proved, and the report is right not to claim it.
  - With `share_floor`, the share lies between `s*` and `s* + (q/p)²·(2q/(p+q))^n`, so the floor is the limit when `q < p`.
- **Header and docstrings.** Apart from line 122, there are two small points, both low:
  - "**The floor is the limit**" (header line 34) sits beside "Not here: the limit of the share as a real number" (line 76). Better: "the two bounds squeeze the share to the floor; the limit itself is not stated as a real number."
  - "the reciprocal growing by at most `1/3`" (line 42) describes how the induction works, not a stated theorem. It could be marked as a description of the proof.

  The readings stay marked as readings, and no sentence claims a percolation threshold or a phase transition.

**3. A telling for a reader of the map**

On the binary tree of depth `n`, each link is kept with natural weight `p` or dropped with weight `q`, independently. The module counts exactly the weight of configurations in which kept links join the root to depth `n`. It proves the recursion of that weight as a theorem about the listing, which contains each tree once, and shows that the two subtrees' failures multiply. For all `p` and `q`, the share joined never rises, and it is at most `(2p/(p+q))^n`. Where `q < p`, the share stays above `(p−q)(p+q)/p²` and exceeds it by at most `(q/p)²·(2q/(p+q))^n`; at `p = q` it lies between `3/(n+3)` and `4/(n+4)`. So, with `0 < p + q`, a positive floor on the share holds at every depth exactly when `q < p`. Read as a lineage with two possible continuers each, it persists exactly when the mean number of continuers exceeds one; that any actual lineage meets these premises is not claimed.

**4. Verdict**

Ready after one fix: remove the clause "that it lists each tree of depth `n` once is not stated" from the `confs` docstring at line 122, or replace it with a pointer to `mem_confs`, `full_of_mem` and `distinct_confs`. The two header wordings above are optional. Nothing in the Lean blocks it.
