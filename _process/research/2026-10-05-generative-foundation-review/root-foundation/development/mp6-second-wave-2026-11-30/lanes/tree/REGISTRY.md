# MP6 tree registry

## 1. Core package table

`experiments/integrated-correction/general-framework/generative-basis/lean/becoming/README.md`

**TreeWeb — one new row after TreeThreshold.** The complete row below is the fold state. In the payload insert this row with only the sentence beginning “For all natural `p,q,n` the joined mass” omitted. The fold adds that sentence to the same row. All three direct imports are present in both phases.

```text
| L1 | [`Becoming.TreeWeb`](Becoming/TreeWeb.lean) | binary-tree configurations as courses on a web of kept links (L1 through `Becoming.TreeThreshold`, `Becoming.WebEnsembles` and `Becoming.WebSubcritical`): at depth `n` the codes list every course of `len n` steps once (`code_listing`, `code_count_once`) and preserve every Boolean event’s mass under common natural link weights `p:q` (`code_mass`). From the leaves, no course reaches the root before `n`, and on a full depth-`n` configuration being joined equals root reach at `n` on its code (`root_before`, `joined_root`, `exactly_root`). Each vertex has in-degree at most two and a listed position determines its link (`treeUps_degree`, `treeUps_oneLink`). For all natural `p,q,n` the joined mass times `(p+q)^n` is at most `(2p)^n` times the whole mass (`TreeThreshold.share_le_first_moment` in this module, through `WebSubcritical.target_bound`). At fixed depth the joined share is nondecreasing when `p·q′ ≤ p′·q` (`reached_share_mono`). On the outward web the all-kept paths to any two vertices are positively correlated in mass, as are their complements (`keptPaths_correlate`). The tree coding with separate weights per link and a floor for other webs containing the tree remain open. |
```

**Fold — replace the TreeThreshold row.**

Old

```text
| L1 | [`Becoming.TreeThreshold`](Becoming/TreeThreshold.lean) | a critical weight on the binary tree (L1 through `Becoming.ConditionalWeights` and `Becoming.SituationTraces`): each link of the full binary tree of depth `n` is kept with weight `p` or dropped with weight `q`, every configuration is listed once (`confs`, `mem_confs`, `distinct_confs`), and the root is joined to depth `n` where a line of kept links runs to a leaf; the failures of the two subtrees multiply (`cut_succ`, with `whole_succ`, through `ConditionalWeights.mass_product`); the joined weight is at most the weighted count of kept lines, `reached n · (p+q)^n ≤ (2p)^n · whole n` (`share_le_first_moment`), so the share falls geometrically where `p < q`; where `q < p` the share is at least `(p−q)(p+q)/p²` at every depth and is squeezed to that floor (`share_floor`, `floor_limit`); at `p = q` it lies between `3/(n+3)` and `4/(n+4)` (`at_threshold`, from `threshold_floor` and `share_le_four_over`); the share never rises with depth (`share_nonrising`); for `0 < p + q`, a positive floor holds at every depth exactly when `q < p` (`floor_iff`), read as a binary lineage that persists exactly where its mean number of continuers exceeds one (`persists_iff_mean_above_one`, a reading). Not a lattice threshold, and not the giant component of a random graph |
```

New

```text
| L1 | [`Becoming.TreeThreshold`](Becoming/TreeThreshold.lean) | a critical weight on the binary tree (L1 through `Becoming.ConditionalWeights` and `Becoming.SituationTraces`): each link of the full binary tree of depth `n` is kept with weight `p` or dropped with weight `q`, every configuration is listed once (`confs`, `mem_confs`, `distinct_confs`), and the root is joined to depth `n` where a line of kept links runs to a leaf; the failures of the two subtrees multiply (`cut_succ`, with `whole_succ`, through `ConditionalWeights.mass_product`); for all natural `p,q,n` the exact weighted line count satisfies `moment p q n · (p+q)^n = (2p)^n · whole p q n` (`moment_closed`). The joined-mass bound `reached p q n · (p+q)^n ≤ (2p)^n · whole p q n` now stands in `Becoming.TreeWeb` (`share_le_first_moment`, the web bound at in-degree two). For `q < p`, writing `c+q=p`, the joined share is at least `c(p+q)/p²` and exceeds it by at most `(q/p)²·(2q/(p+q))^n` (`share_floor`, `floor_limit`). At `p=q` the cross-multiplied bounds are `3·whole ≤ (n+3)·reached` and `(n+4)·reached ≤ 4·whole` (`at_threshold`, from `threshold_floor` and `share_le_four_over`). The share is nonincreasing with depth by cross-multiplication (`share_nonrising`). For `0 < p+q` a positive floor holds at every depth exactly when `q<p` (`floor_iff`), equivalently when `p+q<p+p` (`persists_iff_mean_above_one`), read as a binary lineage whose mean number of continuers exceeds one. A lattice threshold and a giant component remain outside these results. |
```

**Fold — replace the TreeSubcritical row.**

Old

```text
| L1 | [`Becoming.TreeSubcritical`](Becoming/TreeSubcritical.lean) | the subcritical rate on the binary tree, up to constant factors (L1 through `Becoming.TreeThreshold`): with natural product weights `p` for kept links and `q` for dropped links, if `p < q` and `c + p = q`, then at every depth `n` the joined share lies between `[(2q+p)c/(2q²)]·m^n` and `m^n`, where `m = 2p/(p+q)` (`subcritical_rate`, using `TreeThreshold.share_le_first_moment`). When `c + p = q` alone, the cross-multiplied lower inequality (`first_moment_lower`) holds even with `(2p)^n·p(p+q)·reached p q n` added on its left (`lower_with_remainder`). At `p = q` the gap equation gives `c = 0`, so the lower bound is zero and says nothing (arithmetic, not a theorem). Both inequalities are checked at depths 0 to 2 for `(1,2)` and `(1,3)` (`Witness.bounds_one_two`, `Witness.bounds_one_three`). For `0 < p < q`, the limit of the share divided by `m^n` and the best uniform lower prefactor remain open here. |
```

New

```text
| L1 | [`Becoming.TreeSubcritical`](Becoming/TreeSubcritical.lean) | the subcritical rate on the binary tree, up to constant factors (L1 through `Becoming.TreeWeb`): with natural product weights `p` for kept links and `q` for dropped links, if `p < q` and `c + p = q`, then at every depth `n` the joined share lies between `[(2q+p)c/(2q²)]·m^n` and `m^n`, where `m = 2p/(p+q)` (`subcritical_rate`, using `TreeThreshold.share_le_first_moment` from `Becoming.TreeWeb`). When `c + p = q` alone, the cross-multiplied lower inequality (`first_moment_lower`) holds even with `(2p)^n·p(p+q)·reached p q n` added on its left (`lower_with_remainder`). At `p = q` the gap equation gives `c = 0`, so the lower bound is zero and says nothing (arithmetic, not a theorem). Both inequalities are checked at depths 0 to 2 for `(1,2)` and `(1,3)` (`Witness.bounds_one_two`, `Witness.bounds_one_three`). For `0 < p < q`, the limit of the share divided by `m^n` and the best uniform lower prefactor remain open here. |
```

## 2. Regions

**Payload — Becoming.TreeWeb**, collective, chapter 05. Use this note in `theories/becoming/results/data/regions.json`.

```text
At depth n the full binary-tree codes list every prescribed course once, preserve event mass for common natural link weights, and identify the joined event with root reach from the leaves at step n (row MP6 tree, 05)
```

## 3. Mathlib-side checker scope

Neither phase adds a Mathlib-side file.

## 4. Stale module text

Paths below are relative to the core package. The TreeThreshold replacements give the text already supplied by the two placement phases.

### TreeThreshold coding paragraph · payload

`Becoming/TreeThreshold.lean`, row MP2. The part of “Joins attempted” on the subtree failures remains accurate. Replace only the recognition sentence here.

Old

```text
The tree as a kept-links web of
`WebEnsembles` (`keptThreshold`, `kept_connected`) is a recognition, not a proof: it would need the
configurations coded as courses of `2^(n+1) − 2` steps, with the coding shown to list
`Typicality.courses` once each, before the masses could be compared.
```

New

```text
The coding into the kept-links web of `WebEnsembles` is proved in
`Becoming.TreeWeb`. Each course of the prescribed length occurs once (`code_count_once`).
On a full depth-`n` configuration the joined test equals root reach from the leaves at step
`n` (`joined_root`). With common natural weights on kept and dropped links, coding preserves
every course event's mass (`code_mass`). The joined share is nondecreasing at fixed depth
when `p * q' ≤ p' * q` (`reached_share_mono`, through `WebEnsembles.kept_share_mono`).
Under common natural link weights the all-kept path events from the root to any two vertices
are positively correlated, as are their complements (`keptPaths_correlate`, through
`WebEnsembles.ensemble_correlate`).
```

### TreeThreshold first moment · fold

`Becoming/TreeThreshold.lean`. Replace the first-moment header bullet.

Old

```text
* **Below: a first-moment count** (target 2). The weighted number of kept lines from the root to
  depth `n` is exactly `(2p)^n·whole n / (p+q)^n` (`moment_closed`, through `mass_product`), and
  being joined weighs at most it (`reached_le_moment`, through `ConditionalWeights.
  mass_le_of_entries`). So `reached n · (p+q)^n ≤ (2p)^n · whole n` for all `p`, `q`, `n`
  (`share_le_first_moment`): where `2p < p + q` the share falls geometrically. The matching lower
  bound is in `Becoming.TreeSubcritical`: for `p < q`, with `c + p = q`, the share at depth `n` is
  at least `(2q+p)c/(2q²)` times `(2p/(p+q))^n` (`subcritical_rate`).
```

New

```text
* **Below: a first-moment count** (target 2). For all natural weights `p, q` and depths `n`,
  `moment_closed` gives the exact count `moment p q n · (p+q)^n = (2p)^n · whole p q n`;
  no other proof calls this equality. The joined-mass bound `share_le_first_moment` now lives in
  `Becoming.TreeWeb` as the in-degree-two case of `Becoming.WebSubcritical.target_bound`.
  For all `p, q, n` the joined share is at most `(2p/(p+q))^n` in the cross-multiplied
  sense. This upper bound falls geometrically where `p < q`. There, with `c + p = q`,
  `Becoming.TreeSubcritical.subcritical_rate` bounds the joined share below by
  `(2q+p)c/(2q²)` times that rate.
```

In “Joins attempted”, shorten the following passage. The payload’s coding sentence immediately follows it. The revised first-moment bullet above points to `Becoming.TreeWeb`.

Old

```text
and it is not called. Target 2 is a first-moment count by proof term through
`ConditionalWeights.mass_le_of_entries` and `mass_product`; `Flow.count_le` and
`VotedElimination.survivors_first_moment` are its stock neighbours, not called.
```

New

```text
and it is not called.
```

Move the theorem’s docstring from `Becoming/TreeThreshold.lean` to `Becoming/TreeWeb.lean` with the unchanged declaration `Becoming.TreeThreshold.share_le_first_moment`.

Old

```text
/-- **Target 2: below.** For all `p`, `q`, `n`, `reached n · (p+q)^n ≤ (2p)^n · whole n`: the
share of being joined is at most `(2p/(p+q))^n`, a first-moment count (`reached_le_moment`,
`moment_closed`). Where `2p < p + q` it falls geometrically. -/
```

New

```text
/-- For all natural link weights p, q and depths n, the tree's first-moment bound is the
in-degree-two case of the web bound on the tree's own child-to-parent web. -/
```

Two old docstrings disappear with `lines_pos` and `reached_le_moment` in `Becoming/TreeThreshold.lean`. The replacement for the old proof account is the moved theorem’s new docstring above. The third retired helper, `entry_le`, had no docstring.

```text
/-- A joined configuration has a kept line. -/
```

```text
/-- **Being joined weighs at most the first moment**, entry by entry
(`ConditionalWeights.mass_le_of_entries`). Stock neighbours: `Flow.count_le` (the number of
positive members is at most their total) and `VotedElimination.survivors_first_moment` (the first
moment of surviving rules over independent records). This weighted form is a call of neither. -/
```

### WebEnsembles header · payload · offered to its owner

`Becoming/WebEnsembles.lean` belongs to another row. This optional addition gives the proved tree specialization. It uses a different sentence from the web lane’s offer in the same header. The exclusions concerning a giant component, a lattice and scaling still hold.

Old

```text
This is a window for one formation;
  it says nothing of a threshold for a whole web.
```

New

```text
This is a window for one formation;
  it says nothing of a threshold for a whole web. In `Becoming.TreeWeb`, full binary-tree configurations
of depth `n` with common natural link weights code threshold-one reach from the leaves: the joined
event is root reach at step `n`, and the joined share is nondecreasing when `p*q′ ≤ p′*q`.
With links directed outward, all-kept paths to two vertices satisfy the positive-association mass
inequality, as do their complements.
```

### TreeSubcritical header · fold

`Becoming/TreeSubcritical.lean` names the two-sided bound under `p < q` and `c+p=q`. Its finite geometric remainder describes the lower-bound induction and the header assigns no proof source to the upper bound. Only the import and the package row change.

### WebSubcritical header · payload and fold

`Becoming/WebSubcritical.lean` belongs to lane web. Its open coupling problem concerns comparing a web with a tree. Identifying this tree’s own configurations with courses supplies no such comparison for general webs. The header needs no change.
