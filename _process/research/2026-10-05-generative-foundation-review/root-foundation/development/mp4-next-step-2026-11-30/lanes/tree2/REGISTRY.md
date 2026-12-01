## Package table

```markdown
| L1 | [`Becoming.TreeSubcritical`](Becoming/TreeSubcritical.lean) | the exact subcritical rate on the binary tree (L1 through `Becoming.TreeThreshold`): with natural product weights `p` for kept links and `q` for dropped links, if `p < q` and `c + p = q`, then at every depth `n` the joined share lies between `[(2q+p)c/(2q²)]·m^n` and `m^n`, where `m = 2p/(p+q)` (`subcritical_rate`, using `TreeThreshold.share_le_first_moment`). When `c + p = q` alone, the cross-multiplied lower inequality (`first_moment_lower`) holds even with `(2p)^n·p(p+q)·reached p q n` added on its left (`lower_with_remainder`). At equal weights the gap equation forces the lower numerator to be zero. Both inequalities are checked at depths 0 to 2 for `(1,2)` and `(1,3)` (`Witness.bounds_one_two`, `Witness.bounds_one_three`). For `0 < p < q`, the limit of the share divided by `m^n` and the best uniform lower prefactor remain open here. |
```

## Regions note

With natural product weights p < q and c+p=q on the binary tree, the share joined to depth n is between [(2q+p)c/(2q²)]·m^n and m^n for m=2p/(p+q) (row MP4 tree2, 05)

## Mathlib checker scope

No Mathlib-side file in this lane.

## Stale sentences

All three replacements are in `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeThreshold.lean`.

### Module summary of the first-moment bound

Old

```text
So `reached n · (p+q)^n ≤ (2p)^n · whole n` for all `p`, `q`, `n`
  (`share_le_first_moment`): where `2p < p + q` the share falls geometrically.
```

New

```text
So `reached n · (p+q)^n ≤ (2p)^n · whole n` for all `p`, `q`, `n`
  (`share_le_first_moment`). For `p < q` and `c + p = q`, the companion
  `Becoming.TreeSubcritical.subcritical_rate` bounds the share at every depth between
  `[(2q+p)c/(2q²)]·m^n` and `m^n`, where `m = 2p/(p+q)`.
```

### Module summary of the reciprocal bounds

Old

```text
* **At and below the threshold: `1/n`** (target 4).
```

New

```text
* **An upper bound at and below the threshold, with matching order at positive equal
  weights** (target 4). For `p < q` and `c + p = q`, the two-sided geometric rate below the
  threshold is given in `Becoming.TreeSubcritical`.
```

### Docstring of the first-moment upper bound

Old

```text
Where `2p < p + q` it falls geometrically.
```

New

```text
Where `2p < p + q` this gives a geometric upper bound. For `p < q` and `c + p = q`,
`Becoming.TreeSubcritical.subcritical_rate` supplies the matching lower bound with positive
prefactor `(2q+p)c/(2q²)`.
```
