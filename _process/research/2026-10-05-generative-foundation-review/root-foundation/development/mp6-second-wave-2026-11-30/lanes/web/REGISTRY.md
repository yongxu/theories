# MP6 web registry

## Package table

```markdown
| L1 | [`Becoming.WebSubcritical`](Becoming/WebSubcritical.lean) | first arrival and connection on bounded-degree webs (L1 through `Becoming.WebEnsembles`, `Becoming.SurvivingDraws`, `Becoming.Flow` and `Becoming.ConditionalWeights`): on `N` product-weighted positions with common natural weights `p:q`, put `D=p+q`. For threshold-one reach, if each position names at most one link up to reversal, a first arrival at distance `n` has a kept chain through `n+1` distinct formations on `n` distinct positions (`shortest_chain`). With this link premise and in-degree at most `Δ`, first-arrival mass at a fixed formation times `D^n` is at most `(Δp)^n D^N` (`target_bound`). Under the link premise, out-lists of length at most `Δ` covering every in-link with its position, and a list of `S` entries containing every start, the mass of some first arrival at `n` and the sum of first-arrival masses over any repetition-free formation list each satisfy the scaled bound `S (Δp)^n D^N` (`source_bound`, `shell_mass_le`). Under those source premises, for a repetition-free formation list and `c+Δp=D`, the sum of reached masses at any time times `c` is at most `S D^(N+1)` (`reached_total_bound`). Completeness alone identifies reach at the list length with connection by a finite kept chain, so on a complete repetition-free list the summed connection bound follows under the same source and gap premises (`connected_total_bound`). At `p=q=1` and `Δ=1`, a two-link path sharing its one position gives `4 > 2` from end to end (`Walls.shared_wall`), and three starting leaves on three positions into a hub give `14 > 8` at the hub (`Walls.degree_wall`). A sharp general threshold, giant component and infinite-size limit remain open. |
```

## Region note

For threshold-one reach on N product steps p:q with one link up to reversal per position and in-degree ≤ Δ, first-arrival mass at a fixed vertex at n times (p+q)^n is at most (Δp)^n(p+q)^N (row MP6 web, 05)

## Mathlib checker scope

This lane contains one core module and has no Mathlib-side file or checker.

## Stale sentences and downstream references

Paths are relative to the worktree. The first three changes extend stock accounts of downstream uses. The three `TreeThreshold` passages describe a proof and location superseded by the sibling tree lane. Reconcile those passages with its overlay at landing, keeping its additional results and placing the moved docstring in `TreeWeb.lean`.

### 1. `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/WebEnsembles.lean`

Stock web module, row MP.

Old

```text
In the crosswalk's terms,
percolation is carried in part: positive association of connection events (`kept_connected` with
`kept_correlate`) and monotonicity in the
kept share, for every finite web.
```

New

```text
For threshold-one reach and a complete formation list, connection events satisfy the positive-association mass inequality under product weights. With common weights `p:q` their shares are nondecreasing in the cross-product order `p*q′ ≤ p′*q`. In `Becoming.WebSubcritical`, for threshold-one reach on `N` product-weighted positions `p:q`, one link up to reversal per position and in-degree at most `Δ` give a fixed-target first-arrival mass at distance `n` of at most `(Δ*p)^n * (p+q)^N` after scaling by `(p+q)^n`.
```

### 2. `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Correlation.lean`

Stock correlation module, row MP.

Old

```text
`Becoming.WebEnsembles` applies these laws to webs whose links are kept by the steps,
and states a finite counting window in the kept share for one formation.
```

New

```text
`Becoming.WebEnsembles` applies these laws to webs whose links are kept by the steps,
and states a finite counting window in the kept share for one formation.
`Becoming.WebSubcritical.cylinder_eq` uses the common-weight mass recursion. For natural weights `p:q` on `N` positions, the mass keeping all `k` distinct positions below `N`, times `(p+q)^k`, equals `p^k * (p+q)^N`. At `N = 1` and positions `[0]` this is `mass_entry_zero` multiplied by `p+q`. The connection to the one-step theorem is by statement.
```

### 3. `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/VotedElimination.lean`

Stock survivor-count module.

Old

```text
On independent draws from one natural weighting, `survivors_first_moment` counts
  the surviving rules exactly. Sum the survivor count used by `halving` over records,
  interchange the two finite sums, and apply `SurvivingDraws.mass_all` to each rule.
```

New

```text
On independent draws from one natural weighting, `survivors_first_moment` counts
  the surviving rules exactly. Sum the survivor count used by `halving` over records,
  interchange the two finite sums, and apply `SurvivingDraws.mass_all` to each rule.
  `Becoming.WebSubcritical.first_moment` gives the general swap for any finite lists of candidates and outcomes, a Boolean test and natural outcome weights. The weighted count of passing occurrences equals the sum of their passing masses. The two proofs use the same finite-sum identity independently.
```

### 4. `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeThreshold.lean`

Row MP2 tree, revised by sibling MP6 tree.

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
* **Below: a first-moment count** (target 2). On full binary trees of depth `n` with common natural link weights `p:q`, `moment_closed` gives `moment p q n * (p+q)^n = (2*p)^n * whole p q n`. In `Becoming.TreeWeb`, `share_le_first_moment` gives `reached p q n * (p+q)^n ≤ (2*p)^n * whole p q n` by applying `Becoming.WebSubcritical.target_bound` to threshold-one reach from the leaves of the child-to-parent web. Its in-degree is at most two and each position names one link. For `p < q` the normalized upper bound decays geometrically. Under `p < q` and `c+p=q`, `Becoming.TreeSubcritical.subcritical_rate` bounds the joined share below by `(2q+p)c/(2q²)` times `(2p/(p+q))^n`.
```

### 5. `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeThreshold.lean`

Row MP2 tree, revised by sibling MP6 tree.

Old

```text
Target 2 is a first-moment count by proof term through
`ConditionalWeights.mass_le_of_entries` and `mass_product`; `Flow.count_le` and
`VotedElimination.survivors_first_moment` are its stock neighbours, not called. The tree as a kept-links web of
`WebEnsembles` (`keptThreshold`, `kept_connected`) is a recognition, not a proof: it would need the
configurations coded as courses of `2^(n+1) − 2` steps, with the coding shown to list
`Typicality.courses` once each, before the masses could be compared.
```

New

```text
`Becoming.TreeWeb` codes the full binary tree configurations of depth `n` as courses, lists each course of the prescribed length once, and preserves mass under common natural link weights `p:q`. With leaves as starts, the root’s first arrival at distance `n` represents the joined event on the child-to-parent web. Threshold one, in-degree at most two and one link per position give the tree’s bound from `Becoming.WebSubcritical.target_bound`.
```

### 6. `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeThreshold.lean`

Row MP2 tree, declaration moves to sibling MP6 `TreeWeb.lean`.

Old

```text
/-- **Target 2: below.** For all `p`, `q`, `n`, `reached n · (p+q)^n ≤ (2p)^n · whole n`: the
share of being joined is at most `(2p/(p+q))^n`, a first-moment count (`reached_le_moment`,
`moment_closed`). Where `2p < p + q` it falls geometrically. -/
```

New

```text
/-- On full binary trees of depth `n` with common natural link weights `p:q`, `reached p q n * (p+q)^n ≤ (2*p)^n * whole p q n`. The proof in `Becoming.TreeWeb` calls `Becoming.WebSubcritical.target_bound` for threshold-one reach from the leaves, with in-degree at most two and one link per position. For `2*p < p+q` the normalized upper bound decays geometrically. -/
```

The stock exclusions of a lattice critical share, a giant component, sharp general windows and infinite-size scaling still apply. The independent-draw union bound, finite-sum swap and conditional-mass identities used here keep their original statements.
