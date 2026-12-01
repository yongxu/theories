# Registry entries for MP4 conley2

## Package table

```markdown
| L1 | [`Becoming.ConleyListed`](Becoming/ConleyListed.lean) | strict chain recurrence on listed configurations (L1 through `Becoming.ConleyResolution` and `Becoming.StrictTransport`): for a law on a covering list with a decided total scale preorder and `d x y ≤ 0 → x = y`, a positive isolating resolution exists exactly when the scale has a positive value (`isolating_iff_positive`). Given a positive value, the cutoff can be chosen as a least positive pair distance if one occurs (`listed_resolution_preorder`). With a positive value and zero diagonal, recurrence by strict chains at every positive resolution equals law return. The code at a positive isolating resolution equals the law’s code on the same list, never rises along the law, falls exactly off the returning set and separates mutual strict reach at every positive resolution (`listed_complete`, through `ConleyResolution.exact_law_separate` at closed zero). On the three-point line the first point returns by closed chains at every positive natural resolution, yet has neither strict chain recurrence nor a law return (`closed_line_wall`). Over all listed types in each universe, natural-number separation of every propositionally decided equivalence is equivalent to two-valued unique choice (`separation_iff_bool_choice`). Unconditional choice and the compact metric theorem with a continuous Lyapunov function remain open here |
```

## Regions note

For a law on listed points with a decided total scale preorder, a positive value, zero diagonal and d(x,y) ≤ 0 → x = y, strict chain recurrence is law return (row MP4 conley2, 02)

## Mathlib checker scope

Not applicable. The lane contains one core module and no Mathlib-side file.

## Stale sentences

The first four replacements are in the MP2 module. The last updates the earlier module’s forward reference to MP2.

### Calibration of separation

File: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ConleyResolution.lean`

Old text

```text
This stands beside `ConleySplit`'s calibration
  (`split_needs_wem`, `zero_level_decides`): the decision suffices and its `Prop` form is
  necessary; whether the `Prop` form suffices is not settled here.
```

New text

```text
For an equivalence on a listed type, a decision as data suffices for a separating
  reading, and such a reading gives pointwise decision in Prop. The related law-split
  calibrations are `ConleySplit.split_needs_wem` and `ConleySplit.zero_level_decides`. In each universe,
  `Becoming.ConleyListed.separation_iff_bool_choice` identifies the principle that
  every propositionally decided equivalence on every listed type admits such labels
  with two-valued unique choice on all listed types. The unconditional implication
  from propositional decisions to a labelling remains open here.
```

### Closed cutoff and the law’s code

File: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ConleyResolution.lean`

Old text

```text
Where `d x y ≤ ε` only when `x = y`, and `0 ≤ ε`, a chain
  step at `ε` is a step of the law (`chain_step_iff_law`), reach is reach under `T`, and the
  chain readings are the law's: the count is `ConleySplit.law_split`'s
  (`exact_law_split`, by proof term through `law_split`) and the code never rises along `T`, falls
  exactly where `x` does not return under `T`, and separates the law's components
  (`exact_law_separate`, through `reach_separate` at `Law.process T`).
```

New text

```text
Suppose `d x x = 0`, `0 ≤ ε` and `d x y ≤ ε → x = y`. Then closed steps at
  `ε` are precisely the law’s steps (`chain_step_iff_law`), and their reach is law reach. On a covering list
  with configuration equality and scale comparison decided, the closed-chain count
  and code never rise along the law and fall exactly at nonreturning points. The count
  uses `exact_law_split` through `ConleySplit.law_split`. The code also separates mutual
  law reach (`exact_law_separate` through `reach_separate`). In particular, `d x y ≤ 0 → x = y` supplies the
  cutoff at closed zero. With a covering list, a decided total scale preorder, a
  positive value, zero diagonal and this cutoff, `Becoming.ConleyListed.listed_complete`
  identifies the law’s code at a positive strict resolution and separates mutual
  strict reach at every positive resolution.
```

### Passage to all positive resolutions

File: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ConleyResolution.lean`

Old text

```text
**Not proved here.** The chain-recurrent set is usually defined as the intersection over `ε > 0`
of the configurations that return by `ε`-chains (with `< ε`); that passage `ε → 0` is not taken
here. Conley's theorem, that on a compact metric space a complete Lyapunov function exists
(never rising, falling strictly off the chain-recurrent set, and separating its chain
components), is not proved. Nor are attractor–repeller pairs and the Morse decomposition.
```

New text

```text
**Beyond this module.** Here the chains have a fixed closed resolution. For a law on
a covering list with a decided total scale preorder, a positive value, zero diagonal
and `d x y ≤ 0 → x = y`, `Becoming.ConleyListed.listed_complete` takes the intersection
over all positive strict resolutions. Nonempty return at every such resolution is law
return. The code at an isolating resolution separates mutual strict reach at all of
them. The compact metric theorem with a continuous Lyapunov function, attractor–repeller
pairs and the Morse decomposition remain beyond both modules.
```

### Strict and closed steps

File: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ConleyResolution.lean`

Old text

```text
Chains here use `≤ ε`; the usual definition uses `< ε`. On `Nat`, `< ε + 1` is `≤ ε`; on
other scales the two are not compared here.
```

New text

```text
Chains here use `≤ ε`. For any law and natural-valued distance,
`Becoming.ConleyListed.nat_strict_succ_iff_closed` identifies strict steps at `ε + 1`
with closed steps at `ε`. On any ordered scale, for any law and distance, a strict
step is closed at the same resolution, and a closed step at `ε` is strict at each
`δ` with `ε < δ`.
```

### Forward reference to the MP2 extension

File: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ConleySplit.lean`

Old text

```text
It has no topology either, and the passage `ε → 0` that
chain recurrence needs is not taken there.
```

New text

```text
That module treats closed chains at fixed resolutions. For a law on a covering list
with a decided total scale preorder, a positive value, zero diagonal and
`d x y ≤ 0 → x = y`, `Becoming.ConleyListed.listed_complete` treats strict chains at
every positive resolution. Their recurrence is law return, and the code at a positive
isolating resolution separates their mutual reach at every positive resolution.
```
