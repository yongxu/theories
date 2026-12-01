# MP4 · `conley2` · Strict chains on listed spaces

For a law on a covering list, assume a decided total scale preorder with a positive element, zero diagonal, and the closed cutoff `d x y ≤ 0 → x = y`. There is a positive isolating resolution, and strict chain return at every positive resolution is equivalent to return under the law. At any such isolating resolution the strict-chain code equals the law’s own code pointwise on the same list. It never rises along the law, falls exactly off the returning set, and assigns equal values exactly where there is mutual strict reach at every positive resolution. Over all listed types in each universe, separation of propositionally decided equivalences is equivalent to two-valued unique choice.

## Theorems

Here a resolution `ε₀` *isolates* the points when `0 < ε₀` and `d x y < ε₀` implies `x = y`. All names below belong to `Becoming.ConleyListed`.

| Theorem | Statement | Proof dependencies |
|---|---|---|
| `strict_step_closed` | A strict step at `ε` is a closed step at `ε`. | First projection of the strict comparison. |
| `closed_step_strict` | A closed step at `ε` is strict at `δ` whenever `ε < δ`. | `StrictTransport.strict_below_trans` with `OrderedScale.le_trans`. |
| `nat_strict_succ_iff_closed` | For any natural-valued distance, a step is strict at `ε + 1` iff it is closed at `ε`. | `Nat.le_of_lt_succ`, `Nat.lt_of_not_ge`, `Nat.le_trans`, `Nat.le_succ`, `Nat.lt_irrefl`. |
| `least_weight` | A nonempty list has a member of least weight in a totally preordered scale. | `ListTests.mem_cons_iff`, scale reflexivity and transitivity. |
| `listed_resolution_preorder` | On a covering list with a decided total preorder, the closed cutoff at zero and a positive scale value, some positive resolution isolates the points. It is a least attained positive pair distance if one occurs. Otherwise every distance is at most zero. | `least_weight`, `mem_pairsOf`, `ListTests.mem_filter_iff`, `not_true_iff`, `false_iff_not`, `decide_true_iff`. |
| `isolating_iff_positive` | On a covering list with a decided total preorder and the closed cutoff at zero, an isolating resolution exists iff the scale has a positive element. | Forward by projecting positivity from `Isolates`. Backward by `listed_resolution_preorder`. |
| `listed_resolution` | With the same cutoff, list and positive value, a decided total **order** and nonnegative distances give the stronger fallback that all distances equal zero when no positive pair distance occurs. | `listed_resolution_preorder` and antisymmetry. |
| `law_step_strict` | With zero diagonal, every law step is strict at every positive resolution. | Substitution of the successor and diagonal equalities. |
| `strict_reach_iff_law` | With zero diagonal, reach at an isolating resolution equals law reach. | `Reach.map` in both directions, `law_step_strict`. |
| `chain_recurrent_iff_returns` | With zero diagonal and an isolating resolution, nonempty strict return at every positive resolution is equivalent to law return. | `strict_reach_iff_law`, `law_step_strict`, `Reach.map`. |
| `reach_iff_every_positive` | With zero diagonal, reach at an isolating resolution is equivalent to reach at every positive resolution. | `strict_reach_iff_law`, `law_step_strict`, `Reach.map`. |
| `strictEdge_decides` | With a decided scale comparison, the Boolean edge test accepts exactly the strict steps. | `ListTests.decide_true_iff`. |
| `strict_code_eq_law` | With a covering list, decided configuration equality and scale comparison, zero diagonal and any isolating resolution, the strict code equals `reachCode all (lawEdge T)` pointwise. | `ConleyResolution.bits_congr`, `ConleyResolution.reachB_eq`, `ConleySplit.lawEdge_decides`, `strictEdge_decides`, `strict_reach_iff_law`. |
| `listed_complete` | Under the opening premises, the strict code at the isolating resolution it constructs equals the law’s code and satisfies all the recurrence, descent and separation clauses above. | `isolating_iff_positive`, `distanceEq`, `strict_code_eq_law`, `chain_recurrent_iff_returns`, `reach_iff_every_positive`. The proof transfers `ConleyResolution.exact_law_separate` at zero through `bits_congr`, `reachB_eq`, both edge tests, `strict_reach_iff_law` and `chain_reach_iff_law`. |
| `closed_line_wall` | MP2’s three-point line meets the listing, total decided order, nonnegativity, zero diagonal, zero separation, closed cutoff and positive-value premises. One is the least positive resolution. At the first point every positive closed-chain process returns, strict chain recurrence fails, and the law never returns. | `Merge3.every`, `Witness.line.refl`, `Witness.line_exact`, natural-number order, `chain_returns_mono`, `Witness.coarse_returns`, `chain_recurrent_iff_returns`, `Witness.law_not_returns`. |
| `choice_of_separation` | Separation of every propositionally decided equivalence on every listed type gives a selector for each total, single-valued Boolean relation there. | `Bool.decEq`, `Nat.decEq`, `Bool.eq_not_of_ne`. The separating code tests whether a point shares the list head’s value. |
| `separation_of_choice` | Two-valued unique choice on all listed types gives a separating reading for every propositionally decided equivalence there. | `mem_pairsOf`, `bool_eq_of_iff`, `decidable_of_iff`, `ConleyResolution.separating_iff_decided`. Choice is applied to the listed pairs. |
| `separation_iff_bool_choice` | The two principles are equivalent in each universe. | `choice_of_separation`, `separation_of_choice`. |

## Last guarded build

**Passed.** The runner exited 0 with 18 theorems, 27 audited declarations, `"unclean": []`, `"with_axioms": {}`, and empty stderr. [Build receipt](build.json)

SHA-256 of [ConleyListed.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ConleyListed.lean) is `8df5e037f200550a007aa80a015b917b012bd37fc3356327c6198d9b3fd69608`.

## Frozen targets

1. **Strict chains — proved.** The process uses `StrictTransport.Strict M.le`. Both step inclusions hold, with an exact successor shift on the natural scale.
2. **Least positive distance — proved and strengthened.** The minimum is attained whenever a positive distance occurs. Under listing, a decided total preorder and the closed cutoff, existence of an isolating resolution is equivalent to existence of a positive scale element. Zero diagonal enters only in the subsequent dynamics. Nonnegativity and antisymmetry give the literal all-distances-zero fallback.
3. **Chain recurrence — proved.** Given zero diagonal and an isolating resolution, a configuration returns by strict chains at every positive resolution iff it returns under the law.
4. **Complete reading — proved and joined to MP2.** On a covering list with a decided total preorder, closed cutoff at zero, zero diagonal and a positive value, strict and law codes agree pointwise at each isolating resolution. The strict-code separation clause ranges over every positive resolution. The proof constructs configuration equality from the same premises.
5. **Closed-chain wall — proved and strengthened.** The theorem gives the witness’s distance, order and listing premises, together with both chain verdicts and the law verdict at the same point.
6. **Open calibration — proved as an equivalence.** Both directions quantify over arbitrary listed types without assuming decidable configuration equality.

## Existing stock

MP2’s `ConleyResolution.exact_law_separate` already gives a code at **closed resolution zero** that never rises along the law, falls exactly off its returning set and separates the law’s components. Its cutoff there is exactly `d x y ≤ 0 → x = y`. Under the original total-order assumptions this follows from nonnegativity, antisymmetry and separation at literal zero. Conversely, the cutoff gives literal-zero separation by reflexivity. The comparison and zero diagonal decide the configuration equality required by the stock reading.

The new part is the positive strict resolution and the passage to every positive resolution. The proof identifies strict reach there with law reach, applies `reachB_eq` and `bits_congr` to obtain pointwise equality with the law’s code, and transfers the closed-zero theorem to strict chains. The list is held fixed when comparing codes. The strict order itself comes from `StrictTransport.Strict`.

## What stays open

The compact metric space theorem, a continuous Lyapunov function there, and attractor–repeller pairs remain open in this development. With `Classical.choice`, listed two-valued unique choice holds. Whether it holds without that axiom is unsettled here. The module proves neither the listed principle nor its unprovability.
