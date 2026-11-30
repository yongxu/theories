# MP4 tree2 — the exact subcritical rate

For the independently weighted binary tree, let each kept link weigh `p` and each dropped link weigh `q`, with natural weights satisfying `p < q` and `c + p = q`. Put `m = 2p/(p+q)`, `K = (2q+p)c`, and `D = 2q²`. At every depth `n`, the share joined to depth `n` lies between `(K/D)mⁿ` and `mⁿ`, with `K > 0` and `D > 0`. The proof retains a finite geometric remainder and works by cross-multiplication, including when `p = 0`.

## Theorems

All names are in `Becoming.TreeSubcritical`. Write `t = p+q`, `W = whole p q n`, and `S = reached p q n`.

| Theorem | Statement | Direct proof dependencies |
|---|---|---|
| `coefficients_add` | If `c+p=q`, then `K + pt = D`. | `Becoming.add_mul_split`, `Becoming.mul_assoc_nat`, `Becoming.Naturals.mul_right_comm`, and `Init` arithmetic. |
| `weighted_step` | For naturals with `2p+c=t`, `f+pS=2tW`, and `dW≤f`, one has `2[dc(tW)² + pt·f·pS] ≤ (dcW + ptS)tf`. | `Becoming.mul_turn`, `Becoming.mul_assoc_nat`, `Becoming.add_mul_split`, `Becoming.Naturals.mul_right_comm`, and `Init` arithmetic. |
| `lower_with_remainder` | If `c+p=q`, then `(2p)ⁿ(KW + ptS) ≤ D·tⁿ·S` at every depth. | `coefficients_add`, `weighted_step`, and stock `TreeThreshold.{whole_zero, reached_zero, branch_split, whole_succ, reached_succ_eq}`, with the same four arithmetic helpers as `weighted_step`. |
| `first_moment_lower` | If `c+p=q`, then `K·(2p)ⁿ·W ≤ D·S·tⁿ` at every depth. | `lower_with_remainder`, `Becoming.Naturals.mul_right_comm`, and `Init` order and arithmetic. |
| `subcritical_rate` | If `p<q` and `c+p=q`, then `K>0`, `D>0`, `K·(2p)ⁿ·W ≤ D·S·tⁿ`, and `S·tⁿ ≤ (2p)ⁿ·W` at every depth. | `first_moment_lower`, stock `TreeThreshold.share_le_first_moment`, and `Init` positivity and order. |
| `Witness.bounds_one_two` | At `(p,q)=(1,2)` and depths 0, 1, and 2, the share lies between `(5/8)(2/3)ⁿ` and `(2/3)ⁿ`. | `decide` evaluates the stock `whole` and `reached` definitions directly. |
| `Witness.bounds_one_three` | At `(p,q)=(1,3)` and depths 0, 1, and 2, the share lies between `(14/18)(1/2)ⁿ` and `(1/2)ⁿ`. | `decide` evaluates the same definitions directly. |

## Last guarded build

**Passed** with exit code 0, `unclean: []`, and `with_axioms: {}`. The runner audited all 7 declarations, all theorems. [Build verdict](build.json)

SHA-256 of [TreeSubcritical.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeSubcritical.lean) is `bfadb0dafb59c5e3b5a4b7738a774e52a427ca474da1e35373ea6ce14992f8c4`.

## Frozen targets

1. **Lower bound proved with the stated constant.** The stronger induction bound retains `(2p)ⁿ·ptS` on the left and holds under `c+p=q` alone.
2. **Exact rate proved.** One theorem gives both bounds and positivity of the lower prefactor under the frozen premises.
3. **All six depth and weight cases proved.** Both inequalities were written as direct `decide` checks before the first build.

## What was already in stock

`TreeThreshold` supplied the ensemble recursions and the first-moment upper bound. Its reciprocal-share estimates `share_le_four_over` and `threshold_floor` give bounds of order `1/n` on their respective sides of the threshold. The stock sweep found no matching subcritical geometric lower bound.

## What stays open

For `0 < p < q`, the limiting value of the share divided by `mⁿ` and the optimal uniform lower prefactor remain unproved here.
