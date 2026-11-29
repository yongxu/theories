**From mutual withholding, a pair returns to mutual giving in one round exactly when both players pardon and neither gift fails.** The new `dd_return_iff` proves both directions. The new `clean_pardons_restore` proves that this round restores mutual giving from every start. [Lean module](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PairForgiveness.lean)

Give error and clean delivery weights `p,q`, and pardon and refusal weights `g,h`, independently across draws and rounds. Write `B = ((p+q)(g+h))²` and `U = (qg)²`. For `B > 0`, the endpoint share floor `U/B` is positive exactly when `q > 0` and `g > 0`. At error chance 1/20 and pardon chance 1/3, the floor is 361/3600 (10.03%), exact in one round from mutual withholding. From mutual giving the one-round share is 361/400 (90.25%).

| Theorems | What holds |
|---|---|
| `round_whole`, `whole` | One round weighs B, n rounds Bⁿ. |
| `round_joint`, `one_round` | From (a,b), inputs restoring or keeping mutual giving weigh q²H(a)H(b), with H(true)=g+h and H(false)=g. |
| `endpoint_succ`, `endpoint_floor` | Splitting by first round gives an endpoint weight of at least U·Bⁿ at round n+1. |
| `miss_return` | Courses missing mutual giving throughout rounds 1 to n weigh at most (B−U)ⁿ. Its proof now calls both new lemmas, then uses `mass_mono` and `mass_meetsEach`. |
| `answering_step`, `zero_pardon`, `zero_pardon_answering` | Disabling pardons gives projected strict answering. At g=0 every positive-weight round disables both. |
| `strict_step`, `clean_strict`, `strict_joint` | Strict answering swaps last actions on clean delivery. Mutual giving requires previous mutual giving and two clean deliveries. At g=0 its n-round weight is (qh)^(2n) from mutual giving, zero elsewhere. |
| `zero_pardon_trap`, `zero_clean` | Supported rounds preserve mutual withholding at g=0 and force it at q=0. |
| `coupled_trap`, `coupled_marginals`, `all_error_misses` | Copying each error into its pardon traps mutual withholding despite half-weight marginals. Double errors can miss every finite deadline. |

Other proof calls include `mass_product`, `whole_typical`, `whole_courses`, `mass_split`, `mass_joinMap`, `mass_map`, `mass_congr`, `mass_mul_left`, `mass_mul_right`, `mass_le_of_entries`, `length_replicate`, `and_true_iff`, `mul_pow_eq`, `pow_add` and `add_sub_cancel_left`.

The 648-case enumeration passed. At unit weights from mutual withholding, `frozen_counts` agrees with Python on 25/256 ending in mutual giving at round two and 219/256 missing it twice. A failed rewrite required one queued retry. The 303-line module passed with 21 theorems, 44 declarations, `"unclean": []` and `"with_axioms": {}`. [Build JSON](scratch-build.json)

The draft records the answering equality as recognition and adds the `mass_mono` dependency. Board row WD’s comparison with `PairChance.burst_absorbs` and `absorbed_share` is a reading. Unconditional pardon models 宽恕. *Analects* 15.24’s 恕 concerns reciprocity. Matthew 18:21–22 commends repeated forgiveness. The generous tit-for-tat reading covers the response rule alone. Payoffs, stability, two-way noise and exploitation remain outside it. Independence in an actual pair remains untested. [Draft record](record-draft.json) · [Chapter paragraph](HOME-draft.txt)

**Replacement sentences for landing**

- [PairChance.lean, lines 36–37](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PairChance.lean) — “PairForgiveness counts returns under independent pardons and one-way errors.”
- [Chance record, line 79](../../../../../../../../theories/becoming/results/records/errors-by-chance-in-a-pair-keeping-mutual-withholding.json) — “PairForgiveness adds probabilistic pardon, with errors in both models limited to suppressing intended gifts.”
- [Chance record, line 113](../../../../../../../../theories/becoming/results/records/errors-by-chance-in-a-pair-keeping-mutual-withholding.json) — “Run PairForgiveness through PairSelection.step to compare pardon with the two-step window.”
- [Window record, line 317](../../../../../../../../theories/becoming/results/records/a-pair-tolerates-only-within-a-window.json) — “Compare the window with PairForgiveness on shared histories, extend giving to amounts, and study how pairs and waits form.”
- [Window record, line 321, forgiveness sentence](../../../../../../../../theories/becoming/results/records/a-pair-tolerates-only-within-a-window.json) — “The window tolerates spaced errors, while PairForgiveness represents probabilistic pardon in generous tit-for-tat (Molander 1985, Nowak and Sigmund 1992) under one-way noise.”
- [Chapter 05, line 141, last sentence](../../../../../../../../theories/becoming/chapters/05-COLLECTIVES.md) — “With independent draws and positive weights for pardon and clean delivery, mutual giving can return immediately after both withhold (`[theorem](#r-mutual-giving-after-a-breach)`).”

These edits await landing. The window comparison needs both players’ previous two actions.
