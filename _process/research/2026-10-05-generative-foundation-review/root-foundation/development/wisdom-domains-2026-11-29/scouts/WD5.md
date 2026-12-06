**Build one core leaf, `Becoming.PairForgiveness`.** Under the repository’s one-way errors, a second error cannot repair strict tit-for-tat. Forgiveness changes which transitions are possible. From mutual withholding, both players can forgive and both gifts can get through in the very next round. That event gives a sharp lower bound on mutual giving from every start.

## 1. What §5 already proves

I read the Lean proof bodies for all eight cases. File references below are in [the core source directory](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming).

| Record | Verdict and proof |
|---|---|
| `giving-that-waits-on-giving` | *Narrower than said.* `Withholding.lean:223,269,276`. With memory, withholding absorbs a family within bounded reach. Without memory it passes out if chains have bounded length. On a loop it returns. |
| `restoring-giving-from-the-worst-start` | *Narrower than said.* `Tolerance.lean:271,458,490`. Inclusion preservation makes total withholding the worst start. The exact clear-chain criterion is for `givesFirst` with decided sources. `waitsAll` cannot restore from every start. |
| `a-pair-tolerates-only-within-a-window` | *Confirmed.* `WindowedWaiting.lean:1261,1333,1417`. From giving history, a window of at least two absorbs one error. Under spacing, each gives exactly when error-free. A window absorbing one error cannot retaliate against a pattern spaced at two. |
| `errors-by-chance-in-a-pair-keeping-mutual-withholding` | *Confirmed.* `PairChance.lean:93,308,342`. For two `KeepsWithheld` laws, two consecutive joint errors absorb. `absorbed_share` bounds courses with **either** player giving at step `2k` by `((p+q)^4−p^4)^k` out of `((p+q)^4)^k`. The ratio bound falls geometrically for `p>0`. |
| `thresholds-of-waiting` | *Confirmed.* `Tolerance.lean:352,388`. Thin withholding clears in one step. Restart from total withholding requires someone able to spare all its waits. |
| `where-two-courses-rejoin` | *Not a case.* `Rejoining.lean:126,202` accounts for a closing level gap between two balanced flows. |
| `supported-renewal-recovery` | *Not a case.* `RenewalFlow.lean:189` restores a resource threshold through supported net contributions. |
| `endpoint-loss-and-return` | *Not a case.* `Labelled.lean:906` characterizes equality of reachable possibilities along a path. It gives no return weight. |

The single-error echo already has proofs in `WindowedWaiting.lean:722` and `PairSelection.lean:758`. The latter’s answering equations at lines 1028 and 1034 also explain why further suppressive errors cannot recreate joint giving.

## 2. Missing statements

Let `S := Bool × Bool`, `CC := (true,true)`, `DD := (false,false)`. Each round draws two error bits weighted `p:q` and two pardon bits weighted `g:h`, independently across bits and rounds. Each player gives exactly when `(partnerPreviouslyGave || ownPardon) && !ownError`. Thus error probability is `p/(p+q)` and forgiveness probability is `g/(g+h)`.

Use `Typicality.courses 2` for each round’s two tapes and multiply their `Typicality.weight`s. Write `W n` for total course weight, `C s n` for weight ending at `CC`, and `A s n` for weight avoiding `CC` throughout rounds `1,…,n`. All three use the displayed weights.

```lean
variable (p q g h n : Nat) (s err : S)
-- B := ((p+q)*(g+h))^2, U := (q*g)^2
-- H b := if b then g+h else g

whole          : W n = B^n
one_round      : C s 1 = q^2 * H s.1 * H s.2
endpoint_floor : U * B^n ≤ C s (n+1)
miss_return    : A s n ≤ (B-U)^n
strict_step    : step s err DD = CC ↔ s = CC ∧ err = DD
strict_joint (hg : g = 0) :
  C s n = if s = CC then (q*h)^(2*n) else 0
```

All are `Init`-only natural counts, targeting zero axioms. For `q>0` and `g>0`, every positive-time endpoint share is at least `U/B`. Equality holds in round one from `DD`.

## 3. Joins and placement

**By proof**, use `ConditionalWeights.lean:489,712,734` (`mass_product`, `mass_meetsEach`, `whole_courses`) and `Weighted.lean:558` (`mass_mono`). A final clean double pardon forces `CC`. Avoidance requires missing that event every round. Estimate 35–55 lines for both bounds.

**By recognition**, disabling pardons gives `PairSelection.answering` on projected last actions by one step equality. Cite `absorbed_share` for either-giver decay. The deterministic window and grim-trigger results retain their proofs. Rule 9 places this as a model leaf imported by `Becoming.lean`.

## 4. Walls and frozen test

From `DD`, `g=0` traps the pair. With `q=0` every gift fails. With `p=0`, `CC` persists even at `g=0` (`PairSelection.lean:460`), while a strict mixed start echoes. At unit weights, coupling each pardon to its own error traps `DD` despite positive marginals. Even under independence, an all-error course misses every finite deadline.

Freeze direct tape enumeration against the proposed formulas. All 648 combinations of four starts, weights `0…2`, and horizons one and two passed. From `DD` at unit weights, round two has endpoint count **25/256** and avoidance count **219/256**. Either mismatch defeats the implementation.

## 5. Landing and verdict

Allow 140–190 lines in `Becoming/PairForgiveness.lean`. A focused compile must check tape order, projection to `answering`, product arithmetic and the empty axiom report. This scout ran no Lean compile.

Home the record `mutual-giving-after-a-breach` in [05 §5, `#giving-waits`](../../../../../../../theories/becoming/chapters/05-COLLECTIVES.md). Link it from both the window and chance records. No crosswalk “Absent” line closes outright. The nearest reads “Rate-induced tipping by name, a critical rate of a regime, noise-induced transition, escape times beyond one pair's geometric bound”. [Atlas source](../../../../../../../theories/becoming/results/wisdom/history/correspondence_groups.json)

Cite PL’s `mass_all` and copied-draw wall, EV17’s `SelectionHorizon` for selection comparisons, SY’s `LocksAndSpread` for closed classes, KJ/RA’s `GfpBridge` for APS, CE’s hysteresis theorem and LG’s `Soundness` for evaluative claims. [Workboard](../../../../../../../_process/BECOMING-WORKBOARD.md)

**Verdict.** Build the return and occupancy bounds. APS is a comparison by recognition only. Its coalition PPE requires incentive compatibility. Its two-player patience threshold uses deviation gain and monitoring noise. Forgiveness alone sets no discount threshold. [APSSelfGeneration.lean, coalition characterization](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/APSSelfGeneration.lean) · [Patience threshold](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/APSSelfGeneration.lean)

