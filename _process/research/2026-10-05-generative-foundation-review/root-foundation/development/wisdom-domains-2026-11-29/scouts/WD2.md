**Build Condorcet in counts and the three-voter preference cycle. Defer full Arrow.** Coverage §2 missed an existing accuracy proof. For three independent error bits of rate `x`, `independent_error_formula` gives `3x²−2x³`, and `independent_gain` proves strict improvement for `0<x<½`. `shared_error_no_gain` gives exactly `x` for three copies. `common_mode_floor_any_count` gives a floor for a common shock with nonnegative residual error. The gap is the arbitrary odd jury. [CorrectionPopulation.lean:84, 88, 104, 118](../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/universal-ethics/generative-capacity/CorrectionPopulation.lean)

### Stock checked

I read the proof bodies cited here. Each verdict assesses §2’s description.

| Coverage record | Verdict and reason |
|---|---|
| `a-pool-read-by-its-majority` | *Confirmed.* `majority_through_all` factors through members’ readings. `majority_outvoted` preserves the verdict when a strict majority holds on both histories or fails on both. `SelectionPool.lean:244,260`. |
| `what-pooled-coupling-reaches` | *Narrower than said.* `unselected_beyond_pool` requires withheld levels, local balance and selection through the pool. `Selection.lean:386`. |
| `reading-anothers-couplings-is-pooling` | *Narrower than said.* `withinCoupling_reads` gives inclusion. Equality requires the member read to exchange with a coupled condition. `SelectionPool.lean:576,584`. |
| `copied-witnesses-change-nothing` | *Confirmed.* `copied_witnesses_same` preserves inspection and certification when reports, support and admitted fault memberships match. `WitnessRefinementRuns.lean:256`. |
| `fallible-witness-diagnosability` | *Confirmed.* Complete transcripts distinguish opposite answers iff each pair of admitted fault sets leaves a common surviving witness. `WitnessRefinement.lean:234`. |
| `reviewers-count-by-independent-causes` | *Confirmed.* Merging two of three defeats readiness. Cause 9, omitted from the bounds, defeats every member of a ready roster. `Reconfiguration.lean:508,585`. |
| `a-cascade-at-the-histories-reached`, `readers-reading-readers` | Both *confirmed.* `acts_alike_along` uses agreement at reached histories. `acts_alike_of_cascade` uses independence from private input on every history from the cutoff. `Copying.reaches_first_only` compares worlds agreeing on the first signal. `ReachedCascade.lean:84`, `Cascade.lean:129,184`. |
| `taking-what-most-hold` | *Narrower than said.* `majority_held` preserves provenance. `even_rests` exhibits one two-person tie. `SharedCodes.lean:1394,1420`. |
| `protection-priority-excludes-uniform-aggregation`, `finite-agreement-does-not-identify-priority` | Both *not a case* of Arrow. One excludes natural scores satisfying `Comparison`; the other fits lexical priority on each finite sample. Both compare alternatives without voter profiles. `ScoreRepresentation.lean:154`, `PracticalPriorityIdentification.lean:90`. |

### Counting design and joins

All targets are `Init`-only natural counts with zero axioms. Write `S=p+q`, `n k=2*k+1`, `B k=Loops.binom (n k) k`. Encode error as `true`. Equal competence and independence enter through `E k := total (courses (n k)) (atLeast q p (k+1))`. `Typicality.total_weight` gives denominator `S^(n k)`; interpreting a share requires `S>0`.

```lean
jury_step (p q k : Nat) (h : q ≤ p) :
  E (k+1) + B k*(p*q)^(k+1)*(p-q) = S^2*E k
jury_vs_one (p q k : Nat) (h : q ≤ p) : E k ≤ q*S^(2*k)
jury_tail (p q k : Nat) (h : q ≤ p) : E k ≤ 2*q*(4*p*q)^k
jury_vanishes (p q M : Nat) (h : q < p) :
  ∃ K, ∀ k ≥ K, M*E k < S^(n k)
```

**By proof.** Extend twice with `Typicality.total_extend` (:164). Only the two middle counts can change the verdict; complementation equates their multiplicities. Use Pascal recursion (`Loops.lean:832`), about 110 lines. This gives strict improvement at every enlargement when `0<q<p`. `Typicality.typical` (:562) supplies Chebyshev; specializing `concentrated` (:641) at tilt `(p,q)` gives the exponential bound in roughly 35 lines. Handle `q=0` before cancellation. Since `4pq<S²` for `q<p`, `powers_outgrow` (`Resolution.lean:1446`) and monotonicity give vanishing, about 25 lines.

With `maj xs := decide (xs.length < 2*ones xs)`, the copying statement is

```lean
copy_share {W : Type} (Ω : List W) (μ : W → Nat)
    (r : Nat → W → Bool) (fallback : Bool) (n : Nat) :
  share Ω μ (fun w => maj ((Turns.Copying.turns r fallback).acts w (n+1)))
    = share Ω μ (r 0)
```

**By proof**, identify reached acts as repetitions using `Copying.turns` (`Cascade.lean:167`), then apply `ConditionalWeights.mass_congr` (:212), about 30 lines. **By recognition**, source-indexed reports, support and fault membership instantiate the witness and reviewer examples. Their deterministic proofs save zero lines.

### Arrow and walls

`majority_cycle : ¬ Transitive (beats [ABC,BCA,CAB])` gives `A>B>C>A`, each 2–1. For later `Becoming.ArrowAggregation.lean`, estimate 450–750 core lines for

```lean
arrow {A : Type} [DecidableEq A] (a b c : A) (h : PairwiseDistinct a b c)
    (m : Nat) (F : (Fin (m+1) → WO A) → WO A)
    (u : Pareto F) (i : IIA F) :
  ∃ v, ∀ P x y, Strict (P v) x y → Strict (F P) x y
```

`WO` supplies decidable complete transitive comparisons. All profiles are admitted. Pareto preserves unanimous strict preference; IIA preserves both pairwise directions across agreeing profiles. The fit check is shrinking a decisive coalition to one voter and extending decisiveness across pairs including ties. `total_refutes_crossed_relations`, `monotone_scalar_collapse` and `monotone_aggregator_clone_dominates` concern context preservation and clone dominance. They are siblings (`Kernel/Enriched.lean:327,358,379`). Two alternatives admit majority, as does restricting ballots to `ABC/BAC`. Constant indifference drops Pareto. Borda drops IIA. Dictatorship satisfies both.

**Frozen checks.** At `p=q=1` error stays half. At `(1,2)` it rises to `20/27`. At `(2,1)` copies give `1/3`, independence `7/27`, and their equal mixture `8/27`: shared influence alone does not imply equality. Two voters counting ties wrong give `5/9`. Enumeration passed 105 triples (`0≤q≤p≤5`, `k<5`). Retain any failed identity, copy-support check or axiom audit. No Lean compile ran.

### Landing

`Becoming/JudgingTogether.lean`, approximately 250–330 lines including the cycle, is a Rule 9 leaf specializing product courses and copying. Add `odd-jury-error` beside `05-COLLECTIVES.md#r-a-pool-read-by-its-majority`; link from `03-KNOWING.md#r-typicality-by-counting`. Condorcet upgrades an existing correspondence at line 3464. No “Absent” entry closes. Line 3569 reads “Arrow's impossibility and the Paretian liberal. 'Arrow' in the live text is Arrow and Fisher 1974.” Full Arrow would settle only its first clause. [Crosswalk source](../../../../../../../theories/becoming/results/wisdom/history/correspondence_groups.json)

PL’s worktree still has the base sources. Cite its overlays `SurvivingDraws.copied_share_eq` (:226, unanimity on copied draws) and `VotedElimination.halving` (:242, surviving rules). Cite EV17’s `SelectionHorizon` for horizon effects, SY’s `LocksAndSpread` for urn dependence, KJ/RA’s fibre laws, CE’s minority-erasure witness and LG’s `Soundness` for evaluation against a target.

