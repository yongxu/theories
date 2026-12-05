# Compositional depth · CB4

How do formula depth, negations and proof length change when a computation is composed or its permitted operations change? Every De Morgan formula computing parity on $n \ge 1$ bits has at least $n^2$ leaves. For circuits with at most $r$ negations, the canonical chain gives a positive distinguishing advantage whenever $4(2^r-1) < n$.

| Module | Result | Theorems | Definitions¹ | Types | Contracts |
| --- | --- | ---: | ---: | ---: | ---: |
| [KarchmerWigderson](CompositionalDepth/KarchmerWigderson.lean) | Formula–protocol correspondence, quadratic parity bound, balanced composition and its skew counterexample | 134 | 68 | 5 | 19 |
| [KRWPotentialAndTilting](CompositionalDepth/KRWPotentialAndTilting.lean) | Tilted mass on monochromatic combinatorial rectangles bounds protocol depth. A common depth function that bounds additive KRW iterates with sufficient margin for every positive slope has no eventual logarithmic upper bound. | 25 | 17 | 0 | 13 |
| [NegationSeamsAndPhaseTransition](CompositionalDepth/NegationSeamsAndPhaseTransition.lean) | Markov’s chain bound, Fischer’s inverter, coordinate-permutation inversion and the chain distinguisher | 42 | 44 | 4 | 9 |
| [NaturalProofsAndMetaFirewall](CompositionalDepth/NaturalProofsAndMetaFirewall.lean) | Razborov–Rudich’s PRF obstruction, equal-fuel bounded-description asymmetry from failed inverse search, and a Cook extended-resolution refutation of the pigeonhole principle in at most $20n^4$ steps | 44 | 55 | 4 | 13 |
| [CompositionalDepth](CompositionalDepth.lean) | Finite depth and security-prefix limits, the chain test as a natural property, and a concrete witness for evaluative independence | 7 | 4 | 2 | 6 |
| **Total** | | **252** | **188** | **15** | **60** |

¹ Includes abbreviations. Types include structures and inductives. Counts describe authored declarations. The verifier also checks compiler-generated constants.

From this directory, run

```sh
python3 -B -O check_compositional_depth.py
python3 -B -O check_compositional_depth.py --check-only
```

The checker builds the five modules and their standalone ProjectionAudit dependency in a temporary directory, using the parent workspace’s pinned Lean toolchain and built dependencies. Each Lean invocation uses one worker and treats warnings as errors. The KW build disables optional constructor injectivity and size specification generation (`genInjectivity=false`, `genSizeOfSpec=false`). All 504 constants emitted by that build have an empty axiom set. The four remaining modules permit only `propext`, `Classical.choice` and `Quot.sound`.

With `pygit2` available, the frozen-path check reads the repository through libgit2. The first run writes the receipt. The second rebuilds the package and compares every persistent field, including source and checker hashes, all module inventories, the 60 exact contracts, the results of 22 live controls, and evidence for 18 frozen paths. The comparison ignores the timestamp, main and HEAD commit IDs, and the diff against the main tip. Each semantic control proves a counterexample and requires a diagnostic at the attempted bypass. [Receipt](compositional-depth-verification.json) · [Contracts](HeadlineContracts.lean) · [Controls](test_compositional_depth_tampers.py)

For fixed KRW data, the additive estimate beats each slope below $(D(1,a)-δ)/\log_2 a$. The arity and depth law may depend on the proposed slope, but their iterates must all lie below the same $F$ at the corresponding input sizes. For a `ForwardBoundedInjection`, the inverse search tests at most $2^Δ$ seeds, with the same fuel limit on each decoder call. Failure gives a point with a forward description of at most $c_f$ bits and no reverse description of at most $Δ$ bits at that fuel. For the identity, the forward code recovers every input whenever $c_{id} \le Δ$ and the deadline covers the forward computation.

CB1 studies restricted proof systems, including ordinary resolution on the pigeonhole principle. CB4 shows what extension variables buy on that family. CB2 studies resource-bounded inversion, which CB4 examines through directional description costs. CB3 studies algebraic cancellation and restricted arithmetic models. These are sibling workboard rows with independent builds. [Workboard](../../../../../../_process/BECOMING-WORKBOARD.md#now)
