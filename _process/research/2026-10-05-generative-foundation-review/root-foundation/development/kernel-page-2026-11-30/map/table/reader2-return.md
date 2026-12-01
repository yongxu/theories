# reader2 return (sheet read in reverse order)

**Placed:** 778 kinds, one line each in `table/reader2.tsv`. A script checked that every card id on the sheet appears exactly once, `P8-052b` included, in sheet order. **Opened in full:** 0 cards. I placed every kind from its one line.

**Sureness:** 178 kinds at sure 2, 440 at sure 1, 160 at sure 0.

## Count in each row (kinds; member-weighted in brackets)

| Row | Kinds | Weighted |
|---|---|---|
| other | 251 | 1606 |
| judge | 120 | 764 |
| nolaw | 78 | 408 |
| drawdown | 50 | 292 |
| alike | 49 | 309 |
| balance | 47 | 281 |
| descent | 40 | 218 |
| reach | 38 | 191 |
| count | 33 | 233 |
| kept | 27 | 172 |
| late | 21 | 96 |
| lock | 14 | 72 |
| firewall | 6 | 19 |
| diagonal | 4 | 20 |

## Count in each column (kinds; member-weighted in brackets)

| Column | Kinds | Weighted |
|---|---|---|
| one | 228 | 1344 |
| run | 218 | 1326 |
| parts | 136 | 835 |
| scale | 85 | 525 |
| rule | 56 | 318 |
| clock | 30 | 185 |
| open | 25 | 148 |

**Verdicts (kinds):** holds 303, iff 244, needs 89, na 78, fails 57, base 7.

**Named rows by column:** of the 449 kinds in a named row, 242 are in a putting-together column. These figures are over all 778 kinds. I did not split core from periphery.

## The ten most frequent `other` laws

There are 73 distinct `other` names in all.

| `other` law | Kinds |
|---|---|
| ordering of outcomes (widening, lexical, weightings, comparison C, revealed order) | 33 |
| continuation condition and significance | 14 |
| constructive strength (omniscience principles) | 11 |
| laws of the relational grammar | 10 |
| optimal drawing keeps or breaks need | 10 |
| causal order and presence | 10 |
| reordering of independent exchanges | 9 |
| selection decomposition (Price) | 7 |
| value of holding for a reading | 7 |
| relations among world premises | 6 |
| history languages characterize laws | 6 |

The last two tie at 6. Just below the top ten:

- symmetry equivariance of a law: 5
- multilevel selection split: 5
- covering preorder of move outcomes: 4

## Rows and columns that were unclear or overlapped

- **`judge` against `alike`.** Both rows say "two things alike in X are treated alike". Where X is a summary or projection I used `judge`; where X is a coupling closure I used `alike`. The line between them is thin.
  - P5-069: an observation-only policy cannot save two worlds that are alike in what it observes. It could be either row.
  - P5-019: a selection reading only a summary of couplings selects alike any two courses alike in that summary. The summary wording pulls it to `judge`; the couplings pull it to `alike`.
- **`drawdown` against `late`.** A point of no return is both the threshold of the drawdown law and a deadline.
  - P4-009: a level below H+y falls to nothing, called "the point of no return". I put it in `drawdown`.
  - P5-071: a timely switch of scope mode keeps the kernel. I put it in `late`.
- **`late` against `lock`.** When a lock is read in time and turned, the kind sits in both rows.
  - P4-048 and P3-057: I put both in `late`; their notes say "also lock".
  - P4-074: the lock is kept while needs are met, so the test comes too late. I put it in `lock`.
- **`balance` against `reach` against `descent`.** "A quantity kept by every step is kept along the course" reads as conservation and also as an invariant.
  - P10-045: I put it in `balance`.
  - P7-080: "leaving a preserved property passes a mark". I put it in `reach`.
  - "Under dissipation, rising does not recur" (P10-007): I put it in `descent`, but it rests on balance.
- **`reach`, for significance spreading through closures.** P10-041, P6-038 and similar kinds say that valuation reaches the closure of a seed. I put them in `reach`, but they could form an `other` row of their own beside the `other` law "continuation condition and significance".
- **The column `run` against `parts`, for lineages and generations.** Descent passes a property from a giver to a descendant. That is steps on one clock, or a family of parts, or a handoff to a successor (`rule`).
  - P10-035: I put it in `run`, with `parts` as the second column.
  - P10-060, a pattern passed to new carriers: I put it in `rule`.
- **The column `clock` against `scale`.**
  - Blocks and recipes (P1-028, P1-030): these are granularity of steps, so I chose `clock`. They read like `scale`.
  - A finer unit of amount (P8-043): I chose `scale`.
- **`count` against `judge`, for finite-length identification.**
  - P1-024 (Moore's bound) and P1-022 (Fine–Wilf agreement): I put both in `judge`, but they are pigeonhole-style bounds.
- **The column `one` against `parts`, for `other` laws on orderings.** Comparing two courses (restraint against overdraw, P6-028) is a comparison of wholes, not parts put together. I mostly used `one`.
- **`nolaw` against `other`.**
  - P10-023, the Price identity in counts: the earlier standing says library. I put it in `other`, with a note that it could be `nolaw`.
  - P6-070, a gain-loss order on plans: also library standing. I put it in `other`.
- **Hexagram and grammar models.** P10-072, invariants on hexagram runs, and the GrammarConditionals kinds could each be called a reading of a model (`nolaw`) or a law (`reach`, `count`, `other`).

## Things in the table's design that make the test easier or harder to pass

**Easier:**

- `judge` reaches very wide. It takes summaries, projections, bisimulation, learning by narrowing, verification topology and records. It is my second-largest row, and it may be absorbing laws that are really separate (bisimulation and likeness; learnability).
- The column `parts` is also broad. Any coupling, pool or family counts, so many `alike` laws land there almost automatically.

**Harder:**

- The list has no row for orderings and comparison (widening, weightings, the condition C, lexical priority). That alone gives 33 `other` kinds, plus nearby `other` laws on significance.
- Several mature clusters also go to `other`: optimizers' drawing, causal order and trace reordering, selection (Price, multilevel, Hamilton), and constructive calibration.

**Either way:**

- Weighting by members amplifies a few large mixed or witness kinds, whose rows are guesses. Examples are P10-043 (n=30) and P2-060 (n=38).
- Witness bundles are placed by the law they witness, with verdict `needs`. This lifts the named rows only when that law is itself named.
- Many kinds mix two rows. The one-row rule forces a choice that a second reader can easily make the other way, which will lower row agreement without any real disagreement about the law.
