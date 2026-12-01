# The table of laws against ways of putting systems together: the result

*29 November 2026, the session "Theorem management strategy". The test was fixed in `TABLE-TEST.md` before either reader started and is scored by `score.py` exactly as written there (output: `score-output.txt`). Two Opus readers placed all 778 law-kinds alone, from one line each, one in order and one in reverse; neither opened a full card. Weights are the kinds' member laws in the core (4,183).*

## Verdict by the frozen test: partial

| Condition | Needed to hold | Reader 1 | Reader 2 | Both agree |
|---|---|---|---|---|
| core laws in a named row | ≥ 60% | 47.6% | 56.5% | 38.8% |
| of those, in a putting-together column | ≥ 50% | 50.3% | 54.1% | 40.5% |
| same row, by kinds | ≥ 60% | | | 75.3% (κ 0.70) |
| same column, by kinds | ≥ 50% | | | 78.5% (κ 0.72) |

It does not fail (the fail line was under 35% in a named row, or row agreement under 40%), and it does not hold: the share in a named row is short of 60% for each reader, and the share that composes is short for the two together.

## What it shows

1. **The rows are sharp; the list is too short.** The readers agree on the row for three kinds in four, well above chance, so the twelve laws are clear enough to sort by. What is missing is rows: 37% to 44% of core laws fall in `other`, and the same few `other` laws recur in both readers' lists.
2. **The recurring laws the list lacks** (each reader's own words; core laws in brackets, reader 1 / reader 2):
   - comparison and ordering of courses: widening, retaining, weightings, lexical priority (189 / 212)
   - the continuation condition and significance (56 / 102)
   - bisimulation and coarsest quotients (85 + 34 / partly placed under `judge`)
   - causal order, presence and reordering of commuting exchanges, i.e. traces (90 / 112)
   - constructive strength: which conclusions are exactly an omniscience principle (83 / 72)
   - optima of drawing (89 / 113)
   - selection decomposition: Price, multilevel splits (35 / 72)
   - symmetry kept along runs; value of holding for a reading; premises kept under re-timing
3. **Composition is thin.** Of the core laws both readers put in the same named row, 40% compose something beyond a run. The rest are laws of one system at one step (`one`) or along its own run (`run`). Over the whole core, the agreed cells in the five putting-together columns hold 981 laws of 4,183.
4. **Where the composing laws are,** as cells both readers agree on (core laws):

| Row | Composes through | Empty columns |
|---|---|---|
| judge | scale 168 | open |
| alike | parts 156 | one, scale, open |
| descent | open 49, scale 21 | clock, parts |
| lock | rule 47 | all but rule |
| balance | open 30, parts 15 | rule |
| drawdown | parts 32 | clock, scale, open, rule |
| kept | rule 20, parts 9, scale 7 | open |
| late | rule 28, clock 7 | scale, open |
| reach | nothing beyond a run | clock, parts, scale, open, rule |
| count, firewall, diagonal | nothing beyond a run | all five |

5. **The judge row is known mostly by its limits:** of its 261 agreed laws, 86 say a reading fails to carry over and 180 give an exact condition; 34 say it holds.

## What the test cannot tell

- Placement was from one line per kind, and the kinds were built by single readers; a misplaced kind moves all its members.
- The verdict depends on the frozen thresholds; with the `run` column counted as composing, the second condition would pass for both readers. That choice was made beforehand to keep the test hard, and it stands.
- The recurring `other` laws are a finding, not a new table. A table with them as rows would have to be frozen and run again before it could be said to hold.

## What it means for the long path

- **The shape of the ledger is a kernel plus a few large theories, not one table.** About half of the core's laws are about the twelve kernel laws; another large share is about orderings of courses, significance, traces, bisimulation, optima, selection and constructive strength; the rest are regional or not laws.
- **Composition across scales, the north-star question, is the least built part,** and the table gives its frontier concretely: the blank cells above, in rows that are otherwise well filled. The largest holes: what is kept along reach when systems are put side by side, coarsened or opened; drawdown under a change of clock or scale; counting and the firewall under any composition.
- **The candidate rows to add first** are the two largest recurring ones: orderings of courses (they carry the widening laws the ethics side rests on) and traces (reordering and causal order).
