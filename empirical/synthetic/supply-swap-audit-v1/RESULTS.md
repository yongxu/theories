# Results: did experience decide the split, or did our set-up?

**Run once on 2026-12-23**, under the frozen [plan](PROTOCOL.md). Standing: `author-built`. This is a small learner in a world we wrote. It corrects what we say about our own study WM3. It is not evidence about minds, people or trained language models.

## The question

In WM3 a sender describes objects made of two hidden parts, A and B, with two symbols. A listener then picks the right object, including objects it never trained on. We had cited this as a case where a distinction *formed*. But we had made A 2.29 times larger than B. Did the learner need that gap? And when several parts are visible, what decides which one a symbol follows?

One point needed no run. The game did not shape the split: both symbols are fixed from the sender's inputs before the listener starts to train.

## What the frozen rules say

| Part | Label | Sentence printed by the rule |
|---|---|---|
| A. Size gap | `tie_breaker` | "The gap was needed only as a tie-breaker, in worlds whose input leaves several equally good first groupings." |
| B. One part 1.25 times louder | `follows` | "What the learner sees decides its second split, once one part stands out even by 1.25." |
| B. Two parts equally loud | `settled_neither` | "The dice change little, but in most worlds the second symbol follows neither part. No clean second split formed." |

The worlds in the first sentence are **55 of the 120** run (46%). That share comes from our training-set generator, not from nature. An earlier count of 4,000 training sets gave 37%.

**The first sentence holds for the longer search of 300 restarts, which the plan chose as the deciding case. It does not hold for WM3 as it was run, with 6 restarts.** On the same 60 worlds, 6 restarts scored 0.977 with the gap and 0.476 without it. In the 30 untied worlds among them the fall was from 1.000 to 0.531, because the short search missed the best grouping in 26 of the 30. So WM3's own result did need the gap, in both kinds of world: to make the best grouping easy to find, and in tied worlds also to break the tie. (Read from the stored rows after the results. It changes no label.)

## Part A: the size gap

Scores are the share of unseen objects picked exactly (chance 0.04, bar 0.85), at equal size with 300 restarts of the first search. Brackets are 95% intervals over worlds.

| Reading | Untied worlds (65) | Tied worlds (55) |
|---|---|---|
| Each grouping the search found, equal weight | 0.982 [0.955, 1.000] | **0.642 [0.590, 0.693]** |
| Weighted by how many restarts found it | 0.982 [0.955, 1.000] | 0.690 [0.635, 0.745] |
| Every best grouping there is | 1.000 [1.000, 1.000] | 0.510 [0.473, 0.545] |
| The same, only where the second search settled | 1.000 [1.000, 1.000] | 0.526 [0.489, 0.561] |

- **Untied worlds** are those where only the two true splits are best. Their high score was expected from the argument in the plan, so it is not a discovery. Two of the 65 worlds scored low, and in both the search had missed the best grouping.
- **Tied worlds** also allow *mixed* best groupings: some groups share an A value, others a B value. These are what fails. Over every best grouping, the mean score was 0.951 from A, 0.939 from B and 0.341 from the 1,001 mixed ones. That gives each grouping equal weight, so worlds with many mixed groupings count more. With equal weight per world the mixed mean is 0.426 (computed after the results). Only one of the 1,001 reached the bar of 0.85. For 187 of the 1,001 the second search did not settle; without them the mixed mean, again per grouping, is 0.347. The size of the failure depends on how a tie is shared: within a world, the worst grouping found averaged 0.418 and the best 0.926.
- **The gap also made the search easier.** On the same 60 worlds, 6 restarts found a best first grouping in 60 worlds at the original ratio, 44 at ratio 1.25 and 10 at equal size. With 60 restarts it was 60, 60 and 40. With 300 it was 60 in all three. (The frozen rule prints a sentence on this only under a different outcome, so only the counts are given.)
- **Search effort matters.** At equal size, 300 restarts beat WM3's own 6 by 0.473 [0.402, 0.539] in untied worlds and by 0.208 [0.129, 0.286] in tied ones. With 6 restarts the means were 0.509 and 0.434.
- **Other means.** 0.977 at both 1.6/0.7 and 1.25; by the plan's argument these must agree once the first search finds A. The overall mean at equal size, 0.826, decides nothing.

**Checks.** The untouched WM3 learner scored 0.976 on the 60 new worlds (needed: 0.95; published: 0.989). Its worst world scored 0.556 (seed 630035), against 0.889 in the published run. All ten worlds below 1.000 were tied ones. (The worst world and the count of ten were read off after the results.) The shuffled control scored 0.020 (allowed: 0.15). No case contradicted the argument about best groupings. Nothing was voided.

## Part B: which part does the second symbol follow?

The world now has three visible parts. Part `a` is loudest, and `b` and `c` compete for the second symbol (40 worlds).

| | 300 restarts (decides) | 6 restarts (WM3's effort) |
|---|---|---|
| Followed the louder part both ways | **37 of 40** (`follows`) | 23 of 40 (`mixed`) |
| Failed directions, by kind | 2 another grouping fits as well or better, 1 search | 18 search, 1 another grouping |
| Equal loudness: both dice gave the same single label | 35 of 40 | 36 of 40 |
| ... and that label was `b` / `c` / neither | 3 / 4 / **28** | 0 / 0 / 36 |
| Equal loudness: dice disagreed (search / open choice) | 5 / 0 | 4 / 0 |
| ... between `b` and `c` / involving neither | 1 / 4 | 0 / 4 |
| First symbol was not `a` (equal loudness, 80 runs) | 0 | 1 |

All seven worlds that settled on `b` or `c` took the part that was cheaper to group by.

**"The dice change little" is true of the label only.** "Neither" covers every grouping that matches neither part, so two dice can both land on "neither" with different groupings. In 18 of the 40 worlds the two dice reached different lowest losses, and therefore different second groupings, even with 300 restarts. Five of these changed the label. The other 13 count as settled, 11 of them on "neither". With 6 restarts the losses differed in all 40 worlds. So the search had often not settled on one grouping, and this part does not show that experience fixes the second split when two parts are equally loud. (Counted from the stored rows after the results. It changes no label.)

## Read after the results: not planned, decides nothing

- Half of the 60 worlds shared by all ratios are tied. With 300 restarts, the mean in those 30 was 0.953 with a gap and 0.619 without. In the 30 untied worlds it was 1.000 both ways. So even with the gap, tied worlds are not perfect.
- None of the 1,001 mixed groupings scored 1.000.
- In 25 of the 28 "neither" worlds, the second grouping fitted the input better than either true part did under both dice (26 with the first dice alone).

## What this changes

"A distinction formed under communication" is wrong for WM3. The plan's replacement wording stands, with an addition from each part:

> WM3 shows that a two-slot learner can recover, from the input alone, a two-part structure that the input already carries, and that a listener can then reuse it on unseen combinations. The game did not shape the split. The author supplied two slots, five symbols each, and parts that simply add. The author also made one part larger. With WM3's own short search, taking that gap away roughly halved the score on unseen combinations (0.98 to 0.48). With a search fifty times longer, the learner recovered the parts without the gap in almost all worlds where only the true splits were best. Where mixed groupings were equally good, most of them failed on unseen combinations. In a wider three-part world, making one part 1.25 times louder decided which part the second symbol followed in 37 of 40 worlds. With no such lead it mostly followed neither.

The short-search figures were read from the stored rows after the results. A short Chinese form of it was added to `docs/design/GENESIS-FOUNDATION.zh.md` (Pillar 2) when this study landed.

## Deviations

None from the frozen plan: no frozen file changed, all 37 blocks ran once in the listed order, and none crashed. The blocks took about 38 minutes on the clock, on a loaded Mac. The 31 unit tests passed before the run. The repository's full suite was not run.

## What it does not show

- Whether or how distinctions form in people, animals or large models, or without a supplied menu. This learner has one: two slots, five symbols each.
- That information about the parts was missing in tied worlds. Several groupings are equally good *by this learner's rule*, closeness in input space. Another rule might tell them apart.
- What a learner would do whose split could respond to use. WM3's cannot, and we did not build another.
- Which untested supply matters most: the slots, the number of symbols or the additive listener.
- That the second search found the lowest possible loss. In tied worlds, scores may also be off by a few hundredths, because rounding affects which second-step ties are found.
- That 1.25 is a threshold. It is the only lead tested in Part B.

## What would change this reading

- An error in the exact list of best groupings, or a longer second search that lifts mixed groupings to the bar. Either would undo `tie_breaker`.
- Another fair way of sharing ties that brings tied worlds to 0.85. The four frozen ones all stay below it.
- A learner with a different grouping rule that recovers the parts in tied worlds at equal size. The need for a tie-breaker would then belong to this learner, not to the input.

The plan stops here: no added seeds, ratios, restarts or learners.

**Files:** [`RESULTS.json`](RESULTS.json) (all measures), `raw/` (one row per world), [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (hashes; frozen in commit `d2497f6ff7`).
