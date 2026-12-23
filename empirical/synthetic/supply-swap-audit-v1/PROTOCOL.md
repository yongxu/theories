# Did experience decide the split, or did our set-up? A supply-and-swap audit of WM3

- **Name:** `supply-swap-audit-v1`
- **Standing:** plan, written 2026-12-23 and revised twice the same day after independent challenges, before any planned condition was run. `author-built`: a small learner in a world we wrote. It can correct what we say about our own study. It is not evidence about minds, people or trained language models.
- **Case examined:** WM3, `archive/v1-final:experiments/emergent-compositional-language-lab/`, cited in [`GENESIS-FOUNDATION.zh.md`](../../../docs/design/GENESIS-FOUNDATION.zh.md) (Pillar 2) under "the forming of distinctions".

## 1. The question, and what is already answered without a run

In WM3 a sender sees 25 objects. Each is a mixture of two hidden parts, A and B, with five values each. The sender describes an object with two symbols. A listener learns to pick the right object from the two symbols. Sixteen objects are used for training. On the nine it never trained on, the pair of agents scored 0.9889. We have cited this as a case where a distinction *formed*.

Several things can be settled by reading the code and by short arguments. They are stated first so that the run cannot be credited with them.

**1a. The game does not form the split.** In `run_episode` the sender's two codebooks are fitted by clustering the sender's inputs. This finishes before the listener is trained, and nothing the listener does flows back. So the wording "formed under communication" or "through interaction" cannot be right for WM3, whatever its score. At most, the split was formed by *what the sender saw*. If only the useful distinction changes, the split stays the same bit for bit. That needs no run. It is one unit test here.

WM3's own protocol already calls this step unsupervised, and the row in `GENESIS-FOUNDATION.zh.md` already says that the author set the slots and the game. The correction is to the telling: the game did not form the split, and the size gap was not mentioned.

**1b. The size gap is not what makes the true split the best first answer.** The author made part A 2.29 times larger than part B (1.6 against 0.7). One proposal for this lane was that this gap carries the result. On paper it does much less:

- The values of a part are equally far apart. Two objects that differ only in B are at squared distance 2·s_B². Objects that differ only in A are at 2·s_A². Objects that differ in both are at the sum of the two.
- Let s_B ≤ s_A. A group of n objects then costs at least (n−1)·s_B². So any grouping of the 16 training objects into five groups costs at least **11·s_B²**. We call this the floor.
- If A is larger *by any amount*, grouping by A is the *only* grouping that reaches the floor. At 1.25 it is as uniquely best as at 2.29.
- If the sizes are exactly equal, a grouping reaches the floor exactly when the objects inside each group all share their A value or all share their B value. Grouping by A and grouping by B always do. In some training sets *mixed* groupings do too: some groups share an A value, others a B value.

We call a world **tied** if its training set allows a mixed best grouping, and **untied** if only the two true splits are best. This can be counted exactly from the training set, with no learner and no rounding. In 4,000 generated training sets 37% were tied. In a further count of 400, a tied set had 20 best groupings on average and 121 at most.

**1c. After the first symbol, the gap has no further part to play.** The second symbol adds nothing new about the gap. If the first symbol groups by A, the leftover of object (a, b) is s_B times (b's vector minus the mean b vector of its group). The size of A no longer appears in it, so every later step receives the same input at every ratio. By symmetry the same holds with A and B exchanged at equal size. One rare exception: at equal size an unseen object can be equally near a second group, but only if both groups hold a single training object. (Its own group is at distance (1 + 1/n)·s², any other at 2·s² or more.)

Part A can therefore show only two things: how often this search finds a best first grouping, and what happens in tied worlds. A high score in untied worlds at 300 restarts is expected from this argument. It would confirm that the search is adequate. It would not be a discovery.

**1d. Letting the input and the task change together would tell us nothing.** If the useful split and the visible split move together, the new world is the old one with its objects renamed. Any learner would "change its split". A telling swap changes either what is seen or what is useful, and says which.

**What still needs a run:**

1. How often do 6, 60 and 300 restarts find a best first grouping, with a large gap, a small gap and none?
2. How well does the rest of the learner do from a *mixed* best grouping, in tied worlds?
3. When a second and a third part are both visible, does the second symbol follow the one that is only 1.25 times louder?
4. When the two are equally loud, does the choice depend on the learner's private dice? If so, is that because the search stopped early, or because several answers are equally good?

## 2. What was already seen (disclosed)

All of these used seeds that this plan does not use.

| Source | Result |
|---|---|
| Published WM3, seeds 20001–20020 | 0.9889 on unseen objects, size ratio 2.29, 6 restarts |
| Proposer's scratch run, seeds 1001–1005 and 3001–3015 | 0.983 at the original ratio, 0.350 at equal size (range 0 to 1). With 6+6 symbols instead of 5+5, 1.000 |
| Critic's scratch run, seeds 70001–70010 | equal size: about 0.51 with 6 restarts, about 0.90 with 60 |
| Independent reader's rerun of the critic's condition, seeds 70001–70010, 60 restarts | 0.833 / 0.900 / 0.900 / 0.833 at common size 0.7 / 1.0 / 1.2349 / 1.4 |
| Same condition again, while writing the runner | 0.833 / 0.900 / 0.956 / 0.833 at the same four sizes, with 1.2349 typed as four decimals. With that size at full precision, 0.900 |
| This plan's runner, seeds 70001–70010, equal size | 300 restarts: 1.000 in all ten worlds, at common sizes 0.7 and 1.2349. 6 restarts: 0.560 and 0.593. Between 1 and 29 of the 300 restarts reached the floor |

**What the last three rows mean.** The reader noticed that the common size changes the score, and put it down to rounding choosing among tied best groupings. We checked. All ten of these worlds are *untied*. Size 1.4 is exactly double 0.7, so its runs repeat those at 0.7 and the four sizes give 30 different runs. The first step found a best grouping in 22 of them, and all 22 scored 1.000. In the other 8 the search had missed it, and seven of those scored lower. So what rounding changed there was the path of a search that had too few restarts, not the choice among equally good answers. The reader's worry about ties is still right for tied worlds, and none of the seeds above shows such a world.

The direction of Part A in untied worlds is therefore known in advance, from 1c and from these runs. No score of a mixed grouping has been looked at. The checks quoted in section 4 looked only at second-step losses, and at whether and by how much scores changed with the common size.

Other work before the freeze, on seeds 90001–90200 and 91000–94999: timing without looking at scores, counting best groupings, unit tests, and a check with the *true labels* that the second symbol can carry either part in the Part B world. That last check moved the Part B loudness ratio from 1.5 to 1.25. At 1.5 the quieter part could be carried in only about half the worlds, and a failure there would have meant nothing. No Part B label from the learner has been looked at. No planned condition was run.

## 3. Everything the author supplies in WM3

| Supplied | Value | Changed here? |
|---|---|---|
| World is made of two independent parts, simply added, without noise | 5 × 5 values | Part B adds a third visible part |
| Values of a part are equally spaced | orthonormal vectors | no (the argument in 1b rests on it) |
| **Size of A against B** | 1.6 / 0.7 | **Part A** |
| Listener's candidates are built from the *same* two parts, also simply added | equal sizes | no (by 1a it cannot reach the split) |
| Training set: every value appears and all values are linked, plus 7 extra | 16 of 25 | no (the 9-object version is WM3's own failed case) |
| Rotations; 10 and 16 input dimensions | random | no (rotation leaves all distances unchanged) |
| **Number of slots** | 2, the true number of parts | no |
| **Symbols per slot** | 5 and 5, the true number of values | no (6+6 seen in a scratch run) |
| Slot 2 encodes what slot 1 left over | residual clustering | no |
| Rule for a good split: close together in input space | squared distance | no |
| **Clustering effort** | 6 restarts, 18 steps, lowest loss kept | **both parts** vary restarts |
| **Rule for breaking ties between equally good groupings** | first strictly smallest computed loss, so in effect rounding error | **both parts**: every tied grouping the search finds is kept and read |
| Listener adds the two symbol meanings | additive | no |
| Listener training | 55 passes, rate 0.25, temperature 0.35, told the right index. All 25 candidates, unseen ones included, appear as possible answers | no |
| **Order of events** | split fixed first, game played after | no (settled in 1a) |
| **Scoring** | exact pick from 25 (chance 0.04), mean over seeds, bar 0.85 | kept, plus a direct reading of the split |
| **Menu of best first groupings** | exactly 1 if the sizes differ at all; at least 2 if equal | counted exactly per world in Part A |

## 4. Part A: search and ties

**Learner:** the WM3 two-slot learner. World, clustering, listener and scoring are the archived code. Three things are arranged differently, so that ties and search can be told apart:

- *Ties are kept, not rounded away.* Losses that agree to one part in 10⁹ count as equal. Every different grouping that shares the lowest loss is carried through the rest of the learner, and the scores are averaged with equal weight. In the second step the same is done with every tied grouping the restarts find. If an unseen object is equally near two symbols, both messages count for half.
- *Each step has its own dice*, so the second step and the listener do not depend on how long the first step searched.
- *The second step always gets 300 restarts*, so that only the effort of the first step varies. From a mixed first grouping the second step is the harder search. In 18 mixed groupings from throwaway tied worlds, looking at losses only, 60 restarts missed the lowest loss found by 1,200 in 7 cases and 300 missed it in 4. We call a second step *settled* if the first 150 and the last 150 restarts reach the same lowest loss. That is a warning light, not a proof that the lowest possible loss was found.

The archived episode, untouched, is run beside it at the original ratio.

**Why not average over four common sizes?** That was the reader's proposal. It spreads the rounding but leaves it in charge. In the disclosed worlds it would also have averaged over search failures and called them ties. Keeping every tied grouping removes the choice in the first step, where the list is exact. In the second step there is no exact list: only the tied groupings that the restarts find are kept, and rounding can change which ones those are. An independent reader compared common sizes 0.7, 1.0 and 1.2349 on nine throwaway tied worlds with 60 second-step restarts. In three of them the score of some best groupings changed, and the mean over all best groupings moved by up to 0.044. (Sizes 0.7 and 1.4 cannot show this. One is exactly double the other, so the rounding is identical.) The score of a tied world may therefore be off by a few hundredths from this source. How much is left with 300 restarts was not measured. s_B stays 0.7 throughout.

**Worlds:** seeds 630001–630120 at ratio 1.0; the first 60 of them at the other two ratios.
**Ratios:** 1.6/0.7, 1.25, 1.0. By 1b, 1.25 has the same single best grouping as 2.29. It shows whether a small gap makes that grouping easier to find, apart from breaking the tie.
**Restarts:** one search of 300 per world and ratio. Its first 6 and first 60 are the smaller efforts.

**Measures, per world and ratio**

1. `tied`, and the exact number of best groupings at equal size. Computed from the training set before the learner runs.
2. Which restarts reached the floor, and so whether a best grouping was found within 6, 60 and 300.
3. `unseen`: share of the 9 unseen objects picked exactly, with 6 and with 300 restarts. `train` is stored beside it.
4. The kind of each grouping used: A, B, mixed, or **missed** (above the floor).
5. At equal size, `unseen` from *every* best grouping there is, found by the search or not, and whether its second step settled.

**Reading rule.** Means carry a 95% bootstrap interval over worlds (10,000 resamples, seed 650001). The bar is 0.85, because it is the bar WM3 set for its own success. The deciding cell is ratio 1.0 with 300 restarts.

The two groups of worlds are read separately. The overall mean is reported, but it decides nothing, because the share of tied worlds is a property of our training-set generator. U is the interval on untied worlds and T the interval on tied worlds. There is more than one fair way to share a tie. So T counts as above or below the bar only if four readings agree: equal weight on each grouping the search found; weight by how many restarts found it; equal weight on every best grouping there is; and equal weight on every best grouping whose second step settled. The last one keeps a weak second search from being read as the effect of a tie. Otherwise T counts as straddling.

| Outcome | What we say |
|---|---|
| U and T both wholly at or above 0.85 | The size gap was not needed. |
| U wholly at or above 0.85, T wholly below | The gap was needed only as a tie-breaker, in worlds whose input leaves several equally good first groupings. (Give their share.) |
| U wholly at or above 0.85, T straddles | The gap was not needed in untied worlds. Its role in tied worlds is undecided. |
| U wholly below 0.85, and more than half of the imperfect untied runs missed the best first grouping | This learner needed the gap within 300 restarts, because it did not find the best grouping. We do not say the information was missing. |
| U wholly below 0.85, otherwise | The failure lies after the first symbol. By 1c the gap cannot cause it, so compare with ratio 1.6/0.7 on the same worlds and look for an error. |
| U straddles 0.85 | Undecided. Report it. Add no seeds. |

In the first row we add "It made the search easier." only if, on the same 60 worlds, 6 restarts found a best first grouping in at least 12 more worlds at ratio 1.6/0.7 than at ratio 1.0. Twelve of 60 is one world in five, as in Part B. A lead of a world or two could come from the dice alone. The counts for all three ratios are given in every case.

Three side readings:

- **Search effort matters** if, at ratio 1.0, 300 restarts beat 6 by at least 0.15 in the paired mean and the interval excludes 0. A smaller gain would not alter how anyone reads the score. Untied and tied worlds are read separately.
- **Tied worlds, by kind.** The mean score from A, from B and from mixed groupings is given separately. This shows whether the mixed groupings are what fails. The second step may itself stop too early on them. So we also report how many mixed groupings did not settle, and the mean score with and without them.
- **1b holds in the code.** The runner stops if a loss lies below the floor, if a grouping at the floor is not in the exact list, or if at ratio 1.25 or 1.6/0.7 a grouping other than A reaches it. A single case means the argument or the code is wrong.

No outcome shows that "the two-slot form is the key supply". Part A never varies the slots, so a high score there clears the size gap and says nothing on which remaining supply matters most.

## 5. Part B: which visible part does the second symbol take?

**World.** The same 25 objects, now with three visible parts: `a`, `b`, and `c = (a + b) mod 5`. Any two of them identify the object. The sender sees all three added together (15 dimensions). Part `a` is always the loudest (1.6). What is at stake is the *second* symbol: will it become `b` or `c`?

This is not the published WM3 experiment. It is the WM3 splitting step in a wider world. No listener is trained, because by 1a the listener cannot affect the split.

**Sight:** `b` and `c` equally loud (0.7 each), `b` louder, or `c` louder (ratio 1.25, product kept at 0.7²). Objects, training set and rotations are the same in all three.
**Training objects:** 16 of 25, drawn at random until every value of `a` is linked to every value of `b`, and to every value of `c`, through the training objects, and each `a` value has at least two objects.
**Seeds:** 640001–640040. 300 restarts in both steps. The first 6 are read as well, because 6 is WM3's own effort. At equal loudness each world is run with two private dice (`seed+999` as in WM3, and `seed+500999`; 1000 more for the second step). At unequal loudness only the first is used.

**What is known beforehand about the first symbol.** Two different objects share at most one of the three parts. So, by the argument in 1b, the best first grouping costs 11·(s_b² + s_c²), and only grouping by `a` reaches it. If the first symbol is not `a`, the search missed.

**What was dropped, and why.** An earlier draft also changed which part was *useful*, and added a second learner whose clustering could see the listener's target. Neither would teach anything. For WM3's learner the answer is fixed by 1a. For the added learner it is fixed by a weight we would have chosen. With target vectors multiplied by weight w, the useful quieter part counts for 0.392 + w² and the louder part for 0.6125, so use should win above w of about 0.47. We had chosen w = 1. A run would have shown that the code does this sum.

**Measures**

1. `label`: which part the second symbol follows over all 25 objects. For each part, take the best one-to-one matching of symbols to values and count agreements. It follows a part if at least 20 of 25 agree. A perfect copy of `b` agrees with `c` on only 5 of 25, and no code can reach 20 on both. Otherwise the label is "neither". If several groupings share the lowest loss, all their labels are kept.
2. `first_symbol_is_a`: whether the first symbol matches `a` one-to-one on the training objects. Worlds where it does not are counted and reported as first-step failures.
3. `loss2`: the loss of the second grouping, and the loss of the true-label groupings by `b` and by `c` on the same leftover.

**Louder part.** The unit is the world (40). A world follows if the second symbol is `b` when `b` is louder *and* `c` when `c` is louder, with no other label sharing the lowest loss. "Follows" means at least 32 of 40. A learner that truly follows 95% of the time misses this about once in 10,000, and one at 60% reaches it less than once in 100. "Does not follow" means at most 8 of 40. In between is "mixed".

| Outcome | What we say |
|---|---|
| follows | What the learner sees decides its second split, once one part stands out even by 1.25. |
| mixed | Mixed. The worlds that did not follow are sorted below. Only the third kind says that sight favours something other than the louder part. |
| does not follow | Does not follow. The worlds that did not follow are sorted below. Only the third kind says that sight favours something other than the louder part. |

The three kinds: first symbol not `a`; second loss above that of the louder part's true grouping (**search**); second loss at or below it (**another grouping fits as well or better**). Each failed direction is counted, so a world that fails both with `b` louder and with `c` louder counts twice. The largest kind is named. With true labels, the louder part's grouping was the cheaper of the two in 200 of 200 throwaway worlds, so a failure points to search or to a third grouping before it points to sight.

**Equal loudness, two dice.** Each world is put in one bin:

- **settled:** both dice give the same single label;
- **search:** they do not, and their second losses differ by more than one part in 10⁹, or a first symbol was not `a`;
- **open choice:** they do not, although their losses agree. This includes a world where groupings with different labels share the lowest loss under either dice.

| Outcome | What we say |
|---|---|
| at least 8 of 40 not settled, more than half of them **search** | The search did not settle, so the dice show through. This says nothing about whether the experience was enough to decide. |
| at least 8 of 40 not settled, otherwise | Several groupings fit the input equally well and the private dice chose among them. |
| fewer than 8 | The particular objects met settle the choice, more than the dice do. |
| fewer than 8, but more than half of the settled worlds are "neither" | The dice change little, but in most worlds the second symbol follows neither part. No clean second split formed. |

Changes between `b` and `c` and changes to or from "neither" are counted separately. Eight of 40 is one world in five, the mirror of the 32 of 40 used for "follows". Equal loudness is not an open choice in itself: in 200 throwaway worlds the `b` and `c` groupings had exactly equal loss in only one, and the median difference was 3.4%. So we also count how many settled worlds took the cheaper of the two.

The verdicts use 300 restarts. The same counts with 6 restarts are printed beside them. If the dice show at 6 and vanish at 300, weak search was the reason at WM3's own effort. Both dice can miss the same better grouping. So "settled" means that this search settles. It does not prove that the lowest possible loss was found.

## 6. Checks that can void the run

- **Faithful copy.** `wm3_original.py` holds the needed functions, character for character, from the archive tag. The tagged file's SHA-256 must be `9991c3665e5c84447e614750332abf5bd86120f09eb1bbab62178134dc465b2d`. The copy must give the published 0.9889 (lowest world 0.8889) on seeds 20001–20020. The audit's own pieces, put together in the archived order, must give the same score on each of those seeds. All three are unit tests.
- **Fresh worlds.** The archived episode at ratio 1.6/0.7 should average at least 0.95 on the new seeds. 0.95 is the published 0.9889 less about one third of one object in nine; WM3's worst world missed one object. If it does not, WM3's own figure does not carry over to new seeds. That becomes the first thing to report.
- **Shuffled control**, in one cell (ratio 1.6/0.7): the objects the listener must pick are reassigned by a random permutation of all 25. The mean must be at or below 0.15, the bar WM3 used for "fails on unseen objects". This can hardly fail, because the listener is trained away from every candidate that is never a training target. It is a check for leaks only. Above the bar, nothing in Part A is read.
- **Hand-worked cases** in `test_supply_audit.py`: the exact list of best groupings against full enumeration, the tied flag, shared messages, the settled flag, `label`, and every row of the reading tables.

## 7. Running it

Pure Python standard library, one process at a time. From the repository root:

```sh
cd empirical/synthetic/supply-swap-audit-v1
python3 -B -m unittest test_supply_audit
for b in A{1..32} B{1..5}; do
  python3 -B supply_audit.py block "$b" || break
done
python3 -B supply_audit.py summarize
```

| Blocks | Work | Processor time, from throwaway seeds |
|---|---|---|
| A1–A24 | ratio 1.0, 5 worlds each | about 35 s each on average, just under 1 s per best grouping. One world with very many best groupings can add 100 s |
| A25–A28 | ratio 1.6/0.7, 15 worlds each | about 40 s each |
| A29–A32 | ratio 1.25, 15 worlds each | about 30 s each |
| B1–B5 | 8 worlds each | about 55 s each |

The loop needs bash or zsh. The tests and `summarize` take about 10 seconds each. About 25 minutes of processor time in total. On a loaded Mac the clock can show two to three times that. Each block writes one JSON file in `raw/` with one row per world, and refuses to overwrite it. `summarize` applies the rules above and refuses to run if a block is missing. `FREEZE-SPEC.json` holds the hashes of this file, the learner, the runner and the tests, and both `block` and `summarize` check them first. After the first planned block, any change is written down as a deviation.

**Stop after one pass.** No added seeds, ratios, restarts or learners, whatever comes out. A new round needs a new reason that bears on section 1.

## 8. What we will and will not have learned

**About WM3, already from section 1:** the communication game did not form the split. The replacement wording we would propose, once the run is in and the file is free to edit, is:

> WM3 shows that a two-slot learner can recover, from the input alone, a two-part structure that the input already carries, and that a listener can then reuse it on unseen combinations. The game did not shape the split. The author supplied two slots, five symbols each, and parts that simply add.

Part A adds one clause on the size gap. Part B adds one clause on what does move the split. If the results go against section 1, they correct section 1 first.

**Not learned:**

- Whether distinctions form in people, animals or large trained models, or how.
- Whether a distinction can form without any supplied menu. This learner has one.
- What a learner would do whose split could respond to use. WM3's cannot, and we did not build another.
- Which of the untested supplies (slots, symbol count, additive listener) matters most.
- Anything about our other studies. Each has to answer section 9 for itself.

## 9. A plain test for "it formed here"

Any study that says a distinction formed should be able to answer these. "Not tested" is an acceptable answer. Silence is not.

1. **Before and after.** What could the system not tell apart at the start, and what can it tell apart now?
2. **Same start, other world.** Put the same starting system in a world where a *different* distinction is the useful one. Does it end up with that other distinction? Say what was swapped: what it sees, or what follows from what it does. If the two were swapped together, say so.
3. **Same world, other dice.** Repeat with the experience unchanged and only the private randomness different. If the distinction changes, experience did not settle it alone.
4. **The menu.** Which distinctions could it have ended up with at all, how many are there, and who fixed that list? Choosing from a list we wrote is choosing. Passing question 2 with a short list shows no more than that.
5. **Take the cause away.** Remove what is said to have formed it: the game, the pressure, the feedback. If the distinction is still there, that was not the cause.
6. **The cheapest rival.** Does something simpler, such as clustering the inputs or a fixed rule, give the same distinction?

*Experience decided it* is a fair summary only if 2 comes out yes, 3 comes out no change, 5 makes it disappear, and the answers to 4 and 6 are stated next to the claim. These are necessary, not sufficient. The learner dropped from section 5, whose clustering could see the listener's target, would pass them because we would have built it to. So would a fixed table that says "in this world use `b`, in that world use `c`". So also say who wrote the path from experience to distinction, and whether the test worlds were known when it was written.

For WM3, reading the code already answers two questions. The split does not change when only use changes (question 2, swap of use), and it stays when the game is removed (question 5). The swap of sight and question 3 had not been tested before this run.

## 10. Side note: the four-gate definition accepts something trivial

`AdmissibleGenesisWitness` in `formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean` lists four conditions meant to keep out cases where the answer was built in. One bit passes them, with no process at all: the states are `true` and `false`, the old reading ignores the bit, the new reading returns it, the menu is empty, everyone has the same blank history, and "author" and "generator" are two different labels.

More generally, for a given old reading, new reading, menu and target, a witness exists **if and only if**

1. some pair is merged by the old reading and by every menu item, but separated by the new reading and by the target; and
2. the history type is not empty and the label type has two different members.

*Proof idea.* Forwards, read the pair and the labels off the witness. Backwards, use a constant history: the history map is a free field, so "both share the earlier history" can always be arranged. "Generator is not the author" asks only for two unequal labels. Hence the history condition adds nothing beyond "the old reading merges the pair", and the author condition adds nothing about the pair or how it came to be separated. The definition describes a before-and-after difference. It answers question 1 of section 9 and none of the others.

I wrote both statements in a scratch file, on a copy of the structure with its fields unchanged. It compiles on its own under Lean 4.30.0-rc2, and both report no axioms. The project module was not built or edited. The core of the scratch file:

```lean
-- W is a copy of AdmissibleGenesisWitness
theorem fourGateIff (qOld : S → QOld) (qNew : S → QNew) (menu : List (S → Bool)) (novel : S → Prop) :
    (∃ g : W S H QOld QNew Auth,
        g.qOld = qOld ∧ g.qNew = qNew ∧ g.preMenu = menu ∧ g.novel = novel) ↔
    ((∃ a b, novel a ∧ ¬ novel b ∧ qOld a = qOld b ∧
        (∀ f, f ∈ menu → f a = f b) ∧ qNew a ≠ qNew b)
      ∧ Nonempty H ∧ ∃ p q : Auth, p ≠ q)
-- backwards: from a, b, h : H and p ≠ q, take historyOf := fun _ => h, generator := p, evalAuthor := q
```

What follows for wording: meeting the four gates inside Lean is not evidence that anything formed. Where a history or a generator came from is a fact about records, and has to be checked outside Lean. The theorems in that file about fixed menus are not affected. Edits to it are out of scope here.
