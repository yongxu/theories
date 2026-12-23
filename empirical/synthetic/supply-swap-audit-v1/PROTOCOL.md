# Did experience decide the split, or did our set-up? A supply-and-swap audit of WM3

- **Name:** `supply-swap-audit-v1`
- **Standing:** plan, written 2026-12-23, before any planned condition was run. `author-built`: a small learner in a world we wrote. It can correct what we say about our own study. It is not evidence about minds, people or trained language models.
- **Case examined:** WM3, `archive/v1-final:experiments/emergent-compositional-language-lab/`, cited in [`GENESIS-FOUNDATION.zh.md`](../../../docs/design/GENESIS-FOUNDATION.zh.md) (Pillar 2) under "the forming of distinctions".

## 1. The question, and what is already answered without a run

In WM3 a sender sees 25 objects. Each is a mixture of two hidden parts, A and B, with five values each. The sender describes an object with two symbols. A listener learns to pick the right object from the two symbols. Sixteen objects are used for training. On the nine it never trained on, the pair of agents scored 0.9889. We have cited this as a case where a distinction *formed*.

Three things can be settled by reading the code and by a short argument. They are stated first so that the run cannot be credited with them.

**1a. The game does not form the split.** In `run_episode` the sender's two codebooks are fitted by clustering the sender's inputs. This finishes before the listener is trained, and nothing the listener does flows back. So the wording "formed under communication" or "through interaction" cannot be right for WM3, whatever its score. At most, the split was formed by *what the sender saw*.

**1b. The size gap is not what makes the true split the best answer.** The author made part A 2.29 times larger than part B (1.6 against 0.7). One proposal for this lane was that this gap carries the result. On paper it does much less:

- The values of a part are equally far apart. Two objects that differ only in B are at squared distance 2·s_B². Objects that differ only in A are at 2·s_A². Objects that differ in both are at the sum of the two.
- Let s_B ≤ s_A. A group of n objects then costs at least (n−1)·s_B². So any grouping of the 16 training objects into five groups costs at least **11·s_B²**.
- If A is larger *by any amount*, grouping by A is the *only* grouping that reaches this floor. At 1.25 it is as uniquely best as at 2.29.
- If the sizes are exactly equal, grouping by A and grouping by B both reach the floor. For some training sets, certain mixed groupings (some groups share an A value, others a B value) reach it too. In 4,000 generated training sets, with no learner run, 37% allowed such a mixed best grouping.

So the gap can do only two things: make the best grouping easier to *find*, and break a *tie* at exactly equal sizes. The run measures how much each matters for this learner. The argument covers the first symbol only. The second symbol is fitted to what is left over, and there we have no such proof.

**1c. Letting the input and the task change together would tell us nothing.** If the useful split and the visible split move together, the new world is the old one with its objects renamed. Any learner would "change its split". The telling swap holds what the sender *sees* fixed and changes only what is *useful*. Part B does that.

What is left for the run:

- **Part A.** How much of the score at equal size depends on search effort, and how much on ties?
- **Part B.** With identical inputs, does the split follow what is useful? If not, does it follow the louder input, or the learner's private dice?

## 2. What was already seen (disclosed)

All of these used the WM3 learner on seeds that this plan does not use.

| Source | Result |
|---|---|
| Published WM3, seeds 20001–20020 | 0.9889 on unseen objects, size ratio 2.29, 6 restarts |
| Proposer's scratch run, seeds 1001–1005 and 3001–3015 | 0.983 at the original ratio, 0.350 at equal size (range 0 to 1). With 6+6 symbols instead of 5+5, 1.000 |
| Critic's scratch run, seeds 70001–70010 | equal size: about 0.51 with 6 restarts, about 0.90 with 60 |

The direction of Part A at equal size is therefore not a blind prediction. While writing this plan I also did the following, on seeds 90001–90200 and 91000–94999: timed the code without looking at any score, counted mixed best groupings (1b), and checked with the *true labels* that the second symbol can carry either useful part in the Part B world. That last check moved the Part B loudness ratio from 1.5 to 1.25. At 1.5 the quieter part could be carried in only about half the worlds, and a failure there would have meant nothing. No planned condition was run.

## 3. Everything the author supplies in WM3

| Supplied | Value | Changed here? |
|---|---|---|
| World is made of two independent parts, simply added, without noise | 5 × 5 values | Part B adds a third visible part |
| Values of a part are equally spaced | orthonormal vectors | no (the argument in 1b rests on it) |
| **Size of A against B** | 1.6 / 0.7 | **Part A** |
| Listener's candidates are built from the *same* two parts, also simply added | equal sizes | **Part B** changes which two parts |
| Training set: every value appears and all values are linked, plus 7 extra | 16 of 25 | no (the 9-object version is WM3's own failed case) |
| Rotations; 10 and 16 input dimensions | random | no (rotation leaves all distances unchanged) |
| **Number of slots** | 2, the true number of parts | no |
| **Symbols per slot** | 5 and 5, the true number of values | no (6+6 seen in a scratch run) |
| Slot 2 encodes what slot 1 left over | residual clustering | no |
| Rule for a good split: close together in input space | squared distance | **Part B** adds a learner whose rule includes use |
| **Clustering effort** | 6 restarts, 18 steps, lowest loss kept | **Part A** varies restarts |
| Listener adds the two symbol meanings | additive | no |
| Listener training | 55 passes, rate 0.25, temperature 0.35, told the right index. All 25 candidates, unseen ones included, appear as possible answers | no |
| **Order of events** | split fixed first, game played after | **Part B** |
| **Scoring** | exact pick from 25 (chance 0.04), mean over seeds, bar 0.85 | kept, plus a direct reading of the split |
| **Menu of best first groupings** | exactly 1 if the sizes differ at all; at least 2 if equal | counted per seed in Part A |

## 4. Part A: the size gap against search effort

**Learner:** the archived WM3 two-slot learner, unchanged.
**Seeds:** 630001–630060 (60 worlds, the same worlds in every cell).
**Cells:** size ratio {1.6/0.7, 1.25, 1.0} × restarts {6, 60, 300}. Only the ratio matters to this learner, because clustering is unaffected by overall scale. So s_B stays 0.7 and s_A changes. The critic also listed ratio 1.5. It is left out because, by 1b, it is the same case as 1.25, only easier.
**Shuffled control, in every cell:** same inputs, same codebooks, but the objects the listener must pick are reassigned by a random permutation of all 25. The two-part structure is still visible. It no longer matches the task.

**Measures, per seed and cell**

1. `unseen`: share of the 9 unseen objects picked exactly. This is the main measure. `train` is reported beside it.
2. `floor_gap`: loss of the first grouping divided by 11·s_B², minus 1. Below 1e-9 counts as "at the floor".
3. `slot1`: on the training objects, the first symbol matches A one-to-one, matches B one-to-one, or neither.
4. `tied`: whether this training set allows a mixed best grouping at equal size. It is computed from the training set alone, before the learner runs.

Every run with `unseen` below 1 is put in one bin: **search** (above the floor), **tie** (at the floor, `slot1` neither) or **later step** (`slot1` clean, error afterwards).

**Reading rule.** Means carry a 95% bootstrap interval over seeds (10,000 resamples, seed 650001). The bar is 0.85, because it is the bar WM3 set for its own success. The deciding cell is ratio 1.0 with 300 restarts.

| Outcome | What we say |
|---|---|
| Interval wholly at or above 0.85 | The size gap was not needed. It made the search easier. |
| Interval wholly below 0.85, but wholly at or above 0.85 on the untied seeds alone | The gap was needed only as a tie-breaker, in worlds whose input leaves several equally good first groupings. |
| Wholly below 0.85 on the untied seeds too, failures mostly **search** | This learner needed the gap within 300 restarts, because it could not find the best grouping. We do not say the information was missing. |
| Same, failures mostly **later step** or **tie** | The argument in 1b does not carry over to the whole learner. Name the step that fails, and withdraw any use of 1b beyond the first symbol. |
| An interval straddles 0.85 | Undecided. Report it. Add no seeds. |

Two side readings:

- **Search effort matters** if, at ratio 1.0, 300 restarts beat 6 by at least 0.15 in the paired mean and the interval excludes 0. A smaller gain would not alter how anyone reads the score.
- **1b holds in the code** if no run at ratio 1.25 or 1.6/0.7 is at the floor with `slot1` other than A. A single exception means the argument or the code is wrong. Stop and find which.

No outcome shows that "the two-slot form is the key supply". The critic's rule said so for the case of high accuracy at equal size. I disagree: Part A never varies the slots, so a high score there clears the size gap and says nothing on which remaining supply matters most.

## 5. Part B: same sight, different use

**World.** The same 25 objects, now with three visible parts: `a`, `b`, and `c = (a + b) mod 5`. Any two of them identify the object. The sender sees all three added together (15 dimensions). Part `a` is always the loudest (1.6) and always useful, so the first symbol should be `a` in every condition. What is at stake is the *second* symbol: will it become `b` or `c`?

- **Use:** the listener's candidates are built from (a, b) or from (a, c). The sender's inputs, the training objects and the dice are identical in the two.
- **Sight:** `b` and `c` equally loud (0.7 each), `b` louder, or `c` louder (ratio 1.25, product kept at 0.7²).
- **Training objects:** 16 of 25, drawn at random until all values are linked for both uses and each `a` value has at least two objects.

**Two learners, one difference**

- **Sight-only (WM3).** The second codebook is fitted to what the first symbol left over in the *input*.
- **Use-coupled.** Same slots, symbols, clustering, restarts and first codebook. The second codebook is fitted to that same leftover joined, at weight 1, with the leftover of the *listener's target* for the training objects. When describing an object it uses the input only, as before. With weight 0 it is exactly the WM3 learner.

The use-coupled learner is a check on the ruler. We built in a path from use to split, so by arithmetic it should follow use. If it does, the test *can* be passed. That is not a discovery about learning.

**Seeds:** 640001–640040, 60 restarts, two private dice per world (`seed+999` as in WM3, and `seed+500999`). Dice 1 gives every main count. Dice 2 is used only to ask whether the split changes when the experience does not. The listener's starting weights are the same across all cells of a world and dice.
**Cells:** 3 sights × 2 uses × 2 learners × 2 dice. The shuffled control is run for dice 1.

**Measures**

1. `label`: which part the second symbol follows over all 25 objects. For each part, take the best one-to-one matching of symbols to values and count agreements. It follows a part if at least 20 of 25 agree. A perfect copy of `b` agrees with `c` on only 5 of 25, so both cannot hold. Otherwise the label is "neither".
2. `moved with use`: `b` when `b` is useful, and `c` when `c` is useful, in the same world.
3. `moved with loudness`: `b` when `b` is louder, and `c` when `c` is louder, in the same world.
4. `changed with dice`: same world, same use, different label under the two dice.
5. `unseen`, as in Part A.

**Reading rule.** The unit is the world (40). "Follows" means at least 32 of 40. A learner that truly follows 95% of the time misses this about once in 10,000, and one at 60% reaches it less than once in 100. "Does not follow" means at most 8 of 40. In between is "mixed", reported as a count.

| Question | Outcome | What we say |
|---|---|---|
| Sight-only, use swapped | Codebooks must be identical, bit for bit. This is a check of the harness, not a result. If they differ, stop. | In WM3 the split cannot respond to what is useful (1a, now also shown running). |
| Sight-only, louder part swapped | follows | What the learner sees decides its split, once one part stands out even by 1.25. |
| | mixed / does not follow | Even its sight does not reliably decide the second split. The clean WM3 split then depends on a world with nothing else visible. |
| Sight-only, `b` and `c` equal | dice change the label in at least 8 of 40 worlds | Where the input leaves the choice open, private randomness takes a visible part in it. Experience alone does not decide. |
| | fewer than 8 | The particular objects met, more than the dice, settle it. (If most labels are "neither", say that instead: no clean second split formed.) |
| Use-coupled, equal loudness, use swapped | follows | The swap test can be passed with the same slots and symbols. What WM3 lacks is a path from use to split. |
| | anything else | The ruler is not shown to work here. Keep only the statement from the code (1a). Do not say what "a learner driven by use" would do. |
| Use-coupled, useful part is the quieter one (both directions in the same world) | follows / mixed / does not follow | Use outweighs sight at these settings / neither wins / sight outweighs use. These settings only. |

## 6. Checks that can void the run

- **Faithful copy.** `run_lab.py` is read from the archive tag, and its SHA-256 must be `9991c3665e5c84447e614750332abf5bd86120f09eb1bbab62178134dc465b2d`. The new harness must reproduce the archived learner's per-seed scores exactly on the old seeds 20001–20020 (mean 0.9889). Otherwise nothing is read.
- **Fresh worlds.** Ratio 1.6/0.7 with 6 restarts should average at least 0.95 on the new seeds. If not, WM3's own figure does not carry over to new seeds. That becomes the first thing to report.
- **Shuffled control.** The mean must be at or below 0.15 in every cell, the bar WM3 used for "fails on unseen objects". Above it, the scoring leaks and nothing is read.
- **Weight 0.** The use-coupled learner at weight 0 must give the same codebooks as the sight-only learner on one throwaway seed.
- **Helper tests, on small cases:** the floor 11·s_B² and the `tied` flag against full enumeration on a small grid, and `label` on hand-made codes.

## 7. Running it

Pure Python standard library, one process at a time. Timed on this Mac under load, on seed 90001: one episode with 6 restarts takes 0.09 s. Sixty restarts of one clustering stage take 0.10 s in Part A, and 0.12 s or 0.20 s in Part B (without or with the use half).

| Block | Work | Expected time |
|---|---|---|
| A1–A6 | one size ratio × 30 worlds each | about 50 s each |
| B1–B4 | 10 worlds each | about 65 s each |

About ten minutes in total. Each block writes one JSON file with per-seed rows. A separate step reads all ten files and applies the rules above, and it refuses to run if a block is missing. The code, its tests and this file are hashed before the first planned seed is run. After that, any change is written down as a deviation.

**Stop after one pass.** No added seeds, ratios, restarts or learners, whatever comes out. A new round needs a new reason that bears on section 1.

## 8. What we will and will not have learned

**About WM3, already from section 1:** the communication game did not form the split. The replacement wording we would propose, once the run is in and the file is free to edit, is:

> WM3 shows that a two-slot learner can recover, from the input alone, a two-part structure that the input already carries, and that a listener can then reuse it on unseen combinations. The game did not shape the split. The author supplied two slots, five symbols each, and parts that simply add.

Part A adds one clause on the size gap. Part B adds one clause on what does move the split. If the results go against section 1, they correct section 1 first.

**Not learned:**

- Whether distinctions form in people, animals or large trained models, or how.
- Whether a distinction can form without any supplied menu. Both learners here have one.
- That use-coupled learning is better or more genuine. We wrote it to follow use.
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

*Experience decided it* is a fair summary only if 2 comes out yes, 3 comes out no change, 5 makes it disappear, and the answer to 4 is stated next to the claim. WM3 fails 5 for the game by reading the code, and has never been asked 2 or 3.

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
