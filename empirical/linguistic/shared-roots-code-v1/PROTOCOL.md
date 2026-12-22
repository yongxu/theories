# shared-roots-code-v1

**PRE-REGISTERED.** The freeze is `FREEZE-SPEC.json`, written once by `freeze.py`. No result counts without it.

This is a plan fixed before analysis, on public texts. It is not a blind test. The project had read these texts before. Before the freeze we looked only at cleaned samples, character and frequency counts, coverage, position counts, overlap and the atlas entries. No arm was scored on any real text, READ and TUNE included. We did score the arms on synthetic text of the real size (see "What the outcomes mean when we know the truth").

## Question

文 is this project's own formal language, written with Chinese characters. It sorts single characters under a small set of shared "dynamics" (`wen/atlas`). The project says that shared parts let a reader handle combinations never met before. It also hoped that these parts are the best way to compress.

We give a very simple reader some classical Chinese to learn from. Then it meets pairs of known characters that it has never seen together, and has to guess which character comes second. We ask two things.

- **Claim A. 文's groups say something about unseen pairs.** With them the reader guesses better than with the same groups dealt out at random, and better than with no groups.
- **Claim B. 文's groups are as good as those one standard method learns from the text.** With them the reader guesses as well as with groups learned by exchange from the same text.

`docs/README.md` says when the project gives up its claim about compression: if 文's tree does not beat the baseline on real text held out from it, it is lowered to a notation. This test checks one part of that condition, for flat groups, with learned groups as the baseline. **If B fails, this test gives no support to 文's groups as the better way to compress text, whatever A says.**

If B holds, the condition is still not met. B asks only that W is not worse than the learned groups by more than 0.1%. S1 looks only at new pairs of listed characters, and the cost of the table is not judged. We say that W beats the learned groups only if the reported interval of W minus L lies below zero on both sets.

If the outcome is NO SIGNAL, the test did not find a use for these groups in both held-out sets. That does not show that they carry nothing.

Our forecast: A holds and B fails. The groups beat the random deals and lose to the learned ones.

## What the test cannot show

Names used here and defined below. A, without the word claim, is the list of 493 atlas characters. TRAIN is the text the reader learns from. H1, H2 and H3 are held-out texts. W_dyn sorts A into 166 dynamics and W_fam into 7 families. L is the learned groups. A deal is the same groups dealt out at random. H4 is not a text. It is the atlas's name for its modern layer of senses. The lines A1 to A8 are extra reports, not parts of claim A.

- It says nothing about 文's definitions, proofs or judgements. Only one sense per character is used. It does not model the order of the characters, or grammar, beyond adjacent pairs.
- It cannot say why the groups work. If they beat the deals, the cause may be word class or topic, not the dynamics. Family 07 is named `walls_logic_particles` and holds 21 of the 50 commonest characters of A. Those 50 carry 54% of the A tokens in TRAIN. The deals do not hold word class fixed. Reported lines A3 and A7 take such characters out.
- W_dyn is mostly made of modern senses. The atlas dates each sense, and H4 is its modern layer of mathematics and computing. For 416 of the 493 characters the label comes from an H4 sense. They carry 68% of the A tokens in TRAIN. Reported line A8 uses the older senses alone, but it is too thin to show that they fail. For example, 反 is labelled as negative feedback or inverse, 离 as disjoint, 流 as data flow. Only 177 characters have any mapped sense older than H4. So a loss for W_dyn on classical text may only mean that labels of modern senses do not predict classical neighbours.
- H1 and H2 are held out from the reader. They are not held out from the makers of W. Of the 493 atlas entries, 189 name a held-out work or its author, such as 《左传》, 《易》 or 王阳明. For 47 of them the name stands inside a mapped sense, and for 23 inside the very sense that gives the label. The learned groups and the deals have no such help. Reported line A6 takes the 47 out.

## Material

All texts are git blobs under the tag `archive/v1-final`. `INPUTS.json` lists each path, blob id, sha256 and role. Nothing is downloaded and no text is copied into `empirical/`.

| Role | Source | Files |
|---|---|---:|
| READ, what the reader has read | `sources/chinese-classical-texts/atlas-v9.1/evidence/texts/`, without BS01, P07, S10 | 55 |
| H1 | `sources/zhou-texts/` (尚書, 國語, 左傳) | 19 |
| H2 | `sources/zhouyi-yizhuan/` and `sources/wang-yangming/` | 83 |
| H3, reported only | BS01 (雜阿含) | 1 |

P07 is 左傳昭公 and S10 is 傳習錄卷上. Both are also held out, so READ drops them.

## Cleaning

One rule for every file (`build_inputs.clean_text`).

1. A JSON file gives its wikitext. A text file gives its body.
2. Remove comments, footnotes (`ref`), headings, HTML tags and file or category links. A link keeps its shown text. A `-{…}-` mark keeps its text.
3. Remove wiki templates. Five templates hold running text, and keep their first argument: `另`, `另2`, `yw`, `YL`, `!`.
4. Remove page navigation: everything up to the page header, everything from the page footer, arrow lines, edit marks with their titles, footnote lines, and section numbers.
5. Remove editors' matter. In these files `（）` holds an editor's note, an editor's reading or a deleted character, so all of it goes. Text in `〈〉` goes if it has sentence punctuation or more than 8 characters. A note wrapped over several lines counts as one. Variant notes of the form `一作“X”` go.
6. Remove seven sentences by modern editors that stand unmarked in the text of READ files R01, R03, R05 and S14. `EDITOR_SENTENCES` in `build_inputs.py` lists the exact strings.
7. Keep Han characters. Each run of anything else between them is one break.

A pair is two adjacent Han characters with no break between them. A hard line wrap is a break.

Then fold traditional to simplified, one character to one, with `fold.tsv` (macOS ICU `Hant-Hans`, character by character).

## Overlap and split

A held-out character is not scored if it lies in a 12-character window (folded, breaks removed) that also occurs in READ. A pair is dropped when its second character is dropped.

READ is cut into blocks of 2,000 Han characters. Every tenth block is TUNE and the rest are TRAIN. A block end and a file end are breaks. All counts come from TRAIN only, for tuning and for held-out scoring.

## Groups

A is the set of atlas characters with at least one sense mapped to a dynamic. "Mapped" means that the sense has an edge in `sense_to_dynamic.json`. The atlas also has a `status` field, and we do not use it. For 44 characters the sense used has another status than `mapped` (22 `historical_only`, 15 `candidate`, 7 `collision_flagged`).

- **W_dyn.** Each character's primary dynamic. Among its mapped senses, prefer the fit in this order: `exact_primitive`, `partial_facet`, `structural_analogy`, `counter_regime`, `wall_marker`. Then the sense that comes first in the glyph's list. Then the first listed edge.
- **W_fam.** The glyph's `family`, over the same A.
- When the fold makes one sign of two entries, the entry whose own form TRAIN writes most often gives the labels. This happens once: 著 and 着. TRAIN writes 著 153 times and 着 never, so 著 gives the labels.
- Every character outside A is in one further group, "rest", in every arm.
- **Random deals.** 999 deals of the W labels among A. A is sorted by TRAIN count and cut into ten equal bins. Labels move only inside a bin. Deal `i` uses numpy PCG64 with seed base + i. The bases are 10000 (dyn), 20000 (fam) and 30000 (radicals).
- **Learned groups L.** Groups over A learned from TRAIN only, by exchange. Start: characters by falling TRAIN count, dealt round robin. Move one character at a time to the group that raises the average mutual information of adjacent groups the most. "rest" is fixed. No group is emptied. Stop when no move helps, or after 30 sweeps. This is done for 7, 15, 30, 60 and 166 groups. The number with the best S1 on TUNE is L, and a tie takes the fewest groups. L is the same rival for every W.
- **L_same_size** has as many groups as W. It is reported beside L.
- **Radicals R (secondary).** The Kangxi radical of the character's most frequent unfolded form in TRAIN, from `radicals.tsv` (node ICU `unihan` order). It has its own 999 deals.

The atlas is taken at the commit in `FREEZE-SPEC.json`, unedited.

## The reader

The same in every arm. Counts n(p,c), N(p), n(c) come from TRAIN. G(c) is the group of c.

- P_uni(c): Witten-Bell mix of TRAIN frequency with a uniform law over 30,000 signs.
- P_group(c|p) = P(G(c)|G(p)) · P_uni(c) / (sum of P_uni over G(c)), with P(H|J) = (n(J,H) + 50·P_uni(H)) / (N(J) + 50).
- P_low(c|p) = m·P_group(c|p) + (1−m)·P_uni(c), with m from 0, 0.05, …, 1.
- P(c|p) = (n(p,c) + t·P_low(c|p)) / (N(p) + t). t is one of 1, 2, 5, 10, 20, 50, 100, 200, 500.
- The first character after a break is coded with P_uni.
- For S1, m is chosen per arm, and per deal, on TUNE. A tie takes the smallest m. S1 does not use t. For the cost, m and t are chosen together per arm on TUNE.

A reader with no groups has m = 0.

## Scores

**S1, new pairs.** Both claims are judged on this score. It takes the positions where p and c are both in A and n(p,c) = 0 in TRAIN. The score is −log2 of P_low(c|p) divided by the sum of P_low(c′|p) over all c′ in A with n(p,c′) = 0. Given that the next pair is new and both signs are known, how well does the reader guess which one? Mean bits per position.

**Cost.** Reported, and part of neither claim. It takes all scored positions of H1 and H2 together under P(c|p). For W and for L: the bits saved against the reader with no groups, less one table. The table is log2 of the number of ways to split A into groups of these sizes, plus log2 of the number of size lists. There is no table when m = 0.

## The two claims and the outcome

Each is asked of W_dyn and of W_fam. A part counts only if it holds on H1 and on H2.

- **A** holds if (1 + deals at least as good as W) / 1000 ≤ 0.005, W costs fewer bits than no groups, and W saves at least 0.5% of the bits of the median deal.
- **B** holds if W costs at most 0.1% more bits than L.

| Outcome for one W | When |
|---|---|
| NO SIGNAL | the rank among the deals, or the comparison with no groups, fails |
| TRACE | both hold, but the saving is under 0.5% |
| SIGNAL, BELOW LEARNED | A holds and B fails |
| SIGNAL, LEVEL WITH LEARNED | A and B hold |

The outcome of the test is the better of the two. The ledger line gives both and names the one that gave the word. A result from W_fam alone says nothing for the 166 dynamics. In the project's ledger, SIGNAL, LEVEL WITH LEARNED is a pass, SIGNAL, BELOW LEARNED is mixed (A passed, B failed), and the other two are failures.

If the labels mean nothing, the rank passes by luck with a chance of at most 0.5% for each W, so at most 1% for the test. H1 and H2 share one TRAIN and one W, so they are not two independent trials.

The 0.1% in B is about 0.008 bits. It is there because, where W_fam is exactly right, the learned groups can match it to within a few ten-thousandths of a bit. It does not cover the noise of the held-out text, which we expect to be at least five times larger. So the interval of W minus L is reported beside it. If B fails and the interval reaches below zero, the report says that the test did not separate W from L, and not that L is better.

## What the outcomes mean when we know the truth

We made synthetic text at the sizes of the real run, in which the group of the next sign depends only on the group of this one. Only 文's labels are real. `test_shared_roots_code.py controls` repeats this. Each row has 4 worlds with 199 deals each. "Labels right" is the share of labels left as they are. The others are dealt again among themselves, so with W_fam a further 7 to 15% are right by luck. "Strength" is the spread (sd) of the log of the factor by which one group favours the next. With 30 hidden classes outside A, no arm can see part of the structure. We expect real text to be more like that. The last column counts the worlds in which W paid for its table.

| W | Labels right | Outside A | Strength | Saving against the median deal | NO SIGNAL | TRACE | SIGNAL, BELOW LEARNED | SIGNAL, LEVEL WITH LEARNED | Paid for its table |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| W_dyn | 100% | one class | 0.25 | 0.0 to 0.1% | 0 | 4 | 0 | 0 | 0 |
| W_dyn | 100% | one class | 0.50 | 0.6 to 1.1% | 0 | 0 | 0 | 4 | 0 |
| W_dyn | 100% | one class | 1.00 | 4.8 to 6.0% | 0 | 0 | 0 | 4 | 4 |
| W_dyn | 100% | one class | 2.00 | 15.1 to 16.0% | 0 | 0 | 0 | 4 | 4 |
| W_dyn | 100% | 30 classes | 0.25 | 0.0 to 0.1% | 0 | 4 | 0 | 0 | 0 |
| W_dyn | 100% | 30 classes | 0.50 | 0.4 to 0.6% | 0 | 3 | 0 | 1 | 0 |
| W_dyn | 100% | 30 classes | 1.00 | 3.3 to 3.8% | 0 | 0 | 0 | 4 | 0 |
| W_dyn | 100% | 30 classes | 2.00 | 13.8 to 15.3% | 0 | 0 | 0 | 4 | 4 |
| W_fam | 100% | one class | 0.25 | 0.3 to 0.8% | 0 | 1 | 0 | 3 | 0 |
| W_fam | 100% | one class | 0.50 | 1.1 to 3.1% | 0 | 0 | 0 | 4 | 4 |
| W_fam | 100% | one class | 1.00 | 4.3 to 7.8% | 0 | 0 | 0 | 4 | 4 |
| W_fam | 100% | one class | 2.00 | 13.4 to 17.0% | 0 | 0 | 0 | 4 | 4 |
| W_fam | 100% | 30 classes | 0.25 | 0.2 to 0.5% | 0 | 4 | 0 | 0 | 0 |
| W_fam | 100% | 30 classes | 0.50 | 0.9 to 1.6% | 0 | 0 | 0 | 4 | 0 |
| W_fam | 100% | 30 classes | 1.00 | 3.4 to 5.9% | 0 | 0 | 0 | 4 | 4 |
| W_fam | 100% | 30 classes | 2.00 | 9.5 to 16.1% | 0 | 0 | 0 | 4 | 4 |
| W_dyn | 50% | 30 classes | 1.00 | 0.2 to 0.3% | 0 | 4 | 0 | 0 | 0 |
| W_dyn | 50% | 30 classes | 2.00 | 0.5 to 1.0% | 0 | 0 | 4 | 0 | 0 |
| W_dyn | 0% | 30 classes | 1.00 | 0.0 to 0.0% | 4 | 0 | 0 | 0 | 0 |
| W_dyn | 0% | 30 classes | 2.00 | -0.1 to 0.0% | 4 | 0 | 0 | 0 | 0 |
| W_fam | 50% | 30 classes | 1.00 | 0.3 to 0.8% | 0 | 3 | 1 | 0 | 0 |
| W_fam | 50% | 30 classes | 2.00 | 0.8 to 2.4% | 0 | 0 | 4 | 0 | 0 |
| W_fam | 0% | 30 classes | 1.00 | 0.0 to 0.0% | 4 | 0 | 0 | 0 | 0 |
| W_fam | 0% | 30 classes | 2.00 | -0.1 to 0.0% | 4 | 0 | 0 | 0 | 0 |

- When all labels were dealt again, the outcome was NO SIGNAL in all 16 worlds.
- When half were left right, it was TRACE or SIGNAL, BELOW LEARNED.
- When all were right, it was SIGNAL, LEVEL WITH LEARNED, or TRACE if the structure was faint. A fully right W saved 0.14% at most in the faintest worlds and still ranked first among the deals. So TRACE can also mean that the text has little structure of this kind to find.
- A fully right W often did not pay for its table. That is why the cost decides nothing. The last column does not charge the list of A (see "Once" below). If it did, W_fam with 30 classes at 1.00 would be 0, and W_fam with one class at 0.50 would be 2.

Two checks by a reader of this plan, on synthetic text, with scripts that are not kept here:

- In the worlds above, H1 and H2 follow the same habits as READ. Real books differ. When W was exactly right but each held-out book shared only half of the habits of READ (correlation 0.5), the outcome was NO SIGNAL in 8 worlds of 16. In 6 of them W ranked first on one set and last on the other. So the report gives the rank on each set, and on TUNE, whatever the outcome word is.
- Synthetic pairs repeat less than real ones. The S1 positions of a synthetic H1 weigh like about 2,100 equal pairs, the real ones like 551. With the real repetition counts, a right W kept its outcome at strength 1.00. At strength 0.50 W_dyn was NO SIGNAL in 4 draws of 200.

The last lines of `controls` print worlds in which W is too fine: 30 true classes, with each group of W_dyn inside one of them. In all 16, W_dyn beat 166 learned groups and lost to 30 learned groups. This is why the rival may choose its number.

## Reported only

- **A1.** Does W add to what is learned? S1 with P_low = m1·P_L + m2·P_W + (1−m1−m2)·P_uni, grid step 0.1, chosen on TUNE. Compared with each of the first 199 deals in place of W. Whether L with W beats L alone is read against L in the main scores.
- **A2.** A reader who has read little. TRAIN is cut to its first 10k, 30k, 100k and 300k characters, with blocks in a fixed shuffled order (seed 40000). L is learned and its size chosen again each time, and W is compared with the first 199 deals. Pairs count as new relative to the cut TRAIN. The new pairs differ from cut to cut, so bits are compared within one cut only. The reader still tunes on the whole of TUNE, 46,000 characters, which at the smallest cut is more than four times what it has read.
- **A3.** S1 without the 100 most frequent characters of TRAIN. Particles could carry a win.
- **A4.** Radicals in place of W, judged by the same rule (`arms.R`).
- **A5.** All of the above on H3.
- **A6.** S1 without the 47 characters whose mapped senses name a held-out work or its author.
- **A7.** S1 without the 68 characters of family 07 (walls, logic, particles). If W_fam has a signal and A7 has none, the signal may be the particles alone.
- **A8.** W_dyn made from senses older than H4 alone, over the 177 characters that have one, with its own learned groups (up to 60) and 999 deals (seed 60000). It is judged by the same rule, and its word is no part of the outcome. It is thin. On synthetic text of about this size with the older labels exactly right, the outcome was NO SIGNAL in 147 draws of 200 at strength 0.50. So a win here would count, and a loss says nothing about the older senses.
- In A3, A6 and A7 the characters are taken out as p, as c and as candidates, so the law still sums to one. W and L are not made again, and the counts of the groups still include the characters taken out. W is compared with 199 deals in which only the characters that stay change labels.
- **TUNE.** The rank of W on TUNE. Every deal tunes m there as W does, so the rank is fair. The comparison with L is not, because the size of L was chosen there.
- **Beside each S1 score** except A1, which uses the positions of the main scores: the number of distinct pairs, how many equally common pairs the mean weighs like, and W minus L and W minus no groups with 95% intervals. The intervals come from drawing 2,000-character blocks of the held-out text again, 2,000 times (seed 50000).
- **Once:** the cost of listing A among the TRAIN characters, about 2,219 bits. The tables above leave it out. The reader with no groups does not need the list, so against that reader a W has truly paid only if its net is above 2,219 bits.

The side lines rest on fewer positions. In brackets, how many equal pairs they weigh like.

| Line | TUNE | H1 | H2 |
|---|---:|---:|---:|
| A3 | 590 (426) | 1,649 (259) | 1,842 (763) |
| A6 | 934 (639) | 2,049 (378) | 2,895 (1,101) |
| A7 | 688 (516) | 1,748 (272) | 2,304 (808) |
| A8 | 274 (186) | 524 (58) | 996 (330) |

## Procedure

Run with a python that has numpy. On this machine that is `~/miniconda3/bin/python3` (numpy 1.23.5). The default `python3` has no numpy, and then every test is skipped.

```
python3 -B -m unittest test_shared_roots_code    # synthetic text and hash checks, about 30 seconds
python3 -B test_shared_roots_code.py controls    # synthetic text; the table above, about 4 minutes
python3 -B freeze.py                             # once
nice -n 15 python3 -B run.py                     # once; writes RESULTS.json
```

`run.py` checks every hash and refuses to overwrite `RESULTS.json`. It is one process. On synthetic text of the same size it takes a few minutes.

## What was seen before the freeze

From `build_inputs.py report` on the real files. No score was computed.

| Set | Han characters | Removed by overlap | Share in A | Pairs inside A | S1 positions | Distinct pairs | Weigh like |
|---|---:|---:|---:|---:|---:|---:|---:|
| READ (55 files) | 461,872 | | | | | | |
| TRAIN | 415,872 | | 37.3% | | | | |
| TUNE | 46,000 | | 36.0% | 4,989 | 1,223 | 1,027 | 788 |
| H1 | 136,685 | 1,799 | 23.4% | 5,687 | 2,752 | 1,709 | 551 |
| H2 | 119,203 | 812 | 36.7% | 12,207 | 4,013 | 2,650 | 1,427 |
| H3 | 464,948 | 90 | 36.7% | 47,696 | 13,459 | 3,696 | 390 |

- For held-out sets, "Share in A" and all columns after it are over the characters left after overlap. "Weigh like" is the number of equally common pairs that would give the mean the same steadiness. A few set phrases carry much of S1.
- READ has 231 blocks. TRAIN has 4,391 distinct characters.
- A has 493 characters. 15 of them are not in TRAIN.
- Groups: 166 for W_dyn, 7 for W_fam, 123 radicals.
- Radicals agree with the examples in `wen/spec/kangxi_214_operators.json` for 999 of 1,201 (83%). Many misses are simplified forms, which the file lists under the radical of the traditional form.
- Overlap, H1: 國語鄭語 (`guoyu-16-zhengyu`) is removed whole, 1,686 of 1,686, because READ's P06 is the same chapter. Then 洪範 33 of 1,042, 泰誓中 12 of 287, 左傳僖公 40 of 19,193, 左傳昭公 28 of 48,416.
- Overlap, H2: 傳習錄 上 161 of 19,810, 中 231 of 26,430, 下 41 of 18,733; 大學問 50 of 3,310; 周易外傳 28 of 19,702; 繫辭上 154 of 2,338, 下 63 of 2,138; 文言 24 of 2,121; 說卦 24 of 966; hexagram 1 24 of 1,008; hexagram 37 12 of 205.
- Overlap, H3: 90 of 464,948.
- We read the first and last characters of cleaned files, and the notes and brackets of the raw files, and changed the cleaning rules after that.
- An earlier scout of these texts had seen character coverage and the most frequent characters.

## Choices made where the design did not say

- The five text templates, the rules for editors' matter and the navigation rule above.
- Which of two merged atlas entries gives the label.
- In A3, A6 and A7, the characters taken out leave the candidates too.
- A block end is a break. A dropped position is judged by its second character.
- TUNE is not filtered for overlap with TRAIN.
- No learned group is emptied, so L keeps the number of groups it starts with.
- The side lines use the first 199 of the main deals, with bins from the full TRAIN.

## Changed before the freeze

Two readers attacked the first design before any arm had been scored on real text. It had one verdict word and three gates. We changed five things.

- The third gate asked W to pay for its table. On synthetic text it refused a W that was exactly right in 55 worlds of 80, so its failure would have said nothing. The cost is now reported only.
- The learned rival was held to the number of groups of W. With 166 groups there are few TRAIN pairs for each pair of groups, and learned groups that were allowed to be fewer did better. The rival now chooses its number.
- One word, DEFEATED, would have covered both "no signal" and "a signal, but not the best". There are now two claims.
- The first design had no margin between W and L. W may now cost up to 0.1% more.
- The first design had the word UNDERPOWERED for fewer than 500 S1 positions. It is gone. H1 has 2,752 and H2 has 4,013, so it would not have applied.

The first and the fourth make a pass easier, and the second makes it harder. The third changes the ledger word for the result we forecast: "A holds and B fails" was DEFEATED in the first design and is mixed now. The fifth changes nothing here.

Two more readers then attacked this second design. They corrected the deals in A3, A6 and A7, the list in A8 and several sentences, and added the rank on TUNE.

## Limits

- Most classical text is outside A. 也, 其, 是, 曰 and 子 are not in the atlas. 无, 不, 之, 者, 而, 以, 于, 有, 为 and 11 others are in the atlas but have no mapped sense, so they are outside A too. S1 says nothing about any of them.
- The fold works character by character and merges words that differ. Inside A, 余 "I" merges with 餘 "surplus", 后 "ruler" with 後 "after", and 里 "village" with 裏 "inside". In H1, 104 of 145 tokens are written 余, which is mostly "I", while the label is about surplus. Of the S1 positions in H1, 37 involve 余. Many new pairs in H1 are names and titles. 齐, mostly the state of Qi, is in 160 of the 2,752 S1 positions, 56 of them in 齐师. The labels of W do not mean the names. Outside A, 乾 (of 乾坤) merges with 干.
- The fold leaves some variant forms apart from the atlas form: 彊 from 强, 馀 from 余, 隂 from 阴, and 旣, 敎, 寔, 擧, 逹, 逺, 恱, 徳. They fall in "rest". There are 146 such tokens in TRAIN, 58 in H1 and 11 in H2. In H1, 彊 stands 45 times and 强 23 times.
- TUNE comes from the same books as TRAIN. So m, t and the size of L fit READ better than the held-out books. Of the 46,000 TUNE characters, 883 lie in a 12-character window that TRAIN also has.
- READ mixes traditional and simplified copies, and holds some passages twice (for example 莊子 in two editions).
- Some held-out text is scored more than once. The hexagram 1 and 2 pages hold the 文言, and `wenyan.json` holds it again. `zhengyi-10` quotes the 序卦 in full. Characters in a 12-character window that came earlier in the same set: 712 in H1, 4,139 in H2, 155,966 in H3. They hold 11, 116 and 3,090 of the S1 positions.
- The overlap rule finds only exact runs of 12 characters. Shorter quotations stay.
- Some editors' matter stays. In READ's XS04 (莊子 with notes), 33 short notes with 195 characters look like titles and stay. In H1, 10 short readings in `〈〉` stay in the 尚書. READ's R5BU001 (成唯識論) and R5BU003 have outline headings typed into the text, with no mark between heading and sentence, which makes some false pairs.
- The ten frequency bins are wide at the top, so a deal moves group mass somewhat.
