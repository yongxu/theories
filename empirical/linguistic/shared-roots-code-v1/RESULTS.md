# shared-roots-code-v1: results

**Outcome: TRACE. In the ledger: `DEFEATED`.** The plan is [PROTOCOL.md](PROTOCOL.md), frozen in [FREEZE-SPEC.json](FREEZE-SPEC.json) before any arm was scored on real text. It is not a blind test: the texts are public and the project had read them before. It was run once, on 22 December 2026. All numbers are in [RESULTS.json](RESULTS.json). There were no deviations from the plan.

## Answer

We asked whether 文's own groups of characters help a simple reader of classical Chinese at pairs of known characters it has never seen together.

- **The 166 dynamics (W_dyn): TRACE.** They beat almost every random deal of the same groups on both held-out sets. But they save only 0.13% and 0.05% of the bits, and we had asked for 0.5%. Claim A fails.
- **The seven families (W_fam): NO SIGNAL.** On H1 they do worse than most random deals. On H2 they rank 8 of 1,000, and the rule needs 5 or better. As the plan says, this does not show that they carry nothing.
- **Claim B holds for both, and it is worth nothing here.** On H1 and H2 each W costs at most 0.1% more than L. So does the reader with no groups at all, because L itself hardly helped. The plan lets us say that W beats L only if the interval of W minus L lies below zero on both sets. It does not, for either W. B does not change the outcome, because A failed.

**So this test gives no support to 文's groups as the better way to compress text.** Over the whole of the held-out text, the reader did best on its tuning text by not using the 166 dynamics at all. They save nothing there. For this use, reading classical text with flat groups of single characters, they are a notation.

## Both forecasts were wrong

We forecast that A holds and B fails: 文's groups would beat the random deals and lose to the learned ones.

- A does not hold. The effect is a tenth to a quarter of what we asked for.
- B does not fail. L was not better than the dynamics on the held-out books. The interval of W minus L reaches across zero on both sets, so the test did not separate them.

## Main scores

Bits per new pair. Lower is better. "Rank" is the place of W among itself and 999 random deals. "Saves" is against the median deal, which here equals no groups, because at least half of the deals ended with no use for their groups.

| | Set | New pairs (weigh like) | No groups | W | L (30 groups) | Rank | Saves | W minus L, 95% interval |
|---|---|---:|---:|---:|---:|---:|---:|---|
| W_dyn | H1 | 2,752 (551) | 8.4824 | 8.4716 | 8.4809 | 2 | 0.13% | −0.009 (−0.022 to 0.003) |
| W_dyn | H2 | 4,013 (1,427) | 8.1234 | 8.1192 | 8.1305 | 3 | 0.05% | −0.011 (−0.024 to 0.001) |
| W_dyn | H3 | 13,459 (390) | 8.1046 | 8.1044 | 8.1083 | 48 | 0.00% | −0.004 (−0.010 to 0.003) |
| W_dyn | TUNE | 1,223 (788) | 8.1284 | 8.1270 | 8.1161 | 147 | 0.02% | not a fair comparison |
| W_fam | H1 | 2,752 (551) | 8.4824 | 8.4838 | 8.4809 | 883 | −0.02% | 0.003 (−0.005 to 0.011) |
| W_fam | H2 | 4,013 (1,427) | 8.1234 | 8.1203 | 8.1305 | 8 | 0.04% | −0.010 (−0.021 to 0.001) |
| W_fam | H3 | 13,459 (390) | 8.1046 | 8.0957 | 8.1083 | 6 | 0.11% | −0.013 (−0.020 to −0.006) |
| W_fam | TUNE | 1,223 (788) | 8.1284 | 8.1264 | 8.1161 | 63 | 0.03% | not a fair comparison |

## How much the trace is worth

Not much.

- Against no groups, the interval for W_dyn lies below zero on H1 (−0.022 to −0.001 bits) and reaches across zero on H2 (−0.011 to 0.002).
- On books like the ones it had read (TUNE) it ranks 147, and on H3 it ranks 48.
- Without the 68 characters of family 07, walls, logic and particles (A7), the reader drops the dynamics altogether. So the trace may be those characters alone.
- Without the 100 commonest characters (A3) it ranks 2 of 200 on both sets, and without the 47 whose entries name a held-out work (A6) it ranks 3 and 2. The savings stay between 0.04% and 0.20%. So the commonest characters do not carry the trace by themselves.
- For a reader who had read less (A2), the dynamics were no steady help. At 10,000 and 30,000 characters the reader did not use them. At 100,000 they cost bits on H1 and H2. At 300,000 they cost bits on H1, and on H2 they ranked first of 200 and saved 0.06%.
- They add nothing to the learned groups. The best mixture leaves them out (A1).

## How much the failure is worth

The 0.5% line was hard for every kind of group here. That does not excuse the dynamics.

- **On H1 and H2, no groups we tried saved 0.5%.** L, whose size the tuning text chose, saved 0.02% on H1 and cost 0.09% more than no groups on H2. Two other learned tables did better than L and better than W_dyn on both sets. With 166 groups the savings were 0.34% and 0.13%, and with 123 groups 0.38% and 0.14%. The tuning text did not choose 166. The plan's list of sizes did not offer 123, which was made only to stand beside the radicals. On the tuning text it scored better than the chosen 30. A learned table with 7 groups did worse than the seven families on both sets.
- In the synthetic worlds, a W that is exactly right also comes out as TRACE when the text has little structure of this kind. So we cannot tell "the labels are poor" from "this reader finds little to use here". But learned groups of the same number as the dynamics saved about two and a half times as much on both sets, so there was more to find than the dynamics found. No interval was computed for that comparison.
- 416 of the 493 labels come from modern senses. The line with older senses only (A8) gave NO SIGNAL. It is too thin to count.
- The test says nothing about 文's definitions, proofs or judgements.

## Cost over all of H1 and H2

| Groups | Text bits saved against no groups | Table | Net |
|---|---:|---:|---:|
| W_dyn | 0 (not used) | none | 0 |
| W_fam | −102 | 1,383 | −1,485 |
| L (30 groups) | 15 | 2,081 | −2,066 |

Radicals in place of W (A4) gave NO SIGNAL. The reader did not use them.

## A lead, not a finding

A reader who had read only 10,000 or 30,000 characters did gain from the seven families. They ranked first of 200 on H1, H2 and H3 at both sizes (A2). They saved 0.10% to 0.15% on H1 and H2, and 0.31% and 0.67% on H3. This reader still tuned on 46,000 characters, more than it had read. This was a side line, and nothing was promised about it. Word class could explain it, since one family is the particles. It would need its own plan, fixed before looking, on other books.

## Checks

`test_shared_roots_code.py`: 27 tests on synthetic text and hashes. It also recomputes the outcome from the numbers in `RESULTS.json`. One reader rewrote the whole scoring independently before the freeze, and it agreed with this code on synthetic text.

The freeze also pins the files of `wen/atlas`, as they were at the commit named in `FREEZE-SPEC.json`. People will go on editing the atlas. The result holds for the atlas at that commit, and a worktree at the commit that added `FREEZE-SPEC.json` repeats the checks. So `status.json` pins this page, and this page pins the freeze: `FREEZE-SPEC.json` has sha256 `f8433b3213dd2a5dab0fa2cc0689ec03be16ec4e5c6cff3e605202352ada3b17`.
