*Opus reader, read-only; written down by the coordinating session from the reader's final answer because the reader could not write files.*

The harness refused to let me write FINDINGS.md, so the full findings are below. Verdict: **ready after the listed fixes.** The Lean is sound; most fixes are to the tellings, one is a record dependency.

I read READ-COMMON.md, BRIEF.md, BUILD.md, both overlay modules, REPORT.md, record.json, HOME.md, build.json, check_enum.py, the WD6 lane's PassingOn.lean, record, HOME and FINDINGS, and the modules on main that the proofs call (ConditionalWeights, Weighted, Typicality, Drift). This lane has no scout.out; BUILD.md served as the design.

## What checks out

- **(7) Old theorems unchanged.** I diffed against WD6's PassingOn.lean, which is the same file as on the payload branch. Only the new import, the head comment and the section after line 157 differ. Lines 39–156 match WD6's lines 29–146 exactly, so every earlier theorem keeps its name, statement and proof. JudgingTogether.lean is byte-identical to the payload branch and to the WD2 lane.
- **(2) Endpoints.** `endsToward false` is `ones ≤ zeros`, that is falls ≤ rises, which means "at or above the start".
  - At length 2k+1, `odd_endpoint` (:250) makes this the same as having at least k+1 rises. The `true` side is the same as at least k+1 falls.
  - In `odd_endpoint_mass` (:285), the falls side is `errorMass u d k` directly, with falls as the errors of weight d.
  - The rises side counts zeros, but `errorMass` counts ones. `swap_counts` (:274) bridges this: it swaps the two counts (proved by induction through `total_extend`) and turns the rises side into `errorMass d u k`.
  - So `jury_vanishes d u` gets u < d and `jury_vanishes u d` gets d < u, as they should.
- **(3) Every claimed call is present by proof term.**
  - `jury_vanishes d u M loss` at :313, `jury_vanishes u d M rise` at :318, `fair_stays_half` at :324.
  - `best_direction` at :334, and `first_rising_size` with `handoff_bias` at :354 and :356.
  - The lost-weight, total-weight, product-of-masses and rise-count lemmas appear where REPORT says they do.
- **Arithmetic.** I recomputed the examples by hand: 7, 20, 425, 304 and 1215 all hold, and 425 + 304 = 729.
- **Record shape.**
  - All caps pass; the statement is 289 of 300 characters and has no Lean names.
  - All dependency ids exist in `theories/becoming/results/records/`.
  - Every reference hash matches the overlay or main.
  - Every law declaration and every witness is listed in the references.

## Findings

1. **Imprecise — the generation course is posited in the endpoint theorems (question 1).** Places: PassingOn.lean:206–230 against :247–324, record.json:12, HOME.md:5, REPORT.md:3, head comment :19–23.
   - **What is derived:** `generation_course_weight` really does derive each generation course's weight from independent learner draws. It covers G fresh cohorts, uses a weight that ignores the state (so cohorts are independent across generations), and needs no premise beyond product weights and N > 0.
   - **What is posited:** nothing uses that theorem. `endMass`, `generations_balance` and the lost, kept and tied theorems are all stated on courses whose weights u and d are simply given.
   - **What is missing:** no Lean statement says that the learner histories ending on a side weigh `endMass (riseWeight a b N) (b^N) G fall` out of T^G. check_enum.py tests that step on 135 grids; it is not proved.
   - **Where it shows:** the record statement, HOME.md:5 and the REPORT's opening tell the learner-level share as proved.
   - **Fix:** either prove a raw-endpoint mass theorem (induction on G, as in `mass_meetsEach`) and state lost and kept through it, or tell it as it is. Also say that "ends at or above" is falls ≤ rises by definition; no Lean object tracks the best's level.
2. **Imprecise — the mean change is not in Lean.** Places: PassingOn.lean:20, record law 6 (cited only to `generations_balance`), the record statement ("grows linearly"), HOME.md:5, REPORT.md:5.
   - Lean proves only the rise count, G·u·(u+d)^(G−1). The fall count and the signed change are only tested.
   - **Fix:** add the fall count through `Drift.expected_ones`, or reword to the rise count. Replace "grows linearly" with "is linear in G", since the change can be negative.
3. **Nit — the premises of `lost_iff_below_threshold` (question 4), at :350.**
   - The premise a > 0 is right and needed: at a = 0 no cutoff exists, as `no_gain_wall` shows.
   - No premise N > 0 is needed for the equivalence itself, and it holds at N = 0. There, though, u and d are not generation weights, because `handoff_weights` covers only nonempty cohorts.
   - **Fix:** write "for 0 < N, reading u and d as generation weights" in record law 10 and in the REPORT row.
   - **Optional sharpening** (my argument, not checked): for a > 0, a tie happens only at N = 1 with a = b. If proved, "except at a tie" becomes "except one fair learner".
4. **Nit — the walls (question 5).** All three witnesses are real.
   - `copied_learners` shows that independence within a cohort is needed. `shared_error_wall`'s third conjunct is its case at n = 1 by recognition; say so once.
   - `copied_luck_wall` has the same per-generation weights as (u, d) = (1, 2), yet keeps the share at 1/3 on every odd horizon. That shows independence across generations is needed. Since it is one configuration, the head comment at :28–29 should say "can keep", as record does_not_show item 6 already does.
   - `even_tie_wall` shows that the jury identification needs an odd length. Even horizons are handled by stating nothing there, and the tellings correctly say "along odd horizons".
5. **Imprecise — the Gītā sentence at HOME.md:7 (question 6).** "Teaching lost across generations also appears in…" — the word "also" claims the result shows teaching lost.
   - What the result gives is a share tending to one of courses ending below the start, with no floor.
   - The paragraph also never says what is being read.
   - **Fix:** "Read with Henrich (2004): below a first cohort size the best tends to end below where it started. This counting form takes one-level steps; his Gumbel gains grow with ln N." Then cite the Gītā as recounting a teaching lost over a long succession.
6. **Nit — other wording.**
   - PassingOn.lean:30, "Henrich (2004) is a reading of the threshold": change to "The threshold can be read with Henrich (2004)".
   - In the record statement, change "the bias favors loss" to "the bias is toward a fall".
   - The counting form, one-level steps and Gumbel gains growing with ln N are present in the head comment, the REPORT, HOME and the record.
   - Apart from HOME.md:7, no telling says skill "decays" or "is lost".
7. **Imprecise — HOME.md:5.** "First rising size" is undefined now that the one-handoff sentence is gone. **Fix:** "the first size at which the expected best after one handoff exceeds the teacher's level (equivalently d < u)".
8. **Imprecise — the drift reading at HOME.md:10.**
   - It no longer names what is read: self-refitting, that is, training on one's own outputs.
   - "Loses h carriers among N" misdescribes `lost_weight`; the condition 0 < h < N has also been dropped.
   - **Fix:** restore WD6's sentence.
9. **Nit — head comment, :25–31.** It drops the one-handoff walls WD6's version named: one learner can tie or fall, zero gain never rises, an empty cohort has no best, and a shared error. Restore one sentence.
10. **Imprecise — record dependencies.** The lost, kept and tied theorems call JudgingTogether by proof term, but `odd-jury-error` (the WD2 draft) is not listed as a dependency. **Fix:** add a formal-reuse dependency when both land in one batch.
11. **Nit — record references and law 5.**
    - The definitions used in the statements are not listed in the references: `independentWeight`, `meetsEach`, Weighted's `courses` and `openSteps`, and `atLeast`.
    - In law 5, change "For every nonempty cohort" to "For every positive cohort size N".