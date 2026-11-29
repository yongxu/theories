# Lane R: second independent read

No build run; stock paths are under `experiments/.../Becoming/`.

1. **RecordedExchange is RaisedRule clocked by a swap, with the record uncounted.** `possible_iff` and the widening (RecordedExchange.lean:54–64, 114–116) rebuild `RaisedRule.held_iff` and `held_keeps_widening` (HeldPossible.lean:677, 686) uncalled, the rule renamed record. What is new is that the swap's uptake drives the rule. That is conjunct 1 (71), true by the definition of `process` (18). As a witness it is non-vacuous: levels are 1, both formations take and give 1 every step, and the pair is balanced and closed with no net gift. Lines 79–80 refute `reads` on the levels. "Every level stays constant" needs "the record is not a level". "Storage remains open" misses `Web.withRecord` (Entropy.lean:354), the stock's counting of a record as a level. Counted that way, the record is the carrier, rising without end, and the family with it is fed from beyond or breaks the first law (argued; compare `Gathering.gathers`, :2160). Line 79 is a case, by recognition, of `Flow.uncarried_of_bounded` (Novelty.lean:335).

2. **Carrier law (OpeningCarrier.lean:15–20): exact.** Any reading on which equal values from T carry later admissions back takes, under retention and opening, n distinct values within a bounded window, for every n; all premises are used. "Needs a carrier with" reads as existence, which `read = id` meets trivially. Say "every such carrier takes". A constructive obstruction: the stock induction, `req` abstracted.

3. **Fit: really below.** `from_rest_or_open` goes through `from_rest_or_open_of_carrier_values` and `distinct_configs` to `distinct_carrier_values_of_opening`, by proof term. Signatures are kept. The counts check: 17/6/3/2 → 5/1/1/1, and the shared bodies are 30. "Net ten" counts proof lines only (file lines: +83, −20). The fit's KeepingWidening.lean:26 and :273 still cite `unbounded_of_distinct_configs`, which is no longer called. The fold is incomplete: that lemma (Novelty.lean:133), now weaker, stays beside the new one. Gain.lean:109, 160, 205, 332 and 351 are unfolded cases.

4. **RenewalOpening.lean:430 is false for `.losing`.** "The four bounded courses violate one direction" does not hold there: both sides fail, since retention is a conjunct of the right side.

5. **Round 1:**
   - 1 is fixed (`gain_of_config` withdrawn; the stock is a case).
   - 2 is replaced, non-vacuously, but the gain is still off the levels (item 1).
   - 3 is fixed: renamed, and the reversal is compiled (378–386).
   - 4 is fixed: steps 0 and 2 are in the Lean (283–284).
   - 6 is unchanged, not overclaimed.
   - 7 is fixed: the cover is refuted at every time (504, 510).

Verdict: stands narrower: carrier law as "every carrier takes unboundedly many values", the gain bridge its case; RecordedExchange as RaisedRule clocked by a balanced swap with the record uncounted, naming `Web.withRecord` and `Gathering.gathers` rather than "open"; fix the docstrings at fit :26, :273 and :430.
