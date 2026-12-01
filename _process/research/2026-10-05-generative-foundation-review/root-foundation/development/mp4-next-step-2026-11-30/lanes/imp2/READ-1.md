The lane is ready after fixes. Its theorems are true as stated, the three focus points check out, and every claimed call is in the proof text. The one substantive problem is that `held_iff_model_from_one` carries a premise it does not need. I read the Lean and the stock, checked the receipt, and built nothing.

**Findings**

1. **`held_iff_model_from_one` (lines 130–157): stops-short, medium.** The premise `alone : ∀ s a e, b.nextExternal s a e = α e` can be dropped, and with it `α`.
   - The forward direction needs the world equation `b.nextExternal o (r k).2 (m (r k)) = m (frozen b o (r k))`. It already follows from holding and decoding, by the same `congr3` step the proof uses for the sensor equation (lines 151–152).
   - The working is: the left side is `nextExternal (c.sensory) (c.active) (c.external)` with `c = b.course x (1 + k)`. That is the world at step `1 + k + 1`, which is `decodes (k + 1)` at `r (k + 1)`, and `r (k + 1)` is by definition `frozen b o (r k)`. This is the stock's `frozen_reading_steps` argument, which uses neither `Detects` nor `alone`.
   - Fix: prove the world half from `decodes (k+1)`, drop `listed_model_factors`, and state the equivalence for any detecting blanket with a listed regulator and decided equality.
   - The docstring ("an autonomous world"), the module header ("for a detecting blanket with an autonomous world"), the REPORT summary and REPORT target 3 all repeat the premise and need the same change.
   - The answer to the brief's question is honest. The listing premise speaks only of the actual course at steps `1 + n` and does not presuppose holding, so the single iff is legitimate.

2. **Same theorem, right-hand side: stops-short, low–medium.** The reverse direction uses only `(decodes 0).symm`, and no standing premise at all: not `detects`, `listed`, the `DecidableEq` instances or `alone`. It is `holds_of_model_along` applied at `b.course x 1`.
   - So the conjunct `∀ k, m (orbit … k) = (b.course x (1 + k)).external` can shrink to the step-one match `m (agentParts (b.course x 1)) = (b.course x 1).external`.
   - Decoding at every `k` then follows from either side, by `holds_of_model_along` or `listed_model_decodes`.
   - Fix: state that end form, and say in the docstring that the reverse direction holds for every blanket and that `Detects`, listing and decided equality serve only the forward direction.

3. **`both_worlds_return` (line 183) and REPORT target 4: stops-short, low.**
   - The theorem takes `start : agentParts (b.course x 1) = agentParts (c.course y 1)` as a premise. It never calls `same_parts_at_one`, so the brief's "one regulator start held under both" is not stated as one theorem.
   - REPORT target 4 says "A common regulator start and common initial sensor give the shared parts at one. A frozen return then propagates". That describes a composition the module does not state.
   - Fix: add the corollary with premises `agentParts x = agentParts y` and `x.sensory = y.sensory`, deriving `start` from `same_parts_at_one`. Alternatively, reword the report to say the theorem takes the premise at step one.

4. **Module header (lines 5–15): docstring-underclaims, low.** The header does not state the lane's main results:
   - that `OrbitExtension` implies `Becoming.LPO`;
   - the equivalence `held_extension_iff_orbit_extension`;
   - the two-worlds return.

   It marks no reading, such as "the regulator's orbit covers every world it holds against". It has no not-proved line. That line should say that LPO ⇒ `OrbitExtension` is open, that no robustness under perturbation is proved, and that this is not Francis and Wonham's linear, structurally stable theorem. "Tests total decoding at a state whose reachability records a Boolean sequence's first hit" describes the witness, not the result.

5. **`OrbitExtension` / `HeldReadingExtension` (lines 195–200, 372–377): other, low. The world type does the work, and this should be said where the principles are defined.**
   - Both principles quantify over every `E : Type`, including subtypes whose elements carry a proof. LPO comes out because `Visited F r` carries `∃ k, orbit k = t`. Comparing `(f t).val` with `t` then decides membership (`membershipOfDecoder`).
   - With a world type whose parts carry no such evidence (say `Bool`), this argument gives nothing. Whether the principle restricted to such types still gives LPO is not settled here.
   - The header's second paragraph and the report hint at this. The two definitions and `lpo_of_orbit_extension` should state it.
   - The instance is otherwise fair. Every value of `Visited` occurs on the orbit, `Detects` is proved for every pair of configurations through injective `mark` columns, and the world is a copy of the regulator's active part (the model is the identity).
   - Universes are honest: `Type` throughout, decided equality on `T` only, and "total decoding" means `∃ f : T → E` as a proposition.

6. **`orbitDecoder` docstring (lines 220–222): docstring, low.** The sentence correctly explains why this construction does not run from propositional LPO. Add that it is not proved that LPO fails to give `OrbitExtension` in Lean's core. The report's "What stays open" says this; the docstring should as well.

7. **Tests: low.**
   - The Follower test of target 1 is an anonymous `example` (lines 61–66), so it is not on the record and not in the axiom audit. Make it a named theorem.
   - `sensor_equation_needed` and `world_equation_needed` conclude `(b.course x n).sensory ≠ false` at one step, not `¬ HeldAt b false x`. The end form is one more conjunct.
   - Each wall does meet every premise except the one it drops. I checked all three by hand: the copy sensor with identity world, the copy sensor with flipping world, and `latch`.

8. **LLPO corollary: stops-short, low (optional).** NEXT-STEP B says "(`LPO`, and so `Likeness.LLPO`)". The corollary is one call of `Likeness.LLPO.of_lpo` and is absent.

**Read and sound as stated**
- **`holds_of_model_along`, `holds_of_model`:** a correct induction, holding from step 0 (`HeldAt` from step 1). The step-0 conjunct is the premises restated.
- **`held_iff_model_from_one`:** true as stated, and both directions use what the report says (`listed_model_decodes`, `listed_model_factors`, `held_runs_frozen`, `course_one_add`, `congr3`, `Law.orbit_add`, `holds_of_model_along`), apart from findings 1–2.
- **`frozen_eq_of_regulator_steps`, `same_parts_at_one`, `both_worlds_return`:** the last makes two genuine calls of `world_returns`.
- **`membershipOfDecoder` and `orbitDecoder_reads`:** the search is `Onward.search`, which is `Acc.rec` on the `Bool` test `decide (orbit k = t)`. It needs only `DecidableEq T` and an `∃` proof, which goes into the `Acc` proof. It is total, structural and axiom-free, and single-valuedness makes the choice of visit irrelevant.
- **`Hit.counter_spec`, `Hit.visits_none_iff`:** correct, for any Boolean sequence (no at-most-one restriction is needed).
- **`lpo_of_orbit_extension`:** gives the stock's `Becoming.LPO` itself (`Change.lean:361`), not LLPO. No local `LPO` shadows it, and `Clear.false_of_not` is `Change.lean:375`.
- **`OrbitBlanket.detects`, `course_at`, `held`, `frozen_reading_iff`:** this realizes target 6 at row MP2's own `FrozenReading`.
- **`held_extension_iff_orbit_extension`, `lpo_of_held_extension`:** both directions are correct. Backward is `world_of_frozen` for single-valuedness, then the extension; forward is the orbit blanket plus the membership decoder.
- **Stock and build:** no duplicate in the stock. I grepped for `Visited`, `OrbitExtension`, the LPO calibrations and the counter constructions; the nearest, `Lasting.reaches_iff_lpo`, is a different statement. The imports are `InternalModel`, `Change` and `Onward`, all core and none in `INSTANCES` or `APPLICATIONS`. The receipt shows `unclean: []`, `with_axioms: {}`, and 19 theorems plus 13 definitions (32 audited, matching the file).

**Against the frozen targets:**
- **1, 2, 5, 7:** met as frozen.
- **3:** met, but stops short of its end (findings 1–2).
- **4:** met only with the step-one premise; the composite is unstated (finding 3).
- **6:** met and pushed further, into the equivalence of the two principles.

The report is accurate except where findings 1 and 3 say otherwise.

**Verdict:** ready after the listed fixes. Finding 1 is the substantive one, with finding 2 and the header (finding 4). The rest are wording or optional.

**Not read:** `BlanketCouplings`, `Readout` and `Experiment` beyond the declarations called (`agentParts`, `Readout.Reading`, `FactorsThrough`). Also unread: `Prelude` and `CoreHelpers`, `PROMPT.md`, `cx-run1.txt`, and the contents of `build.err`. I re-ran nothing.
