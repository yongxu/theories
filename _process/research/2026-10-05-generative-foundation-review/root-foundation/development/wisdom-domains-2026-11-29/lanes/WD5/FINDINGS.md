# WD5 reader findings (Opus reader, read-only; written down by the coordinating session because the reader could not write files)

Ready after the fixes below; nothing in it is wrong.

**Checks out.** Every statement says what the tellings say. `endpoint_floor` and `miss_return` take no premises, and none are told. 25 and 219 match a hand count. The rule is generous tit-for-tat with one-way errors on top, the same rule as chapter 05's design chain. The one-step recognition with `PairSelection.answering` is correct. All 17 claimed calls are in the proofs, all walls are real, the record is within its caps.

1. **Imprecise:** no telling says the floor U/B is positive only when q > 0 and g > 0. Add it to HOME.md:2, record.json:12 and :28, REPORT.md and the module head (:11–14).
2. **Imprecise:** record.json:113–119 marks the PairSelection dependency `formal-reuse`, but `answering_step` only unfolds definitions. Mark it `interpretive`.
3. **Imprecise, for the landing:** these lines still say forgiveness "is not represented" and need pointers: PairChance.lean:33–34, the chance record (:79, :113), the window record (:317, :321), 05-COLLECTIVES.md:141. The model keeps only last actions, so the window cannot be compared on it; running the step through `PairSelection.step` would fix that.
4. **Imprecise:** no theorem joins this module to `absorbed_share` or `burst_absorbs`; the link is a reading. The board row's "PairChance's strict case" overstates it.
5. **Nits:** "only route from DD" and "restores from every start" have no stated lemma (one-line `decide` each); HOME omits the g = 0 contrast; the generous tit-for-tat note omits payoffs, stability, two-way noise and exploitation; the floor is loose (≈0.10 at ε = 1/20, γ = 1/3).
6. **Imprecise:** nothing links the result to 恕 yet. Any reading must say the pardon is unconditional and models 宽恕, not Analects 15.24's 恕.
7. **Nits:** record `status: "open"` is for targets; one law item has three sentences; a dependency for `mass_mono` (the `fulfillment-chance-floor` record) is missing; `history` is thin; REPORT cites Lean examples that are not in the lane.
