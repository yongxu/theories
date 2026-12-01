# WD6b fix decisions
Apply findings 1–11.

**Finding 1: push it to the end.**
- Prove the learner-level endpoint mass: over `G` generations of `N` independent learners each copying the last best, the learner histories on which the best ends at or above its start weigh exactly `endMass (riseWeight a b N) (b^N) G false` out of `T^G`. Do it by induction on `G`, through `generation_course_weight` and `ConditionalWeights.mass_meetsEach`, or as the induction needs.
- Then state `lost_across_generations` and `kept_across_generations` for the learner histories through that theorem. Keep the generation-course forms as lemmas.
- Track the best's level explicitly if that is the cleaner statement.

**Finding 2:** add the fall count through `Drift.expected_ones` and the signed change, or reword to the rise count. "Linear in G", not "grows".

**Findings 5 and 8:** use the reader's wording for the Henrich and Gītā sentences, and restore WD6's drift sentence.

**Finding 10:** add `odd-jury-error` as a formal-reuse dependency.
