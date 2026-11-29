# WD6 reader findings (Opus reader, read-only; written down by the coordinating session because the reader could not write files)

**Verdict: ready after the fixes below.** The Lean is sound; the fixes are to the tellings.

**Checks out:** every statement matches its telling (`shared_error_wall` B=10, T=9, shared 2/3; `tie_wall`; `rises_by_bound` recomputed by hand). No telling says skill decays across generations; none names Henrich. All claimed calls appear: `Drift.lost_weight` (L48), `FreeEnergyCounting.bernoulli` (L79), `Clear.first_of_true` (L94) and the others. The self-refit recognition is correct: `Drift.sampled` is a two-kind pool refitted and redrawn, and `sampled_none` makes absence absorbing. Record caps, dependency ids and reference hashes pass.

1. Imprecise, `PassingOn.lean:45,61,89`: `0 < N` isn't needed; at N=0, B=0 through `getD 0` and all three hold (hand computation; needs a compile). Drop it, or say it guards the reading.
2. Wrong as told, `HOME.md:8`, "Mutation can restore it": Drift's model has no mutation, and 04 §6 records it as not shown. Reword as not shown.
3. Imprecise, `HOME.md:5`: give hypotheses and limits (one handoff only; ties below the first size); add the `best_direction` sign law.
4. Imprecise, `record.json`: add a `scope` item "one handoff; many handoffs not stated"; "rises" → "exceeds the teacher's level".
5. Imprecise, board row WD6: "below … skill falls" is contradicted by `tie_wall`; "Henrich's threshold" told as identity. Correct at landing.
6. Imprecise, self-refit reading: cite `lost_weight` and "of Nᴺ", point to `varied_vanishes`/`fixation`, and name the premise that each round fully replaces the pool.
7. Nits: Henrich comparison as a reading (Gumbel gain grows with ln N; here capped at one level; the best after one handoff, not the mean; no multi-generation loss proved); "5 of 9", "2 of 3" are weights; `weaker_teacher_wall` is just 2 < 3; status; add a record for the `Clear` lemmas as a dependency; the 150 Lean examples aren't kept; point to PL once on main.
