# Reader: lane L2, `Becoming.StandpointReports`

*29 November 2026. Independent reader (Claude), read only, no build. The `lean/all` copy is identical to L2's. AI-written.*

**Verdict: sign with fixes.** The law, the join and the cases are correct. The fixes: docstrings, one trivial case, one missed join, two one-line wall additions.

## 1. The law

`Conflict` (29–30), `Proper` (35) and `Reporting` (38–40) model the card faithfully. Each colour has one total Boolean report, and every stated answer of each context is reproduced. `reporting_iff_colourable` (59) does not hold by definition: its converse merges the partial answers of each colour class (`colourReport`, 43; `colourReport_fits`, 47). No premise is vacuous; the question type is arbitrary, a harmless generalization. `conflict_iff_edge` (128) needs symmetry and irreflexivity, and the NOTE states that qualification.

## 2. The join

`glues_iff_agree_of_answers` (114) derives `Glues ↔ Agree` for every `contextual a` (71) **without the coverage premise**. The stock instance (`Context.lean:128`, for any `home` and `covers`) therefore follows from it. The hard direction runs through `reporting_iff_colourable` at `k = 1` (104–105), and the easy direction through the stock's `Glues.agree` (`Context.lean:123`, used at 102). So the instance is a case of the new law, and a stronger one. Limit: only families built from answers (decidable `within`, `Bool`, `Fin n`, one configuration); the general `glues_iff_agree` is not a case. The direct call at 224 is real but dispensable, since `one_reporting_iff_agree` settles that case without a `home`.

Rule 9: the module does not generalize the whole stock law, so no fold is forced at landing; the row should record it as a leaf (a finite Boolean instance with a new parameter `k`). The fold making `glues_iff_agree` the `k = 1` case outright, a `k`-class gluing law over `Contextual` in `Context.lean`, is owed by the row, not this lane.

**Missed join.** The `¬ 2` half of `cycle_needs_three` (193–199, by `decide` at 198) is an instance of `Gluing.Cycle.met_iff_even` (`Gluing.lean:811`) with five differ relations. More generally, 2-reporting is the parity system of differ relations on the conflict edges (`ParitySystem.noGlobal_iff`, `Gluing.lean:466`). The Indian reading names this law (`reads/indian.md:75`). Fix: call it, or at least cite it in the docstring, and record the `k = 2` join as owed (rule 4).

## 3. Cases

- **Five-cycle.** `cycle_conflict_iff` (158), `cycle_two_reports_of_omission` (171) and `cycle_needs_three` (182) are correct and sharp. Every subfamily missing one vertex fits 2 reports, and the whole needs 3 and fits 3. This proves more than the reading claims (`indian.md:82`), soundly.
- `cycle_pair_two_reports` (163) **holds for any two contexts of any family**: the colouring is `id`, one report each (165). It says nothing about the cycle. Fix: restate it as the general fact (`n` contexts always fit `n` reports) or drop it, and let 171 carry "local checks pass".
- **Pot** (`pot_needs_two`, 207) is at the reading's level (`indian.md:68`). §B5 (`indian.md:31`) quotes no pot, so "motivated by" is accurate.
- **Wŏnhyo** (219). The two domains are disjoint, so one report follows at once, which is the reading's point (`buddhist.md:89`). Fix the docstring at 217: in the text *one party* affirms and *the other* denies (`buddhist.md:50`). As written, "Wŏnhyo's Ten Approaches §2.2 affirms … and denies" makes Wŏnhyo the speaker.

## 4. Walls

- `pairwise_possible_without_joint` (231). The three witnesses check: `marks .a`, `.b` and `.c` meet the three pairs. With `Specker.noGlobal`, this breaks the `k = 1` "if" direction once answers are sets of assignments, while finiteness and Boolean values are kept. Fix: add the conjunct `Local Specker.within Specker.support` (`Specker.local_`, `Context.lean:220`). It shows each constraint is a set of assignments *to its own two questions*, so the dropped premise is visible.
- `conflict_iff_edge`. `conflict_irrefl` (32) shows irreflexivity is needed, but nothing shows symmetry is needed. Add `conflict_symm`, one line.

## 5. Docstrings

- 113: add "for contexts given by answers, without the coverage premise".
- The module docstring (3–19) does not name the join. Add one line.
- 157: say what is proved (the conflict graph is the five-cycle), not what the reading does.
- 99: "gives agreement" reads one-way; the theorem is an iff.
- `one_reporting_iff_glues` (75) and `conflict_irrefl` (32) have no docstrings.

## 6. Names

`cycle_pair_two_reports` is misleading (see §3). `conflict_iff_edge` would read better as `edgeAnswers_conflict_iff`. The rest are named for what they prove.

## Second read

*30 November 2026. Same reader, read only, no build. Revised `lean/all/Becoming/StandpointReports.lean`, 341 lines.*

**Verdict: sign.** Every fix from the first read is met:
- the Wŏnhyo docstring (315–316) now names the two parties;
- `reporting_by_context` (81) replaces the trivial pair case and serves `pot_needs_two` (307);
- `glues_iff_agree_of_answers` (131–132) and the module docstring (10–14) state the join;
- the wall has its `Local` conjunct (331);
- `conflict_symm` (42) is added;
- the docstrings at 37, 91, 116 and 259 are fixed;
- `edgeAnswers_conflict_iff` (147) is renamed.

The missed join is now made twice. `closed_conflict_walk_even` (232) calls `Gluing.Cycle.met_iff_even` (238), and `cycle_needs_three` uses it for the `¬ 2` half (296).

**The parity law** (`no_two_reports_iff_contradiction`, 222) is stated correctly. It goes from `reporting_iff_colourable` to `two_reporting_iff_differ` (174), then to `two_reporting_iff_parity` (207), then to the stock's `ParitySystem.noGlobal_iff` (`Gluing.lean:466`, called at 228).
- **Claims and equations.** The claims are `down n`, one per context, so `Distinct` is proved at 224–227. Each conflict pair counts its two endpoints and requires odd parity. `Gluing.Cycle.value_pair` needs no `i ≠ j` premise, so `conflictParity_support_iff` (198) hides no premise.
- **What `Contradicts` says.** It says: an odd-length selection of conflict pairs, repetition allowed, in which every context occurs an even number of times. That is the GF(2) cycle-space test for an odd cycle. So the module docstring's "an odd selection counting every context evenly" is accurate.
- **The complete-list premise.** "Complete list of conflict pairs" is honest. It is exactly `noGlobal_iff`'s `every`, it is needed only for the `→` direction, and it can be met wherever conflict between two contexts is decidable, for example for finitely many listed questions.
- **Not vacuous.** By argument: the pot (`[(0,1),(1,0)]` is complete, 2 reports fit, no contradiction) makes both sides false, and the five-cycle's five edges make both sides true. No theorem in the module exhibits either instance.

Optional, not blocking:
- an instance applying 222 to the five-cycle with its listed pairs, so that a case calls the law;
- 189: the `ConflictPair` docstring asserts both orientations impose the same equation, which is not proved; "an ordered pair of conflicting contexts" would be enough;
- 230: "even parity" could read "an even number of conflicts, `last + 1`", since the conclusion is stated through `Gluing.Cycle.polarity`.

The row still owes its rule-9 leaf record.
