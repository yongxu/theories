# WT L1 · independent read of `Becoming.DivisionAcrossConditions`

*29 November 2026, 23:49. Independent reader; read only, no build. AI-written.*

**Verdict: sign with fixes.** `assignment_iff_hall` is Hall's theorem, faithfully stated, and its cases and walls are right. The join to the flow is real in the proof term, but it reads only a headcount. The telling has to say so. The across-conditions gap it cites stays open.

## 1. The law

- `Assignment` (DivisionAcrossConditions.lean:30–34) and `Hall` (:41–42) model the card: without repeats, sublists are subsets and `neighbors` (:37–38) counts distinct units. The iff (:414–418) is not definitional: necessity counts picks (:205–212); sufficiency is the Halmos–Vaughan induction (:374–411). Premises are satisfiable (:536, :575) and none is idle.
- Each `Nodup` premise is used in exactly one direction. `hn` serves only necessity, and `hu` only sufficiency.
- Optional: `assignment_of_hall` (:374) returns `Nonempty`, so no assignment is computable from it.

## 2. The join

- `withinJoint_of_hall` (:507–514) does call `Flow.withinJoint_of_plan` (Exclusion.lean:315) at :513. But its conclusion `L.taken t c ≤ L.given t c` follows from `drawn`, `given` and `roster.length ≤ supply.length`, which `Hall` gives at `s := roster`. `hn`, `hu`, eligibility and the matching never reach the result.
- In 國蓄 `households.length ≤ bags.length` holds (:528): any flow taking 2 against provision ≥ 2 is within joint, yet no assignment exists. The old law is used, not made a case; neither generalizes the other, so no rule-9 fold is owed between them.
- The honest join is that obstruction. The stock's division law can hold where Hall fails.
- The gap as first stated is not closed on the flow side. Its words (history/CHINESE-SOURCES-AND-BECOMING.md:209: 有限列出的条件、各形成有其需要与可取之条件) ask for division across several flow conditions `c`. This module works at one `c`.

## 3. Cases

- Rations (:520–539) is the reading's two-bag model (reads/chinese-beyond.md:135). Its docstrings stay at the reading's level of claim.
- CrewDays (:547–576) is the reading's Monday–Wednesday model (reads/indigenous-african.md:82). Its conjunct `neighbors workable fields days = days` (:566) also defeats a check of the whole roster's reach. That strengthens the case.
- Feasible variants check by hand (false→false, true→true; 0→Tue, 1→Mon, 2→Wed).

## 4. Walls

- The card's two walls sit inside the cases. The headcount wall is in :527–532 and the one-eligible-unit-each wall is in :564–570. Both meet the `Nodup` premises.
- `repeated_need_can_fail_hall` (:581) breaks only `hn` (`[()]` has no repeats). It breaks necessity, the direction that uses `hn`.
- `repeated_unit_can_pass_hall` (:592) breaks only `hu`. It breaks sufficiency, the direction that uses `hu`.

## 5–6. Telling and names: the fixes

1. **:505–507 `withinJoint_of_hall`.** Say in the docstring that Hall is used here only through its whole-roster headcount. Rename it `withinJoint_of_headcount` with that premise, or add the obstruction: `Rations.withinJoint_without_assignment`, for any `L` with `L.taken t c = 2 ≤ L.given t c`, `L.WithinJoint t c ∧ ¬ Nonempty (Assignment stored households bags)`, proved through `withinJoint_of_plan`.
2. **:14–16.** "This answers the finite allocation question raised beside Xunzi" reaches beyond the Lean. Say: Hall's existence condition is proved for one pool; the flow join is at one condition and reads only the count; division across several conditions stays open. Chapter 06:438 should not be turned to 已证 from this module alone.
3. **:449–451.** "On lists without repeated labels these positions identify distinct needs and units" is not proved here. Mark it as a remark, or prove the bridge to `assignment_iff_hall`. Add what the theorem does show: a label listed k times counts as k needs or k units.
4. **:485.** "Each need's *eligible* pick". The plan's leaves are unlabelled singletons, and eligibility is not in the conclusion. Drop "eligible".
5. **Name.** In the stock "condition" means a flow's `c : C`, and this module works within one. Rename it (e.g. `Becoming.DistinctEligibleUnits`) or build the across-conditions join: tokens tagged by condition, take at `c` the needs picked there, Hall iff a division within every condition's provision exists.
6. Card L1.md cites `Exclusion.lean:327`; `withinJoint_of_plan` is at :315 (NOTE.md says so).

**Candidate folds, not checked.** Hall should land below two places:
- `Continuity.PathOfThree.counts_kept_not_along_step` (BalanceRegions.lean:581): `[0]` reaches nothing in `[2]` in one step, so Hall fails there.
- The unit-matching record (`amounts-by-unit-matchings`): with every pair eligible, Hall is the headcount.

## Second read

*30 November 2026, 00:04. Same reader; the revised module (1031 lines); read only, no build.*

**Verdict: sign.** All six fixes are met, the across-conditions law answers the gap as worded, and nothing in the telling reaches past the Lean. Two additions would sharpen the flow side; they are recommended, not conditions of signing.

**The six fixes.**
1. Met. `withinJoint_of_headcount` (:741) takes the count premise. `Rations.withinJoint_without_assignment` (:929) calls `withinJoint_of_plan` (:936) where no assignment exists.
2. Met. The header (:7–18) now states the weighted law, the per-condition join and the one-condition headcount obstruction. It cites history §8, which is correct (history/CHINESE-SOURCES-AND-BECOMING.md:199).
3. Met and proved. `assignment_iff_indexed_assignment` (:511) and `hall_iff_indexed_hall` (:539) prove the bridge, and "repeated occurrences count separately" is stated (:466).
4. Met by strengthening. The conclusion now carries `edge a.val (f.pick a) = true` (:724).
5. Met by the second route. `cs : List C` are the flow's conditions in `withinJoint_of_division` (:779).
6. This one is about the card, not the module. It still cites :327 (lanes/L1.md:3), while NOTE.md gives :315.

My earlier optional point is also met: `assignmentOfHall` (:405) and `divisionOfReachableProvision` (:698) compute the picks.

**The gap.** History :209 asks: with conditions listed finitely, and each formation having its need and the conditions it may draw from, when does a division exist? It asks for a decidable, constructive Hall-type condition.
- `division_iff_reachable_provision` (:689) gives that condition. The proof expands needs and provisions into tagged slots (:611–613), and `token_bounds_iff_reachable_provision` (:630–684) checks out in both directions.
- `decidableReachableProvision` (:620) decides it.
- `restricted_store_cannot_meet_double_need` (:949) is a correct wall: unit Hall and equal totals pass, yet no division exists. It meets both `Nodup` premises.
- Scope: a formation's need here can be met from any of its permitted conditions, which is the gap's wording. The stock's per-condition `W.need t e c` (complementary conditions) is a different model and needs no matching. One sentence in the header would say so.

**Does eligibility reach the flow?** Partly.
- `withinJoint_and_zero_of_formation_takes` (:898) ends with "barred pairs take zero" (:902), which is eligibility in the flow's takes. It follows directly from `drawn` and `d.eligible` (:851–866).
- The `WithinJoint` conjunct (:805–807) uses only the division's injectivity into each condition's slots, not eligibility. Eligibility works through which divisions exist. That is the right place for it, but on the flow side only sufficiency is proved.

**Recommended additions.**
- (a) Necessity at the flow. Suppose every formation in `fs` takes at least its need, only from permitted conditions in `cs`, and `WithinJoint` holds at each of them. Then `ReachableProvision e fs cs need (L.given t)`: for a group `s`, `total s need` ≤ what `s` takes at its neighbours ≤ the joint take there ≤ what is given there. This would make the flow join a two-sided law, and the 國蓄 and ayni cases flow obstructions.
- (b) A conjunct in `withinJoint_and_zero_of_formation_takes` stating that each formation's takes across `cs` total its need (this needs `cs.Nodup`). Without it, the conclusion never says that everyone is served.
