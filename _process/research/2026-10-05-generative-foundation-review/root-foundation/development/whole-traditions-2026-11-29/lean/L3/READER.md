# WT L3 · reader · `Becoming.OneEndWhateverOrder`

*29 November 2026. Independent reader (Claude, Opus); read only, no build. AI-written.*

**Verdict: sign with fixes.** The general law is correct and both walls are exact. The law is a constructive, natural-rank form of Newman's lemma. The join with `normalForm_iff` is a real call but a nominal join. The firing case does not use the law.

## 1. The law

- `paths_join_of_joinable_forks` (36–60) is Newman's lemma on any carrier. It proves correctly by induction on rank, joining at `p`, then `q`, then `c`. Premises satisfiable (`CompetingRules`); nothing holds by definition.
- `one_end_of_joinable_forks` (68–92) and `schedules_agree_by_rank` (102–131) are correct. `TakesAvailable` (96–98) forces a step wherever one exists.
- Strengthenings, named as the card asks:
  - termination enters only as a `Nat` rank, with no well-founded form;
  - `states` serves only successor search (80), so finite branching would do.

## 2. The join

- `normalForm_iff` is called at 157 to decide moves (158–162) and to join forks (165–173).
- Each fork rejoins **in one step at the earlier target** (168, 172). A move goes to any earlier index in one Mazurkiewicz class, so moves compose and Newman's induction is idle.
- The end is the least catalogue index in the start's class, not the normal form. The catalogue need not contain the normal form.
- Any decidable equivalence on a finite indexed list gives the same theorem. The old law is used, not made a case.
- **Fold owed.**
  - Orient single exchanges so that their irreducible ends are the normal forms.
  - Prove that this orientation is locally joinable.
  - Derive `normalForm_agree` from `one_end`.
  - Under rule 9, move the pure law into a low module that imports only `Frame`. At present it sits above `OrderNormal`, so `OrderNormal` cannot use it.
- My hand check, not in Lean: swapping adjacent apart exchanges whenever that lowers the name is **not** locally joinable at the stock's `Triple` (`OrderNormal.lean:1375`). Reversed `2 1 0` forks to `1 2 0` and `2 0 1`, both irreducible. The orientation needed is `normalNext`'s move, as in Anisimov–Knuth. `Triple` is also a stock instance of wall 1.

## 3. The cases

- **`CompetingRules.both_rules_end_at_zero`** (192–212) is a true case of the law (208).
  - Its joinability is trivial: every form reaches 0.
  - "At the same site" (186) goes beyond the Lean, whose forms are bare numbers.
  - On the reading (`reads/indian.md:41, 78, 88`), 1.4.2's conflict is a fork whose rules bleed each other, which is the **wall**. This case is where precedence makes no difference.
- **The triangle** (218–272) is faithful to stock `Net` (`PlaceTransitionNets.lean:84–108`), and its successor table is right. But `triangle_irreducible_end_iff` is a closed-region enumeration from one start, and **no theorem of the law is in its proof**.

## 4. The walls

- `decreasing_fork_has_two_ends` (280–293) keeps the rank, finiteness and decidability, drops joinability, and reaches sinks 2 ≠ 3. Exact.
- `locally_joinable_cycle_has_two_ends` (300–324) is the standard four-element example. It is joinable, finite and decidable, has no rank (322), and reaches sinks 2 ≠ 3. Exact.

## 5–6. Telling and names

- Newman's lemma is not named (4–10, 34–35), though `reads/indian.md:86` names it.
- The citation of Björner, Lovász and Shor (233–234) beside a one-start check reads as claiming their theorem.

## Fixes

1. **Name Newman's lemma** in the header and at 34.
2. **Catalogue** (143–145; `NOTE.md:6, 11`; `SYNTHESIS.md:89`). Say that:
   - forks rejoin in one step;
   - the end is the least-indexed equivalent entry, not the normal form;
   - `normalForm_iff` serves as a decidable equivalence and is not derived.

   Record the fold owed and the `Triple` obstruction on the row.
3. **Triangle.** Either prove it by the law, or say at 242–243 and in `SYNTHESIS.md:89` that it is an enumeration, and drop "order-independent firing" as a join. A proof by the law:
   - prove `LocallyJoinable TriangleStep` on all of `Nat × Nat`: firing false then true and true then false both give `(q.1-1, q.2-1)`;
   - use rank `q.1 + q.2`;
   - derive uniqueness by `paths_join_of_joinable_forks`.
4. **Pāṇini.** Drop "at the same site" (186). At 189–191, point to the wall as the 1.4.2 conflict.
5. **Name** (optional). `triangle_firing_orders` → `triangle_firings_from_two_two`.

## Second read

*30 November 2026. Same reader, revised module (572 lines), read only.*

**Verdict: sign with fixes.** The fixes below are wording only. Every first-read fix is met in the Lean.

**First-read fixes**
- **Newman's lemma.** Named (7, 37). `paths_join_of_joinable_forks` (39–63) is now well-founded Newman. The induction carries the root's descendants, and it is correct. Successor search runs over `choices` with `covers` (74–86).
- **Catalogue.** The telling is now honest (162–165). The statement adds the least-index clause (172–173), and its proof (198–207) is correct.
- **Triangle.** Derived from the law for every marking. Forks commute to `(l-1, r-1)` (472–491), and rank `q.1 + q.2` falls by one (462–469). `triangle_has_one_end` (494–500) and `triangle_irreducible_end_iff` (503–513) are cases of `one_end_of_joinable_forks`.
- **Pāṇini.** "At the same site" is gone. The 1.4.2 conflict is now the wall (223–226, 520–522).
- **Name.** Renamed (424).

**The `Triple` derivation**

`rearranges_iff_same_normal_form` (382) is exactly `normalForm_iff` at the six arrangements. It does not call `normalForm_iff`, and nothing it calls depends on it. I checked by hand that `place`/`origin` give the six words named. I also checked that the `block` table is the Anisimov–Knuth move set: the naive adjacent descents plus 201 → 120.

The law's share differs by direction:
- **→ (uniqueness).** This half is a case of the law. The proof runs: stock `Rearranges.orients`, then an exhaustive split by the joined pair's order (373–376), then `one_end_of_joinable_forks` (354) for the end being equal across a class. The law does real work only at the 210 fork. The fact that the stock `normalForm` *is* that end is evaluated by `rfl` (329–330), not derived.
- **← (reachability).** This half does not use the law. It rests on the block witnesses and stock `Rearranges.trans`/`.symm` (390–403), which come from the stock `rearranges_iff`.

So it is a genuine case of the law there, for the Church–Rosser half. The general fold remains owed, and `NOTE.md` records it.

**Remaining fixes**
1. `NOTE.md` ("derives the full stock iff … from endpoint uniqueness and the swap witnesses") and header 16–18 ("recovers") overstate the law's share. Add that the ← half rests on stock `Rearranges.trans`/`.symm` and the law gives the → half.
2. `SYNTHESIS.md:89` still names "`OrderNormal`'s normal forms" as the join. Say instead:
   - the module uses `normalForm_iff` as a decidable equivalence;
   - it derives the → half of the stock iff at the six `Triple` words through the law;
   - the general fold is owed;
   - firing is a case at every marking of the triangle.
3. At 89, "requires termination and successor search" should read "assumes". Necessity is not proved.
4. At 102, "need only be searchable on each state's list" should change, because `[DecidableRel R]` is still global.
