# WT drafts · independent read of the six record and home drafts

*30 November 2026. Independent reader; read only, no Lean, no build. AI-written. Each draft was checked against its `.lean.txt` (all six hashes equal the modules on `claude/whole-traditions-20261130`), the reads in `tmp/whole-traditions-2026-11-29/reads/`, `style.lint` (no findings on any draft), the chapter anchors and the records directory.*

**Common to all.** All six ids are free: none is on main or on the payload branch. Every declaration named in laws, walls and aliases exists in its module with the meaning claimed, and each is listed in `references`. Each dependency record carries the declaration it is said to supply. Every anchor in the HOME comments exists. Field limits are kept, and the public fields carry no process markers. Every law states what its declarations prove; the fixes below are to the telling.

**Home format (L1, L2, L5, L6).** Each of these drafts is a three-column table row. Its target section is written as `<a id="r-…"></a>` followed by `**Theorem** (scope; premises). …` paragraphs: 05 §1 after `#r-division-by-exclusive-footprints`, 03 §6 after `#r-gluing-under-parity`, 03 §2 at `#r-one-reader-several-conditions`, and 01 §8.4. Rewrite each as such a paragraph, ending `([record](../results/records/<id>.md))`. The L5 and L6 comments also give no position. Write "insert after #r-one-reader-several-conditions" and "insert after #r-balance-from-conservation-along-a-relation".

## L1 · division-across-permitted-conditions — sign with fixes

The second read in READER.md covers the 1031-line module. `total_formationDraw`, `reachable_provision_of_flow_takes` and `feasible_flow_iff_reachable_provision` came after it. I read them, and each holds as laws 11, 3 and 2 state.

1. HOME, 06 row, third column: delete "已在载荷分支 `claude/whole-traditions-20261130` 通过 Lean 核验，待合入主线". It is landing talk and becomes false once the row lands. Open the cell as the other rows do: `已证（[第五章](05-COLLECTIVES.md#r-division-across-permitted-conditions)）：…`.
2. HOME, 05 entry: use paragraph form, for example "**Theorem** (any finite lists; formations and conditions listed once, identity and eligibility decided; for the flow, the step's participants and gifts held)."
3. `hypotheses[6]`: add "conditions listed once, and equality decided on both types". `feasible_flow_iff_reachable_provision` takes these too.
4. `laws[8]`: write "If at every listed condition the flow takes their number and the block fits what is given". `withinJoint_of_division` takes `drawn` and `given` for all `c ∈ cs`.
5. `does_not_show[1]`: write "A step taking two against a provision of at least two meets the joint bound, while …". The theorem assumes `taken = 2`.
6. `does_not_show[2]`: end with what is proved: "…both pass, yet no division exists: the first household reaches only one measure."
7. `references`, NOTE.md: its sha256 is HEAD's. The uncommitted working-tree edit of NOTE.md changes that hash, and its new links (`Becoming/DivisionAcrossConditions.lean#L…`) do not resolve from `lean/L1/`. Drop the edit, or rebind the hash and fix the links.
8. `correspondence`: 民有飢餓不食者 says "people go hungry". The households belong to the model.

## L2 · how-many-reports-preserve-local-answers — sign with fixes

1. **The readings go beyond the passage.** The reads gloss ĀM 14–16 and 103–108 as affirmation and denial, each in its respect (indian.md:31, 68). That gloss has no pot; the pot the reads cite is in ĀM 57–59 (indian.md:30). In `correspondence` and the HOME reading, write "In the model's pot example", not "The pot illustration" beside those verses.
2. `laws[10]` puts the reading into a law. State the model: "one report fits one speaker's yes on one question and the other's no on a second question". Leave "inseparable from / separate from emptiness" to the correspondence. Likewise, in `laws[9]` change "the same pot question" to "one question".
3. `does_not_show[0]`: tie it to this record, as indian.md:84 does: "Where contexts permit sets of assignments instead of single answers, pairwise compatibility does not give a joint reading: …". Use kind `scope`.
4. `laws[0]`: change "the report assigned to a context supplies its colour" to "conflicting contexts cannot share a report, so a fitting assignment is a proper colouring."
5. `correspondence`: change "Wŏnhyo explains why" to "Wŏnhyo explains what each party means" (buddhist.md:50).
6. `references`: add reads/indian.md and reads/buddhist.md with role `integration`, as L1 does. Consider `standard_boundaries: ["formal-not-empirical"]`.

## L3 · one-end-when-forks-rejoin — sign with fixes

The HOME row fits the two-column table in 01 §9.6.

1. `does_not_show[0]` states no non-implication. Write: "A strictly decreasing natural rank does not give one end: without joinable forks, one fork can lead directly to two distinct irreducible states."
2. `statement`, second sentence: write "Adding decidable steps and a finite list covering each state's successors, every start …", so that the joinable-fork premise visibly carries over.

## L4 · when-clearing-receipts-raises-the-assessment — sign with fixes

1. **The HOME stops short.** After "…increases the retained assessment only after b", add: "so no update reading only the carried total and the next name matches the retained assessment on both histories." Then fit the 03 table. The first column takes a short label with the anchor (for example "Cleared receipts"). The second opens with "**Theorem** (any type; identity decided, finite stream)" and ends with `[record](…)`.
2. `does_not_show[0]` restates law 5 and shows no limit. Write: "Consolidation alone does not raise the assessment: with receipts kept, any number of boundaries gives the one-period total."
3. `does_not_show[1]` and `[2]`: lead with the non-implication: "Repetition within one period adds no excess: …" and "Recurrence of a zero-rate liability adds no excess: …". Item `[2]` proves that the two assessments are equal, not that they are three. Write "leaves the two assessments equal".
4. `does_not_show[3]` repeats law 8. Drop it or replace it.
5. `correspondence`: Huang does not ask; he says it 未可知 ("cannot be known"). Write "and suggests that keeping their names might have changed it, which cannot be known".
6. `references`: add reads/chinese-beyond.md. The history cites its section E.

## L5 · when-two-periodic-readings-meet — sign with fixes

1. HOME: use paragraph form and give the position (see above).
2. `laws[0]`: change "A step has" to "Some step has".
3. `does_not_show[0]` and `[1]`: lead with what fails: "Without one tick per step, the least common multiple need not be the first return: …" and "…, nor need each attained pair occur in every window: …".

The readings stay within the cited passages. The 10/12 laws are arithmetic only.

## L6 · when-a-tree-can-supply-every-withdrawal — sign with fixes

1. HOME: use paragraph form and give the position (see above). The record's dependency, `balance-from-conservation-along-a-relation`, leaves its capacitated case open. This entry settles that case for single-source trees, so it belongs directly after it.
2. `laws[0]` repeats `statement` word for word (rule 4). Let the law add what the statement lacks: the source may leave supply unused, and each edge then carries exactly its subtree's sum.

The walls are exact. The readings keep Soprong's reported rotation and storage, and they mark the capacities and the second inlet as hypothetical.

## Fixes applied

*30 November 2026, same reader, at the coordinator's request. No `.lean.txt` file changed.*

- **L1.** I applied fixes 1–6 and 8. The HOME is now a paragraph, and the 06 row opens with `已证（[第五章](…)）` and no longer carries the branch sentence. `does_not_show[1]` keeps its plan clause ("Through an unlabelled plan drawing once on each of two bags, a step taking two …"). Fix 7: once its links point to `DivisionAcrossConditions.lean.txt`, NOTE.md is byte-identical to HEAD, so the bound sha256 `4709bc2a…` is already correct and needed no rebind.
- **L2.** I applied fixes 1–6: the pot is now the model's example, laws 9 and 10 state the model, and wall 0 has kind `scope`. I added `formal-not-empirical` and the reads `indian.md` and `buddhist.md` as `integration` references.
- **L3.** I applied fixes 1 and 2. The HOME is unchanged.
- **L4.** I applied fixes 1–6, and fix 5 word for word. Wall 3 is dropped, not replaced, so three walls remain. I added `reads/chinese-beyond.md`.
- **L5.** I applied fixes 1–3. The HOME comment now reads `03-KNOWING.md#observation — insert after #r-one-reader-several-conditions`. I adapted wall 1 to stand alone: "Without one tick per step, each attained pair need not occur in every window: …".
- **L6.** I applied fix 1 and part of fix 2. Law 0 now restates `delivery_iff` in its own terms and adds "The source may leave supply unused." I did not add "each edge carries exactly its subtree's sum" there. That is `inflow_eq_subtree`, which is already law 2's declaration and not law 0's.
- **NOTE.md links.** L3 and L4 linked `../../SYNTHESIS.md`, which does not exist in the development folder. They now link to the synthesis rows in `../../README.md#L97` and `#L98`. In L4 and L6 I deepened the repository links from four `../` to eight. Lean links now point to `<Module>.lean.txt`. L6's NOTE is byte-identical to HEAD; the L3 and L4 notes differ from HEAD only in line anchors. No record binds the L3, L4 or L6 notes.
- **Checks run.** All six JSON files parse. `style.lint` finds nothing, and all field limits hold. Every bound reference hash matches. `research.check_links` on the six notes reports no errors. Every HOME comment anchor exists. The six record ids are still free.
