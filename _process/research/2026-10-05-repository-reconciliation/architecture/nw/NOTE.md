# Row NW: no hard limit on words — what was lifted, what was kept

AI-written, 30 November 2026. Built by a Claude Opus implementer in a worktree; the diff was read by the coordinating session (Claude Fable). Branch `claude/lift-word-caps-20261130`, commits `f0b11070a7` and `34a84ac83c` on main `1a2c3a06d9`.

## Ren's words

- To every session, 30 November 2026, as relayed by row SY's fork (to be filed by it as `sources/15-codex-theory-conversations/2026-11-30-no-hard-limit-on-words.md`): "First, tell the sessions don't set a hard limit on how many words things needs to be. If there needs to be more words that is necessary, then so be it."
- To this row's session, about 16:55 WIB, asked whether to claim the change to the tools: "Yes, claim it and lift the caps".
- To row QL's session, about 16:59 WIB ([filed](../../../../../sources/15-codex-theory-conversations/2026-11-30-reading-time-caps-are-suggestive.md)): "Yes, remove the reading-time caps(they are only suggestive)".

## What this changes

No tool or test fails, or warns, because a record or a page is long. Cutting repetition stays the writer's judgement.

Over all 687 records the style lint went from 853 warnings to 155 (272 records with findings to 94), with no error before or after:

| Kind | Before | After |
|---|---|---|
| `length` | 691 | 0 |
| `item-count` | 7 | 0 |
| `market-word` | 73 | 73 |
| `negation-lead` | 52 | 52 |
| `status-restatement` | 17 | 17 |
| `one-sentence` | 11 | 11 |
| `stock-boundary` | 2 | 2 |

In the second round (branch `claude/lift-word-caps-2-20261130`, at Ren's word after reading the first round's report: "remove the two-sentence rule too, and fix the diagram boxes") the 11 `one-sentence` warnings went too: 144 warnings on 89 records, the other kinds unchanged.

## (A) Limits on how much is said: lifted

| Where (before) | What it limited | Effect before |
|---|---|---|
| `style.py` `STATEMENT_CAP` | a record's statement, 300 en / 150 zh characters | error |
| `style.py` `CAPS_V1`, `CAPS_V2`, `HARD_CAPS` | title 100/40 (schema 2) or 120/60; claim 1500/700; limitations 800/350; validation scope 600/260 or 800/350; correspondence 1200/500; next step 400/180 | title, statement, validation scope and next step were errors on schema 2; the rest warned |
| `style.py` `ITEM_CAPS_V2` | each item and the number of items: limits 240/110 and 8; not-required 200/90 and 6; progress 240/110 and 16; laws 420/190 and 40; hypotheses 420/190 and 9 | warning |
| `style.py` schema-1 title | a title over 120 characters | warning |
| `style.py` `growth` | schema-1 limitations, validation scope and correspondence growing by more than 40 en / 20 zh characters | error; smaller growth warned |
| `wisdom_ir.py` `MAX_KERNEL_TOKENS` | the compiled `WISDOM-KERNEL(.zh).md` at 1,200 tokens | error: no pages rendered |
| `test_uses_pages.py` | "Do today" at most 50 words; the field block 400; the judge-audit sheet 560; the T7 cell 120 | test failure |
| `test_uses_pages.py` | "Why this matters" at most 5 minutes; the one page 20; the canonical map 30; the one page's shorter route 10 | test failure |
| `test_lineage.py` | the arc in brief at most 240 words (the test checked nothing else and is removed) | test failure |
| `test_map_sheet.py`, `test_the_map.py` | the map page under 4,400 words; the theorem map page under 4,200 (both tests currently skip: `results/map/` is archived) | test failure |

The growth ratchet tested only that text became longer, applied only to schema-1 records, and every record is now in schema 2. It is lifted; what remains of it, `style.downgrade`, refuses a schema-2 record that returns to schema 1, which is not about length.

Reading times are still computed and shown (`navigation.reading_time`, the `{{time:PATH}}` substitutions, the chapter index). Tests that a stated time equals the computed one stay.

## (B) Not about how much is said: kept

| Where | What it is |
|---|---|
| `atlas.py`, `mirror.py`, `lean_catalogue.py` `PAGE_LIMIT` / `PART_LIMIT` and their tests | the 1 MiB size of a rendered page |
| `map_sheet.py`, `the_map.py` `MAX_INTERACTIVE`; `build_site.py` `MAX_PAGE` / `MAP_MAX` | the byte size of a built page |
| `artifacts_policy.py` `MAX_BLOB_BYTES` | the repository's blob-size policy |
| `gate.py` | the Queue line may not lose clauses and the board may not shrink: protection against loss |
| `gate.py` disk and swap thresholds, `proof_uses.MAX_STEPS`, `lineage.title_rows` | machine resources and search bounds |
| `boundary.py` | a failure message trimmed to 500 characters in the data |
| `test_theory_graph.py` | at most five proof-use matches kept per edge, a sample |
| `test_the_map.py` | "AI" said at most three times on a page: one word counted, not length |
| `test_uses_pages.py` and the stated-equals-computed tests | a "ten-minute" label may not stand on a route that takes longer: honesty of a label |

## (C) Pictures and excerpts that depend on length: unchanged, for a later decision

None limits what a source may say; each shapes a picture or an excerpt.

- `connection_map._short` (50) and a 90-character label cut shorten SVG labels with an ellipsis; `mirror.short` (40) shortens titles the same way; `atlas._clip` shortens Mermaid node labels (60 and 70) and an exit's text in a table cell (120); `wisdom_ir.py` cuts a test's note to 100 characters in the rosetta's summary line, which links to `TESTS.md`; `build_site.LEAD_MAX` (360) cuts the search snippet. In each the full text stays in its source.
- `spine.wrap` wraps text into the SVG; its test checks only the wrapping width.
- `architecture_map.py`, `intuition_diagrams.py` and `seam_loop_diagram.py` now fit longer text (second round, `tools/research/svg_fit.py`): a label wider than its room is wrapped at words (between characters in Chinese), never cut, and its extra lines get room by inserting height under its first line, so everything below moves down, every box spanning that height grows, and the canvas grows; where that height would cut a box in another column, the room goes in at that box's foot. Today's labels fit, so the six SVGs come out byte for byte as the unchanged generators wrote them. Lengthened four times, one at a time, every label of the architecture map fits (90 of 90 in each language). In the seam loop every label fits (76 of 90) except those inside the two witness plots: the axis ticks, the `R` axis label and the two callouts on each plot. In the four-intuitions diagram the titles, subtitles, captions, footers and most card and row labels fit (42 of 65 in English, 44 in Chinese); the labels inside the plots of panels 1, 2 and 4, the panel-3 grid cards and two of its rows, and panel 4's branch boxes do not, because a curve in that panel or in the panel beside it crosses the height where room would go; there `svg_fit.Unfittable` names the label rather than stretching the curve, and the `t=1`/`t=2` tick labels of panel 4 still collide with their neighbours under the diagram's own text-overlap check. Taking those would need room inserted per panel (column) rather than across the picture, or labels placed by hand.
- `tools/publishing/build_chiang_mai_canvas.py` (a one-page PDF worksheet that reproduces a printed template) still raises on overflow. It was left: it needs `reportlab`, which is not installed here, it writes into the shared checkout by an absolute path, and its PDF carries a creation time, so byte identity with the tracked PDF could not be checked.

## Decided here, and why

- **The two-sentence rule: removed at Ren's word** (second round). `one-sentence` warned where one item of `does_not_show` or `not_required` ran past two sentences; it no longer exists, and `RESULT-WORKFLOW.md` says what the fields are for (one boundary to an item; what holds, leading with it) rather than how many sentences they take.
- **History is not rewritten.** About forty record-making scripts of October to 1 November under `_process/research/.../development/` import the removed constants and would fail if rerun. Their records are landed and the scripts are history.

## Left for their owners

- `CANONICAL-MAP.md` and `CANONICAL-MAP.zh.md`, line 62, call the wisdom kernel card a "`<= 1,200`-token summary". That stays true only while the card stays that size. A front is not reworded by this row.
- The `brief_en` and `brief_zh` fields of `wisdom-ir.json` exist to fit that budget; they have no length check of their own and may now be lengthened or retired.
- `_process/RESULT-WORKFLOW.md` still calls a title "a short name": guidance, not a check, and left. "In one or two sentences" and "one sentence each" went with the two-sentence rule.

## What was run

Each test file alone, `python3 -B -m unittest tools.research.tests.<name>`, at loads of 9 to 16: `test_style` 24 tests (also with `-O`), `test_schema2` 16, `test_wisdom_ir` 11, `test_uses_pages` 38, `test_lineage` 16, `test_featured_results` 32, `test_the_map` 35 (13 skipped), `test_map_sheet` 39 (11 skipped); all passed. `research.py lint` before and after, for the table above. Not run: the full suite, the gate, any render, Lean, `test_site`, `test_navigation_pages`. Research tools reach every check, so the full gate is the train's. Second round, each alone at loads of 6 to 16: `test_style` 24, `test_diagram_fit` 6 (new; also with `-O`), `test_systemic_root_causes` 12, `test_gate` 161; all passed; `intuition_diagrams.py --check` and `seam_loop_diagram.py --check` pass against the tracked SVGs; `architecture_map.py --check` fails before and after the change alike, because the tracked `architecture(.zh).svg` predate today's live counts (a render refreshes them).

`_process/RESULT-WORKFLOW.md` is a hash-bound source for some records; its edit (the Limit column removed from the field table, the caps and the ratchet removed from the Checks paragraph) may show as Markdown drift for a record whose reviewed text included those lines, to be read and re-pointed at the landing.
