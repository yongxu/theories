# Row AM: hand-over for the train

*Landed by its owner on 30 November 2026, in a gap, under Ren's word on faster landings; this page was written for a train and is kept as written.*

Branch `claude/amounts-in-a-unit-20261130`, cut from main at `7d12c5574e`. Docs only: no `.lean`, no core run owed by this branch.

## What it changes

Sources, by hand:
- `theories/becoming/chapters/01-ROOT.md`: the theorem at `#r-amounts-by-unit-matchings` retitled; two paragraphs added at the end of §8.6.
- `theories/becoming/chapters/08-METHOD.md`: one sentence in §9.
- `theories/becoming/chapters/07-SIGNIFICANCE.md`, `theories/becoming/review/LOGIC.md`: one sentence each.
- Records `amounts-by-unit-matchings.json` (title en and zh, one history entry) and `widening-as-what-every-positive-weighting-ranks.json` (one law text, en and zh).
- `theories/becoming/results/atlas/entries/correspondences.json`: four `says` and two `reading` texts.
- `theories/becoming/results/data/regions.json`: one note.
- Record `what-would-give-c.json` re-pointed to 08 by `repoint.py`, with its line in `_process/architecture/rebinds.jsonl`.
- The board row AM, one new `sources/` file, and this study folder.

Generated, by one render on the branch: `RESULTS.md`, the theory graph and its data, the atlas data and map, two crosswalk pages, two record pages, the three directory indexes, the generated manifest.

## What the train does

1. Merge. On a conflict in a generated file, take main's copy and render again; do not merge a generated file by hand. Conflicts are possible in 01 §8.6, 08 §9 and `correspondences.json` if another payload edits the same lines.
2. If 08, 01 or 07 changed again in the merge, `research.py check` may report source drift on records that cite them; re-point after rereading, as `repoint.py` says.
3. Render once, as for the batch.

## Checks run on the branch (30 November)

- `research.py check`: no error, no source drift, no stale index.
- `research.py links`: none broken.
- Sixteen focused test modules, 563 tests, all passing: `test_front_consistency test_featured_results test_chinese_fronts test_navigation_pages test_atlas test_links test_site test_schema2 test_spine test_shared_laws test_mirror test_index_render test_indexes test_scoped_drift test_registry test_history_notes`.
- The full gate and the full test suite were deliberately not run.

## Owed outside this branch

- Lean comments that still say "second sort": `UnitMatchings.lean` (head, twice), `Weightings.lean` (the docstring of `grammar_widens_iff_every_positive`), `ModelStatements.lean`, `Becoming.lean` (the line for `Becoming.UnitMatchings`), and the Lean package's `README.md` and `README.zh.md` rows for `UnitMatchings`. Offered to row NP; the wording to use is in `TELLING.md`.
- The decision register: whether the reading labelled `[new]` in 01 §8.6 takes a number.
