I've drafted both records and the home paragraphs from the module as it now stands: 27 theorems, 41 declarations, sha256 `5555ffcfd1be2bd1f8b0a071fcfd94cd65f923267b996a17f71bc4cc55093529`. I re-read the changed parts first; `lpo_of_nat_orbit_extension` is sound. No Lean was run.

**Record ids** (both status `open`, family F01, kind theorem):
1. `a-regulator-carrying-a-model-along-its-orbit-holds-what-it-senses` covers sufficiency, the four walls, the form from step one, the equivalence for a listed regulator, and the two worlds' return from a common start. Its statement is exactly 300 characters.
2. `a-model-as-a-function-of-every-held-regulator-is-an-omniscience-principle` covers the decoder by search, the orbit principle giving LPO and LLPO, the fixed-type results (`Option Nat` states: `Nat` worlds give LPO, `Bool` worlds give LLPO), and the equivalence with the blanket form. Its statement is also exactly 300 characters.

**Files written**, all in `tmp/mp-round3-2026-11-30/lanes/imp2/`:
- `record-draft.json`
- `record-draft-2.json`
- `HOME-draft.txt`
- `records/make_records.py`, the helper that generates both records. It also checks the length caps, that every law and witness declaration is among the references, and that the two records together cover all 41 module declarations.

**References.** Each record pins the module at the hash above and the stock files at their bytes in `W`: InternalModel, RequisiteVariety, Blanket, BlanketCouplings and Recurrence, plus Onward, Change, Likeness and Flow for record 2.

**Dependencies:**
- Record 1: row MP2's `a-held-regulator-runs-by-itself-and-the-world-is-read-off-it`, `requisite-variety-and-the-held-regulator`, `the-markov-blanket-as-a-coupling-structure`.
- Record 2: row MP2's record, `requisite-variety-and-the-held-regulator`, `where-a-run-goes-on` (for `Onward.search`), `lifting-where-branching-is-finite` (for `LLPO.of_lpo`).
- Each id other than row MP2's exists in `W`'s records; row MP2's is among its seven.

**Where the home paragraphs go:** `03-KNOWING.md`, §12 "The reading loop", directly after row MP2's paragraph `#r-a-held-regulator-runs-by-itself-and-the-world-is-read-off-it` and its Reading, before `#r-common-responses-across-question-languages`.
- There are four paragraphs: record 1's Theorem and Reading, then record 2's Theorem and Reading.
- Every backticked Lean name was checked against its record's references.

**Line edit** in row MP2's Reading, which becomes false once this lands. The old string occurs exactly once in `W`'s chapter.
- Old: `The linear, structurally stable statement, robustness and the sufficiency half are not proved; holding is assumed, not achieved by feedback.`
- New: `The linear, structurally stable statement and robustness are not proved; the sufficiency half in the same form, and with it an equivalence for a listed regulator, is [the next paragraph](#r-a-regulator-carrying-a-model-along-its-orbit-holds-what-it-senses); holding is assumed, not achieved by feedback.`

**Crosswalk:** I touched no entry and wrote no `crosswalk-edits.json`. The crosswalk has no Francis–Wonham entry. Nothing that `cx-syscyb-good-regulator` or `cx-pal-constructive-calibrations` says becomes false; they could gain targets later, but that is optional.

**What I was unsure of:**
- **Row MP2's record and module go stale.** Row MP2's record draft has a `does_not_show` item ending "and not its sufficiency half", and its `next_delta` reads "Prove the sufficiency half…". Its module header's "Not proved here. The sufficiency half…" is also out of date. These are row MP2's files, so I left them alone. The batch should narrow them as row MP2 did with four landed records, and could add a docstring pointer in `InternalModel.lean` if its owner agrees.
- **Pinned bytes may differ at landing.** I pinned stock files at their bytes in `W`, which is on branch `claude/mp2-text-fixes-20261130`. `RequisiteVariety.lean` there is `d7e1bb…`, which differs from row MP2's draft pin `abfa0b…`. The batch's re-pointing pass should re-read the pins at the landed bytes.
- **The history line and `validation_scope` overstate the reading of the last revision.** The `validation_scope` claims "a read of the last revision", and history's "read it twice and then its last revision" says the same. That last revision is the `Nat`-world change, and I read it only while drafting these records, not as a separate confirm read.
- **`reviewed_at_utc`** is set to 2026-11-30T10:29:51+00:00.
- **Region:** knowing (03), to be added in `regions.json` by the batch.
- **Optional extra:** a row in 08 §5's calibration table could point at record 2. Nothing there becomes false, so I added none.
