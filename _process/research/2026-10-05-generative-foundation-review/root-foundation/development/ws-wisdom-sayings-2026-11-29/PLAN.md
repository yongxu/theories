# One wisdom, many sayings: the staged plan

*30 November 2026, row WS, beside [DESIGN.md](DESIGN.md) (v2). Ren's word to finish ("long horizon, elegant outcome, please, finish", 30 November, about 02:12 WIB) is given; the integrator, now the Claude train session, places each stage in a train. AI-written.*

Each stage says what it advances (AGENTS rule 6), what it builds, the tests said before the build that could make it fail, and what it costs. Each stage helps on its own, and each is undone by reverting its commit.

## Stage 0: the shape and the validator (done)

- **Advances:** sessions can emit readings in one shape for every language and every symbol system, and cite each other's sayings.
- **Built, on main:**
  - `DESIGN.md` (v1), `registry.json` and `validate_sayings.py` (`0693dd320`);
  - the parent's change (`1ca7c332a`): sayings cited from another row's folder are resolved, and one id held in two folders is an error.
- **The rows' passes so far:**
  - row WT: 814 sayings, 399 links, 254 terms, 0 errors, every saying with its script;
  - row DT: 9 sayings and 49 links, citing row WT's sayings instead of copying them, 0 errors;
  - row WD: 117 sayings, 199 links, 7 terms, 0 errors; its two copies of row WT's terms dropped.
- **Landed on main as `f8f4a98a4` (30 November, 01:53 WIB, from the commit stamp):** the v2 validator, at the same path in row WS's study folder, which:
  - holds term ids unique across folders, as sayings already are;
  - takes a term's `word` as its headword, with surface forms under `forms`, and warns on an Arabic headword that carries the article;
  - drops the "not NFC" warnings, since text is verbatim;
  - compares texts up to canonical equivalence with the CJK compatibility ideographs held distinct (`canon`), so a stored 欄 (U+6B04) no longer passes for a saying written 欄 (U+F91D);
  - checks `read.json` where a pass has one, including that every `recheck` id is a saying of that pass;
  - reads stored files through a named decoder (`raw`, `html`, `tei`, `bilara`, `sefaria`, `mediawiki`, `plain-dehyphen`) at a named match (`exact`, `ws-even`, `ws-free`). It warns, naming the decoder to record, when a saying is found only after decoding. On row WT's 50 after-import rechecks this matched 32: all 27 "decoded only", and 5 that WT had classed as differing in marks. The list is `decoder-matches-wt-2026-11-30.json`, beside this plan.

  It gives 0 errors on all three rows, row WT's 43 stored texts passing under the stricter rule. On a deliberate copy it fails with the clash named.

## Where the build stands (30 November 2026, branch `claude/ws-build-20261130`)

Built at Ren's "long horizon, elegant outcome, please, finish", for the train after TR-30N. Focused tests only, no full gate.

- **Stage 1, built:**
  - `tools/research/stores.py`: the record-store convention, the owner check by the row a commit's subject names, and the one-command commit;
  - `tools/research/wisdom.py`: the validator moved here, with a shim at its old path; it checks the whole store, takes languages and scripts from the ISO tables, and accepts a stored source only where git tracks it;
  - the light `wisdom` gate check;
  - strict skipping modifications to the wisdom store;
  - row WT's eight passes moved into the store with their `read.json`, then row DT's pass (`fe63c73be`) and, after TR-30N landed, row WD's (`2496f9f8f`), each at its owner's word;
  - a link's `cases` checked against live records and kept in the index (`f7ce109db`).
- **Stage 1, not yet:**
  - **additions** to the store still reach strict until row NS's stage 3 changes its read set, so test 2 ("a light commit") holds for modifications only;
  - the owner check's replay over 29 November's board sweeps needs row NS's board stores, so test 3 is shared acceptance still to run.
- **Stage 2, built:**
  - the wisdom tables in `atlas_index.py`'s full index, with independent lines and the views (matrix, reach, gaps, word senses);
  - search in every script, which folds Arabic and Hebrew marks and case and matches queries of one or two characters by substring.
- **Stage 2, owed:**
  - the headword match key's IAST, ISO 15919 and Devanagari join;
  - Han variants by direct Unihan pairs;
  - the probable-duplicates view;
  - the JOINS page's wisdom counts;
  - stable line ids. A page now numbers a saying's independent line by its place among all lines, so adding row WD's pass moved a saying on the page Ren read from line 205 to line 320. The id should come from the line's first saying instead.
- **Stage 5, smallest form, built:** one page per wisdom with a law, written by `wisdom.py pages`, which the train runs.

## Stage 1: the store, `stores.py` and the shared gate rule

- **Advances:** tonight's readings land in the repository without loss, any number of sessions can add to them at once, and the board design's stores have a home to declare into. One mechanism instead of two.
- **Builds:**
  1. `tools/research/stores.py`. It declares each store: kind, grain, owner field, whether strict skips it, how its text is normalized (never, for verbatim kinds), and the base its relative links resolve from. It loads and checks the stores by kind, lists the records a commit changed, and runs the owner check across all stores.
  2. The store `theories/becoming/results/wisdom/`:
     - `passes/<read-id>/` with `read.json`, `sayings.jsonl`, `links.jsonl` and `terms.jsonl`;
     - `wisdoms/<id>.json` and `systems/<root>.json`.
  3. The validator moved under `tools/research/`, checking passes in study folders and in the store alike. Its "text not NFC" warning goes, because text is verbatim. It reads result-record ids so that it can fail on links and cases left pointing at no live record.
  4. In `gate.py`:
     - the light `wisdom` check, which reads `results/wisdom/**` and the records' ids;
     - the per-store strict rule: strict skips `results/wisdom/**` (and, when the board lands, `_process/board/**`) and never `results/records/`.
  5. The first passes land: rows WT, DT and WD, each moving its pass folder into the store (`git mv`) with its `read.json`, as a pathspec commit of that folder alone. Each row does its own, or the integrator does all three in one train.
- **Tests that could fail:**
  1. **Nothing lost or changed.** After the move, the store check finds exactly the records, fields and links the validator found in the drafts, and every saying's text is identical code point for code point.
  2. **A light commit.** `gate.py plan` on a commit that only adds a pass folder lists the light checks (`wisdom`, `secrets`, `links`) and nothing heavy. On a commit that changes one result record, strict is still selected.
  3. **The owner check catches the sweeps.** Replayed over 29 November's history:
     - it flags the three commits that swept another session's board row (`c301d5a52`, `70bb01d5c`, `76a3ffd95`);
     - it flags no commit that only added records;
     - it flags no commit whose subject's row owns everything it changed.

     This test runs on the board's split files from the board design, so it is shared acceptance.
  4. **Links per base.** The links check resolves a board row file's links from `_process/` and a pass's from its own folder, and reports a broken link in either.
  5. **Speed.** Checking the store with the three rows in it takes under 5 s at load 60.
  6. **No shared file.** Landing a pass writes nothing outside its own folder.
- **Cost:**
  - about 350 lines of Python with tests (`test_stores.py`), plus the gate rule and its test;
  - one paragraph in `RESULT-WORKFLOW.md` on landing a reading pass;
  - checks: the focused tests, the validator, and `gate.py plan` on sample commits. No full gate.

## Stage 2: the index

- **Advances:** the questions Ren asked can be put directly:
  - how languages and systems map onto each wisdom;
  - where one word's senses part;
  - what was found only once;
  - what no law yet states.
- **Builds:** the wisdom tables (`read` among them), the trigram full-text table and the views (`matrix`, `reach`, `gaps`, `word_senses`, `probable_duplicates`, independent lines) inside `atlas_index.py`, taken from `build_db.py`. The JOINS page also gains four counts:
  - wisdoms with no law;
  - teachings with no counterpart;
  - texts owed;
  - probable duplicates.
- **Tests that could fail:**
  1. **Counts agree.** The index's counts equal the store check's counts, kind by kind.
  2. **One word, many forms.**
     - These count as one word: ميزان and ٱلْمِيزَانَ; a Sanskrit headword in IAST and in Devanagari; 說 and 説 (glyph variants); 為 and 为, and 臺 and 台 (direct traditional–simplified pairs).
     - These do not: 臺 and 颱 (joined only through 台); ميزان and its Persian or Urdu cognates.
     - 爲 and 為, and 匱 and 饋 (semantic variants), count as one only where a reader has listed the pair in the term's `variants`.

     Before the build, on the downloaded Unihan file, this was checked once: the automatic and proposed classes came out as listed, and the chained fold was the over-merge the rule exists to stop.
  3. **Every script.** A fixed set of ten phrases, one each in Han, kana, Hangul, Devanagari, Tibetan, Arabic, Hebrew, Greek, Thai and Ethiopic script, is found by substring.
  4. **Duplicates found.** The probable-duplicates view lists every pair a hand check of fifty random sayings finds.
  5. **Speed.** The build takes under 10 s at load 60 with the three rows landed, and the map index's existing page (JOINS.md) is unchanged except for the added counts.
- **Cost:** about 200 lines moved and adapted from `build_db.py`, plus one test file. Checks: the index's own test, and the render of JOINS.md alone.

## Stage 3: the wisdom layer

- **Advances:** each pattern names its laws once, so the map of wisdom and the theorem stock meet in one place. Ren asked that the 20K theorems be better connected; this is that connection, made by recognition.
- **Builds:**
  - wisdom records for row WD's six domains and row DT's three themes, written by those rows;
  - `cases` checked by a second reader, as the WD scouts did for COVERAGE.md;
  - `standing` computed, never typed.
- **Tests that could fail:**
  1. **No dangling cases.** Every case names a live record.
  2. **States is argued.** No wisdom is marked `anchored` without a case with role `states` that a second reader accepted.
  3. **Laws are not copied.** No wisdom repeats a law's statement in its own words where a record already states it.
- **Cost:** reading work, mostly by the rows that recognized the patterns; little code.

## Stage 4: the migration of the crosswalk, the Rosetta and the IR

- **Advances:** one source for the cross-tradition map in place of three. Rule 4: each thing said once.
- **Builds:**
  - `tools/research/migrate_wisdom.py`;
  - the earlier theory folders as systems under `lineage/`;
  - the Rosetta's and the IR's entries as wisdoms with `aliases`;
  - the crosswalk, Rosetta and WISDOM-KERNEL pages rendered from the store;
  - `correspondences.json`, `daoli-rosetta.json` and the IR's atoms kept, frozen, in `history/` with their hashes.
- **Tests that could fail:**
  1. **Bijection.** 1,183 entries reach exactly 1,183 sayings, and every field of every entry is found again.
  2. **Absent lists.** The 28 groups' absent lists are found again, line for line.
  3. **Paradigm strings.** The 48 Rosetta paradigm strings are covered, character for character, by the sayings split from them.
  4. **Crests stay coined.** No crest becomes a saying.
  5. **Pages unchanged.** The regenerated pages equal today's byte for byte, or a reviewer names each change as formatting alone.
- **Cost:** about 300 lines, and one reader on the round trip. This is the stage most likely to find something the earlier stores held that the design has no field for. If it does, the design gains the field before the migration lands.

## Stage 5: the pages, written by the train

- **Advances:** a person can read the map of wisdom by wisdom, by language, by system and by word, and see the matrix.
- **Builds:**
  - the page generators in `atlas.py`;
  - the train runs them once per batch, with the board design's stage 2 (indexes and pages written only by trains);
  - `atlas.py wisdom-pages --out tmp/…` for anyone, at any time.
- **Tests that could fail:**
  1. **Links hold.** The links check passes on the generated pages.
  2. **Complete.** A wisdom's page lists exactly the links in its folder.
  3. **Readable.** Ren reads one page, 物极必反 for instance, and can see how languages and systems map onto it. If he cannot, the page design changes before more pages are made.
- **Cost:** about 250 lines and one cold read.

## Stage 6, ongoing: texts owed

- **Advances:** sayings stand on verbatim texts, not on recollection.
- **Builds:** reading work by the rows, against stored or cited editions. Downloads of texts follow Ren's rules for each file. Work starts from the store's `recheck` lists: the sayings whose exact text a pass could not check after a transformation, first among them row WT's seven CJK texts. The index lists every open `recheck` entry with its pass and reason.
- **Copyright, revisited** (Ren, 01:08 WIB: "alright just skip the copyrighted for now, and note it in repo, let's keep moving wisely"). The index lists every `withheld: "copyright"` saying with its edition. For each, stage 6 looks for a public-domain edition of the same passage. Where one is found, its text is stored as a `variant` saying beside the withheld one, which stays. A withheld saying is never deleted or replaced by a paraphrase, and the list is read again each time a work enters the public domain.
- **Test that could fail:** every `recheck` entry ends in one of two states. Either the text is confirmed against the edition, code point for code point under `canon`, and the entry closes with the edition named, or the text is corrected from the edition and the old line is kept in git history. An entry closed without one of these fails the light check.
- **Measure, not a pass or fail:**
  - the share of sayings with verbatim text, by tradition;
  - the share of stored texts whose verbatim check passes, which must be all of them.

## The second reader (frozen 30 November 2026, before any link is read)

Ren's word for row WS's finish, as filed in `c0a8e77f4`: a second reader samples the links before the page says "checked".

- **Who reads:** one reader that wrote none of the links (a fresh agent session, given only this rule and the files). It reads each sampled link's saying (its text, or its rendering where the text is withheld or owed), the result record the link names (title, statement, laws, `does_not_show`), and the link itself (relation, part, note).
- **Population:** every link of the three passes as they stand at the cut: rows WT (399), DT (49) and WD (199).
- **Sample, per row:** n = the larger of 25 and a tenth of the row's links, rounded up, capped at the row's total. Links are drawn uniformly without replacement, by Python's `random.Random(20261130)` over the links sorted by (saying, wisdom), one draw per row in the order WT, DT, WD. Every relation the row uses appears at least twice where it has two; a missing one is added by the same generator.
- **Verdict per link:** one of four.
  - `agree`: the reader would give the same relation.
  - `near`: agreement against scope, or divergence against contrary-reading.
  - `disagree`: any other relation, with the reader's own relation and one sentence of reason.
  - `cannot-judge`: the text is owed, withheld, or in a language the reader cannot read with confidence, with the reason.
- **Pass, per row:** of the links judged (all but `cannot-judge`), at least 85% are `agree` or `near`, and at least 60% are `agree`; and `cannot-judge` is at most 20% of the sample.
- **What the page shows:**
  - "checked" only on a link the reader marked `agree`;
  - both readings, side by side, on `near` and `disagree`;
  - "not read by a second reader" on every unsampled link;
  - the row's pass or fail beside its pass.

  Nothing is deleted or rewritten because of a verdict: the link's owner decides what to change, and says so.
- **Where the verdicts go:** their own file, `theories/becoming/results/wisdom/checks/r-ws-second-reader-2026-11-30.jsonl`, with a `read.json` beside it. The reader writes nothing else.

*The rule above, from its heading to here, has sha256 `15d95ba5e6bb4f0a47dce6f0ab3b5cda0661d6649308ce1fb3b7e51a1f4ff941`. It is not edited after the reader starts; a change is a new rule with a new hash, said before reading.*

## The page Ren reads (frozen with the rule above)

The finish line is test 7: Ren reads one wisdom, with its sayings across languages, on its generated page. The wisdom is the result record with the most independent lines among all its links, any relation. On the three passes at 30 November, 02:19 WIB (clock) that is `evaluative-independence-universal`: 34 independent lines, 12 languages, 48 links, most of them divergences and contrary readings. That makes it the hardest test of the page's design, since disagreement must be as legible as agreement. Counted by agreement and scope alone, the first is `self-concern-through-dependence` (9 lines, 3 languages); it is the second page, if Ren wants one.

**Result: test 7 passed.** Ren read the page, every link of it read twice (12 checked, 30 with both readings, 6 not judgeable), and answered at 03:05 WIB on 30 November: "Yes, I can see it" ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-yes-i-can-see-it.md)). This shows that the page is legible to its first reader. Whether each link is right is carried by the second reader's verdicts and the owners' revisions, not by this test.

## The page Ren reads, read whole (frozen 30 November 2026, before any of its unsampled links is read)

The random sample above reached 6 of the 48 links on the page Ren reads (`evaluative-independence-universal`), so most of that page would say "not read by a second reader". So every one of its links not already in the sample is read too:

- **Who and how:** the same second reader, blind. The packet carries the saying and the law, without the link's relation, part or note. The reader gives its own relation, or says why it cannot judge.
- **Verdicts:** computed afterwards by the rule's definitions (`agree`, `near`, `disagree`, `cannot-judge`), written to the same verdict file with `"targeted": true`.
- **What it does not change:** each row's pass or fail stays computed on the random sample alone, because a targeted read is not a sample. The page shows each targeted verdict as it shows a sampled one.

*The rule above, from its heading to here, has sha256 `edb2f15a71661ecafe3dbe4efad04dfed10c9e6a4bfbac9af281836f46c65f9f`.*

## The second reader, round 2 (frozen 30 November 2026, before any link of round 2 is read)

Round 1's verdicts were shown to the passes' owners, who revised their links with them in view, and the store's relations were then defined (`registry.json`, `relation_meanings` and `relation_tests`, at `2fabada68`). Round 2 asks whether, under the definitions, a reader who has seen neither the links nor round 1 gives the relations the owners give.

- **Who reads:** one reader that wrote none of the links and has seen neither round 1's packets and verdicts nor the owners' revisions. It is a fresh agent session, given only this rule, the definitions and the packets. For each sampled link it reads:
  - the saying: its text, its text at the citation, or its rendering;
  - the law the link names: a result record's title, statement, laws and `does_not_show`; for a link to a wisdom node, the records under `cases`; for one of row DT's themes, the law's paragraph on row DT's page, without its closing sentence about a saying.

  It does not read the link's relation, part or note.
- **Population:** a pass enters round 2 when its owner says it has been re-read under the definitions. Its population is every link of the pass as it stands at that commit, which the round's `read.json` names.
- **Sample, per pass:** n = the larger of 25 and a tenth of the pass's links, rounded up, capped at its total. Links are drawn uniformly without replacement, over the links sorted by (saying, wisdom), by Python's `random.Random` seeded with the integer of the first 8 bytes of sha256 of `r-ws-round-2|` followed by the pass id. Each pass's draw stands alone, so no pass's sample depends on another's or on the order in which passes become ready. Every relation the pass uses appears at least twice where it has two; a missing one is added by the same generator.
- **The reader's answer, per link:** its relation, or `cannot-judge` with the reason; the step of `relation_tests` that decided it; and one sentence of reason.
- **Verdict and pass:** as in round 1. A verdict is `agree`, `near` (agreement against scope, or divergence against contrary-reading), `disagree` or `cannot-judge`. A pass passes when, of the links judged, at least 85% are `agree` or `near` and at least 60% are `agree`, and `cannot-judge` is at most 20% of the sample.
- **Where the verdicts go:** `theories/becoming/results/wisdom/checks/r-ws-second-reader-round-2-2026-11-30.jsonl`, each line with `"round": 2`, and a `read.json` beside it. Where a link was read in both rounds, the page shows round 2's verdict. The reader writes nothing else.

*The rule above, from its heading to here, has sha256 `08a5641912630cab3ed8e988ee1058cea34bee93848b47a5d42efb3f3d5525cc`. It is not edited after the reader starts; a change is a new rule with a new hash, said before reading.*

## The second reader, round 3 (frozen 30 November 2026, before any link of round 3 is read)

After round 2, version 2 of the relation definitions was written (`registry.json`, at `1bcab0b36`), and rows DT and WD re-read their passes under it (`12e6b02e4`; row WD's `0c9b59b3c`, merged at `008aa7047`). Each owner took the round-1 and round-2 readers' relations on the links those readers drew. Round 3 therefore reads only what no second reader has judged.

- **Who reads:** a third reader. It wrote none of the links and has seen none of rounds 1 and 2, nor the owners' revisions: a fresh agent session, given only this rule, version 2 of the definitions and the packets.
- **Population, per pass:** every link of the pass at the commit above that no second reader has judged against the law it names now. A link's law is the set of records under its `cases`, or else its `wisdom` where that is a record or a row DT theme; a no-counterpart link names no law. A link is judged when a verdict of round 1 or 2 judged its saying against the same law, in the pass as it stood when read. A no-counterpart link is judged when a reader also found no law. `second_reader_round3.py` computes this from the tracked checks and the commits each round read: row DT, 5 of 22 links; row WD, 155 of 198.
- **Sample, per pass:** as in round 2, over the population: n = the larger of 25 and a tenth, rounded up, capped at the population. Links are drawn by Python's `random.Random`, seeded with the integer of the first 8 bytes of sha256 of `r-ws-round-3|` followed by the pass id, over the population sorted by (saying, wisdom). Every relation the population uses appears at least twice where it has two.
- **The packet:** the saying, and the law. Where a link names `cases`, the law is their records, and a row DT theme's paragraph is shown only as the wisdom node's context. Where a row DT theme link names no case, the law is the theme's paragraph without its closing sentence about a saying. Where a link names no law, the packet says so, and the reader searches the stock. It never shows the link's relation, part or note.
- **The reader's answer, per link:** its relation, or `cannot-judge` with the reason; the step that decided it; `other_law`, when step 1 finds that the law named is not the one the saying speaks to, or finds a law for a link that names none; and one sentence of reason. Where it gives `other_law`, its relation is judged from step 2 against that law.
- **Verdict:** `agree`, `near` (agreement against scope, or divergence against contrary-reading), `disagree`, or `cannot-judge`, as before. One addition: a link whose named law the reader finds wrong, or a no-counterpart link for which it finds a law, is `disagree` whatever the relation, since the link names the wrong law.
- **Pass:** as before. Of the links judged, at least 85% are `agree` or `near` and at least 60% are `agree`, and `cannot-judge` is at most 20% of the sample. A pass whose sample is smaller than 25 says so beside its result.
- **Where the verdicts go:** `theories/becoming/results/wisdom/checks/r-ws-second-reader-round-3-2026-11-30.jsonl`, each line with `"round": 3`, and a `read.json` beside it. The reader writes nothing else.

*The rule above, from its heading to here, has sha256 `6a5385bf6689762358e6d30690067fb1c98feccacd17e812f687e0a26db1e7eb`. It is not edited after the reader starts; a change is a new rule with a new hash, said before reading.*

## The second reader, round 4 (frozen 30 November 2026, before any link of round 4 is read)

After round 3, version 3 of the relation definitions was written and amended (`registry.json` at `fafac2af1`): a saying may bear on several laws; a practice described is a case and one demanded a remainder; a notion no law defines is a remainder; can- and must-claims against proved cases; no counterpart only after a search in the map's own words; a saying judged against each case record under its premises, never against a node's wording. Rows WD, DT and WAY re-read their passes under it, and row WD added a pass of contrary sayings, all landed on main at `bd000b9ace`. Round 4 reads what no second reader has read as it now stands.

- **Who reads:** a fourth reader. It wrote none of the links and has seen none of rounds 1 to 3, nor the owners' revisions, nor the writers' own second reads: a fresh agent session, given only this rule, version 3 of the definitions and the packets.
- **Population, per pass:** every link of the pass at `bd000b9ace` whose present relation no second reader has given against its present law. A verdict of rounds 1 to 3 is a reading of the saying, the law the link named when read (or the `other_law` the reader gave instead), and the reader's relation. A reader's no-counterpart with no other law is a reading of the saying with no law. A link is read when one such reading matches its present law and relation; a link whose relation its owner changed after a read is unread. Laws are compared by record id. `second_reader_round4.py` computes this from the tracked checks and the commits each round read: row DT 10 of 22, row WD 143 of 207, row WD's contrary sayings 14 of 14, row WAY's THEWAY.md 21 of 21.
- **Sample, per pass:** as in round 3, over the population. n = the larger of 25 and a tenth, rounded up, capped at the population. The seed is the integer of the first 8 bytes of sha256 of `r-ws-round-4|` followed by the pass id, and the draw runs over the population sorted by (saying, wisdom). Every relation the population uses appears at least twice where it has two.
- **The packet, the reader's answer, the verdict and the pass:** as in round 3's rule, under version 3 of the definitions. Where a link names cases, the law is their records, each under its own premises, and a wisdom node's wording is shown only as context. A link whose named law the reader finds wrong, or a no-counterpart link for which it finds a law, is `disagree`.
- **Where the verdicts go:** `theories/becoming/results/wisdom/checks/r-ws-second-reader-round-4-2026-11-30.jsonl`, each line with `"round": 4`, and a `read.json` beside it. The reader writes nothing else.

*The rule above, from its heading to here, has sha256 `10071112a90e62d9a04b61f9bec9cd7b4598f16dcf652109a53d63a9f11e6c5d`. It is not edited after the reader starts; a change is a new rule with a new hash, said before reading.*

## The second reader, round 5 (frozen 30 November 2026, before any link of round 5 is read)

Row WD took round 4's verdicts on its passes (`5720e9046`, merged at `02ea9464f`) and asked for a fresh sample of what is still unread in its main pass.

- **As round 4's rule, except:** the pass is row WD's main pass at `d71192c2a8`, alone. Its population is every link whose present relation no second reader of rounds 1 to 4 has given against its present law: 114 of 207. The seed is the first 8 bytes of sha256 of `r-ws-round-5|` followed by the pass id. The reader is a fifth, new to the links, to rounds 1 to 4 and to the owners' revisions, under version 3 of the definitions at `fafac2af1`. `second_reader_round5.py` computes the population and the draw.
- **Where the verdicts go:** `theories/becoming/results/wisdom/checks/r-ws-second-reader-round-5-2026-11-30.jsonl`, each line with `"round": 5`, and a `read.json` beside it.

*The rule above, from its heading to here, has sha256 `42522ebb24ce0e93302c8c20c7fbd8088e56286e94d1bc7925466a7975609aff`. It is not edited after the reader starts; a change is a new rule with a new hash, said before reading.*

## The second reader, round 6 (frozen 30 November 2026, before any link of round 6 is read)

After round 5, version 4 of the relation definitions was written (row WD's entailment test) and its wording settled after a check by a reader who wrote neither and had seen no verdicts (`registry.json` at `5d93a0c80`). Row WD re-read its main pass whole under version 4 (`c00ae0864`, merged at `c3b1a66ec`). At Ren's word, round 6 runs now rather than waiting for a date ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-dont-wait-merge-when-right.md)).

- **Who reads:** a sixth reader. It wrote none of the links and has seen none of rounds 1 to 5, the owners' revisions or the wording check. It is a fresh agent session, which row WD's session starts because this session's own capacity for such readers is spent until 5 December. It is given only this rule, version 4 of the definitions and the packets. The packets, the verdicts and their computation are row WS's.
- **Population, at `a43da51c0a`:**
  - row WD's main pass: every link, since no reader has read any under version 4 (207);
  - row DT's pass: the links whose present relation no second reader of rounds 1 to 5 has given against their present law (2: Mādhava contrary to evaluative-independence-universal, and Zhu Xi to where-a-run-turns).
- **Sample, per pass:** as in round 4's rule, with the seed taken from `r-ws-round-6|` followed by the pass id. `second_reader_round6.py` computes the population and the draw.
- **Packet, answer, verdict and pass:** as in round 3's and round 4's rules, under version 4. Each verdict line also carries the link's `cases`, naming the law it judged.
- **Where the verdicts go:** `theories/becoming/results/wisdom/checks/r-ws-second-reader-round-6-2026-11-30.jsonl`, each line with `"round": 6`, and a `read.json` beside it.

*The rule above, from its heading to here, has sha256 `60fa81f984eb3b4d5ebff9dee7a5dcc309e05cfc20bce14bd7da58a67fbcdcf9`. It is not edited after the reader starts; a change is a new rule with a new hash, said before reading.*

## The second reader, round 7 (frozen 30 November 2026, before any link of round 7 is read)

After round 6, version 5 of the relation definitions was written from row WD's four points and three checks by readers who wrote none of it (`registry.json` at `55565f1e6`). Row WD re-read its passes under it (`5402e5353`, merged at `b7ef18322`).

- **Who reads:** a seventh reader, new to the links, to rounds 1 to 6, to the owners' revisions and to the wording checks. It is a fresh agent session that row WD's session starts, given only this rule, version 5 of the definitions and the packets. The packets, the keys and the verdicts are row WS's.
- **Population, at `f8cb1b0c4c`:**
  - row WD's main pass and its pass of contrary sayings, every link, since no reader has read either under version 5;
  - from row DT's pass, the one link whose last reading was not blind, named here only by its saying and law: `s-indian-madhava-enjoyment` against `evaluative-independence-universal`.
- **Sample, per pass:** as in round 4's rule, with the seed taken from `r-ws-round-7|` followed by the pass id. `second_reader_round7.py` computes the population and the draw.
- **Packet, answer, verdict and pass:** as in rounds 3 and 4, under version 5. Each verdict line carries the link's `cases`.
- **What this rule's text says of the links:** no relation of any link. A rule names its population by pass, saying and law only.
- **Where the verdicts go:** `theories/becoming/results/wisdom/checks/r-ws-second-reader-round-7-2026-11-30.jsonl`, each line with `"round": 7`, and a `read.json` beside it.

*The rule above, from its heading to here, has sha256 `611c34adff323e8d186756f9e1a3b710377ae7963175c35af5a388a5dc40c5d8`. It is not edited after the reader starts; a change is a new rule with a new hash, said before reading.*

## The night's lessons, kept as checks

Ren, 30 November, 01:04 WIB: "Oh, let's just pick the long horizon. Best choices for the whole wisdom to have is best representation, right? So, and we improve as we learn, and then we make less or not make the same mistakes." A lesson kept only in prose is met by the next session too late. So each lesson of 29–30 November has a check or a tool that enforces it:

| Lesson | Enforced by | Stage |
|---|---|---|
| Read the stock by meaning before calling a domain absent; a list of what is "absent" that searches by name goes stale | the index's `gaps` view says what is absent from what was read, by the records' text; a crosswalk or pass `absent` entry that names a record the index finds is flagged stale | 2, 4 |
| Keep text exactly as the source has it; NFC changes CJK compatibility ideographs | `canon()` in every verbatim check and search; no store normalizes a verbatim kind; a pass's text that differs from its stored edition under `canon` fails the light check | 0 (staged), 1 |
| Cite, don't copy | a saying or term id in two passes is an error; the `probable_duplicates` view lists the same passage under two ids | 0 (staged), 1, 2 |
| Han variants by pairs, never by chains | the match key joins only direct pairs; the test of `臺/颱` and `匱/饋` is in stage 2's acceptance | 2 |
| Stage and commit in one command; a commit swept another session's files three times | `stores.py commit <paths>`, a single command that checks the diff touches only the named store's files and the caller's owner, then runs `git commit --only -- <paths>` with an argument list (so no shell splits paths); the owner check flags any sweep | 1 |
| A render counts untracked files, other sessions' drafts included | the index, the pages and the board design's scoped render read tracked files only (`git ls-files`); a local preview may add untracked files by a flag and says so on the page | 1, 2, 5 |
| zsh does not split an unquoted path list | every tool takes paths as an argument list; kits do not build path strings for a shell | 1 |
| A stored edition is often TEI, JSON or segments, not plain text; a byte search misses true matches and an unnamed decoder makes a match unrepeatable | the verbatim check reads through the decoder and match named on the saying; a match found otherwise warns until named | 0 (staged), 1 |
| An edition can carry look-alike letters from another script. Row WT's Khomiakov saying has Latin p and y inside five Cyrillic words (пастыpь, могyт …), and the stored Wikisource page has them too, so they are the edition's, probably from an old scan | a mixed-script check: a word of one script containing a letter of another warns. The text stays verbatim; a reader records the flaw on the saying (`note`, with the corrected reading beside it), never correcting the text silently | 1 |
| Times from the clock, not from memory (this design's first headers and dates were from about twenty minutes to an hour later than the clock) | `read.json`'s `date` and a filing's times are written by the tool from the clock and the transcript's stamps, never typed | 1, and the filing script |
| Ren's words from the transcript, never retyped | the filing script builds a `sources/` file from the session transcript, asserting each quotation and stamping its time | 1 |

A lesson found later joins this table with its check. The table is not closed.

## Order and dependencies

- Stage 1 comes first, and the board design's stores declare into its `stores.py` once it lands, as agreed with that session (30 November, 00:05 WIB). The coordinator decides the order.
- Stage 2 needs stage 1.
- Stage 3 can run beside stage 2.
- Stage 4 needs stages 1 and 2.
- Stage 5 needs stages 2 and 4, and the board design's stage 2.
- The gate rule in stage 1 is the board design's stage 3 as well, stated per store. It is built once, in stage 1, with the board lane's tests in its acceptance.

## Decisions before the build

1. **Ren, one word for both designs (taken: "Yes, agree", 30 November, 00:13 WIB):** the truth is text in git, each file with one writer; the database is built from it and never written to; pages are written by the train.
2. **Ren (taken: "Yes, download", 30 November, 00:15 WIB):** the download of three standard tables: ISO 639-3 (SIL), ISO 15924 (Unicode), and Unihan's variant fields (Unicode). Downloaded, hashed and filed in `sources/standards-2026-11-30/`.
3. **Ren, the board design's own question:** whether the board's table is committed at all.
4. **The coordinator and the integrator:** who builds stage 1, the shared gate rule, and the gap for the first pass.
