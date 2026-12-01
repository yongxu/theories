# One wisdom, many sayings: design v2

*30 November 2026, written between about 00:00 and 00:15 WIB (times from the clock and the transcript). Row WS, written by the focused fork Ren asked for ("maybe you should just fork a version of you that carries on this design, think through with focus"). It replaces v1 (`_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ws-wisdom-sayings-2026-11-29/DESIGN.md`, main `0693dd320`) where they differ, and keeps v1's model. A first draft of v2 put every record in a file of its own. The parent's validator change (main `1ca7c332a`), and row DT citing row WT's sayings instead of copying them, showed that one writer per file is enough; this text says so. Filed in this study folder on row WS's build branch at Ren's "long horizon, elegant outcome, please, finish" (30 November, about 02:12 WIB, filed in `c0a8e77f4`); v1 stands in git history at `0693dd320`. AI-written.*

## The idea in one paragraph

**Every file has one writer, and every view is derived.** A reading pass, meaning one reader going through one tradition, domain or text, is a folder of its own:
- `read.json`, what was read, how, and what was found absent;
- `sayings.jsonl`, `links.jsonl` and `terms.jsonl`, one record per line.

The few curated nodes, the wisdoms and the systems of thought, are one small file each. Nothing is written by two sessions, so any number can add at once without conflicting.

The question Ren asked, "see how languages maps onto them with a good data structure", is answered by a database built from those files. The map's existing SQLite index, `tools/research/atlas_index.py`, gains the wisdom tables. That index is never committed and is rebuilt in seconds. It joins every saying to the records, chapters, dynamics, tests and Lean declarations it reads. Pages (a wisdom's, a language's, a system's, a word's, and the matrix) are written by the integrator's train, not by each writer.

This is not a new mechanism. It is what already works in the repository, made general:
- `theories/becoming/results/records/` holds one JSON file per result, 622 of them;
- `sources/15-*/` holds one Markdown file per filing of Ren's words;
- `atlas_index.py` already builds a disposable SQLite index of the map in `tmp/`, with full-text search;
- since `1ca7c332a`, the validator resolves sayings cited from another row's folder, and makes one id held in two folders an error.

What has not worked is shared files: one crosswalk JSON of 4 MB, one board of 172 KB, counters every filing rewrites. v2 removes them for this work and offers the same principle to the board.

## Where the truth lives, weighed again

Ren: "I feel using a database may be a good idea. Think through it. Maybe your idea is better than mine." His sense is right that the questions need a database. The question is only whether the database is the source or is built from it.

| Option | What it gives | Why not, or why |
|---|---|---|
| SQLite file as the source, committed | constraints at write time, one place | a binary file does not diff or merge: two sessions writing it conflict on the whole file, every review is blind, and one bad write loses history (Rule 5) |
| SQLite as the source, kept outside git | the same | the repository no longer carries the work (Rule 5); a lost file is lost |
| A text dump (`.sql`) committed | diffs | one big file again: every writer rewrites it, the hot-file problem moves there |
| A versioned database (Dolt and the like) | SQL with branches and merges | a new tool every session must run, data stored outside git's text, no plain diff for a reader; for a few thousand rows it buys little |
| **Text in git, one writer per file, with a derived SQLite index** | text a reader can diff; writers commute; history kept; every query and constraint of a database, rebuilt in seconds | the index lags the files until rebuilt: a rebuild is one command, and the train rebuilds it |

So the database is the way to look, and the files are what is kept. Ren's idea and v1's answer meet here: the database exists from the first stage, and nobody ever writes into it.

## The grain: one writer per file, not one record per file

| Grain | Writers commute | Ids unique | Cost |
|---|---|---|---|
| one shared file per system root (v1's plan) | no: appends from two sessions conflict | checked | none to build, but it breaks the first ask of the board design |
| **one writer per file: a folder per reading pass, one file per curated node** | yes | checked across the store by the light check (an error since `1ca7c332a`) | what rows WT and DT already do |
| one record per file | yes | by construction (a clash is one path) | thousands of tiny files, an import step, per-record history nobody reads |

The middle grain is enough, and it is the simplest that is correct. Its unit, the reading pass, is also the unit of provenance: who read, how, when, and what they found absent. A later reader's links to older sayings go in the later reader's own `links.jsonl`, citing the older ids. That is how row DT now cites row WT. So the rule "a reader never edits another reader's file" holds without one file per link.

Two cases want a file each, because they are small, curated and edited over time by an owner, like a board row:
- **a wisdom**, whose cases are added as readers recognize them;
- **a system of thought**, with its name, its own name for itself, its languages, period and branches.

If corrections by later readers to earlier passes' lines turn out to conflict often, that kind moves to one record per file. That is a test below, not a guess.

## The model

v1's model stands: wisdoms, sayings, systems and terms, with links from saying to wisdom and from saying to saying. v2 names the two kinds v1 left implicit (system, read) and gives each kind its place.

| Kind | Where | What it is |
|---|---|---|
| read | `passes/<read-id>/read.json` | a reading pass: reader, date, scope, method (stored, cited, recalled), absent list, summary |
| saying | `passes/<read-id>/sayings.jsonl` | one writing (or recording, figure, formula) as made, in its language and system |
| link | `passes/<read-id>/links.jsonl` | this pass's reading of how a saying (its own or another pass's) bears on a wisdom |
| term | `passes/<read-id>/terms.jsonl` | a word as one system uses it |
| wisdom | `wisdoms/<id>.json` | a pattern, with the laws that are its cases |
| system | `systems/<root>.json` | a system of thought and its branches |

All under `theories/becoming/results/wisdom/`, beside `results/records/`: it is the map's data, not a session's study.

### Reading passes

`read.json` holds:

| Field | Meaning |
|---|---|
| `id` | `r-…` |
| `reader`, `date` | who read (the row and the model or person), and when |
| `scope`, `method` | what was read, and how: stored texts, cited editions, recalled |
| `absent` | what was searched for and not found, as a list |
| `summary` | `{en, zh}` |
| `recheck` | sayings whose exact text must be checked again against the edition: ids, or `{saying, why}`. Row WT will list the seven CJK texts it NFC-normalized before the text rule was settled and cannot re-fetch now (3 ctext block pages, 1 j-soken page, 3 PDFs). Stage 6 works through these lists. |

The crosswalk's 28 groups and row WT's eight tradition readings are the same kind of thing. A reader goes through one domain, finds what bears on the map, and says what it searched for and did not find. The "absent" lists are how gaps stay visible, and they cannot live on any one saying. Every link names its pass, so two readers who read one saying differently keep both readings side by side. Their disagreement is information, as row WT's 86 contrary readings and 73 divergences show.

### The wisdom layer

A wisdom is a pattern. Its laws are its cases, and the laws are the result records already in `results/records/`. Nothing about a law is copied.

| Field | Meaning |
|---|---|
| `cases` | `[{record, role, read}]`, role one of `states` (the record states the pattern), `case` (a special case), `part` (one part of it); `read` names the pass that recognized it |
| `families` | law-family ids from `results/data/law-families.json` |
| `parts` | narrower wisdoms it is made of (物极必反 is made of a rising take ending, a rise drawing from beyond, a lock drawing its readers out …) |
| `standing` | **computed, never typed**: `anchored` if a case `states` it, `in-part` if only cases or parts, `no-law` if none |
| `name`, `statement` | keyed by any language tag; `en` and `zh` required (Tier 2) |
| `crest` | optional 文言简铭, Tier 3, always `coined` |
| `aliases` | ids this wisdom had in the Rosetta, the IR atoms or a row's page |
| `owner`, `checked_by` | the row that keeps the file, and the second reader who checked its cases |

**Who writes wisdoms:** the session that recognizes the pattern owns the file. Tonight that is rows WD and DT for their nine; later, the migration for the Rosetta's twelve invariants and the IR's ten atoms. Another reader who recognizes a further case writes it in its own pass as a link to the wisdom, with role `case`, and the owner folds it into `cases` once a second reader agrees. That a pattern has these cases is a recognition (Rule 2), so the role `states` needs a reader to say why.

### Sayings, as v1 had them, with four changes

1. **`sense`**: `{en, zh}`, an AI-written statement of what the passage says, labelled as such. The crosswalk has one for every entry; v1 had no place for it.
2. **One source shape**: `basis` plus `source: {path, sha256, line}` for stored texts, or `source: {edition, url}` for cited ones. The flat form row WT emits stays valid.
3. **Two more kinds of `derives_from`**:
   - `variant`: another witness of the same text, such as an edition with 爲 for 為;
   - `parallel`: texts that share an ancestor without one coming from the other, such as a Pāli sutta and its Chinese Āgama parallel.

   Both put the two sayings in one independent line. Without them the count of lines would credit one source twice.
4. **`retired: {replaced_by, why}`**: a saying found to be a copy or an error stays on its line, marked. It is never deleted (Rule 5), and the index leaves it out of counts.

**Text is kept as the source has it, character for character.** The rule, settled with the parent session on 30 November:
- **Canonical equivalents count as the same character.** Greek with oxia (U+1F71) and with tonos (U+03AC) is no change, and neither is a precomposed accent against its decomposed form.
- **The CJK compatibility ideographs (U+F900–U+FAFF, U+2F800–U+2FA1F) count as distinct**, although Unicode makes them canonically equivalent to unified ideographs and NFC maps them away. Sources use them for real distinctions: Korean reading-specific duplicates, glyph variants.
- So nothing in the store is ever normalized. The verbatim check and the search compare texts by one function (`canon` in the validator): NFC on everything except the compatibility ideographs, which stay as written.
- A text transformed before this rule, which can no longer be checked against its edition, goes in its pass's `recheck` list.

**A stored file is read through a named decoder.** Many editions are not plain text, so a passage can be in the file without being a byte sequence of it. Row WT found 27 such sayings (30 November, after landing `b142f5769`). So a stored saying's `source` names how it was matched:
- **`decoder`**, one of:
  - `raw` (the file's text, in any encoding);
  - `html` (tags stripped, ruby readings dropped, entities resolved);
  - `tei` (TEI or EpiDoc XML: the text under `<text>`, without header, notes, variant readings or references; `<lb/>`, `<pb/>` and `<cb/>` a space unless `break="no"`);
  - `bilara` (SuttaCentral's segments, in file order);
  - `sefaria` (its versions' verses, in order, markup stripped);
  - `mediawiki` (a Wikisource API response: the wikitext, with templates, references, links, emphasis, indent markup and the `-{…}-` language-converter marks reduced to their text);
  - `plain-dehyphen` (plain text with line-end hyphens rejoined).
- **`match`**, one of:
  - `exact`;
  - `ws-even` (runs of whitespace made one space: line breaks are layout);
  - `ws-free` (whitespace removed: for scripts without word spaces).

The check uses exactly the named decoder and match, so a match stays reproducible. A saying that names none and is found only after decoding gets a warning naming what to record. The test on row WT's list:
- all 27 matched by a named decoder: 13 by `bilara` exactly, 8 by `raw` and 3 by `html` with whitespace evened, and 3 by `mediawiki` exactly, one of them only once the `-{…}-` marks were handled;
- 5 sayings WT had classed as differing in marks matched exactly once decoded, so they are not edition differences;
- the 18 left (13 in marks, 3 in letters, 2 not found) need a reader against the edition.

v1's "NFC-normalized" is withdrawn for `text`.

### Terms: keyed by headword, with surface forms kept

Building the database across all three rows, the parent found the same Qur'anic word entered twice: row WD wrote ٱلْمِيزَانَ (vocalized, with the article, as the verse has it), row WT wrote ميزان (the headword). Counting "one word across systems" needs one rule for this.

- **A term is keyed by its language, its system and its headword.** `word` is the headword, in the form a dictionary of its language lists, under a convention the registry names per language:
  - Arabic without the article, vowel marks optional;
  - Hebrew as the standard lexicon has it;
  - Sanskrit and Pāli by stem, in the script the term declares;
  - Classical Chinese in the character the source edition writes;
  - Greek and Latin as LSJ and the Oxford Latin Dictionary list them.
- **Surface forms stay with the sayings.** `forms` lists the forms the sayings have, each with its saying id. So ميزان carries ٱلْمِيزَانَ from Q 55:7, and nothing a source wrote is changed.
- **"One word" is counted on a match key the index computes, never stored:**
  - Arabic and Hebrew vowel and cantillation marks and tatweel dropped, and the Arabic alef forms (ٱ أ إ آ) taken as ا;
  - Sanskrit and Pāli in IAST, ISO 15919 and Devanagari brought to one transliteration;
  - Han variants, by Unicode's Unihan variant fields, **pair by pair, never by chains**. Chaining over-merges: with semantic variants, the largest chained group joins 匱 ("to lack") with 饋 ("to offer food") through 櫃, and traditional and simplified forms alone join 臺 (terrace) with 颱 (typhoon) through their shared simplified form 台. So:
    - joined automatically: direct glyph variants (`kZVariant`: 說 and 説) and direct traditional–simplified pairs (為 and 为, 臺 and 台);
    - proposed, joined only when a reader confirms: semantic variants (`kSemanticVariant`, `kSpecializedSemanticVariant`). These include 爲 and 為, but also 匱 and 饋, which some classical texts use for each other, so whether they are one word depends on the text. A reader confirms a pair by listing the form under the term's `variants`, and the confirmation is a reading (Rule 2);
  - case folded in Latin, Greek and Cyrillic script.

  So, once a reader confirms 為 as a variant of 爲, the two count as one word across systems, while each saying keeps its own character.
- **Not folded: cognates across languages** (dharma and dhamma; 道 and 도). A reader may relate two terms as `cognate`. That is a reading, not a key.
- **One term per (language, system, headword) in the whole store.** The validator holds term ids unique across passes, as it does sayings' ids. It warns on an Arabic headword that carries the article (الله, where the article is part of the word, excepted).

**Texts in copyright are skipped for now, never dropped.** Ren, 30 November, 01:08 WIB: "alright just skip the copyrighted for now, and note it in repo, let's keep moving wisely". So:
- a passage whose only edition at hand is in copyright is not downloaded or stored;
- it is kept as a saying with `withheld: "copyright"`, its edition and its locator, so the gap stays on the map;
- it is revisited in stage 6. Where a public-domain edition holds the same passage (Bekker's 1831 Aristotle for Ross's text; Hude's or Jones's 1898 Thucydides), that edition becomes a `variant` saying with its text, and the withheld one stays beside it. Where none does, it waits for the work to enter the public domain or for an open licence;
- each pass names its skipped texts in its own tracked study notes, as row WT does in its README.

Everything in v1's "every language and every symbol" section stands: ISO 639-3 languages, ISO 15924 scripts, forms beyond text, transcriptions apart from renderings, formal systems such as Lean as systems of their own, and `community-protocol` for restricted knowledge.

## Ids, duplicates, and "cite, don't copy"

- **Ids** are ASCII slugs with a kind prefix (`w-`, `s-`, `t-`, `r-`), never reused. The light check holds them unique across the whole store; one id in two passes is an error, as the validator already enforces across folders.
- **The same saying under two ids** is the subtler case: one passage entered twice by two readers. The index lists probable duplicates by content key, either the same NFC text hash or the same work and locator. A person resolves each pair:
  - the same text: the later one is retired, `replaced_by` the first;
  - another witness: `variant`;
  - a shared source: `parallel`.
- **Cite, don't copy** is then the habit: a reader who finds a saying already in the store links to its id from its own pass and never writes the passage again. Row DT dropped its 33 copies of row WT's passages tonight and now does exactly this.

## How sessions add to it

- **While reading,** a session writes its pass in its own study folder, as rows WT, DT and WD do now. `validate_sayings.py` checks it, resolving ids cited from other passes (`--with`).
- **To land it,** the pass folder moves into the store: `git mv` of the folder to `theories/becoming/results/wisdom/passes/<read-id>/`, plus `read.json`. Then a pathspec commit of that folder alone. There is no import step and no format change, since a draft line is already a record.
- **A later correction** to another pass's line is a one-line edit of that pass's file, by the owner where it can be, and otherwise by any reader with the reason in the commit. Git merges different lines of one JSONL file without conflict. Only two writers on the same line conflict, and the check after the merge catches it.
- **The light `wisdom` check** reads `theories/becoming/results/wisdom/**` and runs the validator over the store: shape, ids unique across passes, links resolving, stored text verbatim against its sha256, the forms' assets. It takes seconds.

## The index (the database)

The schema tested in `build_db.py` moves into `atlas_index.py`, the map's one index, as its wisdom tables:
- `read`, `wisdom`, `wisdom_case`, `saying`, `link`, `term`, `term_notion`, `system`, `derivation`, `rendering`, `transcription`;
- `saying_text`, the FTS5 trigram table, which matches by substring in every script without word breaks;
- the views `matrix`, `reach`, `gaps`, `word_senses` and `probable_duplicates`;
- independent lines, computed over `derives_from` (translation, commentary, quotation, paraphrase, school, variant, parallel).

Because it is the same index, one query can go from a saying to a wisdom, to its records, to their chapters, to the Lean declarations those records name, and to the tests bound to them. A second database would need joins between two files.

The index is built in `tmp/`, never committed, by `python3 -B tools/research/atlas_index.py`. The JOINS page gains a few wisdom measures (wisdoms with no law, teachings with no counterpart, texts owed, probable duplicates), so the gaps are counted on every train.

## Views

| View | Built from | Written by |
|---|---|---|
| a wisdom's page: its laws, then its sayings by language and, within a language, by system; independent lines; divergences last | the index | the train |
| a language's page, split into its systems; a system's page with its terms; a word's page across systems | the index | the train |
| the matrix: wisdoms against (language, system) | the index | the train |
| the crosswalk, Rosetta and WISDOM-KERNEL pages, once migrated | the index | the train |
| any of these, locally, at any time | the index | anyone, with a command stage 5 adds |

Writers never commit a page. This is the board design's stage 2 (generated pages written once per train), applied here too.

## The gate

Today `strict` reads every path and every added path (`gate.py`: `('**',), added=True, heavy=True`), so any new file sends a commit to the heavy run. Two changes, shared with the board work:
- **A light `wisdom` check**, as above.
- **`strict` skips a store only where nothing it compares is built from that store, except views the train writes.** This holds for `results/wisdom/**`, as it does for the board design's `_process/board/**`.
  - It does not hold for `results/records/`. Strict reads the records directly: they feed the register, the atlas and the record pages, and carry receipt bindings. So a record commit stays heavy.
  - Under `sources/` it holds only for added Markdown files that no record cites. It never holds for `.lean` files, which the Lean catalogue lists wherever they lie.
- **The `wisdom` check also runs when result records change.** Links and cases name record ids, so a retired or renamed record can break a wisdom link. The check reads `results/records/*.json` for their ids and fails on any case or link left pointing at no live record.

One rule covers both designs, stated per store: each store has its own light check, and strict skips the stores it builds nothing from except the train's views.

## Migration, losing nothing

| From | To | Test that could fail |
|---|---|---|
| 1,183 crosswalk entries (`atlas/entries/correspondences.json`) | sayings and links in 28 passes, one per crosswalk group: `quote` → `text`, `sense`, source; `targets` → links with role and `says`; `carried`, `relation`, `agreement_of`, `reading`, `account_adds`, `source_adds`, `absence` kept on the link | a bijection: 1,183 entries, each to exactly one saying; every field of every entry found again in the store |
| the 28 crosswalk groups (`correspondence_groups.json`) | the 28 passes' `read.json` (summary, absent list, scope) | every group's absent list found again, line for line |
| the earlier theory folders the crosswalk reads (`alignment-selection-on-cognition`, `meta-attractor`, `wamotopia` …) | systems under `lineage/<folder>`: the project's own earlier systems of thought, one among the others | none left without a system |
| `same_as` (88 entries) | resolved: the same claim restated becomes `parallel`; the field retires | every pair resolved or listed |
| the 12 Rosetta invariants (`results/data/daoli-rosetta.json`) | wisdoms; their 48 paradigm strings split into sayings (`recalled`, text owed) in one migration pass; classical lines become crests | every character of every string covered by the split, separators aside |
| the 10 IR atoms (`results/data/wisdom-ir.json`) | wisdoms; overlaps with the Rosetta resolved by `aliases` | each atom and invariant reaches one wisdom; every crest stays `coined` |
| the generated CROSSWALK, DAOLI-ROSETTA and WISDOM-KERNEL pages | rendered from the store | the regenerated pages equal today's byte for byte, or a reviewed diff names each change |

The RO and ZH passage maps over `sources/chinese-classical-texts/` come in later as stored sayings, in passes of their own.

## The principle, offered to the board

The board design's stage 1 (rows as files, queue clauses as files, the table as a derived view) is a case of the same principle, at a finer grain. That is better than a second mechanism.

A **record store** is a folder where:
- each file has one writer;
- each kind has one light check;
- nothing is deleted (retiring marks or moves a record);
- every view is derived and never committed by a writer;
- text is normalized only where its kind says so. Verbatim kinds (Ren's words in `sources/`, sayings' `text`) are never normalized.

Whether strict may skip a store is decided per store, as in the gate section above. Fitting the shape does not make a store light.

The grain follows how the records are written:

| Store | Written as | Grain |
|---|---|---|
| `theories/becoming/results/records/` | one result at a time, by its owner | one file per record (fits today) |
| `sources/15-*/` | one filing at a time | one file per record (fits today; only its index is a hot view) |
| `_process/board/rows/`, `queue/` | one row or clause, edited by its owner | one file per record (the board design's stage 1) |
| `theories/becoming/results/wisdom/passes/` | hundreds of records at once, by one reader | one folder per pass, one record per line |
| `theories/becoming/results/wisdom/wisdoms/`, `systems/` | one node, edited by its owner | one file per record |

One small library, `tools/research/stores.py`, would do five things:
- **declare** the stores, each with its kind, grain, owner field, whether strict skips it, how its text is normalized, and the base its relative links resolve from (the board's row files keep their table lines byte for byte, with links relative to `_process/`);
- **load and check** them by kind;
- **list the records a commit changed**;
- **check owners across all stores:** never flag an addition. Where the commit's subject names a row ("Row WT: …", "Claim row DT: …"), flag each existing record it changes whose owner is another row, unless the commit gives a reason. Where the subject names no row (some Codex commits do not), flag a commit that changes existing records of two or more owners. Git cannot tell sessions apart, since every commit is authored by Ren; on 29 November three of 75 board-row commits swept another session's row (`c301d5a52`, `70bb01d5c`, `76a3ffd95`);
- **resolve links per store**, from the declared base.

The board's views need no database. The index can load the board's stores too if a question ever needs them, such as which open rows cite which records.

Who holds the queue's head stays a record: a queue clause with `state: head`, because board rule 6 says "a row here is the claim". Only the gate's machine slots are runtime state, under the shared git directory.

## What would count against v2 (said before any build)

1. **Moving a pass loses or changes something.** After a pass folder moves into the store, the light check or the index finds fewer records, fields or links than the validator found in the draft, or any saying's text differs by a single code point from its draft line.
2. **The record-only commit is not light.** After the gate rule, `gate.py plan` on a commit that only adds a pass folder still selects `strict` or another heavy check.
3. **Corrections collide.** In the first month, corrections by later readers to earlier passes' lines conflict more than twice. Then that kind moves to one record per file.
4. **Duplicates slip through.** A second reader finds the same passage under two ids that the probable-duplicates view did not list.
5. **Migration is not faithful.** The regenerated crosswalk pages differ from today's in a way the review cannot name.
6. **The search misses a script.** A fixed test set across at least ten scripts (Han, kana, Hangul, Devanagari, Tibetan, Arabic, Hebrew, Greek, Thai, Ethiopic) is not all found by the trigram table.
7. **Readers cannot use it.** Ren reads one wisdom's page, 物极必反 for instance, and cannot see how the languages and systems map onto it.

## Decisions

Ren's, one at a time:
1. **Taken, 30 November, 00:13 WIB.** Ren: "Yes, agree" ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-a-database-built-from-the-files.md), filed on main in `d0e69abb8`). **The truth is text in git, each file with one writer; the database is built from it and never written to; pages are written by the train.** This is the answer to his question on the database. The board design takes the same word for the board (agreed with that session, 30 November, 00:05 WIB), so one word covers both.
2. **Taken, 30 November, 00:15 WIB.** Ren: "Yes, download". Downloaded at 00:16 WIB and filed, with `PROVENANCE.json`, in `sources/standards-2026-11-30/` on row WS's build branch. Checked: all 49 languages and 13 scripts the three rows use are in the tables. **Downloading three standard tables** into `sources/` with their provenance and hashes. They are:
   - SIL's ISO 639-3 code table (`iso-639-3.tab`), for every language, living, historical, sign and ancient: 178,362 bytes, 7,928 codes;
   - the Unicode Consortium's ISO 15924 list (`iso15924.txt`), for every script: 14,444 bytes, 226 codes;
   - the variant fields of Unicode's Unihan database (`Unihan.zip`, 8,340,649 bytes; only `Unihan_Variants.txt` is kept, 726,700 bytes, Unicode 18.0.0), so that Han variants can count as one word, under the pairwise rule above.

   Then every code is valid from the first day, and no session grows a hand-made list in a shared file. Downloading a file needs his word.
3. **Pages written only by the batch** were part of decision 1's question, so they are taken with it. Ren's later word (30 November, 01:04 WIB, in the parent session) confirms the reading: "Oh, let's just pick the long horizon. Best choices for the whole wisdom to have is best representation, right? So, and we improve as we learn, and then we make less or not make the same mistakes." The board design's own question, whether its table is committed at all, was settled by that session under his "keep going": not committed, with a batch-committed copy as the fallback.

The coordinator's and integrator's, after his word: who builds stage 1, the gate rule, and which gap the first pass lands in.

**Tools in this folder have one writer.** From 30 November, `validate_sayings.py`, `registry.json` and `build_db.py` are changed only by this fork. The parent stepped back from them (its message of 00:03 WIB).
