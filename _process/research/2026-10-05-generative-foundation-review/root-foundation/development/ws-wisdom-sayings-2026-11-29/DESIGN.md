# One wisdom, many sayings: a design

*29 November 2026, late. Claude session (the coverage look), at Ren's word: "many different culture, many different writings recorded the same thing, the same logic in different language and different system many times. So if we discover two that both covers this area, we don't want to throw one away. So we need to kind of like keep track of which wisdom has which linguistic or like phrase mapping onto them. Maybe for the Chinese there will be a group, for the English there will be a group, and then we can see how languages maps onto them with a good data structure." Claimed as row WS on the board at his word "Yes, claim and send" (23:31 WIB), with the system axis added at his next message (23:32 WIB) and the design made to fit all languages and all symbols at his word of 23:45 WIB; [his words](../../../../../../sources/15-codex-theory-conversations/2026-11-29-one-wisdom-many-sayings.md). A design: nothing built yet. AI-written.*

## What he asked for, in my words

A wisdom is one pattern: what keeps something going, what a selection cannot see, when excess turns. People have written it down many times, in many languages and systems, mostly without knowing of each other. When two writings say the same thing, both are kept, because their being two is part of what we know. The data needs two views:
- **from a wisdom:** every saying of it, grouped by language and, within a language, by the system of thought it was said in;
- **from a language or a system:** which wisdoms it has words for, and which none.

And, his general principle: "The system itself should fit all languages and all symbols."

## What the repository has now, and why it cannot do this

| Structure | Keyed by | What it holds | Where it falls short |
|---|---|---|---|
| Crosswalk, `atlas/entries/correspondences.json` (1,183 entries) | a source claim | a sense in English, an optional quote, a relation (agreement, scope, divergence, contrary), and targets in chapters and records; 88 entries carry `same_as` links to other entries | no node for the wisdom itself, so "the same thing said twice" exists only as `same_as` links; names in English only; no language field; **the world traditions have no quotes at all** (Greek–Roman 48 entries, Abrahamic 32, other Indian 28, Indigenous–African 12, modern philosophy 62 and the sciences hold 0 quotes) |
| Rosetta, `data/daoli-rosetta.json` (12 invariants) | a wisdom | per invariant, one prose string per paradigm (48 strings, such as "佛家「缘起／无自性」；道家「万物负阴而抱阳」") | several sayings run together in one string, with no source, locator or language, and nothing joins them to the crosswalk |
| Wisdom IR, `data/wisdom-ir.json` (10 atoms) | a kernel slot | Lean anchors, then controlled EN/ZH, then our own 文言简铭 crest | only our coined phrases, not historical sayings |
| Passage maps (RO, ZH) and `sources/chinese-classical-texts/` | a passage | stored, hashed Chinese texts and fragment readings | Chinese only; not joined to the other two |
| `data/law-families.json`, the survey's 73 families | a law | records grouped under a lead and one statement | the natural home for the Tier 1 side, not yet tied to any sayings |

So each piece exists, in three places that do not meet. The design below joins them and adds the two missing things: **a saying kept verbatim with its language**, and **which sayings come from which**.

## The model

Four kinds of node (wisdom, saying, system, term) and two kinds of link.

### Every language and every symbol (the general principle)

Ren, later the same night: "The system itself should fit all languages and all symbols. That's the general principle."

So nothing in the model is fixed to English or Chinese, or to writing at all:

| What | How it is open | Examples |
|---|---|---|
| Language | `lang` is any ISO 639-3 code: living, historical, ancient, constructed and sign languages. `zxx` is for content with no language (formal systems, figures), `und` for undetermined, `mul` for several. Pages compose a BCP 47 tag from `lang` and `script`. | `lzh-Hant`, `san-Deva`, `san-Latn`, `pli-Sinh`, `egy-Egyp`, `akk-Xsux`, `ase` |
| Script | `script` is any ISO 15924 code, required wherever a language is written in several scripts. | `Hant`, `Hans`, `Deva`, `Arab`, `Hebr`, `Tibt`, `Ethi`, `Maya`, `Cans`; `Zmth` mathematical notation, `Zsym` symbols (䷀ ☰), `Zxxx` unwritten, `Sgnw` SignWriting |
| Form | `form` is `text` by default, or `formula`, `figure`, `image`, `audio`, `video`, `gesture`, `oral-record`. A form other than text carries an `asset` (path and sha256) and a description in en and zh. A script not yet in Unicode enters as an image with a transcription. | a hexagram figure, the 太极图, a Lean statement, a recorded oral teaching, a signed teaching |
| Transliteration | `scheme` names it where the text stands in for an original in another script. `transcriptions` give the same words in other scripts. Both are kept apart from `renderings`, which are translations. | IAST, ISO 15919, pinyin, Egyptological, Leiden |
| Formal systems | systems under `formal/` (`formal/lean4`, `formal/math`, `formal/logic`), with `lang: zxx`. A law's Lean statement can stand among its wisdom's sayings with `basis: checked`. It is the one saying that checks; the others are read. | `Closed.not_entails` beside 道可道，非常道 |
| Restricted knowledge | `withheld` is `copyright`, `community-protocol` or `other`. Under community protocol only the fact of a teaching is recorded: no text and no rendering text, ever. | sacred or restricted Indigenous knowledge |
| Names and senses | keyed by any language tag. en and zh are required for now as the operating languages; any other is welcome. | a Sanskrit or Arabic name a tradition gives a wisdom |
| Text itself | Unicode, NFC-normalized, kept exactly as the edition has it (variant characters such as 爲 and 為 stay). Normalization is for matching only. Stored files may be in any encoding. | |
| Ids | ASCII slugs, so tools and file paths work everywhere. Content is in any script. | `s-buddhist-mmk-24-18` |
| Direction and layout | the pages' work, from the tag (`dir`, vertical layout, fonts). The data carries none. | Hebrew and Arabic right to left; vertical Chinese and Mongolian |

The registry of closed lists is open by addition. A language, script or system root not yet listed is a warning, and adding it is one line, so no language or symbol system has to wait for a decision to enter.

### Wisdom (what is said)

| Field | Meaning |
|---|---|
| `id` | `w-…`, stable |
| `name` | `{en, zh}`, controlled wording (Tier 2) |
| `statement` | `{en, zh}`, the pattern in one or two sentences |
| `laws` | records (and through them Lean names) that are its cases, each with a role: `states`, `case`, `part` |
| `standing` | `anchored` (a law states it), `in-part` (laws state parts) or `no-law` (sayings agree, no law yet) |
| `crest` | optional 文言简铭, flagged `coined: true` (Tier 3, ours; never a saying) |

A wisdom is a pattern, and laws are its cases, because one saying such as 物极必反 carries several laws (`where-a-rising-take-ends`, `what-a-rise-draws-from-beyond`, `the-lock-draws-its-readers-out` …). Ids are reused: the ten kernel atoms, the twelve Rosetta invariants and the law families become the first wisdoms, so nothing is renamed.

`no-law` wisdoms are the most useful output for building: a pattern many traditions say and no theorem states.

### Saying (one writing, as written)

| Field | Meaning |
|---|---|
| `id` | `s-<system-root>-…` |
| `text` | verbatim, in the original script |
| `lang` | ISO 639-3: `lzh` Classical Chinese, `cmn`, `san`, `pli`, `grc`, `lat`, `hbo`, `arb`, `eng` … |
| `work`, `locator` | e.g. 《老子》四十; *Nicomachean Ethics* 1106b; Qohelet 3:1 |
| `system` | the frame it was said in, from the closed nested list below |
| `period` | approximate date range |
| `basis` | `stored` (a path in `sources/` and its sha256, flat or inside `source` with an optional `line`), `cited` (the edition and its URL, not stored), `recalled` (AI knowledge, unchecked) or `checked` (a formal statement with its receipt) |
| `withheld` | `copyright` (a modern work under copyright), `community-protocol` (knowledge its community keeps restricted) or `other`: `text` stays empty, and the work and locator still say where it is |
| `renderings` | translations into other languages, each with translator and source, the text carried only where the translation is from before 1929 or openly licensed; **a rendering is never a new saying** |

### System (the frame it was said in)

Ren, later the same evening: "Even within the same language, sometimes there are many systems, paradigms, framings. I think we should also separate them, not just put everything in one language as one word."

A **system** is any frame of thought a saying is made in: a tradition, a school within it, a discipline, a paradigm, or a framing inside one. Systems form a closed, nested list, independent of language:

| Language | Some of the systems written in it |
|---|---|
| `lzh` Classical Chinese | `chinese/confucian/mencian`, `chinese/daoist/laozi`, `chinese/legalist`, `chinese/yijing`, `chinese/medicine/neijing`, `buddhist/madhyamaka` (中论 in Chinese), `chinese/neo-confucian/zhu-xi` |
| `eng` English | `science/evolution/neo-darwinian`, `science/evolution/multilevel`, `science/thermodynamics`, `science/ecology/resilience`, `economics/neoclassical`, `economics/institutional`, `cybernetics/second-order`, `philosophy/process`, `ai-alignment` |
| `san` Sanskrit | `buddhist/madhyamaka`, `indian/vedanta/advaita`, `indian/jain`, `indian/nyaya` |

A saying carries one `lang` and one `system`. Language and system cross both ways: Buddhist thought is written in Pāli, Sanskrit, Chinese and Tibetan, and one language holds many systems that may disagree. In English, a neo-Darwinian framing and a multilevel one say different things about cooperation (row EV17's ground). So every view can be cut by language, by system, or by the pair.

### Term (a word as one system uses it)

A **term** is keyed by language, system and word together, because one word means different things in different systems:
- 理 for 朱熹 is not 理 for 华严;
- 道 for Laozi is not 道 for Mencius;
- "selection" in population genetics is not "selection" in economics;
- "energy" in thermodynamics is not "energy" in everyday talk.

| Field | Meaning |
|---|---|
| `id` | `t-<lang>-<system>-<word>` |
| `word` | in the original script, with a transliteration where useful |
| `sense` | `{en, zh}`, what it means in this system |
| `notions` | the account's notions it maps onto (for example 闭 or 续, the grammar's words; or a kernel predicate), each with a relation (`same`, `narrower`, `wider`, `differs`) |
| `in_sayings` | the sayings that use it |

Two terms of one word in two systems are two nodes, joined by a `same-word` link. So the page for 理 shows where its senses part.

### Link: saying → wisdom (many to many)

| Field | Meaning |
|---|---|
| `saying`, `wisdom` | the two ends |
| `relation` | the crosswalk's closed list: `agreement`, `scope`, `divergence`, `contrary-reading`; and `no-counterpart`, with `wisdom` empty, for a teaching no wisdom on the map holds, so the gap is kept |
| `part` | which part of the saying and which part of the wisdom, where it is only part |
| `note` | what the saying adds, and what the law adds (the crosswalk's `source_adds`, `account_adds`) |
| `read_by`, `checked` | who made the link, and whether a second reader checked it against the text |

*The fields `withheld`, `no-counterpart`, the edition URL and `{work, kind}` were added by row WT in its first emission (29 Nov, 23:40 WIB).*

One saying can link to several wisdoms, and one wisdom to any number of sayings. Divergence and contrary links are kept beside agreement ones, so a wisdom's page shows where traditions differ too.

### Link: saying → saying (where one comes from another)

`derives_from` with a kind: `translation`, `commentary`, `quotation`, `paraphrase`, `school` (taught within one lineage). It names another saying, or a work (`{work, kind}`) where the source is not on file as a saying.

This is what keeps "many cultures said it" honest. Seven sayings that all go back to one text are one discovery, not seven. That is our own law `copied-witnesses-change-nothing`, applied to our own evidence. A wisdom's page therefore reports two counts: sayings, and **independent lines** (groups of sayings joined by `derives_from`). Absence of a `derives_from` link is "no known derivation", not proof of independence. Contact between cultures (the Silk Road, Buddhism reaching China) is recorded as a `school` or `paraphrase` link where it is known.

## The views (generated, never hand-edited)

1. **A wisdom's page:** its laws first, then its sayings grouped by language and, within each language, by system. Each original text stands beside its rendering. Then the count of independent lines, and divergences last.
2. **A language's page:** for `lzh`, `san`, `grc` and so on, split into its systems. For each system, which wisdoms it has sayings for and which it has none for. Where two systems of one language link the same wisdom by different relations (one `agreement`, one `contrary-reading`), the page shows them side by side.
3. **A system's page:** across all the languages it was written in, with its terms (和, 中, 时, 几, 势 for its Chinese systems; *mesotēs*, *kairos*; *pratītyasamutpāda* …), each in its own sense.
4. **A word's page:** every term that shares the word, one per system, with where their senses part.
5. **The matrix:** wisdoms against (language, system) cells, each giving the count of sayings and of independent lines. At a glance it shows:
   - a wisdom said everywhere;
   - a wisdom said only once;
   - a system with words for something no law yet states;
   - a system that is silent where its neighbours in the same language speak.
6. **Two gap lists:** wisdoms with sayings and `no-law` (to build), and laws that no saying matches (to look for, or new).

## Where it lives and how it is checked

- **Data:** `theories/becoming/results/atlas/entries/`, beside the crosswalk:
  - `wisdoms.json`;
  - `sayings/<system-root>.jsonl` and `links/<system-root>.jsonl`, one file per top-level system (`chinese`, `buddhist`, `indian`, `greek`, `abrahamic`, `science` …), so that parallel sessions (rows WT, WD, DT tonight) write to different files;
  - `terms/<lang>.jsonl`;
  - the closed lists live in `registry.json` beside this design until the build moves them into `vocabulary.json`.
- **Rendering:** `tools/research/atlas.py`, like the crosswalk pages.
- **Checks in `research.py check`:**
  - every id resolves;
  - every law is a record;
  - every `lang`, `script` and `system` is well formed, and on the registry or warned as owed;
  - text is NFC; a `stored` text is found verbatim in its file, in whatever encoding it is stored;
  - a form other than text has its asset, and its hash matches;
  - `community-protocol` carries no text and no rendering text;
  - a `stored` saying's text is found in its hashed file;
  - `derives_from` has no cycle;
  - no saying carries `coined: true`. This is Firewall 2's twin for words: a Tier-3 crest never passes as a historical saying.

## Moving what exists, losing nothing

| From | To | How |
|---|---|---|
| 856 crosswalk entries with a quote | sayings plus links | automatic: `quote` becomes `text`, `relation` and `targets` become a link, `lang` comes from the script and the group, to be checked |
| 327 entries from AI knowledge, no quote | links from a `recalled` saying with empty `text` | flagged "text owed"; filling them from real editions is reading work, and the first job for row WT's readers |
| `same_as` (88 entries) | derived | two sayings linked to one wisdom; the field retires after its pairs are checked |
| 48 Rosetta paradigm strings | split into sayings | each phrase in a string becomes its own saying, `recalled`, text owed |
| 10 IR atoms, 12 Rosetta invariants, the law families | wisdoms | ids kept; crests carried as `coined` |
| RO and ZH passage maps | sayings with `basis: stored` | their texts are already hashed in `sources/chinese-classical-texts/` |

The crosswalk pages, the Rosetta page and `WISDOM-KERNEL` then render from one source: each thing said once (Rule 4).

## What it does not do

- It does not decide that a saying means a law. Every link is a reading (Rule 2), labelled with who read it and whether it was checked. The relation types keep scope and divergence visible.
- It does not rank traditions or systems, or count sayings as votes for a wisdom being true. Independent lines say how often a pattern was found, not that it holds.
- It does not translate for us. A rendering names its translator. Our own coined phrases stay in their own tier.

## Decisions taken, and what is left

Ren answered "Yes, claim and send" to a question naming both open choices. Read (a reading, not his words) as taking both as proposed:

1. **The grain of a wisdom:** a pattern, with laws as its cases.
2. **The crosswalk:** moves into this map as its one source, rather than staying beside it.

**Timing** was settled the same way: the shape was sent to rows WT, WD and DT the same hour. Each emits `sayings.jsonl`, `links.jsonl` and, optionally, `terms.jsonl` in its own study folder, and the build imports them. No session writes under `atlas/entries/` before the build lands.

**Left for the build, in order:**
1. The closed lists of `lang` and `system`.
2. The schema and the checks in `research.py check`.
3. The migration of the 856 quoted crosswalk entries, then of the rest marked "text owed".
4. The imports from WT, WD and DT.
5. The generated pages.

## Using it now

Any session can check its folder before the build exists:

```
python3 -I _process/research/2026-10-05-generative-foundation-review/root-foundation/development/ws-wisdom-sayings-2026-11-29/validate_sayings.py <its folder>
```

The folder holds `sayings*.jsonl` or `sayings/*.jsonl`, and likewise for links and terms. Errors break the shape and fail the run. Warnings name what is owed or unlisted.

First run, on row WT's emission as it stood at 29 November, 23:55 WIB: 652 sayings, 348 links and 231 terms in 34 languages and 15 system roots; 0 errors. The warnings were mostly text owed and script owed.

A test folder covered a hexagram figure (`zxx`, `Zsym`), a Lean statement (`formal/lean4`), a signed teaching as video with its asset, a Sanskrit text in IAST with a Devanagari transcription, a teaching under community protocol, and broken lines. It passed the first five, rejected a published rendering under community protocol, and caught each deliberate error.
