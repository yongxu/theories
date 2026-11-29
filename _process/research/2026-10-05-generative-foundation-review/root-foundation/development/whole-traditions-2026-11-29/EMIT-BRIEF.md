# Row WT: emit your reading as sayings and links

*29 November 2026, late. Claude session holding row WT. AI-written.*

Ren asked that the map keep **one wisdom with many sayings**. Every saying is kept verbatim, with its language and with the system of thought it was said in, so that two writings of the same pattern are both kept. Read the design first: `/Users/ren/theories/tmp/wisdom-sayings-design-2026-11-29/DESIGN.md`. Your reading is part of the main supply.

Turn your own reading into three files, writing nothing else. Use only what you read; do not search anew. Put them in `/Users/ren/theories/_process/research/2026-10-05-generative-foundation-review/root-foundation/development/whole-traditions-2026-11-29/`:
- `sayings/<your slug>.jsonl`
- `links/<your slug>.jsonl`
- `terms/<your slug>.jsonl`

Your slug is the name of your report file in `reads/`.

## sayings: one JSON object per line

| field | rule |
|---|---|
| `id` | `s-<system root>-<short slug>`, unique, lower-case ASCII with hyphens |
| `text` | verbatim, in the original script, exactly as in the edition you read. Use `""` where you did not read the original (see `basis`), or where it is withheld (see `withheld`). |
| `lang` | ISO 639-3 of `text`'s language: `lzh` Classical Chinese, `cmn`, `san`, `pli`, `grc`, `lat`, `hbo`, `arc`, `arb`, `fas`, `tam`, `pan`, `jpn`, `kor`, `ind`, `jav`, `nah`, `yor`, `ave`, `sux`, `akk`, `egy`, `eng`, `fra`, `deu` … For a work whose original you read only in translation, give the original's language and leave `text` empty. |
| `system` | a nested path, lower-case. Use these roots: `chinese`, `buddhist`, `indian`, `greek`, `roman`, `abrahamic`, `tibetan`, `japanese`, `korean`, `southeast-asian`, `persian`, `near-eastern`, `african`, `indigenous`, `mesoamerican`, `science`. Nest by school or framing, as in `chinese/medicine/neijing`, `greek/medicine/hippocratic`, `indian/jain`, `indian/samkhya`, `buddhist/madhyamaka`, `buddhist/pali/samyutta`, `abrahamic/hebrew-bible/wisdom`, `abrahamic/rabbinic/mishnah`, `abrahamic/christian/thomist`, `abrahamic/islamic/hadith`, `indigenous/haudenosaunee`, `african/yoruba/ifa`, `science/physiology/homeostasis`. Buddhist thought written in Chinese stays under `buddhist/…`, with `lang` `lzh`. |
| `work`, `locator` | as in your report |
| `period` | approximate, for example `"c. 300 BCE–200 CE"` |
| `basis` | `stored` if the text is in `sources/` (then add `path` and `sha256`, the file's sha256 as `PROVENANCE.json` gives it or `shasum -a 256` computes it); `cited` if you read it in a named edition online (then add `edition` and `url`); `recalled` if you did not check it (then `text` is empty and add `"text_owed": true`) |
| `withheld` | `"copyright"` where the original is a modern copyrighted work (a modern speech, book or article): then `text` is empty, and the work, locator and URL carry it. Never paste copyrighted text. Public-domain originals are fine. |
| `renderings` | a list of `{lang, text, translator, source}`. Give `text` only for a translation published before 1929 or under an open licence (SuttaCentral's CC0, for example); otherwise give `translator` and `source` with `text: ""`. **A rendering is never a new saying.** |
| `derives_from` | a list of `{saying, kind}` with `kind` one of `translation`, `commentary`, `quotation`, `paraphrase`, `school`. Use the id of the saying it comes from, if that saying is in your file; otherwise give `{work, kind}` instead of `saying`. This decides which sayings are independent lines, so mark every derivation you know of: a commentary on a root text, a later text quoting an earlier one, or a school's teaching within a lineage. Leave the list empty only when you know of no derivation. |

One teaching in your table may give several sayings: the root verse and its commentary, or two passages from two works. Give each passage you quoted or located as its own saying.

## links: one JSON object per line

`{saying, wisdom, relation, part, note, read_by, checked}`:
- `wisdom` is the record id your report named (for example `consumption-ends-with-feeders`). Where your report named a chapter anchor without a record, use the anchor path instead.
- `relation` is one of `agreement`, `scope`, `divergence`, `contrary-reading`. A teaching your report found to have **no counterpart** gets no link: list it in a line `{"saying": …, "wisdom": null, "relation": "no-counterpart", "note": …}` so the gap is kept.
- `part` says which part of the saying and which part of the law, where it is only part.
- `note` says what the source adds and what the account adds, briefly, as in your report's section D.
- `read_by` is `"WT-<slug> (Codex astra ultra)"`.
- `checked` is `false`; no second reader has checked the link yet.

## terms: optional, one JSON object per line

`{id, word, lang, system, sense, notions}`:
- Give the key words your reading turned on: 理, 和, ṛta, dharma, λόγος, ἁρμονίη, mīzān, ubuntu, ayni and so on, each with its sense *in that system*.
- One word in two systems is two terms.
- `id` is `t-<lang>-<system with slashes as hyphens>-<word in ASCII transliteration>`.
- `notions` is a list of `{notion, relation}`. `notion` is a record id or a grammar word (闭, 续 …); `relation` is `same`, `narrower`, `wider` or `differs`.

## Check before you finish

Every line must parse as JSON. Ids must be unique. Every `stored` saying's `text` must occur verbatim in its file. Every link's `saying` must be an id in your sayings file, and every `wisdom` a file in `theories/becoming/results/records/` (as `<id>.md`) or an anchor path that exists. Run a short Python check and report its result.

Your final answer is at most 150 words: the counts of sayings, links and terms; the counts by `basis`; any `derives_from` across traditions you know of; and anything you could not do.
