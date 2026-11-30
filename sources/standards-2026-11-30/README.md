# Standard tables for every language, every script and every Han variant

Downloaded on 30 November 2026 at 00:16 WIB for [row WS](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ws-wisdom-sayings-2026-11-29/DESIGN.md), at [Ren's word](../15-codex-theory-conversations/2026-11-30-a-database-built-from-the-files.md) ("Yes, download"), so that every language, every script and every Han variant is recognized from the start rather than through a list sessions grow by hand.

| File | What it is | Publisher | Size |
|---|---|---|---|
| `iso-639-3.tab` | every language code: living, historical, ancient, constructed and sign languages (7,928 codes) | SIL International, the ISO 639-3 registration authority | 178,362 bytes |
| `iso15924.txt` | every script code (226), including mathematical notation, symbols and unwritten | the Unicode Consortium, the ISO 15924 registration authority | 14,444 bytes |
| `Unihan_Variants.txt` | the variant pairs between Han characters, from Unicode 18.0.0's `Unihan.zip`; the other seven Unihan files are not kept | the Unicode Consortium | 726,700 bytes |

Every file is bound by its SHA-256 in the [provenance](PROVENANCE.json), with its source URL, its retrieval time, the server's last-modified date and its terms of use. SIL's terms allow free use of the ISO 639-3 tables with attribution; Unicode's data are under the Unicode License and terms of use.

The files are kept byte for byte and never edited. Row WS's validator reads the language and script codes from them, and its word matching joins Han variants from `Unihan_Variants.txt` pair by pair, never by chains: chaining joins 匱 with 饋 through 櫃 and 臺 with 颱 through 台. Glyph variants and direct traditional–simplified pairs join automatically; semantic variants join only where a reader lists them under a term's `variants`.

AI-written.
