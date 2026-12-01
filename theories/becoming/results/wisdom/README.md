# The wisdom store: one wisdom, many sayings

Every saying of a wisdom, in every language and every symbol system, kept beside the laws that are its cases, with its language and its system of thought kept apart. The design is row WS's [DESIGN.md](../../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ws-wisdom-sayings-2026-11-29/DESIGN.md); Ren's words are filed under [sources](../../../../sources/15-codex-theory-conversations/2026-11-29-one-wisdom-many-sayings.md).

## What is here

- **`passes/<read-id>/`**: one reading pass each, written by one reader and by no one else:
  - `read.json`: who read, when, the scope, the method, what was searched for and not found, a summary, and the sayings whose exact text is still to be checked;
  - `sayings.jsonl`: each passage as the source has it, with its language (ISO 639-3), script (ISO 15924), system of thought, work and locator, and how it is held (stored, cited, recalled, or withheld);
  - `links.jsonl`: how each saying bears on a law (agreement, scope, divergence, contrary reading, or no counterpart on the map), with the part and a note;
  - `terms.jsonl`: words as one system uses them, by headword, with their sense.
- **`checks/`**: a second reader's verdicts on sampled links, in a file of its own, under a rule frozen before any link was read ([PLAN.md](../../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ws-wisdom-sayings-2026-11-29/PLAN.md)).
- **`registry.json`**: the closed lists: forms, bases, relations, kinds of derivation, system roots. Languages and scripts come from the standard tables in [`sources/standards-2026-11-30/`](../../../../sources/standards-2026-11-30/README.md).

A wisdom's laws are the result records in [`../records/`](../records/); nothing about a law is copied here.

## How to add to it

1. Read in your own study folder, and write `sayings.jsonl`, `links.jsonl`, `terms.jsonl` and `read.json` there.
2. Check it against the whole store: `python3 -B tools/research/wisdom.py check <your folder>`.
3. To land it, move the folder whole into `passes/<read-id>/` and commit that path alone (`python3 -B tools/research/stores.py commit -F <message> -- <paths>`).
4. Cite a saying another pass already holds; never copy it. A saying or term held in two passes is an error.

## What is derived, never committed by a writer

- **The pages**, one per wisdom with a law: the law first, then its sayings by language and, within a language, by system, the original beside its rendering, independent lines counted, and divergence and contrary readings after agreement and scope. The train writes them with `python3 -B tools/research/wisdom.py pages --out theories/becoming/results/wisdom/pages`.
- **The index**: the map's SQLite index (`python3 -B tools/research/atlas_index.py`, written to `tmp/`) holds the store's tables beside the records, the atlas and the Lean declarations, with search in every script.

AI-written, 30 November 2026.
