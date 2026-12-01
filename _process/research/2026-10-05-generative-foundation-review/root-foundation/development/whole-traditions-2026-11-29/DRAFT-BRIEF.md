# Row WT: draft the record and the home section for your module

*30 November 2026. Claude session holding row WT. AI-written.*

Ren, 30 November: "long horizon, elegant outcome, please, finish". Row WT's six modules go to the integrator's next train on the payload branch `claude/wisdom-domains-20261129`'s model. The batch writes the records and home sections from drafts, so each module needs a draft that tells exactly what its Lean proves.

Your module is final: `tmp/whole-traditions-2026-11-29/lean/all/Becoming/<Name>.lean`, signed by two reads, listed in your lane's `READER.md`. **Do not change the Lean.** Write two files into `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/whole-traditions-2026-11-29/lean/<lane>/`:

## 1. `record-draft.json`

A schema-2 record, in the shape of `tmp/whole-traditions-2026-11-29/record-examples/WD6-record-draft.json` and `WD4-record-draft.json`. Follow the field rules in `_process/RESULT-WORKFLOW.md`, section "Writing a record (schema 2)", and its limits (title ≤ 100 characters; statement ≤ 300 characters, no Lean names). Fields:
- **`id`:** a slug at what is proved, in the style of the existing ids under `theories/becoming/results/records/`. Check that it is not taken.
- **`status`:** `"open"`, as the examples have it; the batch sets it.
- **`family`:** the family of the record your module joins. Look it up in that record's JSON.
- **`laws`:** one item per law, each with its `declarations` (full names, `Becoming.<Module>.<theorem>`).
- **`hypotheses`:** every premise the theorems use.
- **`does_not_show`:** your walls, with `witness` declarations.
- **`dependencies` / `related`:** the existing records whose theorems your module calls by proof term. Say which in `history`.
- **`correspondence`:** the tradition's cases, with their citations from `tmp/whole-traditions-2026-11-29/reads/<slug>.md`. It is a reading, so label it so.
- **`references`:** the module path and every declaration named.
- **`history`:** row WT, and Ren's words filed at `sources/15-codex-theory-conversations/2026-11-29-whole-traditions-onto-the-map.md` and `2026-11-30-long-horizon-elegant-outcome-finish.md`.

Leave out `reviewed_at_utc`, `proof_bindings` and receipts; the batch fills them.

## 2. `HOME-draft.txt`

The entry for the chapter section where the result belongs, in the shape of the `WD*-HOME-draft.txt` examples:
- a comment line naming `<chapter file>#<section anchor>`;
- the table row with `<a id="r-<id>"></a>`, the statement and the declarations;
- at most two "Reading." lines.

Find the home by where the record you join lives: grep `chapters/*.md` for `#r-<that record>`. Lane L1 also drafts the replacement for chapter 06's row "跨多个条件的'分'" (line 438), in the chapter's Chinese, saying what is now proved and that the new law is on the payload branch, without marking it landed.

## Rules

- Say what is proved and its premises. Of the tradition's case, say it is a reading.
- No round numbers, dates or session talk in public fields, as the workflow lists.
- Write only your two files.
- Run no build.
- Your final answer is the record id and one line on each file, at most 80 words.
