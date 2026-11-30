# Row MP6: records at their whole claims (30 November 2026)

*AI-written. One more round for every lane, asked by the owner of rows MP2 and MP4's records after the lanes were done.*

## What changed

Until today a record's `statement` had to fit 300 characters and its `validation_scope` 600, and statements left out premises to fit. Board row NW lifted every cap on length at Ren's word of 30 November (`_process/RESULT-WORKFLOW.md`: "No check concerns length"). Row MP7 (another session) is bringing row MP's records back to their whole claims. For the records within this row's reach, the owner of rows MP2 and MP4's records asked this row to do the same in the edits it makes anyway:

- **New records** (this row's six drafts) are written at full claim from the start: do not cut them to 300.
- **Landed records this row edits anyway** (six of rows MP2 and MP4's): in the same edit, the statement is written out with every premise of its theorems, checked against the Lean, and its `validation_scope` and `next_delta` are brought to what is now true. A history note. The lane's reader reads the lengthened statement.
- A landed record this row does not edit is not touched just to lengthen it; it goes back to row MP7.

## What "the whole claim" means (rule 1 of `AGENTS.md`)

"A telling of a proof says what is proved and its premises." So, for a `statement`:

- Lead with what holds. Then every premise of every theorem the statement tells: the binders and hypotheses of the Lean statement, in plain words (which objects, which weights, which finiteness or nonemptiness, which decidability, which inequality or equation between parameters). Where two theorems of the record have different premises, say which premise goes with which conclusion.
- Say "exactly when" only where the Lean has an iff, "every" only where the Lean quantifies so, a bound's direction and its constants as the Lean has them.
- No length cap. No padding either: a premise is said once. Readings stay out of the statement (they are in the home paragraph, marked).
- The `laws` and `hypotheses` are read against the Lean too and completed where a premise is missing.

For a `validation_scope`: what was built and read, as it is now true, with no cap. No sentence that says a core run or a receipt binding is still owed when the record's `history` or `proof_bindings` show it done. For this row's own changes, name the receipts in the row's study folder: `payload-scratch-build.json` and `fold-scratch-build.json` (the joint scratch builds of nine core modules, at the payload and with the fold; `unclean` empty, every axiom report empty), `env-audit.log` (generated constants), `payload-mathlib.txt` (the Mathlib-side compiles, warnings as errors, the three standard axioms), and say that the train that lands the row runs the core run and binds the proofs to its receipt.

For a `next_delta`: what is still open after this row, not a step this row or a landed row has done.

## Where things are

- Worktree `W` = `.claude/worktrees/mp6-second-wave-20261130`. The Lean is final and placed there under `experiments/integrated-correction/general-framework/generative-basis/lean/` (the working tree holds the fold of `TreeThreshold.share_le_first_moment`; the payload without it is commit `ddbf78d8de`). The landed records are under `W/theories/becoming/results/records/`.
- Working folder `R` = `tmp/mp-wave2-2026-11-30`; your lane folder is `R/lanes/<lane>/` with `record-draft*.json`, `HOME-draft.txt`, `landed-record-edits.json`, `crosswalk-edits.json`.
- Final figures: `R/assembly/INSTALL.md`, section "Checked".

## Rules

- No Lean change, no build. Write only in your lane folder. Edit no repository file. No git command that changes anything. Do not spawn subagents.
- Never an edit to a `sha256` pin. Every edit to a landed record keeps the format of your lane's `landed-record-edits.json` (an exact `old` value copied from the record in `W`, and the `new` value); where an edit already in that file changes the same field, replace it by one edit, so that each field of a record is edited once.
- English fields only (`statement.en`, and so on); a record's Chinese is the train's pass.
- A reader is never the one who wrote: a statement the implementer lengthens is read by the lane's reader, and a statement the reader lengthens is checked by the implementer.
