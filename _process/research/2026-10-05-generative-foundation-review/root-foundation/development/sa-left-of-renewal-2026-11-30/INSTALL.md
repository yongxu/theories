# Row SA: what the train does with this payload

*AI-written, 30 November 2026. Payload branch `claude/sa-left-of-renewal-20261130`, cut from main at `7b979865b0`. Row SA claimed on main at Ren's word; row WD, owner of `Reversal` and a user of `RunTurns` (closed row CY's module), agreed and asked for the climbing wall.*

## What the row proves

Where the next level is what the level's demand leaves of its renewal (`R x - d x`, nothing else carried), with demand rising strictly and renewal not rising: either demand at nothing takes the whole renewal and every run is at zero after one step, or every start that is not a rest moves at every step for ever, between the same two levels from step `2·R 0` (`Becoming.LeftOfRenewal.collapses_or_never_settles`). Under weakly rising demand the step reverses the order, so `RunTurns.reversing_period_two` gives rest or period two; a rest is a level that with its own demand makes up its renewal, or the collapse zero; at most one. Two walls: reading the level as what it gains, the run climbs to where renewal is exhausted and stays (`ClimbsToExhaustion`); in a two-stock model, conserving, whose level is the take, period three (`ConservedPeriodThree`). Limits: the module header's "What is not shown" and the record draft's `does_not_show`.

## On the branch

- **One new core leaf,** `Becoming/LeftOfRenewal.lean` (sha256 `896517f94ebb7d2ce2a8192396f1d75429a8bd8fbf1cef198e326196857871dc`), `Init` only, importing `Becoming.RunTurns` and `Becoming.ReflexivePrediction`; byte for byte the overlay file of round 3. No stock module changed.
- **Registration:** the import and one index bullet after `RunTurns`'s in `Becoming.lean`; the name in `check_becoming.py`'s `CORE` after `Becoming.RunTurns` (no description added); one row in `becoming/README.md` after `RunTurns`'s; one entry in `theories/becoming/results/data/regions.json` after `Becoming.RunTurns`'s (region `map`, base `general`). `README.zh.md` gets no row.
- **This folder:** this page; `DESIGN.md` (rounds 1 to 3); the `search*.py` whole-number searches, each checking its premises by program; `RECORD-draft.txt`, the new record `what-demand-leaves-of-renewal` with `<INSTALLER>` placeholders, its Chinese one pass and unread by a second reader; `HOME-draft.txt`, one new paragraph after `r-where-a-run-turns` in `02-MAP.md`, with the exact old text; `payload-scratch-build.json`.

**Not on the branch:** no count, no receipt, no record, no chapter edit, no render.

## Checked

- **Scratch build** of the overlay (`payload-scratch-build.json`), rerun after the header fix of the last read, from the main checkout at `dc6b1834ba`, not from this worktree: `unclean: []`, 41 theorems, 56 declarations, empty axiom report. No file under `Becoming/` differs between `7b979865b0` and `dc6b1834ba` (`git diff --stat`), so the build saw the branch's stock modules; the train's core run is the check of record.
- **Import closure** read against `check_becoming.py` on the branch: 83 modules, all in `CORE`, none in `INSTANCES` or `APPLICATIONS`.
- **Independent reads:** one reader read round 1 cold (the reversal was the step's form restated; the strict law under-stated; one wall mislabelled) and re-read round 2 (met but for a few sentences, corrected in round 3). No one has read round 3's edits, the registration lines or the drafts.
- No `lake`, no `check_becoming.py`, no tests, no render, no gate.

## What the train does

1. **The core run** with the leaf registered.
2. **`tools/research/proof_uses.py`** after the core run and before the render, and **`tools/research/shared_laws.py`** before the render.
3. **The counts** the core run gives, wherever the fronts and `lean-architecture.json` state them.
4. **The record:** write `theories/becoming/results/records/what-demand-leaves-of-renewal.json` from `RECORD-draft.txt`, filling `<INSTALLER>` (receipt, sha256s, the full declaration list of the leaf, proof binding in the shape of `where-a-run-turns.json`, `reviewed_at_utc`), after a second reader has read the Chinese fields.
5. **The home:** apply `HOME-draft.txt` to `theories/becoming/chapters/02-MAP.md` (the old text occurs once).
6. **Render, then the gate.** Someone other than this row's author reads the gate's `restated` list.
7. **After landing:** the declaration names go to row WD for its store links (the climbing wall for the contrary readings of 物極必反 and 否极泰来, with the citation limits in the record's correspondence); the coordinator's proposal to move `fixed_unique_of_reverses`, `straddles_of_reverses`, `swaps` and `rests_or_alternates_of_reverses` into `RunTurns`, a closed row's module (row CY's), is to be claimed on the board as a payload of its own; row WD, which uses it, has no objection.
