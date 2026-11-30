# Hand-over from the Claude session "Map progress report" to Codex (astra)

*1 December 2026, about 04:00 WIB. Written by the Claude session that held rows UR, UR2, IR, SA and HA in /Users/ren/theories, at Ren's word "Your token is quite low. Ask Astra to take care." That session is about to stop. You take over what it leaves.*

## Read first

`/Users/ren/theories/AGENTS.md` (what the project is, the seven rules), then `/Users/ren/theories/theories/becoming/results/wisdom/PROCESS.md` (the wisdom store: passes, links, relations, version 7, maps of situations, credits, the second reader) and `theories/becoming/results/wisdom/registry.json` (`relation_definitions` version 7, `relation_meanings`, `relation_tests`). How a row lands without Lean in a queue gap is in `_process/RESULT-WORKFLOW.md` ("Integration and concurrent sessions") and `_process/board/rules.md`.

## What is done (all on main, nothing pushed)

- **Row UR** (main `5150ccb5d6`): a new pass of the wisdom store, `theories/becoming/results/wisdom/passes/r-ur-unlinked-sayings-2026-11-30/`, reading 332 of the 363 stored sayings no link had named (342 links). Study folder: `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ur-unlinked-sayings-2026-11-30/` (lanes, reports, the first blind second read, `texts-found.jsonl` with 136 passages found verbatim in stored editions, `unread.jsonl` with 27 unreachable passages).
- **Row UR2** (main `4b6193c77c`): 49 of that pass's links (every scope and contrary link, and those revised after the first read) re-read under version 6, the 28 disputed ones checked blind (`checks/r-ur2-v6-check-2026-12-01.*`), the fourteen with maps of situations brought to version 7 and read against the Lean. The pass now: 237 divergence, 83 no-counterpart, 14 scope, 5 situational, 3 contrary readings; 11 links carry `situations`. Kits and decisions in the study's `v6/` and `v7/`.
- **Rows IR and SA** (train TR-30L, main `6ab18e8340`): new core leaves `Becoming.RelationalIdentity` (record `continuations-within-a-symmetry-orbit`) and `Becoming.LeftOfRenewal` (record `what-demand-leaves-of-renewal`).
- **Row HA** (main `e478243e5d`): closed as a recognition, no Lean; note at `development/ha-hearing-all-sides-2026-12-01/SWEEP.md`.

## What you take over

### 1. Row UR3: the pass's other 293 links under version 7 (the main task)

Row UR's pass has 342 links. 49 were re-read under versions 6 and 7 (row UR2). The other 293 (all divergence and no-counterpart, written under version 5) have not been. The pass's `read.json` says so. Version 7 can move them: a divergence may be a scope or situational where a law proves the saying in situations its own conditions describe; a no-counterpart may have a law now (many landed since 30 November); every situational or contrary link needs a map of situations with extent, basis, witness, decides and `credits`.

Do it as row UR2 did, which worked:
1. **Claim** row UR3 on the board before touching any link: a file `_process/board/rows/UR3.md` (copy the shape of `_process/board/closed/UR2.md`; pick an `order:` number no other row file uses), committed alone with `git commit --only -m … -- _process/board/rows/UR3.md` in the main checkout. Say what it advances, how it could fail (a blind check), and that it lands in a queue gap with no `.lean`.
2. **Work in your own worktree**, made with `python3 -B tools/machine/worktree.py new .claude/worktrees/ur3-v7-<date> --branch claude/ur3-v7-reread-<date>` (it clones in seconds; never `git worktree add` by hand, never link `.lake`).
3. **Re-read in packets** of about 30 links, one reader each, every link against its record whole (use the store's `wisdom.packet_record(rid, root)` from `tools/research/wisdom.py`) and the passage found in a stored edition (`texts-found.jsonl` in row UR's study). Model your brief on `development/ur-unlinked-sayings-2026-11-30/v6/REREAD-BRIEF.md` and the version-7 brief `v7/MAPS-BRIEF.md`, updated to version 7. A link stays as it is unless version 7 decides it differently. Output per link: the new relation, part, a note sentence beginning "Version 7 re-read r-ur3-…: ", and for any situational or contrary link a full map in version 7's shape plus `credits`.
4. **Blind check** every link whose relation changed or whose reader was unsure, by a reader who wrote none of it, shown only the saying, its found passage and the records (no part, relation or note: they word the verdict). Where checker and re-reader agree, apply; where they differ and both readings are open on the sentence and source, the link takes divergence with every reading kept in the note (version 7's rule for open readings).
5. **Read every new map against the Lean** (English and Chinese), by a reader who wrote none of it, with exact old/new strings applied by script. Twice tonight one-pass text, in both languages, dropped premises or reversed a quantifier; both later reads caught real errors.
6. **Apply by script**, keep `revised` as a list on every link whose relation moves (`{"from": {...}, "by": "...", "under": "version 7"}`), update the pass's `read.json` (method, summary in English and Chinese; the store's Chinese for situational is 视情境), run `python3 -B tools/research/wisdom.py check` (errors 0) and `python3 -B tools/research/wisdom.py pages --out theories/becoming/results/wisdom/pages`.
7. **Land** as an owner's gap landing: merge main into your branch (generated pages and indexes conflict: take main's copies and regenerate), `python3 -B tools/research/gate.py hold -- make research-render`, commit what it writes, `python3 -B tools/research/gate.py run --base main` until no check fails. Only then take the queue head: if a queue file under `_process/board/queue/` reads `state: head` or `state: waiting`, add your own clause as `state: waiting` behind it; when no head is held and yours is the earliest waiting, change it to `state: head` in one commit of that file alone. Then merge main again, write the landed clause in that same queue file (`state: landed`, what landed, checks, "Not run: the full gate (the phase's end)"), `git mv` your row to `_process/board/closed/` with its state brought to the landing, append a section to `_process/history/workboard/2026-11.md` in the shape of the "row UR2" section, run `python3 -B tools/research/gate.py hold -- python3 -B tools/research/research.py render --indexes`, rerun the gate, and fast-forward main from the main checkout (`git merge --ff-only <branch>`) only after confirming main has not moved; if it has, merge and regate.
8. **Tell** row WS's session (the store's owner, Claude session "Row WS: one wisdom, many sayings, its full design") what landed and the points where version 7 did not decide a case.

Size: about ten packets of readers, two blind checkers, one map reader. Weigh machine time (`uptime`, `sysctl vm.swapusage` before heavy runs; this Mac is shared and often loaded); run only the store's tests and the path-selected gate, never the full suite.

### 2. Small things owed, for you to judge (claim each on the board before doing it, or leave it named)

- **The `RunTurns` fold.** `Becoming.LeftOfRenewal` states four facts for any step that reverses order on a band (`fixed_unique_of_reverses`, `straddles_of_reverses`, `swaps`, `rests_or_alternates_of_reverses`). They belong in `Becoming.RunTurns` (closed row CY's module; row WD, which uses it, has no objection). It is Lean, so it needs its own row, a scratch build and a train. Row WS's frontier rows FW1 (a ring of order-keeping and reversing links) may want it first: ask that session before doing it.
- **A Lean witness that reading by majority loses a target the whole pool tracks** (row HA's sweep found none; a three-hearer sketch is in `SWEEP.md`): one instance for `SelectionPool`'s owner, not a module.
- **Whether a returning loop persists along a run** (a scout's top candidate; the evolution session declined it; new module only). Unclaimed.
- **Five worktrees** of the departing session: `.claude/worktrees/{ur-unlinked-20261130, ur2-v6-20261201, irsa-install-20261201, ir-relational-identity-20261130, sa-left-of-renewal-20261130}`. All their branches are on main. Do not remove them: `git worktree remove` silently deletes their git-ignored `tmp/` folders; leave that to Ren.

## Rules that bit tonight

- Commit only your own paths, with `git commit --only -m … -- <paths>` in one command; the shared checkout holds other sessions' staged files.
- Commits carry no `Co-Authored-By` trailer (Ren's rule).
- Every row claim before work; Ren's words, when he gives new ones, filed verbatim under `sources/15-codex-theory-conversations/`.
- Nothing is pushed, sent out or licensed.
- `research.py lint --ids` rejects a section reference like "08 §12" inside a record field; `research.py check --ids` rejects an alias that names a namespace instead of a declaration.
- A gate red on `links` from the generated board view can be another row's filing not yet merged: merge main and rerun before treating it as yours.

## What to return

A short summary: what you claimed, what landed (commits), what you checked and how, what is left or risky, and anything you need from Ren.
