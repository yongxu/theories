# No shared writes: claims, filings and small landings without one hot file

*AI-written design note (Claude Opus), first written 29 November 2026 at 23:50 WIB, revised on 30 November at 00:20 WIB. Brief: from the session that wrote board rule 10 (`d1d55c053` on `claude/wait-on-use-20261129`). Ren agreed to the shared principle on 30 November at 00:13 WIB ("Yes, agree", given in row WS's session; [his words here](../../../../../sources/15-codex-theory-conversations/2026-11-30-the-board-as-record-stores.md)): truth is text files in git, each with one writer, the database is built from them and never written to, and pages are written only by the integrator's batch. Here he then said "Or you can just keep going." This note is a design: nothing is built. Building waits on row NS's claim, the Codex coordinator's order, and row WS's stage 1.*

## The question

Ren, 29 November: some holds "should not block other sessions from advancing". He then asked whether one more branch would solve this. This note answers the remaining part rule 10 does not cover: the shared files every session writes on `main`. These are the board, and the generated pages over `sources/` and the studies that every filing re-renders.

## What the repository shows today (measured read-only, 29 Nov)

- **The board is one file written by everyone.** `_process/BECOMING-WORKBOARD.md` is 172 KB in 105 lines. The Queue bullet is one line of 104 KB, with about 410 clauses. Today 86 non-merge commits touched the board: 76 edited open-claim rows, 11 the Queue line, 2 the rules and 1 Now. 67 of them were board-only commits.
- **Sweeps happen.** Of the 75 commits that edited rows, 5 changed two rows. Three of those carried another session's uncommitted row: `c301d5a52` (WT carried WD), `70bb01d5c` (AU carried DT) and `76a3ffd95` (SY carried NP). The other two were one owner's two rows. While this note was written, the shared checkout held an uncommitted WD row edit, which would block any fast-forward that touches the board.
- **A filing changes the same lines as every other filing.** In `dbdf4cc55`, filing one source file changed four things: the file count in `DIRECTIVE-INDEX.md` (464→465), its kind tally, one inserted row, and the group count in `sources/README.md` (445→446). It also changed two digest lines in `generated-manifest.json`. Today 12 commits rewrote each index page and 26 rewrote the manifest. What filings add commutes, since each adds one new file. What they write does not.
- **The slow part is not the indexes.** The full render took 17+ minutes at load around 30 (figure from the brief). The six pages of `indexes.render()` alone took 3.2 s at load around 30 and 11 s at load around 60. Inside that, the inventory took 0.3–0.6 s, `sources_readme` 0.1 s and `directive_index` 0.2 s (scripts in [`measure/`](measure/), nothing written).
- **The render lock does not span checkouts.** `render_lock` takes `git rev-parse --git-path research-navigation.lock`, which is per worktree (`.git/worktrees/<name>/…`). So it serializes renders only inside one checkout. The indexes also count untracked files. Right now, two other sessions' untracked study folders make `_process/research/README.md` and the root-foundation `INDEX.md` render differently in the shared checkout.
- **The shared index sweeps too (30 Nov, 00:19 WIB, this note's own claim).** Row NS's claim staged its 8 files and checked them. Then it committed without a pathspec, because the board file also held another session's uncommitted row. Between the check and the commit, row WT's session staged its landing in the same index, so `b628aac78` carried 88 files. `git commit -- <paths>` (`--only`) takes only the named paths and ignores what others have staged. It is unsafe today only because one file, the board, holds several sessions' edits. With row files every commit can be a pathspec commit, so this hazard goes too.
- **Half the design already exists.** The strict check already does not read the board while its headings stay the same (`unread_when=((BOARD, 'same_headings'),)`). The non-strict check reports stale directory indexes without failing. The integrator's Now line already lets payload branches skip the render and board edits. Rule 10 already moves the render to the batch.

**The root cause is many writers on one file.** Each claim, row update, filing and landing rewrites the same bytes: one table, one Queue line, the same counters. What they add would commute. Where that file lives does not change this, which is why one more branch does not solve it: a board branch keeps one file with many writers, moves it off main (readers on main see a stale board), and needs a second checkout or plumbing to edit.

## Recommendation: one writer per file, in three stages

**Joined with row WS (30 November).** Row WS's database design v2 (`tmp/wisdom-sayings-design-2026-11-29/v2/DESIGN.md` and `PLAN.md`) reaches the same rule from the other side. Truth is text in git, with one writer per file. The database is the map's existing SQLite index (`atlas_index.py`, in `tmp/`, never committed), rebuilt from those files. Views are never committed by a writer. It names the shared shape a **record store**:
- a folder of one kind of record;
- one writer per file. A curated record that its owner edits over time is one file, named by its id: a board row, a queue clause, a wisdom, a system of thought. A reading pass is one folder written by its reader: `read.json` plus JSONL files with one record per line;
- one light check per kind;
- an owner field;
- no deletion: a record leaves by moving to `closed/` or `retired/`;
- derived views.

One small library, `tools/research/stores.py`, declares, loads and checks all the stores. Stage 1 below is therefore not a second mechanism: the board rows and the queue are two more stores in that library, beside row WS's. The board view needs no database. The index may load the board stores if a question ever needs them.

Three corrections to the shared convention. Row WS took all three into its v2, along with this note's owner check and per-store link bases. I read its DESIGN.md "The gate" and "The principle, offered to the board" and its PLAN.md stage 1 on 30 November, about 00:10 WIB. Its stage 1 acceptance replays 29 November and must flag `c301d5a52`, `70bb01d5c` and `76a3ffd95`, and no pure addition.
- **Not every store can skip `strict`.** `theories/becoming/results/records/` has the store's shape, but `strict` reads records directly (`registry.load_records`): they feed the register, the atlas and the record pages, and they carry receipt bindings. So a record change stays heavy. The rule is per store: `strict` skips a store only where nothing it compares is built from that store, except views the train writes. That holds for the board stores and for `results/wisdom/`. For `sources/` it holds for added `.md` files that no record cites, as stage 3 already says.
- **Verbatim stores are never normalized.** Bytes under `sources/` are Ren's words verbatim, so the library normalizes per kind, never by default. Row WS found this matters more than it looks. NFC rewrites the CJK compatibility ideographs, for example U+F91D 欄 → U+6B04, so it would alter verbatim editions. Its sayings now keep text as the source has it, and use NFC only for matching.
- **The head of the queue stays a record.** Row WS read my first message as keeping "who holds the head" in a runtime place under the shared git directory. This note keeps it as a queue record (`state: head`), because board rule 6 says "a row here is the claim". Only the gate's machine slots are runtime state. A runtime lease stays deferred, as below.

**Stage 1: the board as files, the table as a local view** (two stores in `stores.py`).
- Each open row becomes a file: `_process/board/rows/<ID>.md`. Its front matter holds `item` and `since`, and its body is the row's table line, byte for byte. The three Codex rows that have no short ID get slugs at migration.
- Each Queue clause becomes a file: `_process/board/queue/<UTC time>-<ID>.md`, with `state: head | waiting | landed | left`. The coordinator's closing order sits in `queue/order.md`. Today's 104 KB line is kept verbatim as the first queue file, and its bytes also go to the November archive.
- The prose sections become their own files: `head.md` (title and why), `rules.md`, `now.md` (all of Now except the Queue bullet), `landing.md`, `precision.md` and `decisions.md`. They are edited rarely: today, 3 commits.
- `tools/research/board.py view` assembles `_process/BECOMING-WORKBOARD.md` in milliseconds. The page keeps the same path, the same five headings and the same anchors (`#decisions-pending-ren`, linked 22 times; `#now`; `#open-claims`). It shows the open Queue clauses, the last few landed clauses and a link to the queue log.
- **The view is git-ignored, not committed.** Committing it would make the generated file the new hot file, and sweeps would come back through it. The installed hooks in `.git/hooks` (post-commit, post-merge, post-checkout, post-rewrite) are shared by all 9 worktrees and already hold the LFS lines. One added line in each rewrites the view after every commit, merge and checkout. `board.py view --rev main` prints main's board from git objects inside any worktree, with no checkout.
- The view is written read-only (0444). Its header says "generated; edit `_process/board/rows/<ID>.md`". If its bytes differ from what the tool last wrote, the tool moves them to `tmp/board-unincorporated/` and says so, so an old-habit edit is never lost silently.
- The gate's `board` check works per file:
  - the view's path is not tracked;
  - a queue file is never deleted, and changes only from head or waiting to landed or left;
  - a new queue file sorts after every queue file at the base;
  - item IDs are unique, and a row file leaves only by moving to `closed/`;
  - a commit that touches two row files is flagged unless it gives a reason. That is how today's three sweeps would have been caught. Git cannot tell sessions apart, since every commit is authored by Ren.
- A train writes only queue files, never a row file. The owner closes its own row, as rule 4 already says. So the train never fast-forwards onto a path an owner is editing.
- **Links inside rows.** The open rows carry 65 links written relative to `_process/`, the board page's folder. They resolve from the view, not from `_process/board/rows/`. So the `links` check skips `_process/board/**` and checks the view instead, rendered in memory as a planned page. A row file's front matter names that base.
- **The owner check generalizes.** Git cannot tell sessions apart, so the store library flags a commit that changes existing records with two or more different owners, in any store. Adding a record is never flagged. This catches sweeps on the board and in row WS's stores alike.
  - It misses one case: a commit that changes only someone else's record. Commit subjects already name their row ("Row WT: …", "Claim row DT: …"). Where a subject names a row, the check also compares it with the owner of every existing record the commit changes, and flags a mismatch unless the commit gives a reason. That would flag `c301d5a52` twice over.
  - Where a subject names no row, as with some Codex commits, only the two-owner rule applies.

**Stage 2: generated indexes written only by the train.**
- A claim or a filing commits only its own new files (`git commit -- <paths>`) and never renders.
- The six directory indexes catch up at the next train. The train runs a scoped `research.py render --indexes` after its last merge of main. It renders from tracked files only, so other sessions' drafts are never listed, and takes about 3 s, against the full render's 17+ minutes.
- The strict check stops comparing the six pages. A light check, `indexes`, compares them instead, and the scoped render step follows it as the full render follows `strict` today. On feature runs, stale indexes are reported, not failed, as the non-strict check already does. The train's full run and the push screen fail on them.
- Only trains write the indexes, so the manifest's six digest lines change only in trains. No merge driver is needed. If a merge between two trains conflicts on them, the train takes main's copies and re-renders, as the landing kits already do.

**Stage 3: the queue's hold narrowed to what does not commute.**
- Rule 5 now freezes all of main while a head is held, board lines included. That freeze is what makes everyone wait for hours under load. It becomes: while an item holds the head, a commit to main may go in when `gate.py plan` says it reaches no heavy check and no writing step except the scoped index render. Before its fast-forward, the lander merges main once more, which cannot conflict because the paths are disjoint. It then reruns the light checks that merge reaches and the 3-second index render, and fast-forwards.
- This needs two read-set changes in `gate.py`. Strict must not read `_process/board/**`. It must also not read files added under `sources/` when no record references them and they are not `.lean`, since the Lean catalogue lists `.lean` files wherever they are. This is rule 10, "wait only on what you use", applied to main's shared files. Row WS's stage 1 needs the same change for `results/wisdom/**`. It is one rule ("`strict` skips the stores that build nothing it compares; each store has its own light check; views over stores are checked when the train renders them"), built once, by whichever lane lands first. Both lanes' tests go in its acceptance: row WS's "a commit that only adds records reaches nothing heavy", and this note's tests below.

Each stage helps on its own and is undone by reverting its commit. Stage 1 alone removes about 85% of today's shared writes and every sweep.

## What each operation costs

| | Today | After stages 1–3 |
|---|---|---|
| Claim | Edit one line of a shared 172 KB file in one working tree, staging only your own hunk. Wait for a queue gap. If the claim adds a study note, also a full render. Risk of sweeping, or being swept. | Write `rows/<ID>.md`, then `git commit -- <it>` in the shared checkout, at any time (seconds). No worktree. |
| Row update | The same as a claim. | Edit your own file and commit it. |
| Filing Ren's words | Write the file, run a full render (17+ min, ideally in a 3.6–5.3 GB worktree), commit 3 generated files, and wait for a gap. Any concurrent filing kills the render. | Write the file and commit it. The indexes follow at the next train. |
| Landing (train) | Holds the head, and so all of main, from its merge through render and gate to the fast-forward. Each commit in between costs it another merge and render. | Validates on a fixed candidate. Commuting commits go in meanwhile. At the end: one merge, light checks and a 3 s index render, then fast-forward. Trains still go one at a time. |
| Reading the board | One page, live in the shared checkout. Its Queue line is 104 KB. | The same path, headings and anchors, live by hook. The Queue shows what is open and recent, with the full log one link away. `--rev main` from any worktree. |

## The other directions, attacked

- **One more branch.** It moves the hot file without giving it fewer writers (see the root cause above).
- **One file per row, with the table committed by each writer.** Every writer regenerates and commits the same view, so the collisions and sweeps move into that file. In a shared tree, the view also picks up other sessions' uncommitted rows. Rejected.
- **One file per row, with the table committed only by the train.** It stays as close to today as possible, but between trains (hours) the page Ren and the sessions read lags the row files. A claim is then invisible on the page where people look, which invites double work. It is kept as the fallback if Ren wants the table in git history.
- **A merge driver that regenerates generated files.** It runs only inside a merge, but claims and filings in the shared checkout are direct commits with no merge. It sees one file at a time, not the merged tree. It lives in `.git/config`, which some tools may bypass. Once only trains write the indexes, it is not needed.
- **A scoped render alone.** At 3 s it is the right tool for the train. Alone, it still has every filing commit the same count lines, so two filings still conflict, and each conflict costs the lander a heavy strict rerun. Used inside stage 2.
- **Compare-and-swap of main from worktrees** (`git update-ref main NEW OLD`). `main` is checked out in `/Users/ren/theories`. Moving the ref underneath leaves that tree's index behind, so `git status` there would show others' new files as staged deletions, and one plain `git commit` would delete them. This is unsafe while the shared checkout sits on main. `git merge --ff-only`, run in the shared checkout, already is a compare-and-swap that keeps the tree in step. Optional extra: a small helper that builds a commit by plumbing in a temporary index (main plus your paths), then fast-forwards the shared checkout. With row files, a plain pathspec commit there is already safe, so it is not needed now.
- **A lease for the head in `.git/gate/`, like the heavy-run slots.** It is instant and needs no commit, but the claim would leave the repository ("a row here is the claim", rule 6). Deferred. A queue file costs one commuting commit.
- **A database or messages.** Excluded by AGENTS rule 5 and board rule 6.

## What readers lose

- The board page is not in git. A fresh clone shows it only after `board.py view`, and there is no `git log -p` of one board file. Instead, `git log -p -- _process/board/` gives each row's own history, which is arguably clearer. Nothing is pushed now (rule 7). When Ren says the work is ready, the push step can commit a snapshot, decided then.
- The Queue bullet on the page shows the open clauses and the recent ones, not all 410.
- The six index pages (the sources README, the directive index and the studies indexes) lag by up to one train. The newest words are always in `sources/` itself. `ls -t sources/15-*` or the scoped render to stdout shows them.
- Sessions must learn one new habit: edit your row file. The read-only view, the guard and the header catch the old habit.

## Cost to migrate

- **Stage 1:** about 400 lines of Python with tests on its own, or about 250 if row WS's `stores.py` and the shared gate rule land first (the store loading, the per-kind check and the owner flag are then theirs). That covers `board.py` (split, view, guard), the new per-file `board` check in `gate.py`, `links` rendering the view as a planned page, a hook installer and `test_board.py`. Docs: board rules 4 and 5, and one paragraph of `RESULT-WORKFLOW.md#integration-and-concurrent-sessions`. AGENTS.md needs no change, since rule 6 already points to the board. The cut-over is one commit in a queue gap, after the owners of uncommitted board edits in the shared checkout commit them (WD's is there now). The board's last bytes are copied to `_process/history/workboard/` first. Old kits that edit the Queue line (`claim_head.py`, `trim_queue_1122.py`) stop working: they hit the read-only view, and the guard keeps their bytes. A branch in flight that carries a landed clause converts it to a queue file once. Estimate: one session's afternoon at low load, plus a second reader on the round trip.
- **Stage 2:** about 100 lines (`render --indexes`, tracked-only inventory, the split-out `indexes` check), a text change in the workflow, and one strict run at a quiet hour.
- **Stage 3:** about 60 lines (the read sets in strict and the narrowed rule 5 in `board_check`), plus the test below.
- **Checks to run** (per `~/.claude/CLAUDE.md`): focused tests for `board.py`, `gate.py board` and indexes, and the links check on the view. One strict check at the end of stage 2. The full gate is deferred to the integrator's next full run.

## What would count against it (said before any build)

1. **Round trip at cut-over.** The view generated from the split files must equal the current board byte for byte. If it does not, the split is wrong: do not cut over. *Run before any build (30 Nov, 00:35 WIB), with the prototype [`prototype/board_split.py`](prototype/board_split.py). It reads a revision's board through git and writes only under `--out`. On main at `f652e9492` it gave 40 row files with unique ids and one verbatim queue file, and the rebuilt view was byte-identical. Replayed over every one of the 106 board versions committed since 29 November 00:00, it was byte-identical in all 106. The test must be run again at the cut-over itself.*
2. **Sweeps.** In the first week after stage 1, a commit carries another session's board edit without the check flagging it. Or a `merge --ff-only` is refused on a path under `_process/board/` because of someone else's uncommitted edit.
3. **Stale view.** A session acts on a stale view because a hook did not run (a plumbing commit, or a tool that skips hooks), and double-claims or misses a head. If this happens more than once, build the view on read instead of on commit.
4. **A lost edit.** An edit to the view is lost without the guard catching it.
5. **Stage 2 too slow or too late.** The scoped render takes more than about 30 s at load 60, or a session misses Ren's words because the directive index lagged.
6. **Stage 3 commutes something it shouldn't.** Test: add a source file that no record cites, render everything, and check that every generated page except the six indexes is byte-identical. If any other page changes, source filings keep waiting for a gap.
7. **Readers.** Ren finds the board harder to read or wants the table in git. Then use the train-committed snapshot instead and accept the lag. Or the coordinator or integrator finds that per-file queue entries hide an ordering decision they need on one line.

## Decisions

- **Taken by Ren, 30 November, 00:13 WIB:** "Yes, agree" to the principle that covers both designs. Truth is text files in git, each with one writer. The database is built from them and never written to. Pages are written only by the integrator's batch.
- **Taken by this session, at his "Or you can just keep going":** the board view is not committed. It is generated on this Mac, read-only, at the board's path. The reason: the board is the live coordination page, and a copy committed by the batch would lag the rows by hours. This also keeps his principle strictly, since no writer commits the page. If he wants the table in git, the fallback is a copy committed by the batch: delete the ignore line, and the train runs `board.py view` and commits the page. When the work is pushed (rule 7, at his word), the push step can commit a snapshot.
- **Who builds the store library and the shared gate rule:** one lane, not two. Row WS is ahead (its validator is on main at `0693dd320`). The natural order is row WS's stage 1, building `stores.py` and the gate rule, and then the board's two stores declared in it. The coordinator decides.
- **The Codex coordinator and the merge integrator:** who builds it, which queue gap is the cut-over, and whether trains take on the scoped index render.
- **Left to the coordinator, as rule 10 already lists:** the counted figures pinned by hand and the whole-core receipt pins. Two more hot files noted, not designed here: `_process/navigation/zh-editions.json` (19 commits today) and `theories/becoming/results/data/source-index.json` (11).
