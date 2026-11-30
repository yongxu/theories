# GT: the landing gate by what a change reaches, and trains

**Status:** landed 4 November 2026 (main `34a3b6c97`); GT1, the follow-up of 5 November, adds the push tier, link-only freeze differences, salvaged pins and the board guard's corrected replay (§3.5 to §3.7). AI-written. The tool is [tools/research/gate.py](../../../../../tools/research/gate.py), with its tests in [test_gate.py](../../../../../tools/research/tests/test_gate.py). Ren asked whether the checks are "just the right amount" and said the work waits on them; he agreed to this direction the same day ([source](../../../../../sources/15-codex-theory-conversations/2026-11-04-checks-and-order.md)). The coordinator's ten requirements, sent before any slot was asked ([kept here](COORDINATOR-REQUIREMENTS.md)), are all met (§9). The draft rests on four read-only maps of what each check reads and costs ([measurements/](measurements/)). It was reviewed by an independent author of its tests, who found twelve bugs, and by two readers, one for soundness and one for the text, whose findings are all taken (§10). About twenty-five minutes to read; §0 takes three.

## 0. In three minutes

A check's result is a function of what it reads. Two things follow.

1. **Run a check only when something it reads has changed.** A landing's changed paths select its checks (§3.1). A rule naming a path the tree lacks fails the gate, and a path in a new top-level area selects every check. So a stale rule stops the gate instead of skipping a check. A path missing from a rule inside a known area is not caught that way; the guards against it are the strict check, which reads nearly everything, the reasons stated beside each rule, and the full set at each phase's end (§7).
2. **Run it once for one state of what it reads.** A pass is kept with the tree it passed on and the command as run. It holds again on the same tree. It also holds on a later commit, when the passed commit is an ancestor and the diff between them touches nothing the check reads. When main moves under a landing, only what the move reaches is run again (§3.2).

Three further changes keep the runs that remain short and few:

- **The checks made cheaper where a part of one is a function of its inputs** (§2). `research.py check` took about 77 seconds, about 50 of them recomputing the same Markdown drift comparisons on every run. These are now kept by the bytes compared, with identical results, and the check takes 33 seconds.
- **Trains** (§4). Landings ready together are merged and checked once, each keeping its own commits and landed clause.
- **Slots** (§3.3). Heavy runs, the core run and the render included, take one of a few slots shared by this repository's worktrees, so its sessions queue instead of slowing each other.

**What does not change: what passes.** Every check that could fail on a change still runs on it. The strict check reads every path except three it is shown not to read (§3.1), so it runs on every landing that changes anything else. The whole set runs once at a phase's end and before a push (`make gate FULL=1`), as the machine-wide practice asks, and CI runs the check and the tests on every push.

**What it adds.** The gate runs checks no landing ran before (§3.1):

- the board guard, which would have caught US's wipe of the Queue line and six merges that dropped a landed clause;
- every freeze, read from its own files: a landing that edits a frozen file or a freeze record fails;
- the receipt check, that the committed core receipt covers the Lean now in the tree;
- the dossier check, run by the gate rather than by hand;
- a list of the live lines that link what a landing changed, for a reader other than the author (§3.4). About forty restatements had gone stale past every check.

## 1. What the checks cost now

Measured on 4 November 2026 at `3bf962941` (main `1e9bc6b85` and a board line), at loads of 7 to 93, or taken from landing logs where named.

| What | Cost | Source |
|---|---|---|
| `research.py check` | 74.8 s (77.6 s on the starting tree, in the implementer's report); about 50 s of it in the drift comparisons, difflib over 79 (reviewed, current) pairs. A profile shows the same shares, inflated: 179 s, 131 s in drift | [timings](measurements/identity/), [profile](measurements/check-profile-2026-11-04.txt) |
| completion inside it | about 4.6 s parsing 386 Lean modules, 2.9 s of it stripping comments | the implementer's report |
| the strict check | 1:56 to 3:21 | landing logs (t2-land, ue31-land) |
| `make research-test` | 281.6 to 454.3 s for 307 or 308 tests, single-threaded | landing logs |
| render | about 2 to 4 min; 5.5 min (LA4); over 9 at load 60 | landing logs, memory |
| links | 6 to 9 s | landing logs |
| a core run with Lean changed low | 1,450 to 1,500 of its 1,544 steps, 3.6 to 4.7 min at six jobs; 80 to 115 s of any changing run is the environment audit's fixed tail | the Lean map |
| a new worktree | 2 to 5 minutes and 5.3 GB; switching an owned one to main took 2.2 s | memory; timed here |
| main held by a landing | median 24 minutes, up to 88, for the ten head clauses since 1 November | the board's commits |
| commits on main from the 3 November rewrite of AGENTS (`0423d4000`) to `1e9bc6b85`, 43 hours | 150, of which 41 board-only | `git rev-list --first-parent` |

A landing today runs render, the strict check, links, the whole test suite (which runs the dossier check again) and the dossier check twice more. It does so after a rehearsal that ran the same, and again whenever another landing moves main first. That is two to four runs of about ten minutes of checks per landing, where one run of what the change reaches would do.

**What the checks miss.** The same day, seven readers found about forty places where a page is stale or overstates its home, every one past every check ([the atlas plan](../../../2026-10-05-generative-foundation-review/root-foundation/development/aa-attractor-atlas/PLAN.md), Appendix C; verified in [Phase 0](../../../2026-10-05-generative-foundation-review/root-foundation/development/aa-attractor-atlas/phase0/ROUTING.md): 32 hold, 7 hold in part, 1 already fixed). The checks test form: links, freshness, schemas, receipts, the Lean. Whether a restatement still says what its home says is tested by a reader, and only where someone asks. Several area checks never run at a landing: the RO, ZH and Y verifiers, which have failed silently since 23 October, the periphery checkers (the fallible-inquiry receipt has been stale against the core since 31 October), the freeze hashes and the move receipts.

## 2. Part 1: the checks made cheaper

**The drift comparisons.** For each record whose Markdown source changed since its review, the check compares the reviewed version with the current text, line by line, with difflib, and keeps the rewrites that bear on what the record cites. That comparison depends on the two texts alone. Each one is now kept outside the repository, in `~/.cache/research-drift-comparisons/` (or `$RESEARCH_DRIFT_CACHE`):

- **One file per pair**, named by the two texts' sha256, under a tag of the algorithm and Python's version, so sessions running at once never write the same file.
- **Only the opcodes are kept.** The removed and replacing lines are rebuilt from the texts, exactly as before.
- **A bad entry is computed again.** An entry that cannot be read, or whose spans do not fit the lines, is computed and rewritten.
- **The cache only saves work.** A write that fails is ignored, and deleting the directory costs only time.

| `research.py check` at main | Real time |
|---|---|
| before | 74.8 to 77.6 s |
| new, cold cache | 72.7 s |
| new, warm cache | 33.4 s |

**The comment stripper.** Completion strips comments from every Lean module before reading its statements, one character at a time. It now jumps from mark to mark, as the Lean catalogue's scanner does, with the same rules: nested block comments, strings kept, and a quote after a backslash or an apostrophe neither opening nor closing one. Over the 30,373 tracked `.lean` files it took 3.4 s against 98.8 s; each check parses the 386 core modules, saving about 2.8 s.

**The results are the same.** On the starting tree, the old code, the new code with a cold cache and the new code with difflib forbidden (every answer from the cache) were compared ([identity/](measurements/identity/)):

- `changed_lines` is equal for 79 of 79 comparisons, and `scoped_drift` for 838 of 838 (record, source) pairs.
- The stripper's output is equal on every string up to length 7 over the characters that matter (960,800 strings), on 200,000 random strings and on every tracked `.lean` file; `parse_module` and `sources()` are equal too (26,373 declarations, in order).
- The check's whole JSON output is byte-identical between the old code, cold and warm.

**One record re-pointed.** `completion.py` is a source of the record `central-laws-over-every-exchange`, bound by exact bytes, so the new stripper drifts it. Its output is unchanged, so the landing re-points that reference with `repoint.py --reason`, a re-point that changes nothing the record says, logged in `rebinds.jsonl`.

**Left for later**, each a function of its inputs and kept by them the same way: re-hashing the 1,634 referenced files (about 1.2 GB) on every check; parsing 220 receipts (about 533 MB of JSON); the Lean catalogue's two whole-tree walks; the secrets scan per blob. The outputs map lists them with the keys each would need ([map](measurements/map-check-outputs.md)).

## 3. Part 2: the gate

### 3.1 The checks and what each reads

Every check is also reached by its own code: the research tools, the config and the script its command runs.

| Check | Command | Reads (a changed path here selects it) | Why the set is complete |
|---|---|---|---|
| `secrets` | `research.py secrets` | every path | it greps every tracked file |
| `strict` | `research.py check --strict-fresh` | every path, and any added or deleted path; not a modification under `tools/research/tests/` or `.github/`, nor one of the board that keeps its headings | it validates every record and every file a record references, renders every generated page in memory, and walks every `.lean` file and every directory index, untracked files included. No tool reads the tests or the workflows; the board is read only through a generated page's link to one of its headings (`OPEN-QUESTIONS.md`, from the config), and the Lean catalogue's documents leave `_process/` out but for its studies |
| `links` | `research.py links` | every `.md`, every `.gitignore`, `.gitattributes`, and any added or deleted path | a link breaks only through a change to Markdown, an added or deleted target, or a change to the ignore rules that decide whether a missing target counts |
| `test:<file>`, one per test file | `unittest discover -s tools/research/tests -p <file>` | the tests' own files, and the live files that test asserts on, with derived inputs where it reads them (the files the first screen times, the receipts records bind, what the migration drafts reference, what the dossiers quote) | from the test map ([map](measurements/map-test-suite.md)): a live assertion the strict check also makes is left to the strict check, which every content change reaches; a test file with no entry reads every path |
| `board` | `gate.py board` | the board | §3.5 |
| `frozen` | `gate.py frozen` | every live freeze record (a `*FROZEN*.sha256`, a `.json` named with *freeze*, a `*FROZEN-AT` pin), every path a record lists, and each pinned experiment's folder | derived from the records at each run, not from a hand list (§3.6) |
| `receipt` | `gate.py receipt` | the Lean directory | the core receipt names the bytes of every module it checked (§3.6) |
| `proof-uses` | `gate.py proof-uses` | the package's Lean (its root module, its `Becoming/` folder, the core receipt's sources outside it, its toolchain file), the core receipt, the print, the tool | the print's index binds the core receipt's sources and toolchain, the printer and the format, and the print's files are whole; passes while no print exists; added 22 November 2026 (RESULT-WORKFLOW, "The print of the uses between proofs") |
| `dossiers` | `check_dossiers.py` (no argument) | the review packet, the corpus, the Lean directories it searches and copies blocks from (`physics`, `warning`, `deeper`, `review-checks`), its own script, and every file a dossier quotes | the quotations are parsed with the checker's own pattern at each run, root-level files such as GLOSSARY.md included |

**Before the gate.** Three steps write what the landing commits, so they run first, each through `gate.py hold`, and their output is committed: the core run for changed Lean; the shared-laws generator after a change to the Lean, COVERAGE, the measure, the connectivity dump or a record's laws (RESULT-WORKFLOW, "Shared laws under each law"); the render whenever the strict check is selected. `gate.py plan` lists the ones the change reaches under `before_the_gate`. The gate verifies the core run through the receipt check and the render through the strict check, which fails on any page a render would change. The shared-laws data it cannot verify, since the check reports that data stale but never fails on it; the lander runs the generator where the plan lists it.

**The worktree is exactly its commit.** The directory indexes count untracked files and list the folders under `sources/`, and the Lean catalogue reads ignored `.lean` files and ignored Markdown in its documents. So the gate refuses a worktree with uncommitted or untracked files, stray ignored `.lean` or document Markdown, or a folder under `sources/` git tracks nothing in. It also refuses the shared checkout, which other sessions fast-forward and which holds their drafts.

**Unread paths.** The outputs map lists more paths that no check reads when only modified, such as some data files no generator opens. The table takes only the three above, where the reason is short and the cost of a mistake small. Others can be added by the same argument, each with its reason beside the rule.

### 3.2 A pass kept, and reused after main moves

A pass is stored under the repository's common git directory, so every worktree sees it. Its key covers:

- the check, and its command as run, arguments included (`--base`, `--all`);
- Python's version;
- the checkers' own code: the blobs of `tools/research`, its tests aside, and the command's script;
- where it matters, a tool's version (ripgrep for the Lean catalogue, Lean for the test that compiles stubs).

It is stored only when the command exits 0, for the tree and commit the check began on, and only if HEAD has not moved while it ran and the worktree is clean.

A kept pass holds for HEAD under one of two conditions:

- **The same tree.** HEAD has the tree the pass was kept on, and the passed commit is an ancestor of HEAD.
- **A later commit.** The passed commit is an ancestor of HEAD, and no path in the diff from it to HEAD is one the check reads.

Ancestry is required because the drift check reads history. A reviewed version found in the passed commit's history is still found in a descendant's. On the same tree the check's other inputs are the same bytes. Under the second condition they are unchanged by construction.

What this saves:

- **The rehearsal's run counts at the landing** when main has not moved, since the trees are the same.
- **When main moves**, the lander merges again, and only the checks the move reaches run again. A board-only move that keeps the board's headings runs the board check, links and secrets; any other change runs the strict check.
- **The coordinator's check after the fast-forward**, and the push's `--full` on that commit, reuse the landing's passes where the command is the same. The frozen check under `--full` is a different command (`--all`), so it runs. `make gate FULL=1 FRESH=1` runs everything again.

**Nothing cached lets a stale page or a changed hash pass.** The strict check is reused across a diff only of the paths it is shown not to read. The drift cache (§2) returns, for the same two texts, what difflib would. No source hash is refreshed anywhere.

### 3.3 Slots

`GATE_SLOTS` slots (two by default) are lock files under the common git directory, shared by this repository's worktrees; other repositories' runs take none, so the machine's load is still looked at before a heavy run. The kernel frees a slot's lock when its holder ends, so a dead process never blocks one. These take a slot:

- **any heavy command run through `gate.py hold -- …`**, the core run and the render included;
- **the gate's heavy checks**, the strict check and the tests, which since 30 November 2026 take slots of a second kind (§3.8).

Checking for a twin and taking a slot are one step, under a short lock. A run identical to one already held, the same command on the same tree, is refused rather than started twice. `gate.py status` shows who holds what. The core checker uses half the cores by default, so two slots keep the machine at most full from this repository.

### 3.4 Restatements to re-read

`gate.py restated` reports two kinds of change:

- **A home section with a changed line.** A table row carrying `r-<id>` anchors is the home of those records. Otherwise an anchor's block runs to the next anchor of any kind or heading; anchors stacked on bare lines, or over the heading they name, share one block, as do several anchors on one line.
- **A record whose stated fields changed**: title, statement, laws, hypotheses, what it does not show, counterexamples, standard boundaries, status or kind. A re-point changes none of these, so it lists nothing.

For each, it lists the other live Markdown lines, read at HEAD, that link it by its exact anchor or its record page, outside studies under `_process/research/` (they record past work) and outside the home itself. A line that is another record's home is kept, since it restates the one it links. The list covers the lines that link a change, a start and not every page that restates it in its own words. It goes to a reader other than the author, as AGENTS asks, and never fails the gate.

### 3.5 The board guard

The board check compares the board after the change with the board at the base:

- it keeps its five sections and has exactly one Queue line;
- it is not a fifth shorter: landed rows that move to history are a few kilobytes each;
- the Queue line loses no clause besides head clauses, waiting clauses whose item now has a head clause ("RAE behind GT and AA" becoming "RAE at the head of the queue (landing now …"), and the coordinator's closing order. A head clause is one worded "landing now", "landing run now", or "at (or holds) the head of the queue (" followed by its parenthesis, wherever the rule of its day put it. A clause that only mentions the head, such as "waits until L1 no longer holds the head of the queue", is not one. The order is the clause beginning "Then, in the coordinator's order" and what follows it. Clauses are cut at a full stop or a semicolon outside brackets and compared whole, their closing mark set aside, since a clause's ";" becomes "." as it moves along the line.

A board-only change is refused while the base's first clause is a head clause, since board-only commits go in gaps; nothing waives this. `GATE_BOARD_REWRITE='reason'` accepts a deliberate rewrite and prints the reason with the pass.

Replayed over main's own moves since 25 October (its reflog: each fast-forward from the board main had to the board it got, which is what the guard compares at a landing), 753 of which changed the board, the guard flags nine:

- US's wipe of 380 clauses (`90c8bfbaa` to `d1f855417`), the one loss; the Queue line points to `90c8bfbaa` for it;
- eight deliberate rewrites, each of which would now carry a reason: two moves of landed clauses to history (`15765701b`, 83 clauses; `88777db50`, the board halved), two landed clauses dropped as the next head claimed (U4's C line at `0249ba3fe`, SJ1's at `e98999fbf`), and four clauses amended in place (UE7's, given UE8's qualifier at UE9's landing; LA4's Stage A check line; the freeze line after its push; the pointer to the earlier landed clauses).

A first replay compared each commit on main's first-parent chain with its first parent. For a branch fast-forwarded in, that parent is the branch's side, not main's, so it flagged correct merges that took main's trimmed board; and it compared clauses with their closing mark, so it flagged clauses that had only moved. Both are corrected.

Every ordinary claim and landing passes.

### 3.6 Freezes and receipts

**Freezes.** The frozen check reads every live freeze record from its own files: `*FROZEN*.sha256` lines, a freeze JSON's `files`, `sources` or `source_sha256` (a list of {path, sha256}, or a map from path to hash; a path not in the tree is read from the record's folder), and `*FROZEN-AT` pins, each naming one or more commits. A record inside a run folder or under history is evidence of that run, not a freeze on the live tree, and is not read. The check judges what the landing does:

- deleting or editing a freeze record fails;
- changing a file a record lists fails, and so does changing a file a pin's experiment held at a pinned commit, unless `GATE_FROZEN_ACK` names that file with the reason;
- a record the landing touches must have every entry at the bytes it names;
- a pin the landing adds must name a commit in main's history, and every commit a pin names must be in main's history or kept under `refs/salvage/` (a pre-rebase original beside the rebased one); where a pin names its rebased commit ("on main, rebased, X", "rebased onto main as X"), X must be in main's history;
- a landing that changes the folder of a freeze record the check cannot read (its hashes name no path) fails until that record is read and acknowledged.

A frozen Markdown file whose difference from its frozen bytes lies only in link targets, as the repository's moves rewrite them, is listed apart as link-only (the frozen version is found in history by its sha256 and the two compared with every `](…)` target set aside) and never fails; any other difference is a content change. A freeze JSON that binds its sources to a parent commit (`parent_commit`, `accepted_parent_commit`) is read against that commit, and against the tree only for files absent there; a source that has moved on since its parent is noted, never failed, and so is one written after the parent to its frozen bytes. A frozen file never committed at the bytes its record names (the record states a state before the file's first commit) is noted as such: nothing after the freeze changed it. What already stands on main is listed for its owner and never fails, even under `--full`. A landing cannot cause it, and a gate cannot undo history. Under `--full` the list is given whole, with each pinned file changed since its pin. A pin may name a pre-rebase or salvage commit beside the one on main, so one commit in main's history is enough.

On main on 5 November, of 47 live freeze records, the check reads 25, alongside 20 pins, and finds no content changed after a freeze: seven frozen files differ in link targets only, seven have moved on since the parent commit their record binds them to, and three were never at their frozen bytes in any commit (agentdojo's `check_analysis.py` and `AGENTDOJO-EVIDENCE-REVIEW.md`, stochastic-prediction's `Exposure.lean`, each committed with its freeze record). Twenty-two records give hashes that name no path. A change to freeze 1's `told/` files reaches every record that lists them, so all eight freezes of formations-that-read are checked together.

**Receipts.** The receipt check reads the Lean package's receipts. The core receipt (`becoming-verification.json`) must have passed, and must bind the current bytes of every module it lists, so the core run ran on this Lean. A module under `Becoming/` that no receipt lists fails too. Another checker's receipt beside it, such as fallible-inquiry's, fails where the landing changes a source of its own that the core receipt does not list. Where only the core modules it imports moved on, it is listed as an area check to run again. That checker's receipt has been stale against the core since 31 October.

### 3.7 Use

```
make gate-plan                 # what the change reaches, and the steps before the gate
make gate                      # the gate on the merged tree (BASE=main by default)
make gate FULL=1               # every check: at a phase's end and before a push; FRESH=1 with it reuses nothing
make gate-push                 # the push screen from the remote's main (git ls-remote) to HEAD; GATE_PUSH_ACK names binaries and large files looked at
python3 -B tools/research/gate.py run --train BRANCH ...   # names, under each check, the landings that reach it
python3 -B tools/research/gate.py hold -- make research-render
python3 -B tools/research/gate.py status
```

Run it in the background with a log. A red under load is rerun alone before it is called a failure, as the machine-wide practice asks: a run of several checks at once does this itself (§3.8), and `--only NAME` does it by hand. A report says which checks ran, which were reused and from which tree, and that the full set waits for the phase's end.

### 3.8 Checks at the same time (QL, 30 November 2026)

**What was measured.** Train TR-30N carried eight payloads and took about 130 minutes from its claim to its gate, at loads of 9 to 60 (the times are those of its step logs, kept under `tmp/train-logs/` in the train's worktree while it stands, and of the commits on `claude/train-20261130-736719`).

| Part of the train | Minutes | How it ran |
|---|---|---|
| Eight merges, with their joins | about 15 | by hand |
| Core run on the combined tree | 5 | 916 Lean steps run, 1,076 reused |
| Proof-use print, connectivity, shared laws, one receipt | about 10 | one after another; 5 of them waiting for a slot |
| Records installed and re-pointed, counted figures, Chinese editions | about 20 | by hand, beside the next row |
| 21 package receipts | about 43 | one package after another; about 30 of it repairing a shared Mathlib build that a `lake` run on the wrong toolchain had deleted |
| Four tamper suites | 28 | one after another (565 s, 254 s and 246 s for three of them) |
| Render | 3 | |
| Full gate | about 17 of work | 55 checks, one at a time |

The gate already ran only what a change reaches and kept its passes (§3.1, §3.2). It ran them one at a time, and its heavy checks, each a single process, shared two slots with the Lean runs, which use half the cores each.

**What changed.** No check, and nothing a check verifies.

- **A run does several checks at once**: `GATE_JOBS`, four by default (`make gate JOBS=N`). `GATE_JOBS=1` is the old run, one check after another in order.
- **Slots of two kinds.** `gate.py hold` keeps the two run slots (`GATE_SLOTS`). The gate's heavy checks take check slots (`GATE_CHECK_SLOTS`, four by default, shared by this repository's worktrees), so a gate does not wait behind a core run for a core it would not use. Checks run at low priority, as before.
- **A red beside others is run again alone before it counts.** Load, or a file another check writes and removes, can redden a check that passes alone. The result keeps the first run under `beside_others`, with a log of its own, and the run's summary lists every check that passed only alone (`passed_alone_after_a_red_beside_others`). A check that fails alone has failed.
- **A pass is kept as before**: for the tree and commit the check began on, with the worktree clean, now looked at once the checks that ran together have ended.

**The first real run (30 November 2026, this change's own landing, which reaches every check).** 57 checks at four at once took 10 minutes 46 seconds at loads of 26 to 43, where the checks' own times summed to 34 minutes: about a third of the time one after another would have taken under that load. No check failed beside others and passed alone. One, `test_universal_kernel_tampers`, failed both ways: it runs `lake env lean`, and the fresh worktree had no built libraries, so Lake first cloned the nine packages into it (686 MB, removed) and then found no `UniversalKernel`. With `.lake/packages` linked to the main checkout's and `lake +leanprover/lean4:v4.30.0-rc2 -d <the Lean folder> build UniversalKernel` (through `gate.py hold`, which runs from the repository root, so the folder is named), it passed alone. A worktree that will run the gate needs its packages and that build first; without packages the test's Lake clones them from the network. **Since the evening of 30 November the packages are cloned into the worktree, never linked (§3.12):** a link is what let a removal inside one worktree take the shared Mathlib.

### 3.9 Package receipts side by side, and tamper suites kept (QL, 30 November 2026)

The package receipts and the four tamper suites were the largest part of TR-30N (§3.8): `check_periphery.py` ran one checker after another, without `--with-tampers`, so the four receipts that carried tamper evidence lost it and were run a second time by hand, one after another.

**What the checkers already allow.** Every checker compiles through the core checker's step cache, which writes each step under a lock of its own and replaces files whole, and every Lean process takes one of the machine's Lean slots (`BECOMING_LEAN_SLOTS`), whichever checker starts it. A checker asks, for each module it inherits, for a passed receipt that binds the module's current bytes; any receipt that does so counts.

**What changed, in `check_periphery.py`.**

- **Checkers run side by side**: `--jobs`, three by default (`PERIPHERY_JOBS`); `--jobs 1` is the old run.
- **A checker waits only for what it needs.** It waits for another selected checker where its last receipt reads a file of that package whose bytes have changed, since only that checker's new receipt may bind them. After a change to the core alone no checker waits. Where the ones left all wait for each other, the first in the manifest's order goes.
- **A checker that fails is run once more after the others have ended.** OperationalSpace and GenerativeViability import each other's modules, so when both change the first to run fails for want of the other's receipt; this was a rerun by hand. The output keeps the first failure (`first_failures`, `failed_first_then_passed`). A single selected checker is not rerun.
- **A tamper suite runs where the receipt being replaced says it ran** (`--tampers keep`, the default), in the same pass. `--tampers all` runs every suite a checker offers. `--tampers none` runs none and lists what it dropped; without it, a refresh that leaves `tampers_checked` false where it was true fails.
- **`--check-tampers`** reads the receipts and fails where a checker offers a suite and its receipt does not say it ran. The gate runs it as the check `tampers`, reached by a change to a package receipt, a checker, the manifest or the driver.

**Why the suites are not left for the phase's end.** Fifteen records name a tamper suite, most with its count (44/44, 24/24, 20/20, 14/14 and others), beside the receipt they are bound to. A receipt refreshed without its suite says `tampers_checked: false`, and a record re-pointed to it would then state a count the receipt does not carry. Leaving the suites for the phase's end needs the receipt to name the run its count comes from and the records to say so; that is a change to four checkers and to those records, not made here. Run side by side, the four suites take about as long as the longest of them, which was 1,112 s for ConcernEmergence at its last full run, against 28 minutes one after another on TR-30N plus the first pass without them.

**What is checked.** The driver on a made-up manifest (`test_periphery_driver.py`, 14 tests: the order, a circle, the second pass, the three tamper settings, the audit), and three real checkers side by side on cached steps (FiniteProbKrylov, InterfaceBits, SurvivalDistinguishability: all passed, their receipts not kept). **Not run:** a real refresh after a Lean change, and the four tamper suites side by side; the times above are from receipts and logs, and the saving is an estimate until a train measures it.

### 3.10 Headroom before a slot (30 November 2026)

At 05:44 WIB on 30 November 2026 the machine stopped: memory was full and 52 swap files had taken the free disk, which fell from 53 GiB earlier that night to about 1 GiB some twenty minutes before. The load average showed neither, and the gate looked only at its slots. Heavy runs were going at the time: a train's gates, the first gate at four checks at once, and six rows rebuilding on the new main.

**What changed.** Before taking a slot of either kind, a run reads what the machine has left and waits while it is short:

- **free disk** on the repository's volume under `GATE_MIN_FREE_DISK_GB` (10): the early sign, since swap grows into it;
- **swap in use** over `GATE_MAX_SWAP_GB` (24), read from `sysctl vm.swapusage`; where the system does not tell it (Linux, CI), it is not judged.

A run that waits says so once a minute. After `GATE_HEADROOM_WAIT` seconds (900) it is refused with what is short, and takes no slot: starting it then makes the shortage worse for every session. `GATE_HEADROOM=off` runs anyway. `gate.py status` shows the reading and what is short, so a session can look before a heavy run it starts outside the gate. A light check takes no slot and is not held.

**What it does not cover.** Lean runs started without `gate.py hold` (a checker run directly, a scratch build) take the core checker's own Lean slots and do not look. A run already in a slot is not stopped when the machine becomes short. The swap limit of 24 GiB is a first setting, not a measured one: swap stood at zero when it was chosen, hours after the restart, and it is to be moved once a working day's readings are known.

**Checked:** six tests on given readings (`HeadroomTests`), never the machine's own.

### 3.11 What takes the disk, and what is made again (30 November 2026)

The afternoon after the machine's stop (§3.10), free disk fell from 93 GiB at 13:54 WIB to 35 GiB at 17:53. Measured then:

| What | Then | Grown that afternoon | Why |
|---|---|---|---|
| Linked worktrees | 30, 98 GiB | 8 new, about 24 GiB | each is a full checkout of 3.7 GiB |
| Lean cache, step entries | 160,000, 77 GiB | about 7 GiB | every passed step is kept; nothing was ever removed |
| Lean cache, scratch builds | 255 folders, 41 GiB | about 9 GiB | each scratch tree keeps up to 0.9 GiB of copies of step products |
| Swap | 7 GiB | 7 GiB | memory |

Of the step entries, 40 GiB had been read by no run for three days. The file system keeps each file's last read, so use is told from that and not from when an entry was made: entries made over a month earlier and still read every day stay.

**What was done, at Ren's word ("Yes, prune it").** One prune of the cache: 214 scratch folders not written for 12 hours and 105,433 step entries neither read nor written for 3 days, 68.4 GiB, with no error; free disk stood at 103.7 GiB after. Two package checkers run afterwards passed, compiling their 12 steps again in under two minutes: a checker that finds no entry runs the step, so a removed entry costs that time and nothing else. No receipt, run folder, salvage or worktree was touched.

**What now keeps it from filling again.**

- `python3 -B tools/machine/disk.py report` shows the free disk, the cache by last use and every worktree with whether it is clean and already on main. `prune` names what a prune would remove and removes nothing without `--apply`; the ages are `--scratch-hours` (12) and `--steps-days` (3). The integrator runs it at a train's start, or when `gate.py status` shows the disk short.
- `scratch_build.py` removes, at each build, the cache's scratch folders that no build has written for 12 hours (`BECOMING_SCRATCH_KEEP_HOURS`; a negative value removes none), never its own.

**What it leaves.** Step entries are still removed only by the tool, since the core checker's own code is part of every step's key and was not changed. Worktrees are the larger part and are their owners' to remove: fifteen of the thirty were clean with their commit on main when counted, though a session may still be using one it has just switched.

**Before a worktree is removed, look at what git ignores in it** (added that evening, after a mistake). `git worktree remove` without `--force` refuses only where an untracked or changed file stands. A file git ignores it deletes without a word, and a worktree's own `tmp/` is ignored: receipts, scripts and sketches that exist nowhere else can go with it. At 21:11 WIB the session of the merge's speed asked every session, at Ren's word, to remove its own finished worktrees, and its note said git's refusal protected such files. Row DT's session checked before removing, found 1.8 MB of build receipts and scripts under its worktree's `tmp/`, copied them out and reported it; the correction went to every session at 21:13. Twelve worktrees had been removed by then, two minutes after the note (free disk went from about 85 to 129 GiB), eleven of them before the correction.

**Whether those eleven lost anything, checked at Ren's word at 22:24 WIB: no sign that any did.** The folders are gone and the machine keeps no snapshot or backup, so this is read from what sessions did and listed, not from the folders.

- *Listed by their owners seconds before removal:* `ns-stage2-indexes` (ignored: the board's generated page and Lake's folder), `mp2-six-pieces-20261130` (the board's generated page), `whole-traditions-20261130` (none).
- *The other eight* (`kp2-20261130`, `math-logic-gaps-20261130`, `mp-install-20261130`, `mp3-cleanups-20261130`, `rs-residue-spectrum-20261130`, `rs2-classical-ends-20261130`, `sy-fold-pigeonhole-20261130`, `symmetry-ladder-20261129`): in the 1,573 Claude and Codex session transcripts written since noon of 29 November, no file tool wrote under an ignored path of any of them, and no shell command resolved to a `tmp/` or `work/` path inside one. The `tmp/<row>-<date>/` paths named beside them that were checked stand in the main checkout's `tmp/`, where the rows keep their scratch. A listing made inside `math-logic-gaps-20261130` at 13:12 WIB that day, the busiest of them (2,846 commands run inside it), showed no ignored path outside Lake's folder.
- *All eleven:* none was removed with `--force`, so no untracked or changed file went; each commit is on main. Checker run folders go to the Lean cache and not into a worktree.

What this cannot rule out is a file some program wrote into an ignored folder of one of the eight with no trace in a transcript; nothing pointed to one. The two scan scripts and their results are machine-local, in the main checkout's `tmp/ql-r-notes/removed-worktrees-check/`.

So, before a worktree is removed:

1. `git -C <worktree> status --short --ignored`, or `disk.py report`, which lists for each worktree the ignored paths that a run does not make again (`ignored_to_look_at`: not Lake's folders, Python's caches or the board's generated view).
2. Copy out what exists only there.
3. `git worktree remove <worktree>` from the main checkout, without `--force` and never `rm -r`; if its Lean folder's `.lake/packages` is a link, `unlink` the link first (§3.12).

- `python3 -B tools/machine/worktree.py new PATH --branch NAME` (or `--detach`; `--start REV`; `--lake`) makes a worktree as a copy-on-write clone of the main checkout. It adds the worktree without checking it out, clones the main checkout's tracked files into it, tells the index which commit those are, and lets git write only the files that differ: what the main checkout held uncommitted, which does not come along, and what differs at the commit asked for. An untracked file is never cloned. Nor, since 1 December, is a file staged in the main checkout and not yet committed: the files cloned are the commit's, not the index's. Until then such a file (a row's claim another session had staged, seen three times on 30 November by the session "Map progress report") was cloned, stood untracked in the new worktree, and the tool reported the worktree unclean. Measured on this repository at load 35: 41,637 files, 46 seconds, 0.04 GiB, against 3.7 GiB and some minutes for `git worktree add`. With `--lake` the Lean folder's packages and its build are cloned from the main checkout, never linked (§3.12), which is what a worktree needs before the gate's Lake test (§3.8). The result is an ordinary worktree; a file takes its own blocks only once it is written. Where files cannot be cloned it is `git worktree add` as before.

**Checked:** six tests of the disk tool, and three more that evening (the ignored paths named, a changed file making a worktree unclean, and git removing a worktree's ignored file without refusing, on a throwaway repository), and two of the scratch cleanup on made-up folders, the dry run and the prune on the real cache, one real scratch build with the cleanup in place; six tests of the worktree tool on a throwaway repository (clean at the commit, nothing uncommitted or untracked carried, modes and links kept, a detached start at an older commit) and one real worktree made and removed.

### 3.12 The shared packages are cloned, never linked (30 November 2026)

**What happened.** At 18:40:47 WIB on 30 November 2026 the folder `mathlib` vanished from the main checkout's `.lake/packages`, with its compiled files; the other eight packages were untouched. Seven worktrees had their `.lake/packages` as a link to that folder, as §3.8 then advised and as `worktree.py --lake` then did, so all of them lost Mathlib at once.

**How, as row NW's session reconstructed it** (no process log proves it; every fact fits):

1. A gate run in a fresh worktree reached `test_universal_kernel_tampers`, which runs `lake env lean`. With no packages there, Lake began `git clone mathlib4` into the worktree's own `.lake/packages/mathlib`. The test's time-out ended `lake` and left the `git clone` under it running.
2. The worktree's `.lake/packages`, a real folder holding only that unfinished clone, was removed and a link to the main checkout's packages put in its place, while the clone was still writing.
3. The clone, its folder gone, failed and removed the folder it had been cloning into, by path. That path now led through the link to the main checkout's `mathlib`.

Nothing in the gate, the disk tool or the worktree tool removes a package; the remover was a leftover process and the link gave it the way.

**How it was made whole, by row NW's session, at 19:00 WIB.** Nothing was downloaded. Lake runs of other sessions had cloned Mathlib's source back, since Lake clones a package it finds missing. Row NW staged a copy-on-write copy of another worktree's Mathlib source, ran `lake +leanprover/lean4:v4.30.0-rc2 exe cache get` in it, and found all 8,015 `.ltar` files of the pinned revision already in `~/.cache/mathlib`: they unpacked in 14 seconds. Once no clone was running into the shared folder, the staged `.lake/build` was renamed into place (renames only). Mathlib then held 8,022 compiled files where it had held about 3,650, and a file importing `Mathlib.Data.Real.Basic` and `UniversalKernel` compiled in 5 seconds. So while `~/.cache/mathlib` stands (417 MB), a loss of Mathlib's compiled files is a repair of seconds; `tools/machine/disk.py` reads and prunes only the Lean step cache and never that folder, and no other prune should take it.

**What changed.**

- `worktree.py --lake` clones `.lake/packages` and `.lake/build` file by file and never links them. A clone shares the disk blocks and nothing else, so whatever removes or rebuilds a package in one worktree leaves every other as it was. It clones nothing where files cannot be cloned, and it does not clone a main checkout whose Mathlib has no compiled `Mathlib/Init.olean`.
- §3.8's advice is corrected above.

**What stands open, for whoever holds each.**

- The worktrees that still link (six after the first was converted; three at 21:00 WIB, which `packages.py status` names) are to be given a clone in place of the link: remove the link itself (`unlink`, never `rm -r` or a path through it), then clone, as `worktree.py`'s `lake_ready` does.
- The shared packages made read-only once whole, so that anything trying to remove or rebuild them fails at once: done that evening, §3.13.
- Before replacing a folder a process may still be writing, look for that process: a time-out that ends a parent does not end its children.
- Row NW has, on its own branch, a check in `test_universal_kernel_tampers` that fails at once with instructions when the packages or the built library are missing, so Lake is never started where it would clone.

**Checked:** eight tests of the worktree tool, among them the removal of a package inside a worktree leaving the main checkout's whole, and a main checkout without a built Mathlib not being cloned. **Measured once the packages were whole:** one worktree's link replaced by a clone, 120,302 files in 27.9 seconds at load 50, 0.03 GiB taken against 7.9 GiB shown; the main checkout's packages were not touched.

### 3.13 The shared packages are read-only between repairs (30 November 2026)

At Ren's word that evening ([his words](../../../../../sources/15-codex-theory-conversations/2026-11-30-please-lock-the-shared-packages.md)) the main checkout's `.lake/packages` has no write permission, on its folders and on its files. Whatever tries to remove, replace or rebuild a package there fails at once with "permission denied" and the compiled files stay; the removal by path that took Mathlib at 18:40 (§3.12) would have failed on its first file. The tool is `tools/machine/packages.py`:

```
python3 -B tools/machine/packages.py status    # whole? locked? hash files Lake would rewrite; worktrees that link here
python3 -B tools/machine/packages.py lock
python3 -B tools/machine/packages.py unlock    # for a repair; lock again after it
```

**Why nothing that works is stopped.** In the 110 minutes after the repair, with a train and its gate running, no file in the shared packages was written. A file importing Mathlib and Aesop compiled over read-only packages (`lake env lean`, exit 0), and so did a Lake build of a library over Mathlib, both with nothing changed (3,499 jobs replayed, 6 seconds) and with a source changed (its module rebuilt).

**The one thing Lake did write there, found by the first trial.** That first build over read-only packages failed on two Mathlib modules, each on a `.hash` file. The restore from Mathlib's prebuilt files (§3.12) had left seven of its 48,115 hash files one or two characters short: a hash whose sixteen hexadecimal characters are all digits had lost its leading zeros (`0687536021318021` stood as `687536021318021`). Lake does not accept the short form, works the hash out again and writes it back on the first build that reads the module. Run over a writable clone, Lake wrote all seven, and each was the old value with its zeros back. So `lock` first writes exactly that on every hash file that holds fewer than sixteen hexadecimal characters and nothing else, and a build over the locked packages has nothing left to write. A later `lake exe cache get` can leave short ones again; `lock` settles them each time.

**Git's index.** Removing write permission moves every file's change time, and git can no longer write its index in a locked package, so each `git status` Lake runs there would read every source file again, for good. `lock` therefore refreshes each package's index once, with `.git` writable for that moment only.

**Clones stay writable.** A clone takes its source's permissions, so `worktree.py --lake` gives the owner's write back on a clone of locked packages: a worktree's own packages are its to rebuild, and nothing done to them reaches the main checkout's. A hand copy needs the same (`cp -c -R` then `chmod -R u+w`).

**A repair** is `unlock`, the repair (`lake +leanprover/lean4:v4.30.0-rc2 exe cache get` in the package, §3.12), `lock`. `lock` refuses a Mathlib with no compiled `Mathlib/Init.olean`, a link, and a folder that is not there.

**What it does not do.** The permission is the owner's to give back, so it stops an accident, not an intent: a process that first changes the permission can still write. A worktree that still links its packages to the main checkout's now gets "permission denied" where it would have written through the link, which is the wanted outcome; the three that stood at 21:00 are named by `packages.py status`. Lake started with another toolchain than the pinned one would try to rebuild the packages and now fails at once instead of removing their compiled files.

**Checked:** six tests of the tool on made-up packages (the zeros put back and no other file changed; nothing written, removed or replaced after a lock, by `rm -rf` or a recursive removal; unlock and a second lock; git reading a locked package as clean; a link, a missing folder and a Mathlib that is not whole refused) and one more of the worktree tool (a clone of read-only packages is writable and the main checkout's stay read-only). **Tried on a worktree's own clone before the shared folder:** the lock in 10 seconds, the two builds above, and `rm -rf` of a compiled file refused.

## 4. Part 3: trains

When landings are ready together, they go as one train under the Queue line's order, which still decides who boards.

- Each landing's head clause stands on the Queue line.
- The lander merges the branches in that order into one branch. Each landing keeps its own commits and, at the end, its own landed clause.
- The lander runs the steps that write once, then the gate once on the merged tree.
- A red names the landings whose own change reaches the failing check (`--train`). Those leave the train and the rest go on.
- Owners resolve merge conflicts within a train; the coordinator settles disputes over order.

A train costs one render, one strict check and one core run, however many landings it carries. It is worth the most for Lean. A batch of liftings costs as much as its lowest-reaching member (§5), so the root's unification lands as trains of batches.

## 5. Lean runs for the root's unification

From the Lean map ([measurements/](measurements/map-lean-speed.md)): a core run costs about 4|U|+2 Lean steps, where U is the changed modules and everything above them. Changing any of the 25 lowest modules (Prelude has 372 dependents, Grammar 369) is a near-full run; a module with only the root above it adds about four steps. So:

1. **One landing per batch of liftings, never one per module.**
2. **Batches bottom-up** by the import graph (depth 41). A lift that keeps the model law's name and statement, the grammar law below proving it (board rule 9), needs no edit to the modules above. Those only recompile.
3. **The base batch first.** Every lift touching the 25 low modules goes in one batch.

The checker itself can be made faster without changing what it checks. In order of saving for risk:

- the environment audit in one pass: most of the 80 to 115 s tail every changing run pays;
- one driver per module for the audit and the signatures, about a quarter of the steps;
- skipping the root's empty drivers;
- a lock per step key, so two runs of one tree never run a step twice;
- a machine-wide cap on Lean processes, through the gate's slots;
- recording each step's time;
- one task builder shared with `scratch_build.py`.

Removing `import Std` from GenerativeCore would save about a quarter of the steps, but it changes a foundation module that 467 receipts bind, so it is a decision, not a speedup. These are GT2 (§8). They come before RU, after the atlas plan's objectives.

### 5.1 GT2: what was done, and measured

GT2 (5 November 2026) gives the checker, the fallible-inquiry checker and `scratch_build.py` one plan of a run's steps (`lean_plan`) and one runner of a step (`lean_step`). Each part keeps what is checked the same, and says why:

- **The environment audit in one pass.** It lists the environment's constants once and sorts them by module, each module's constants in the list's order, so its messages are the old ones in the old order. On the core's 386 modules its output was byte for byte the old driver's, in 27 s where the old driver took 90 s; the rest is `collectAxioms`, unchanged ([harness](gt2/measure_environment_audit.py), [result](gt2/out/environment-audit-core.json)).
- **A lock per step key.** A step not in the cache runs under its key's lock and is looked up again once the lock is held, so a second run wanting the same step waits and then reuses it.
- **Lean processes in the machine's slots** (`BECOMING_LEAN_SLOTS`, by default the cores): every Lean process of the three tools takes one while it runs, its timeout starting once it has it.
- **Each step's seconds** in the receipt (`lean_steps.seconds`, `wall_seconds`) and in the cache entry.
- **The compiles from the prelude keyed by their inputs alone.** Without the old tag, a module whose bytes and imports do not change when `import Std` is removed (32 of them, those below GenerativeCore) has its module's compile key: it is the same command on the same bytes with the same imports, so it is the same step.
- **Imports parsed once in a run**, about 8 s of the run's Python.
- **One task builder.** A scratch build now takes the checker's own steps for the modules it names, its signatures and its compiles from the prelude included, so a landing reuses them.

The evidence, on one tree: a run of the new checker beside one of the old gave receipts whose 29 non-run fields are equal and which list the same 1,544 steps. Keys changed only where inputs did: the environment audit and the 386 compiles from the prelude, 32 now their modules' keys ([comparison](gt2/compare_receipts.py), [result](gt2/out/compare-first-run.json)). In that run 356 steps ran under the new runner; its Lean part took 58 s on a machine at load 22. A scratch build of two unchanged modules reused all 270 of its steps. A comment added to one module ran its audit, signatures and compile from the prelude, and the compile, the same step, waited on the lock and was reused. Twelve unit tests cover the runner, the lock, the slots and the plan ([tests](../../../../../tools/research/tests/test_checker_steps.py)).

Two items were measured and left:

- **One driver per module for the audit and the signatures.** Each driver costs about 0.3 s ([result](gt2/out/drivers.json)), so merging them saves about 115 s of processor time and 20 s of a full run's wall time. It would change the `<Module>Signatures.log` layout that kits read statements from, so it is not done. That holds so far (5 November 2026): it lapses if drivers grow costly or kits stop reading the logs by name.
- **Skipping the root's empty drivers** saves about 0.6 s, which is not worth a different receipt.

Two readers read the change, one for what is checked and one for concurrency. They found no change to what is checked. They made eight findings, six of them distinct, and two were medium: the slots were claimed for every periphery checker, and the removed-lock test could not fail. All were taken. A failed or interrupted run stops the steps still waiting, a file system that cannot lock takes no lock, and the lock test was shown to fail without the inode check. A second reading of the fixes found nothing high or medium. Its four lows were taken too. The holder of a step's lock now touches the lock's file at least every ten seconds, while it waits for a slot and while Lean runs, and a waiter goes on without the lock only after two minutes untouched, so a slow holder is never passed. A wait for a slot ends only when one is free or the run stops: a deadline there would let a starved step run outside the cap. Each of these rules has a test, each shown to fail when its rule is removed.

The first measured runs:

- **The fallible-inquiry receipt, stale since 31 October, renewed through `gate.py hold`.** It passed: 4 steps ran in 3.7 s of Lean, and 41 were reused. Of its five minutes, about 80 s were the wait for a gate slot and about 215 s the checker's own Python, finding the receipts that bind its 41 inherited modules (§8). Its three records bind FallibleInquiry.lean's own bytes through the 31 October run, and those bytes have not changed, so none was rebound.
- **BoundaryModels' current bytes (AA's E11).** No checker run can bind them. The pre-spine checker (`lean/check.py`) requires its modules byte for byte as preserved on 6 October, and the 16 October comment on the first line of BoundaryModels (and of Depletion) fails that before any Lean runs. Binding them needs a new checker for the pre-spine modules, or the comment's removal; that is the record owner's choice. E11 keeps its fallback wording.

**The runner in the key.** Before GT2, a step's key covered the toolchain, the binary's sha256, the step's label, its bytes and the keys of its imports, and nothing of the checker's code, the argument vector or the directory a step ran in, so a change to what a step runs was invisible to the cache. At the coordinator's word, every key now holds the runner (`RUNNER`, the receipt's `runner_sha256`): a digest of the code that finds Lean, makes and writes a step's arguments, drivers and files, runs it and keeps and restores its outputs (`resolve_lean`, `source_file`, `imports_of`, `step_key`, `module_keys`, `reuse`, `store`, `lean_plan`, `write_files`, `lean_step`, `run_lean`). All three tools take their steps from `lean_plan` and run them through `lean_step`, which writes each driver itself, so the code that shapes a step is the code in the digest. The digest reads the code as tokens, leaving out comments, docstrings and line breaks inside brackets but keeping statements and blocks, so a change to wording or layout leaves the cache whole, and a change to what a step runs changes every key by itself. An f-string is read whole, as Python 3.11 reads it, since from 3.12 the tokenizer splits it; the digest is the same under Python 3.11, 3.12, 3.13 and 3.14 on this machine. It goes into `step_key`, so the 95 tools that compute keys through it agree with the checker. About 40 of them run Lean with their own code and store results under those same keys, so a key alone cannot say which code made its entry. Each entry `lean_step` keeps therefore names its runner, and the three tools reuse only entries their runner wrote; another tool's entry under the same key is read by that tool and never by them. The digest does not cover the rest of the checker (what a receipt reports, the locks and slots), the environment Lean is given, the toolchain's own library files, or what the periphery checkers that run Lean themselves do until they move onto the runner. For those the rule stays: a change to what a step runs needs one fresh run before anything reuses the cache. A change to the runner also changes every key, so the generators that read the core's modules by key (the shared laws, through `boundary.py`) are run again after the core run, as the gate's steps already order.

The comparison run took 1,188 of its steps from the cache the old checker wrote, so its equal fields show that the new checker reads the old results as the old one did; they are not the new code's own results throughout. GT2 therefore lands with one fresh run of the new checker on the merged tree, at the coordinator's word: the checker's phase end. With the runner in the key, no later run can reuse a step the old checker kept. Every step is run by the new code, and each step's log and output digests are compared with the old checker's cached results ([comparison](gt2/compare_steps.py)). That run's receipt is the one committed. The weekly fresh run in CI and the run before a push remain.

The fresh run (core receipt `20261104T201844.426739Z`) ran all 1,544 steps with the new runner in 219 s, 206 s of it Lean, and about 1,100 s of processor time, at load 16 to 24. Every step's log and output digests are the old checker's, 1,544 of 1,544, the compiled modules included ([result](gt2/out/compare-fresh-steps.json)). The 28 receipt fields compared are equal, and every key changed, since each holds the runner. The inherited receipts gained only the fallible-inquiry receipt renewed before the run, and lost none ([result](gt2/out/compare-fresh-receipt.json)). The fallible-inquiry receipt was then renewed from it (`20261104T202342.059457Z`), its 40 reused steps all the fresh run's, and a scratch build of two modules reused all 270 of its steps. The eleven records bound to the two renewed files were re-pointed with `repoint.py` after reading them, and the shared laws were regenerated.

## 6. The text changed

- **AGENTS.md, Working together.** Before landing:
  - run what writes and commit it;
  - pass `make gate` on the merged tree, with the area checks it does not yet run;
  - `make gate FULL=1` runs the whole set at a phase's end and before a push.

  The gate keeps passes by tree and reruns only what a move of main reaches. Landings ready together go as one train, each keeping its own clauses. Heavy runs go through the gate or `gate.py hold`, which share slots among this repository's worktrees, after a look at the machine's load.
- **AGENTS.md, Records and text.** The gate lists the live lines that link what a landing changed, a start and not the whole set.
- **RESULT-WORKFLOW, landing.** The lander's order in one place: head clause, merge, steps that write, landed clause, gate, re-read, fast-forward. Use a worktree you own, switched to the branch, not a new one per rehearsal. Run the gate in the background and report what it reused. The `restated` list goes to a reader other than the author.
- **RESULT-WORKFLOW, Markdown drift.** The drift comparisons are kept outside the repository by the texts compared.
- **The board's rule 5.** Heavy runs take this repository's slots, and landings go in the queue's order; trains as in §4. This is edited at landing, on the board as it then stands.

Before-copies: [AGENTS](../../../../history/2026-11-04-instructions/AGENTS-before-gate.md), [RESULT-WORKFLOW](../../../../history/2026-11-04-instructions/RESULT-WORKFLOW-before-gate.md). GT lands under the rules it replaces, with AA's plan and Phase 0 in the same landing and the old checks run in full. The new rules apply from the landing after it.

## 7. What could go wrong

- **A rule misses an input,** so a check is skipped that would fail. The guards:
  - the strict check reads every path but three it is shown not to read;
  - a stale rule fails the gate, and a path in a new top-level area selects everything;
  - each rule's reason is stated beside it, for a reader other than its author;
  - the full set runs at each phase's end and before each push, and CI runs the check and the tests on every push.

  A path inside a known area that a narrow rule should name but does not is caught only by these. The soundness reviewer's GLOSSARY.md case was one.
- **A cache hides a change.** Passes are keyed by tree, ancestry, the command as run, the checkers' code and their versions; the drift cache by the two texts' bytes, with the same algorithm and Python. Neither can return a result for different inputs.
- **A slot holder hangs.** A slot holds one run and never waits on another, so slots cannot deadlock. The kernel frees a dead holder's lock, and a hung run blocks one slot until its own timeout.
- **A train hides which landing broke.** The gate names, under each failing check, the landings whose change reaches it.
- **The board guard refuses a legitimate rewrite.** `GATE_BOARD_REWRITE` with a reason, printed with the pass.
- **A freeze changes legitimately.** `GATE_FROZEN_ACK` names each file with its reason, so the change is deliberate and on the record of the landing.

## 8. What comes next

- **GT2, the Lean checker** (§5.1): done 5 November 2026, with an independent reading of the checker; the merged drivers measured and left.
- **A periphery checker's inherited receipts, done in GT2b (5 November 2026).** `receipts_for` walked every passed receipt, about 160 MB of JSON, once for each inherited module: about 215 s of processor time for the fallible-inquiry checker's 41 modules, against 5 s of Lean ([profile](gt2/out/fallible-profile.txt)). Each receipt's bindings are now gathered once (`bindings`). On every receipt each checker reads (814 for the core, 1,293 for the fallible-inquiry checker), for the 44 modules the two ask about and 19 more, the index gives the walk's lists, 63 of 63, in 11 s where the walk took 295 s ([comparison](gt2b/compare_receipts_for.py), [result](gt2b/out/receipts-for-equal.json)); a seeded test over random receipts covers both branches and the artifact exclusion. It shapes no step, so the runner's digest and every key are unchanged.
- **The other periphery checkers onto the runner.** 29 periphery checkers still run Lean themselves, outside the slots and the step locks. Each moves onto `lean_step` at its next renewal, in one batch, as `check_fallible_inquiry.py` did.
- **GT3, the tests on fixtures.** Thirteen test files assert on the live records today, so a landing that touches a record runs most of the suite. The test map gives the way out:
  - move the live assertions the strict check does not yet make into it: the regions, the front-page rules, the stock against the standard boundaries, the shape of the shared laws;
  - drop those it already makes;
  - move the thirty tests whose only live use is a fixture onto a temporary root.

  Each test then runs only when its code changes ([map](measurements/map-test-suite.md)).
- **E30**, found in Phase 0 of the atlas: an explicit `<a id>` or a `###` anchor a record cites locates no section, so 39 citations are not protected from drift. Fixing it will show drift on main that then needs reading, so it is its own item.
- **The area checks no landing runs**: the periphery checkers (the fallible-inquiry receipt first) and the move receipts. Each joins the gate with its inputs once it passes. The RO, ZH and Y verifiers joined as RAE's test (`test_classical_verifiers`), given their inputs by GT2.
- **The freeze records with no paths**, and the seven standing mismatches: for their owners, through the coordinator.

## 9. The coordinator's requirements

The coordinator sent ten requirements on 4 November before any slot was asked ([text](COORDINATOR-REQUIREMENTS.md)). Each is met as follows.

1. **A clean tree, keyed by its hash, plus the checkers' code and Python; never the shared checkout.** §3.1, §3.2.
2. **The landing order:** the head clause first, the merge, the render committed, the checks on the merged tree, the Queue line re-read, a fast-forward only. No cache lets a stale page or a changed hash pass. §3.1, §3.2, RESULT-WORKFLOW.
3. **A board guard.** §3.5.
4. **Board-only commits in gaps only,** needing only links and the board's parse. §3.5, §3.2.
5. **Freeze integrity derived from the hash files, and the review packet's check.** §3.6, §3.1.
6. **A missing path fails, and an unplaced one selects everything.** §0, §3.1.
7. **The push screen outside the research checks.** The coordinator's script, copied unchanged into `tools/research/push_screen.sh`, run by `gate.py push` (`make gate-push`) from the remote's main read by `git ls-remote`. A binary or a new file over 2 MB is a finding to look at, passed when `GATE_PUSH_ACK` names it. A core run's receipt also passes: every core run adds one of about 5.3 MB at `becoming-checks/<stamp>/verification.json`, so the size rule flagged every Lean landing, and the wrapper passes a file there that parses as a receipt whose `utc` is that stamp (GT2b, 5 November 2026; the script itself is unchanged). Every other finding fails. Pushing stays Ren's.
8. **Load:** slots shared by this repository's worktrees, the core run included, a dead holder's lock freed, no second copy of a run, and a red rerun alone. §3.3, §3.7.
9. **Trains:** each landing keeps its own commits and clause, and the Queue line decides who boards. §4.
10. **Before-copies** in `_process/history/…-instructions/`, linked from AGENTS.md's header. §6.

## 10. The reviews

- **The tests' author** wrote 77 tests against the tool's stated contract and found twelve bugs. The worst four: a change to a check's own code did not select it; train attribution was always empty; a pass could be kept for a tree the check never read; and the shared-checkout guard missed the shared checkout when run from another directory. All twelve are fixed, and their tests pass. Eight more tests cover what the readers found. 85 tests pass in about 50 s.
- **The soundness reader** found five high gaps, all fixed:
  - round pins went unread;
  - freeze records with other names went unread;
  - a root-level file a dossier quotes selected no check;
  - the full set reused a landing's frozen pass;
  - nothing checked that the core run ran.

  It also asked that a pin's salvage commits be allowed beside the one on main, and that only true head clauses be exempt.
- **The text reader** found the rules claiming more than the tool does: the strict check "never" reused, a "machine-wide" slot, the restatement list as "every" page that restates. It also found the dropped "area's own checks", a missing landing order and figures off against their sources. All are corrected above.
