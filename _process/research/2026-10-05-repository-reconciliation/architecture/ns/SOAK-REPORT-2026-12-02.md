# Row NS Soak Audit (Tests 2–4 & Stage 2/3 Performance)

*Audited read-only on `2026-12-02` in `/Users/ren/theories/.claude/worktrees/p1-p3-synergy` over git range `e11bf4bd0^..c7ec187131` (`2026-11-30 16:13:15 +0700` to `2026-12-02 22:01:41 +0700`, ~53.8 hours of live multi-session operation).*

## Scope & Corpus Counts

- **Total commits in `e11bf4bd0..HEAD`:** `1,192` (`951` non-merge, `241` merge; `327` first-parent commits). Including `e11bf4bd0` itself: `1,193` commits (`328` first-parent).
- **Commits touching `_process/board/**` or `_process/BECOMING-WORKBOARD.md` (`e11bf4bd0^..HEAD`):** `328` total (`288` non-merge, `40` merge). Excluding `e11bf4bd0`: `327` (`324` post-cutover descendants of `e11bf4bd0`, plus `3` pre-cutover side-branch commits merged later: `4b1b61151`, `67f5bc18d`, `f44a6faf4`).
- **Tracked `_process/BECOMING-WORKBOARD.md` touches:** `0` post-cutover commits touched `_process/BECOMING-WORKBOARD.md` (the only 2 touches in `e11bf4bd0..HEAD` were `4b1b61151` and `f44a6faf4`, both on pre-cutover branches).
- **Unit tests (`HEAD`):** `python3 -B -m unittest tools/research/tests/test_board.py tools/research/tests/test_stores.py` — `23/23` passed in `17.332 s`.

---

## Test 2 — Sweeps (`stores.py` / `gate.py` & `merge --ff-only`)

**Verdict: Partial pass with two real gaps observed (same-session multi-row commits unflagged at commit time; one same-ID cross-session collision undetected by `stores.py`; one `merge --ff-only` block on an uncommitted row).**

1. **`stores.py owners e11bf4bd0^..HEAD`:** Exited `1` with **21** file flags across **10** commits (`11` board-row flags across `4` commits; `10` `wisdom-passes` flags across `6` commits):
   - `9e1443925` (`_process/board/rows/EV23.md` modified under `"Claim row EV24: ...; row EV23 frozen..."`, no `Reason:` line).
   - `3fdd638c8` (`_process/board/rows/EV24.md` modified under `"Claim row EV25 ...; row EV24 frozen..."`, no `Reason:` line).
   - `fc3ac529b` (`_process/board/rows/NW.md` and `WAY2.md` modified under `"Board: row NW's third round claimed ...; row WAY2's tip after merging main"`, no single row in subject, no `Reason:` line).
   - `1770ed112` (`_process/board/rows/FW1.md`, `FW2.md`, `FW3.md`, `FW5.md`, `FW6.md`, `FW7.md`, `FW8.md` modified under `"Board: rows FW1–FW8 built, second-read and frozen..."`, no single row in subject, no `Reason:` line).
   - **Owner analysis of the 4 flagged board commits:** None were cross-session sweeps; each was one session updating multiple rows it owned (`EV`, `THEWAY`, `WS` wave-1) without adding a `Reason:` line. They landed on `main` because no `pre-commit` hook enforces `stores.py` / `board.py check` on direct `main` commits, and `board.py check --base main` only inspects `merge_base(main, HEAD)..HEAD`.
   - **Multi-row commits with `Reason:`:** Out of `15` post-cutover non-merge commits touching `>= 2` existing `rows/` or `closed/` files, `13` carried explicit `Reason:` lines (`d103c72f3`, `9261c2ad7`, `407a66f7a`, `8f3327ac5`, `752eecbd8`, `1a90c0a97`, `a7e9e5ce8`, `a2b4d0a40`, `3a0e0f228`, `6633ae65a`, `28d592ddf`, `3787cd0d5`, `cf5e0b664`), and `2` did not (`fc3ac529b`, `1770ed112`). Overall, `22` board-touching commits carried `Reason:` lines.
2. **Same-ID cross-session collision missed by `stores.py` (`7bf40cf593` → `5960e5fc5d` → `22e94e5ae`):**
   - At `2026-12-01 03:41:25 +0700`, `7bf40cf593` added `_process/board/rows/MP10.md` (`order: 78`, `"topology, logic, maths and philosophy of science gaps"` session).
   - Five seconds later (`03:41:30 +0700`), `5960e5fc5d` committed the fork session's uncommitted `rows/MP10.md` (`order: 70`, `"Mathematics and philosophy gaps (fork)"` session) **under the first session's commit message** (`"Claim row MP10: what row MP's line still owes after MP7..."`), overwriting the first session's `MP10.md`.
   - `stores.py owners` did **not** flag `5960e5fc5d` because `front:item` is `MP10` (matching `Claim row MP10` in the stolen subject), not a session identifier. The first session recovered 26 seconds later (`22e94e5ae`) by re-claiming as `MP11` with an explanatory `Reason:` line.
3. **Recorded `merge --ff-only` blocks:**
   - **1 recorded fast-forward block** on `_process/board/`: commit `6ab18e834` (`2026-12-01 03:36:51 +0700`, Train TR-30L) records: `Reason: the owner's session was not reachable, and the uncommitted edit blocked the fast-forward; the text is the owner's, unchanged.` An uncommitted edit to `rows/NPF.md` in the shared checkout (`/Users/ren/theories`) blocked Train TR-30L's fast-forward; the integrator archived it to `/Users/ren/theories/tmp/board-unincorporated/` and folded the paragraph verbatim into `closed/NPF.md`. (Separately, `a3905e308` repaired branch-only links in `MP6.md` under `Reason:` so `links` could pass during WS's landing.)

---

## Test 3 — Stale View & Hook Coverage

**Verdict: Hooks are intact and 0 stale views were found where the view exists; however, APFS-cloned worktrees created via `tools/machine/worktree.py new` lack `_process/BECOMING-WORKBOARD.md` until a checkout/commit/merge occurs.**

1. **Hook coverage:** `/Users/ren/theories/.git/hooks/` (shared across all worktrees) has executable (`0755`) `post-checkout`, `post-commit`, `post-merge`, and `post-rewrite` hooks, all containing the exact `HOOK_LINE`:
   `[ -f tools/research/board.py ] && [ -d _process/board ] && python3 -B tools/research/board.py view --quiet || true  # row NS: the board view`
   (`/opt/homebrew/bin/git-lfs` is present on PATH; no `pre-commit` hook exists.)
2. **Current worktree (`/Users/ren/theories/.claude/worktrees/p1-p3-synergy`, at `HEAD` `c7ec187131`):**
   - `python3 -B tools/research/board.py view --rev HEAD` renders cleanly (`162,915` chars / `163,401` UTF-8 bytes, sha256 `2fb593e31c42f68c48138aa2b2c2738a8c024a190ec1375667b248dcd068f5e9`), matching `board.view()` on the working tree (which has clean `_process/board/`).
   - `_process/BECOMING-WORKBOARD.md` **does not exist on disk** in this worktree (and `.git/worktrees/p1-p3-synergy/board-view.sha256` does not exist).
3. **All 17 worktrees (`git worktree list`):**
   - **12 / 12** worktrees that have `_process/BECOMING-WORKBOARD.md` on disk match their own `HEAD` byte-for-byte (`0` stale-view discrepancies), including the main checkout (`/Users/ren/theories`, at `6e3feb8e5`, `164,461` bytes, sha256 `b1060c51d1a69e8c895b414c3aa9bbe7ea6a5c9ac148d3cefbacf359036ef468`, mode `0444`, `.git/board-view.sha256` present).
   - **5** worktrees lack `_process/BECOMING-WORKBOARD.md` altogether (`p1-p3-synergy`, `s1a-barnum-necessity`, `s1b-catalytic-open`, `s1c-open-site-cap`, `s1d-rule9-joins`). Root cause: `tools/machine/worktree.py new` uses `git worktree add --no-checkout` + APFS `clonefile` + `git read-tree` + `git reset --hard`, which bypasses git's `post-checkout` hook.

---

## Test 4 — Lost Edit & Row/Queue Conservation

**Verdict: Pass on row conservation and view-edit guard; 1 early NS queue-file replacement (`2b684f4e6`) and 13 post-landed queue annotations noted.**

1. **`tmp/board-unincorporated/`:**
   - Absent in `/Users/ren/theories/.claude/worktrees/p1-p3-synergy/tmp/`.
   - Present in the main checkout (`/Users/ren/theories/tmp/board-unincorporated/`) with **2** files from Train TR-30L (`6ab18e834`, 2026-12-01 03:36): `NPF-row-uncommitted-20261130T2322.md` (`3,544` bytes) and `NPF-row-uncommitted-20261130T2322.patch` (`4,874` bytes). **0** automated `<UTC>-BECOMING-WORKBOARD.md` captures from `board.py write_view()` exist, indicating no direct edits to the read-only `0444` view had to be rescued.
2. **Row conservation (`rows/` vs `closed/`):**
   - `113` unique row files ever existed in `_process/board/rows/` or `closed/` across `e11bf4bd0..HEAD`.
   - At `HEAD`: `21` files in `rows/`, `92` files in `closed/` (`21 + 92 = 113`), `0` overlap, **`0` deleted rows**. (`24` closures appeared as `D rows/<ID>.md` + `A closed/<ID>.md` under default `git diff-tree -M` only because the row text was rewritten in the closing commit; `4c624e5bc` reversed `closed/SX.md` back to `rows/SX.md` when TR-30J closed it early, and `SX.md` later closed to `closed/SX.md` in `752eecbd8`/`d88631079`.)
3. **Queue conservation:**
   - `56` unique queue files ever existed; `55` exist at `HEAD` (`55` in `queue/`, `0` in `queue/archive/`).
   - `1` deletion: `2b684f4e6` (`2026-11-30 16:29:57 +0700`, 16 minutes after cutover) deleted `20261130T091315Z-NS.md` (`state: head`) and added `20261130T092956Z-NS.md` (`state: landed`) instead of editing the file in place.
   - `0` queue state regressions (`MOVES` respected); `13` queue files received post-`landed` text amendments (gate counts/clarifications).

---

## Stage 2 / Stage 3 Performance & Index Lag

- **Measured read-only at `HEAD`** (`43,034` tracked files, `538` filings in `sources/15-*` and `sources/16-*`, `745` records, `3,637` `.lean` files):
  - `indexes.render()` in-memory: **`4.706 s`** across `6` index pages (`229,281` total chars; `_process/DIRECTIVE-INDEX.md` is `123,514` chars).
  - `python3 -B tools/research/research.py check --indexes`: **`9.259 s`** wall-clock (`3.12 s` user, `1.94 s` sys), `0` stale indexes (`"differ": [], "errors": []`).
  - Well within `DESIGN.md` Test 5's `~30 s` budget (baseline in `DESIGN.md` was `6.2 s` render / `3.8 s` check).
- **Observed Stage 2/3 workflow usage:** `10` commits in `e11bf4bd0..HEAD` ran `research.py render --indexes` explicitly (`c742197f1a` noted a missed `render --indexes` after fast-forward `b045320406`).
