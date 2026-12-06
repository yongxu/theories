# Ren: Accelerate Merges and Local MacBook Development Speed (`BO4`)

6 December 2026, ~13:34–13:40 WIB. Ren's words in Antigravity Desktop chat in the local repository (conversation `ce7ec221-0403-4527-8181-3df5aa37b7ac`), preserved verbatim; AI context separated.

## Verbatim messages from Ren

### Message 1 (`2026-12-06T13:34:56+07:00`)

> 我觉得现在 merge 的速度是我们整体项目的瓶颈，可以思考一下我们有没有什么好的办法。我们怎样可以最快速地推进这个项目的进展，在这台本地的 MacBook 上。

### Message 2 (`2026-12-06T13:39:57+07:00`)

> 好的，请开始，都做了吧，大幅增加我们的开发速度。

## AI reading (not Ren's words)

- Establishes Board Row `BO4` (`_process/board/rows/BO4.md`) in isolated CoW worktree `.claude/worktrees/bo4-merge-speed` (`antigravity/bo4-merge-speed-20261206`, strictly `EXACT_LEAN=0` and local per Rule 7):
  1. **Batch Git object reader in `tools/research/board.py`**: single `git ls-tree` + `git cat-file --batch` instead of ~750+ per-file `git show` subprocesses (`~33s -> <0.5s`).
  2. **Sound incremental `secrets` and `links` in `tools/research/research.py` + `tools/research/gate.py`**: add `--base` diff-scoped secret scan and sound anchor/deletion-guarded incremental link check (`gate.py run` uses `--base` on incremental runs while `FULL=1` keeps full-repo scans).
  3. **Automated deterministic merge-train engine (`tools/research/merge_train.py`)**: `<git-common-dir>/train-queue/` dropbox decoupled from `main` (preventing `main`-head livelock), hot-worktree batch merging with conflict isolation, auto-render/catalog support, gate execution, and atomic `--ff-only` with auto-retry on `main` movement.
  4. **Decouple hardcoded periphery counts (`tools/research/check_foundation_freeze.py` + `_process/FOUNDATION-FREEZE-v1.json`)**: support `"count_mode": "at_least"` (non-regression floor + strict integrity checks) so adding a new verified module stops requiring multi-file exact-count boilerplate commits.
  5. **Local Git performance config & `Makefile` / Rule 11 shortcuts**: enable `feature.manyFiles`, `core.untrackedCache`, `core.fsmonitor`, `core.commitGraph`, `fetch.writeCommitGraph`, and expose `train-status`, `train-run`, `secrets-fast`, `links-fast`.
