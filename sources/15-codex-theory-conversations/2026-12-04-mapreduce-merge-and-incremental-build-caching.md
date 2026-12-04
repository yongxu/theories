# Ren: MapReduce Tree-Merge and Incremental Two-Tier Build Caching (`BO2`)

4 December 2026, ~22:45–22:50 WIB. Ren's words in Antigravity Desktop chat in `/Users/ren/theories` (conversation `071e6649-453f-48dd-a0bb-e941cc53168d`), preserved verbatim; AI context separated.

## Verbatim messages from Ren

### Message 1 (`2026-12-04T22:45:52+07:00`)

> 为什么这里要是串行的？其实相近的可以先 merge，然后再一起 merge，类似于 mapreduce，可以大幅加快我们的速度。

### Message 2 (`2026-12-04T22:47:37+07:00`)

> 对于内存问题来讲，我们为什么要一次跑这么多？我们少 build 不好吗？很多时候当你 build 完，然后 build 其中的绝大多数的测试，只是在被一遍一遍完整地执行，这其实是一个我们可以最快地加速的点。

### Message 3 (`2026-12-04T22:49:30+07:00`)

> 是的，都很重要，请完全做完。

### Message 4 (`2026-12-04T22:50:08+07:00`)

> 先做完，提速、耗时对比什么的都不重要，先把整个 workflow 的速度上上去。

## AI reading (not Ren's words)

- Establishes Board Row `BO2` (`_process/board/rows/BO2.md`, `order: 154`) in isolated worktree `.claude/worktrees/bo2-incremental-builds` (`antigravity/bo2-incremental-builds-20261204`), strictly local per Rule 7:
  1. **Per-paper content-addressed incremental cache in `papers/verify_collection.py`**: hashes paper directory files, manifest, cited `.lean` sources, and cited JSON receipts in shared `<git-common-dir>/paper-collection-cache-v1.json`, adding `--only`, `--fresh`, and `--no-cache`.
  2. **Selective low-RAM Lean target builder (`tools/machine/worktree.py build-target`)**: auto-syncs `.olean`s via APFS CoW from `main`, skips fresh targets, and builds only stale modules/libraries under `LEAN_NUM_THREADS=2` and `BECOMING_LEAN_SLOTS=3`.
  3. **Shared two-tier content-addressed check runner (`tools/research/fast_check.py`)**: separates `inner` loop checks from `seal` checks and shares verified pass stamps across worktrees and merge trains via `<git-common-dir>/fast-check-cache-v1.json`.
  4. **Rule 11 (`_process/board/rules.md`) & `_process/board/now.md`**: codifies MapReduce tree-merge (domain-local reduce before `HC1` global reduce) and two-tier incremental verification.
