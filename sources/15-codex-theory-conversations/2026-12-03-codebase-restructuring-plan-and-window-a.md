# Ren's Words — Codebase Restructuring Plan & Window A Approval (3 December 2026)

- **Date:** 2026-12-03, ~13:12–13:37 WIB
- **Context:** Ren asked for a full structural review of the repository, its mechanisms, and whether now is the time to restructure. After reviewing the 6 structural fault lines (buried/drifting Lean manifests, 42-file `theories/becoming/` front-door explosion and 4 overlapping wisdom stores, `_process/` at 44% of tracked files, 43k-line `tools/research/` monolith, 71 mixed `experiments/` folders, and local disk/branch/worktree clutter) and a 3-window restructuring plan (Window A: immediate zero-disruption hygiene + registry sync + guardrails; Window B: 1–2 day consolidation pause after `PRC1` and `FB1–FB4` land to promote `daoli/`, re-tier fronts, unify wisdom stores, and replace bespoke `check_*.py` scripts; Window C: pre-release archive/worldbuilding separation and optional top-level `lean/` hoist under Rule 7), Ren approved the direction and authorized starting Window A.

## Verbatim

> Please review the current project codebase and its structure. Are all the files, mechanisms, and code all structured nicely? Is this the best way to do it? Do we still have a lot of unorganized things? How can we make the shape right? Is this the time?

Followed by:

> Ren, your direction is totally right. We just need to figure out our precise plan and when to do this restructuring.

Followed by:

> Okay, approved. You can start.

## Operational Reading (AI-written)

1. **Window A starts immediately (row `SH1`, isolated CoW worktree `.claude/worktrees/sh1-window-a`):**
   - **A1 (Hygiene & queue archiving):** Clean non-active disk clutter safely (salvaging before removing any non-regenerable artifacts per Rule 5, never `git prune` or `git clean`), remove obsolete `.venv`/empty `scratchpad/`, untrack `tmp/wisdom-domains-2026-11-29/wdl/INSTALL.md` (preserving its bytes in `_process/history/`), and archive already-landed queue files from `_process/board/queue/` to `_process/board/queue/archive/`.
   - **A2 (Close Lean manifest drift):** Synchronize recently landed Lean packages (`HumanAICoLearning`, `SymbolicFlow`, `SeeingTheWay`, `OpenFrontier`, `AffectiveAttractors`, `DaoliL2`, `ImmanentChain`) across `lakefile.toml`, `lean-architecture.json`, and `periphery-manifest.json`, and add a gate unit test enforcing manifest/lakefile alignment going forward.
   - **A3 (`papers/` registration & sprawl guardrails):** Register `papers/**` in `tools/research/gate.py` `AREAS`, `_process/research-config.json`, and `_process/REPOSITORY-LAYOUT.md`; publish `_process/RESTRUCTURING-PLAN.md` establishing the layout contract and the Window B consolidation pause once `PRC1` (`HC-TRAIN-6`) and `FB1–FB4` (`HC-TRAIN-7`) land.
2. **Zero interference with active feature work:** Do not move hash-pinned Lean root paths or touch files owned by `PRC1` or `FB1–FB4`; stay strictly local per Rule 7.
