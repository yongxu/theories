# Ren: Worktree Cleanup, Auto-Cataloging Papers, Incremental `daoli-wasm`, and Operational Adoption (`BO3`)

4 December 2026, ~23:07 WIB. Ren's words in Antigravity Desktop chat in `/Users/ren/theories` (conversation `071e6649-453f-48dd-a0bb-e941cc53168d`), preserved verbatim; AI context separated.

## Verbatim message from Ren

### Message (`2026-12-04T23:07:22+07:00`)

> 是的，四个都非常重要，请把它们搞定。

## AI reading (not Ren's words)

- Approves all four follow-up workflow speedup and hygiene items under Board Row `BO3` (`_process/board/rows/BO3.md`, `order: 155`) in isolated worktree `.claude/worktrees/bo3-workflow-automation` (`antigravity/bo3-workflow-automation-20261204`), strictly local per Rule 7:
  1. **Safe merged-worktree cleanup (`tools/machine/worktree.py prune-merged`)**: dry-run by default; removes only clean (`status --untracked-files=all` empty), merged (`HEAD` ancestor of `main`), non-protected worktrees after recording `refs/salvage/worktree-prune/...` refs (never `git prune`, `git gc --prune`, or `git clean`), then prunes historical merged worktrees without touching active/unmerged/dirty ones.
  2. **Declarative per-paper metadata & automated catalog (`papers/*/paper.json` + `papers/render_catalog.py`)**: eliminates sequential `Paper N` / `CATALOG.json` / `papers/README.md` merge-train hotspots via deterministic `--write` / `--check` generation.
  3. **Incremental crate/stage filtering for `daoli-wasm/tests/run_all.mjs` & `fast_check.py preset`**: adds `--plan`, `--changed-from`, `--changed-files`, `--only`, and `--tier inner|seal|all` while preserving 100% full-run defaults, plus built-in `fast_check.py` presets for heavy tamper/periphery/collection checks.
  4. **Workflow documentation & `HC1` handoff**: wires `BO2`–`BO3` and Rule 11 commands into `_process/RESULT-WORKFLOW.md`, `_process/board/rules.md`, and `_process/board/now.md` (keeping `AGENTS.md` untouched) and hands off operational instructions to `HC1`.
