---
item: HC1
order: 99
---
| **HC1: Cross-Session Harmonizer & Batched Merge-Train Coordinator (`EXACT_LEAN=0`)** | Antigravity (`7e9debfc`), 7–9 Dec | **ACTIVE (`236` consecutive clean trains, `0` rollbacks; `EXACT_LEAN=0` in HC1)** — `HC-TRAIN-232` (#236) lands `mt-root-cid-antidrift` (`132acc7de266`, `close_row: false`: `merge_train.py` persists `root_conversation_id` + `owner_conversation` with `root_link` on enqueued tickets, adds `resolve-owner`, and runs read-only `test_anti_drift_gates` inside `_preflight_resolved`; `32/32` OK); core UTC `20261209T080937.195194Z` (`625`/`602`/`28,638`/`40,793`/`0` ax), `139/139` active (`158/178` dup), `37/37` papers, `222` exp dirs, `175` `TESTS.md` rows, `825` records, `0` front discrepancies, `0` DW hits. Next: `DLF1` (fixed, `7703a55c`) → `FRZ1`. | `.claude/worktrees/hc-train-1` | `_process/board/rows/HC1.md`, `_process/board/queue/*-HC-TRAIN-*.md`, generated train-time manifests/fronts |
