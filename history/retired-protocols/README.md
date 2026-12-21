# Retired 0-Run / 0-Byte Protocol Kits (`history/retired-protocols/`)

Moved intact from `empirical/human/` during Wave 0 archival hygiene (`2026-12-22`, baseline `6001fb0dbe`) because each kit recorded `0` real human runs (`0 B` ledgers) with no active code imports.
Keep `empirical/human/wen-mirror-pilot-v1-ai-persona-fills/` untouched (cited by `docs/design/MATHEMATICAL-DIRECTION.zh.md`).

| Retired Kit | Files | Original Path | Why Retired |
|---|---:|---|---|
| `wen-mirror-pilot-v1/` | 8 | `empirical/human/wen-mirror-pilot-v1/` | Superseded by `wen-mirror-pilot-v2/`; `pilot_runs_ledger.jsonl` = `0 B` |
| `human-validation-workbench/` | 6 | `empirical/human/human-validation-workbench/` | `HVW1` unrun (`awaiting_human_run`, `0` real human sessions) |
| `reading-handoff/` | 5 | `empirical/human/reading-handoff/` | `0` real human runs; JS gate in `wen/tests/run_wen4_all.mjs` does not read this dir |
| `revision-handoff/` | 5 | `empirical/human/revision-handoff/` | `0` real human runs; JS gate in `wen/tests/run_wen4_all.mjs` does not read this dir |

## Deferred Active-Caller Targets (Kept In Place — Do Not Break Live Imports / Freezes)

1. `empirical/mirror/real-repo-incidents-v1/{HUMAN-WORKFLOW-PROTOCOL.md,mir_hw1_harness.py,mir_hw1_q5_bearer_gate.py,test_mir_hw1_*.py}` — actively imported by `empirical/human/q5-bearer-return-v1/run_q5_bearer_return.py:844` (pinned in `FREEZE-SPEC.json:34`), asserted present by `test_real_incidents.py:263`, and referenced by `test_mir_hw1_harness.py:672` and `empirical/TESTS*.md`.
2. `docs/design/nature-of-wen/{prw_phi_intake/,prw_phi_ledger.jsonl}` — live default path `DEFAULT_PRW_PHI_LEDGER` in `mirror/prw_phi.py:32` (used by `mirror/{cli,mcp_server,web_ui}.py`), asserted by `mirror/tests/test_prw_phi.py:272` and `mirror/tests/test_prw_phi_intake_kit.py:33`, and read by `wen/bridges/replay_review.py:18`.
3. `empirical/agents/q14-q15-genesis-followability-v1/live_runs_ledger.jsonl` — SHA-pinned (`0 B`) in `FREEZE-SPEC.json` and asserted present & `0 B` by `test_q14_q15_suite.py:90-93,130` and `test_score_live_runs.py:72-75,106`.
