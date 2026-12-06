# `EV19` — Real Ecological System Freeze vs Equally Informed Rivals

[Becoming Workboard (`EV19`)](../../_process/BECOMING-WORKBOARD.md) · [Stage 1 Selection (`SCOUT-AND-SELECTION.md`)](SCOUT-AND-SELECTION.md) · [Stage 2 Protocol Freeze (`PROTOCOL-FREEZE.md`)](PROTOCOL-FREEZE.md) · [Canonical JSON Freeze (`FREEZE-SPEC.json`)](FREEZE-SPEC.json) · [Tests Ledger](../../TESTS.md)

> **Current Stage & Rule 2 / Rule 7 Boundary:**
> - **Completed:** Stage 1 candidate selection + Stage 2 pre-registered rival-discriminating freeze (`FREEZE-SPEC.json` SHA-256 `59e11967c35b155b0c1ba72778be086feb6ee95742dc441c4c8a5ef3e8b3f148`), synthetic discrimination + deliberate-defeat dry-run (`ev19_stage2_freeze_dryrun.json`), and live `daoli-trace-v1` `Op 14` WASM provenance (`kernel_verified: true`, `overall_certification: NEVER_CERTIFIED_BY_FINITE_LOGS`).
> - **Stage 3 (`status: stage3_no_raw_numeric_table_in_plos_si`):** Following `CONV1` landing on `main @ ed951db0db73` and Ren's Stage 3 approval, all 6 public PLOS Biology SI files (`s001–s005` `.eps` figures + `s006` `.docx` Text S1) were downloaded outside the repository and audited ([STAGE3-DATA-AUDIT.md](STAGE3-DATA-AUDIT.md), [ev19_stage3_data_audit.json](receipts/ev19_stage3_data_audit.json)): **no machine-readable CSV/XLS trajectory tables exist in the PLOS SI**, so scoring halts honestly without fabricating numbers from plots.

---

## Verify Locally (Zero External Data Downloaded)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/horizon-and-system/ev19_evaluator.py --verify-freeze
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/horizon-and-system/ev19_evaluator.py --dry-run
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/horizon-and-system -v
```
