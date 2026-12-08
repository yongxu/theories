# Workboard Store (`_process/board/`)

This directory holds the **one-writer-per-file** source records for [`_process/BECOMING-WORKBOARD.md`](../BECOMING-WORKBOARD.md), assembled by [`tools/research/board.py`](../../tools/research/board.py).

## Directory Layout

| Path | Role | Writer / Lifecycle |
|---|---|---|
| `rows/<ID>.md` | One open claim (`item`, `order`, Markdown table row) | Claim owner edits only its own row; moves to `closed/<ID>.md` via `git mv` when landed or dropped |
| `closed/<ID>.md` | Closed/landed/dropped rows | Preserved via `git mv` from `rows/` |
| `queue/<UTC>-<ID>.md` | Queue clause (`item`, `state: head \| waiting \| landed \| left`) | Claim owner / integrator; state moves forward only; never deleted |
| `queue/archive/<UTC>-<ID>.md` | Archived `landed` or `left` queue clauses | Moved unchanged from `queue/` |
| `order.md` | Closing paragraph of the Queue line | Coordinator / integrator |
| `head.md`, `rules.md`, `now.md`, `claims.md`, `landing.md`, `precision.md`, `decisions.md` | Board prose sections | Assembled in order around `rows/` and `queue/` |

## Workflow & Snapshot Tracking

- **Edit source files, not the assembled page directly:** Update your row at `_process/board/rows/<ID>.md` or add a clause at `_process/board/queue/<UTC>-<ID>.md`, and commit with `git commit --only -m "Row <ID>: ..." -- _process/board/rows/<ID>.md`.
- **Slim tracked snapshot:** `_process/BECOMING-WORKBOARD.md` is tracked in Git as a slim generated snapshot so fresh clones and GitHub links never 404. Historical `HC1` waves (`HC-TRAIN-1..171`) are archived in [`_process/history/workboard/HC1-archive-2026-12.md`](../history/workboard/HC1-archive-2026-12.md).
- **Commands:**
  - `python3 -B tools/research/board.py view` — regenerate `_process/BECOMING-WORKBOARD.md` from `_process/board/`
  - `python3 -B tools/research/board.py check --base main` — validate front matter, one-writer ownership, row conservation, and queue monotonicity
