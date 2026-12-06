# 15-Minute Human Cold-Read Guide (`初读`)

[Home](../../../README.md) · [中文](HUMAN-COLD-READ-GUIDE.zh.md) · [Review Packet](README.md) · [Start Here](../topics/START-HERE.md) · [One Page](../ONE-PAGE.md) · [1-Hour Audit](../topics/HUMAN-AUDIT-GUIDE.md)

> **Status:** `awaiting_human_run` (strictly local on this Mac per [`AGENTS.md`](../../../AGENTS.md) Rule 7 until Ren authorizes external release; **no human run has been recorded yet**).
>
> **Purpose:** A practical, uninflated 15-minute self-run protocol for Ren—and future external human readers once Rule 7 permits—to test whether the public front doors, transfer tasks, and `PRC8` Chinese compiler/IDE tooling make sense on a cold read without prior coaching.

**Two grounding rules before you start:**
1. **Save before scoring.** On transfer tasks and blind notation items, save your verbatim response *before* opening any scoring key.
2. **Boundary honesty (`⊭`).** Passing any tool or finite check never certifies eternal real-world premise satisfaction (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), and dynamics never entail a normative orientation (`独 ⊭`, `not_entails`).

---

## Schedule at a Glance (~15 minutes)

| Track | Time | What You Do | Blinding Rule |
|---|---:|---|---|
| **Track A · Theory & Transfer Cold Read** | ~5 min | Read [`START-HERE.md`](../topics/START-HERE.md) (or [`ONE-PAGE.md`](../ONE-PAGE.md) short route) → answer [`REPAIR-COOP-TRANSFER.zh.md`](../../../experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.zh.md) / [`REPAIR-COOP-TRANSFER.md`](../../../experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.md) or [`PUBLIC-MAP-TRANSFER.md`](../../../experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER.md) | Save answer *before* opening the key |
| **Track B · Toolchain & Compiler Cold Read (`PRC8 M5.5`)** | ~10 min | Score `T1–T8` on [`HUMAN-BLIND-PACKET.md`](../../../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md) → run CLI / Offline `见道` IDE v2 ([`daoli-wasm/web/README.md`](../../../daoli-wasm/web/README.md)) / VS Code extension ([`tools/vscode-daoli/README.md`](../../../tools/vscode-daoli/README.md)) | Lock `T1–T8` *before* opening rubric/scorer |

*(AI cold-read baselines in [`COLD-READ-2026-12-05.md`](COLD-READ-2026-12-05.md) and [`BLIND-EVAL-REPORT.md`](../../../experiments/prc-phase3-eval/BLIND-EVAL-REPORT.md) are model runs only and never substitute for human data. For a 60-minute deep verification of Lean proofs and failure walls, see [`HUMAN-AUDIT-GUIDE.md`](../topics/HUMAN-AUDIT-GUIDE.md).)*

---

## Track A (60s–5m) — Theory & Transfer Cold Read

1. **Read one primer (1–3 min, timed):**
   - Open [`START-HERE.md`](../topics/START-HERE.md) ([`中文`](../topics/START-HERE.zh.md))—or the shorter `What it is` + `One case` + table + `The ethics` route in [`ONE-PAGE.md`](../ONE-PAGE.md) ([`中文`](../ONE-PAGE.zh.md)).
   - Mark the exact timestamp where you finish, plus any phrase or claim that felt unclear, circular, or overclaimed.
2. **Attempt one unfamiliar transfer case (2–3 min, closed-book):**
   - Using *only* the primer you just read, write a short response in your ordinary language to [`REPAIR-COOP-TRANSFER.zh.md`](../../../experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.zh.md) (English version: [`REPAIR-COOP-TRANSFER.md`](../../../experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.md)).
   - Optionally use [`PUBLIC-MAP-TRANSFER.md`](../../../experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER.md) (the two cutting tables) as a second unfamiliar case.
   - Copy and keep your first answer verbatim before looking at any other file.
3. **Score only after saving your answer:**
   - Repair co-op: [`REPAIR-COOP-TRANSFER-KEY.zh.md`](../../../experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER-KEY.zh.md) / [`REPAIR-COOP-TRANSFER-KEY.md`](../../../experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER-KEY.md) (`0–5` items + passage/limit use).
   - Two cutting tables: [`PUBLIC-MAP-TRANSFER-KEY.md`](../../../experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER-KEY.md) (`0–5` items + `0–1` source use).

---

## Track B (5–10m) — Toolchain & Chinese Compiler Cold Read (`PRC8 M5.5`)

1. **Blind notation & defect-spotting check (4–6 min):**
   - Open [`HUMAN-BLIND-PACKET.md`](../../../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md) and choose one form (`Form X` four-channel `文`, `Form Y` native English Lean, or `Form Z` pure Hanzi prose) per [`HUMAN-AB-BLIND-PROTOCOL.md`](../../../experiments/prc-phase3-eval/HUMAN-AB-BLIND-PROTOCOL.md).
   - Run either **cold (`no primer`)** or **reference-assisted** using only the 1-page [`PRIMER-V1-REFERENCE.md`](../../../experiments/prc-phase3-eval/PRIMER-V1-REFERENCE.md) (`≤ 15` min onboarding target).
   - For each of `T1–T8`, record: chosen label (from the 7-label closed menu), stratum, 1-sentence pinpoint, elapsed seconds, and confidence (`1–5`).
   - **Stop before opening** [`ANSWER-KEY-AND-RUBRIC.md`](../../../experiments/prc-phase3-eval/ANSWER-KEY-AND-RUBRIC.md) or [`score_blind_eval.py`](../../../experiments/prc-phase3-eval/score_blind_eval.py) until all 8 responses are locked in the log below.
2. **Live local compiler & IDE hands-on (3–4 min):**
   - **Quick zero-build CLI check (10s, Python 3 stdlib only):**
     ```sh
     python3 -B -O tools/daoli.py diagnose ecological_fishery_mussel_bed
     python3 -B -O tools/daoli.py zh-judge 外推则坠。 --situation physical_cup_edge --json
     ```
   - **Offline `见道` IDE v2 ([`daoli-wasm/web/README.md`](../../../daoli-wasm/web/README.md)):** Follow the `cargo build` + `copy_wasm.mjs` + `serve_local.mjs` steps in that README, open `http://127.0.0.1:8787`, and inspect:
     - **`证 · Prove (文 1.0)`** (`daoli-elab` multi-module `引` DAG, `构/类/例`, `算`, `化/得/链`, independent `daoli-kernel` `DCERT` replay);
     - **`语 · Semantic CGG`** (Op `12` `SemExpr` & Op `13` `VerbSchema` verification returning `KERNEL_VERIFIED`, `UNDECIDED_UNMAPPED_YET`, `REJECTED_FW2`, `REJECTED_READING_U`, or `KERNEL_REJECTED`).
   - **Local VS Code extension ([`tools/vscode-daoli/README.md`](../../../tools/vscode-daoli/README.md)):** Launch a zero-npm dev host (`code --extensionDevelopmentPath="$PWD/tools/vscode-daoli" .`) and open a scratch `.wen` / `.daoli` / `.dl` file (e.g., `外推则坠。` / `遮者，使彼以为开而实闭也。` / `鲲。`). Confirm Firewall 2 errors show as `Error`, hover shows stratum + `OperatorKind → ConstId`, and unknown glyphs (`鲲`) stay `Information` (`依然未知`, never erased as deadwood). See [`ARCHITECTURE.zh.md`](../../../daoli/semantic_compiler/ARCHITECTURE.zh.md) for the compiler architecture.

---

## Human Cold-Read Log (`status: awaiting_human_run`)

*Leave blank until an actual human run completes. Never backfill AI runs into human fields.*

```text
status: awaiting_human_run
reader_id: ________
scope: local_mac_rule7 | external_authorized
date_utc: ________
script_fluency: en | zh | bilingual
prior_exposure: none | brief | author
```

### Track A Log — Theory & Transfer

| Step | Material Used | Elapsed (min:sec) | Score | Stumbling Points / Unclear Sentences (Verbatim) |
|---|---|---:|---:|---|
| A1 · Primer Read | `START-HERE` / `ONE-PAGE` (`EN` / `ZH`) | `__:__` | — | |
| A2 · Transfer Case 1 | `REPAIR-COOP-TRANSFER` (`ZH` / `EN`) | `__:__` | `__/5` (source use: `__/1`) | |
| A2b · Transfer Case 2 *(optional)* | `PUBLIC-MAP-TRANSFER` (`EN`) | `__:__` | `__/5` (source use: `__/1`) | |

### Track B Log — Blind Packet & `PRC8 M5.5` Tooling

| Step | Condition / Surface | Elapsed (min:sec) | Result / Score | Stumbling Points & Friction Notes |
|---|---|---:|---:|---|
| B1 · Blind Packet (`T1–T8`) | Form `X / Y / Z` · Primer `no / yes (__m)` | `__:__` | `__/8` exact · `__/2` control FP · conf `__` | |
| B2a · CLI (`tools/daoli.py`) | `diagnose` + `zh-judge` (`-B -O`) | `__:__` | pass / fail / skipped | |
| B2b · Offline `见道` IDE v2 | `daoli-wasm/web/` (`证` + `语` tabs) | `__:__` | pass / fail / skipped | |
| B2c · VS Code `见道` Extension | `tools/vscode-daoli/` (`daoli lsp --stdio`) | `__:__` | pass / fail / skipped | |

**Overall 15-minute verdict (`what worked` / `what broke` / `next wording or UI fix`):**

```text
What worked cleanly on cold read:

What blocked or confused me in the first 15 minutes:

Single highest-value fix before sharing further:
```
