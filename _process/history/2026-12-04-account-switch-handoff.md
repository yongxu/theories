# Account-Switch Handoff & Multi-Branch Resume Playbook (4 December 2026)

*Written at `2026-12-04 03:42 WIB` (`2026-12-03T20:42Z`), strictly local per `AGENTS.md` Rule 7 (nothing pushed, sent out, licensed, or paid for). Read [`AGENTS.md`](../../AGENTS.md), [`_process/DIRECTION.md`](../DIRECTION.md), and [`_process/BECOMING-WORKBOARD.md`](../BECOMING-WORKBOARD.md) first; this document captures exact branch coordinates, uncommitted worktree states, merge-train ordering, and step-by-step resume instructions so work continues seamlessly after switching accounts.*

---

## 1. Converged `main` Baseline & Landing Queue

- **`main` HEAD:** `be220412a7` (`HC-TRAIN-10: render Lean indexes, declarations, and manifests after EA3 + SA1 (78/78 periphery)`).
- **Merge train streak:** 16 consecutive zero-rollback trains (`HC-TRAIN-1` through `HC-TRAIN-10`, including `6A`, `6P`, `6W`, `6W2`, `6W3`, `7`, `7C`, `8`, `9`, `10`).
- **Just landed (`HC-TRAIN-10`):**
  - `EA3` (`InterconnectedBecoming`, frozen `d79f6a3395`, `38` Lean theorems [`28/28` `0`-ax Core + `10/10` Mathlib PhaseTransitions], `12/12` tampers, bilingual guides) — **closed**.
  - `SA1` (`SocietalAllostasis`, frozen `75b0863008`, `38` Lean theorems, `10/10` `societal-allostasis-lab`, bilingual guides) — **closed**.
  - Periphery verification ledger: **`78/78` verified (`73` Mathlib + `5` non-Mathlib, `0` stale)**; `75/75` gate checks passed on first run; `board` check `0` errors / `0` flagged.
- **Landing queue:** **`QUEUE_EMPTY`** (no held `head`, no pending queue clauses).
- **Paper catalog on `main`:** Papers `1–10` registered `on_main` (Paper 10 = `EA2` `CognitiveAttractors`). Next available catalog numbers: **Paper 11, 12, 13, 14** (see numbering collisions noted below).
- **Main checkout hygiene:** `/Users/ren/theories` is clean on `main` except a stray `0`-byte untracked file `/Users/ren/theories/76` (timestamp `Dec 3 22:12`, safe to ignore or inspect/remove after verifying).

---

## 2. Exact Status of Every Active Branch & Worktree

> **Important before restarting/signing out:** All local git commits, branches, `refs/salvage/*`, `.claude/worktrees/*` files, and `~/.gemini/antigravity/brain/<conv-id>/` transcripts stay on this Mac across an Antigravity account switch. However, **7 worktrees below currently hold uncommitted edits on disk** while active local `codex`/`python`/`lean` child processes are finishing their current step. None of those worktrees were modified or interrupted by this handoff. Upon returning on the new account, **first check `ps` and each dirty worktree's `git status`** before running any new commands in them.

### Tier 1 — Nearly Frozen & Next Up for `HC-TRAIN-11`

| Row | Branch & Worktree | HEAD SHA (ahead of `main`) | Dirty? | Prior Conv ID | Current Stage & Exact Resume Step |
|---|---|---|---|---|---|
| **`EA4`** | `antigravity/ea4-ea123-synthesis-20261204`<br>`.claude/worktrees/ea4-ea123-synthesis` | `b2eb02d004` (`+7`) | `0` (clean) | `319e64a1` | **Round 5 closed; Astra Round 6 blind audit running on `b2eb02d004`.** Next: inspect Round 6 verdict (transcript `319e64a1` or latest `~/.cache/cx/runs/`). If `ACCEPT`, cut `refs/salvage/ea4-ea123-synthesis-20261204`, update `_process/board/rows/EA4.md`, queue for **`HC-TRAIN-11`**. Note: `EA3` is now on `main`, so `EA4` merges cleanly onto `be220412a7`. |
| **`ES1`** | `antigravity/es1-evolutionary-way-20261203`<br>`.claude/worktrees/es1-evolutionary-way` | `f6d1e47b28` (`+9`) | `0` (clean) | `816c5eb9` | **Round 7 verifier hardening committed (`f6d1e47b28`); Astra Round 7 blind re-read running (`cx -r 01a23d21-...`).** Next: read verdict; once `ACCEPT`, cut `refs/salvage/es1-evolutionary-way-20261203`, update `_process/board/rows/ES1.md`, queue for **`HC-TRAIN-11`** (brings periphery `78 → 79` with `EvolutionaryWay`). |

> **Paper numbering coordination for `HC-TRAIN-11`:** Both `EA4` (`from-affective-attractors-to-interconnected-becoming`) and `ES1` (`evolution-selecting-the-way-and-conscience`) provisionally drafted as "Paper 11", and `CFP2` drafted as "Paper 10" (already taken by `EA2` on `main`). Resolve sequential catalog numbers cleanly at `HC-TRAIN-11` integration (e.g., `EA4` → Paper 11, `ES1` → Paper 12, then `CFP2`/`CFP3` → Papers 13/14) without altering frozen proof receipts.

### Tier 2 — Active Convergence Wave (Required Before `SH1` Window B & `CB1`–`CB4`)

| Row | Branch & Worktree | HEAD SHA | Dirty? | Prior Conv ID | Current Stage & Exact Resume Step |
|---|---|---|---|---|---|
| **`PRC1`** | `antigravity/prc1-compiler-20261203`<br>`.claude/worktrees/prc1-compiler` | `d850b257e3` (`+4`) | **`24` modified/untracked** | `bac62706` | **M0–M2 committed; M3.2 Wave 7 passed (`1,200/1,200` F14 round-trip, `19/19` runtime); Wave 8 surgical worker (`worker_m3_2_8`, Astra) running on last 10 details.** Next: check `git status` & test suite in `.claude/worktrees/prc1-compiler`, commit M3.2 cleanly, run M3.3 + final audit, freeze & queue for **`HC-TRAIN-6B`**. |
| **`PRC2`** | `antigravity/prc2-zh-grammar-20261203`<br>`.claude/worktrees/prc2-zh-grammar` | `767fc52789` (`+0`, Swimlane 1 landed in `HC-TRAIN-8`) | `0` (clean) | `fd47cb26` | **Idle, waiting on `PRC1` landing.** Next: once `PRC1` lands (or co-rides `HC-TRAIN-6B`), execute thin **Swimlane 2B** (`PRC1 B2` wiring, `daoli_glyph_dag.py` Check 20, `gate.py`), audit, and close `PRC2`. |
| **`LR0`** | `antigravity/lr0-m0-20261203`<br>`.claude/worktrees/lr0-m0` | `f178f81c80` (`+8`) | **`9` modified** | `71808439` | **Consolidated Stage 0 branch (already merges `lr0-gates` `9444c5558d` & `lr0-fixes` `26f6d0b99d`).** Astra currently running Step 3 `.lake/build` + `daoli-l2` / receipt refresh. Next: check `git diff` and build result in `lr0-m0`, merge latest `main` (`be220412a7`), re-run `test_anti_drift_gates.py`, `test_lean_manifest_sync.py`, and `test_wave4_checkers.py`, freeze & queue for **`HC-TRAIN-12`**. *(Sub-worktrees `lr0-gates` and `lr0-fixes` are clean ancestors of `lr0-m0` and can be removed once `lr0-m0` lands.)* |
| **`SH1`** | Window B (`RS-B1`–`RS-B4`), no worktree yet | Window A landed in `HC-TRAIN-6A` | N/A | `050aa27c` | **Paused per [`_process/RESTRUCTURING-PLAN.md`](../RESTRUCTURING-PLAN.md):** triggers once **`HC-TRAIN-6B` (`PRC1` + `PRC2`)** lands (`FB1–FB4` already landed in `HC-TRAIN-7`). Runs four sequential sub-trains: `RS-B1` (`daoli/` package), `RS-B2` (re-tier fronts, absorbs `FD`), `RS-B3` (collapse 4 wisdom stores), `RS-B4` (generic Lean verifier & trim `experiments/`). |
| **`FD`** | `antigravity/fd-front-consolidation-20261203`<br>`.claude/worktrees/fd-front-consolidation` | `dd6d6168aa` (`+7`) | `0` (clean) | Claude (`FD`) | **Clean, frozen (`refs/salvage/fd-front-consolidation-20261203`), awaiting Ren's read** (touches front pages named in `AGENTS.md`: `README`, `KERNEL`, `CANONICAL-MAP`, `ONE-PAGE`, EN/ZH). Currently rendered at `73/73`; rebase/merge atop converged `main` or fold into `SH1` Window B `RS-B2` when Ren reviews. |

### Tier 3 — Active Physics Frontier Lines (`CFP2`, `CFP3`)

| Row | Branch & Worktree | HEAD SHA | Dirty? | Prior Conv ID | Current Stage & Exact Resume Step |
|---|---|---|---|---|---|
| **`CFP2`** | `antigravity/cfp2-complex-spaces-projection-20261203`<br>`.claude/worktrees/cfp2-complex-spaces-projection` | `a1317b6b4b` (`+0`) | **`4` untracked dirs/files** (`lean/causal-space-projection/`, `papers/complex-spaces-situations-and-projections/`, `CAUSAL-SPACES-AND-PROJECTIONS{.zh}.md`) | `381a5b8a` | **Hardened `-O` full check + `20/20` tampers passed; final receipt written; Astra follow-up/audit (`pid 61376`) running.** Next: verify Astra output, commit payload (move `CAUSAL-SPACES-AND-PROJECTIONS{.zh}.md` under `theories/becoming/topics/` per `SH1` Layout Contract Rule 1 if requested, reconcile paper number with `EA2`/`EA4`/`ES1`), cut salvage ref, queue for `HC1`. |
| **`CFP3`** | `antigravity/cfp3-inevitable-laws-and-loss-20261203`<br>`.claude/worktrees/cfp3-inevitable-laws-and-loss` | `53242ed042` (`+0`) | **`4` untracked dirs/files** (`lean/inevitable-laws/`, `papers/inevitable-laws-and-information-loss/`, `INEVITABLE-LAWS-AND-LOSS{.zh}.md`) | `80540d1f` | **Verifier (`pid 53343`) actively running in worktree.** Next: check verifier/tamper output, commit payload, run independent blind adversarial review, check `SH1` Layout Contract Rule 1 (`topics/`), cut salvage ref, queue for `HC1`. |

### Tier 4 — In-Flight Complexity Quartet (`CB1`–`CB4`, Governed by [`COMPLEXITY-BOUNDARY-CHARTER.md`](../../theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md) §5)

> **Charter §5 Governance (Ren's 4 Dec Option 1 decision):**
> 1. Let in-flight `CB1`–`CB4` finish and freeze locally — do not abort sunk compute; hard freeze on any `CB5+`.
> 2. **Merge strictly AFTER** the convergence wave (`PRC1`, `PRC2`, `LR0`, `SH1` Window B) and with host swap `< 24 GiB`.
> 3. **Three mandatory landing gates before `HC1` integrates any `CB*` branch:**
>    - **Layout (`SH1` Rule 1):** Move guides (`COMPLEXITY-BARRIERS`, `COMPUTATIONAL-ARROW`, `ALGEBRAIC-CANCELLATION`, `COMPOSITIONAL-DEPTH`, EN/ZH) under `theories/becoming/topics/` — zero new top-level `theories/becoming/*.md`.
>    - **Blind non-vacuity & honesty (Rules 1–2):** Verify concrete models/lower bounds, zero `MARKET_WORDS` in Lean names, no `LinearGluing.support_exchange ⇒ Mal'tsev`, non-axiomatic `NPHardnessPostulate` (`CB2`), explicit `VP ≠ VNP ⇏ P ≠ NP` & `Statement.lean` gap (`CB3`), proved vs. conditional `KRW` separation (`CB4`).
>    - **Stratum-2 bridge:** Wire the $C_6$ vs. $K_4 + 2K_1$ fiber split (`Ker ≠ 0` vs. `Ker = 0`) into `projection_audit.py` in `CB1` or immediately post-convergence.

| Row | Branch & Worktree | HEAD SHA | Dirty? | Prior Conv ID | Current Stage & Exact Resume Step |
|---|---|---|---|---|---|
| **`CB1`** | `antigravity/cb1-complexity-barriers-20261203`<br>`.claude/worktrees/cb1-complexity-barriers` | `e60bbc6c56` (`+0`) | **`4` untracked** (`lean/complexity-barriers/`, `.lake`, `COMPLEXITY-BARRIERS{.zh}.md`) | `e542254e` | Wave 3C-1 patches on disk (`376` thms, `67` contracts, `29` tampers); `check_complexity_barriers.py` + tampers running (`pid 49821`). Next: check pass, move guides to `topics/`, commit, run Charter §5 blind non-vacuity audit, freeze for post-convergence train. |
| **`CB2`** | `antigravity/cb2-computational-arrow-20261203`<br>`.claude/worktrees/cb2-computational-arrow` | `49fcfd819d` (`+0`) | **`4` untracked** (`lean/computational-arrow/`, `experiments/computational-arrow-lab/`, `COMPUTATIONAL-ARROW{.zh}.md`) | `5534ae15` | Astra Pass 1 running `check_computational_arrow.py` + `test_computational_arrow_tampers.py` + `v2.0.0` lab prep (`pid 4661`). Next: inspect results, move guides to `topics/`, commit, run blind audit, freeze for post-convergence train. |
| **`CB3`** | `antigravity/cb3-algebraic-cancellation-20261203`<br>`.claude/worktrees/cb3-algebraic-cancellation` | `c5e5822d59` (`+1`) | `0` (clean) | `f34b332f` | **Wave 3 committed (`c5e5822d59`: `87` thms / `63` defs / `11` types + `audit_digest` + 10 frozen-path guards); post-commit receipt refresh running (`pid 53783`/`58013`).** Next: commit refreshed receipt if changed, move guides to `topics/`, run Round 2 blind audit, freeze for post-convergence train. |
| **`CB4`** | `antigravity/cb4-compositional-depth-20261203`<br>`.claude/worktrees/cb4-compositional-depth` | `f31fc9d42c` (`+0`) | **`4` untracked** (`lean/compositional-depth/`, `experiments/compositional-depth-lab/`, `COMPOSITIONAL-DEPTH{.zh}.md`) | `15b4d66c` | Hardened lab (`7/7` `-O`) + guides verified; Astra running targeted Lean polish + verifier (`pid 59344`/`59388`). Next: verify pass, move guides to `topics/`, commit, run blind audit, freeze for post-convergence train. |

### Tier 5 — Planned / Paused / Deferred Open Board Rows

- **`LR1` & `LR2`** (`71808439`): Lean 4 Proof Review Stages 1 & 2; start strictly after `LR0` (`lr0-m0`) lands on `main`.
- **`WS`** (`03d7880d`): Stages 1–3, 4A, and 5 landed on `main` (`292` wisdom pages). Stage 4B (live cutover) awaits review; Stage 6 (`11` unstored rechecks) paused under Rule 7.
- **`WT`**: `205/208` Tier-A verbatim sweep landed; remaining `27` unstored works & `4` core folds (`KJ`/`RA`) honestly paused.
- **`HC1`** (`7e9debfc`): Active Merge-Train Coordinator role (all 10+ trains landed cleanly; resume under `HC1` on the new account).
- **Deferred legacy open rows (triaged `2026-12-01`, paused under Rule 7):** `AJ`, `DW`, `EV19`, `LA4`, `T1B`, `T2O`.

### Tier 6 — Already-Merged Worktrees Safe to Clean Up After Switch

All 11 worktrees below are **already merged into `main` (`be220412a7`)** and backed by `refs/salvage/*` (or folded into landed `PRC4`). After switching accounts, they can be removed with `git worktree remove <path>` (never `git prune` or `gc --prune` per Rule 5) to keep disk and worktree lists tidy:

- `.claude/worktrees/cb-charter-option1` (`455fe9543a`, landed `HC-TRAIN-9`)
- `.claude/worktrees/cfp1-causal-flow-physics` (`c1b05e87a6`, landed `HC-TRAIN-7C`)
- `.claude/worktrees/ea2-cognitive-attractors` (`f0c53eae2b`, landed `HC-TRAIN-8`)
- `.claude/worktrees/ea3-interconnected-becoming` (`d79f6a3395`, landed `HC-TRAIN-10`)
- `.claude/worktrees/fb-lean-frontiers` (`3c1e42c65b`, landed `HC-TRAIN-7`)
- `.claude/worktrees/hc-train-1` (`be220412a7`, reuse for `HC-TRAIN-11`!)
- `.claude/worktrees/prc3-projection-audit` (`0ecf9d0c82`, landed `HC-TRAIN-6P`)
- `.claude/worktrees/prc4-kernel-fixes` (`e19bf7ffa6`, A-1..A-7 folded into `PRC4`, landed `HC-TRAIN-9`)
- `.claude/worktrees/prc4-wasm-bootstrap` (`9a3c9569c0`, landed `HC-TRAIN-9`)
- `.claude/worktrees/prc5-daoli-ucic-metatheory` (`c1565f1eb2`, landed `HC-TRAIN-9`)
- `.claude/worktrees/sa1-societal-allostasis` (`75b0863008`, landed `HC-TRAIN-10`)

---

## 3. Seamless Resume Protocol (First 5 Steps After Switching Accounts)

When Ren returns on the new account, start from this exact sequence:

1. **Check live state & salvage any interrupted runs:**
   - Run `git log -n 3 --oneline main` and inspect `git -C .claude/worktrees/<wt> status --short` on the 7 previously active dirty worktrees (`prc1-compiler`, `lr0-m0`, `cfp2-complex-spaces-projection`, `cfp3-inevitable-laws-and-loss`, `cb1-complexity-barriers`, `cb2-computational-arrow`, `cb4-compositional-depth`) plus `cb3-algebraic-cancellation`, `ea4-ea123-synthesis`, `es1-evolutionary-way`.
   - Check `~/.cache/cx/runs/` for the latest finished Codex (`astra`) audit reports from `EA4`, `ES1`, `PRC1`, `LR0`, `CFP2`, `CB1–CB4` so zero completed reasoning is repeated.
2. **Land `HC-TRAIN-11` (`EA4` + `ES1`, `78 → 79` periphery, Papers 11 & 12):**
   - Both branches are already clean (`dirty=0`) and on their final blind-audit check. Once both show `ACCEPT`, cut salvage refs, reconcile Paper 11 / Paper 12 numbering, and batch-land via `.claude/worktrees/hc-train-1`.
3. **Complete the Convergence Wave (`HC-TRAIN-6B` + `HC-TRAIN-12`):**
   - Finish `PRC1` M3.2 Wave 8 → M3.3 + audit, then land **`PRC1` + `PRC2` Swimlane 2B** together in `HC-TRAIN-6B`.
   - Finish `LR0` (`lr0-m0`) Step 3 build & receipt sync, then land `LR0` in `HC-TRAIN-12` (unlocking `LR1`/`LR2` and removing `lr0-gates`/`lr0-fixes`).
4. **Land Physics Frontiers (`CFP2` + `CFP3`) & Trigger `SH1` Window B (`RS-B1`–`RS-B4` + `FD`):**
   - Complete blind audits and Paper 13/14 registration for `CFP2` and `CFP3`.
   - Once `HC-TRAIN-6B` is on `main`, open the short `SH1` Window B consolidation pause (`daoli/` promotion, front re-tiering absorbing `FD` with Ren's read, wisdom-store consolidation, generic Lean verifier).
5. **Audit & Land `CB1`–`CB4` Under Charter §5:**
   - Verify all three Charter §5 gates (`topics/` placement, blind non-vacuity audit, `projection_audit.py` $C_6$ vs $K_4+2K_1$ wiring) with host swap `< 24 GiB`, then batch-integrate cleanly onto `main`.
