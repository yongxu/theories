# Synergy Convergence Playbook (`UK → GV → Synergy → Single Render`)

*AI-written merge-train playbook (27 November 2026) on branch `feat/synergy-front-20261127` (`[On Synergy branch]`), prepared for Merge Integrator session `6221b989` under [AGENTS.md](../../../../../../AGENTS.md) Rules 4–7 and [`_process/BECOMING-WORKBOARD.md`](../../../../../../_process/BECOMING-WORKBOARD.md) Rule 5. Strictly local (`Rule 7`).*

---

## 1. Pre-Flight State Snapshot (Verified 27 Nov 2026)

| Worktree / Path | Branch & HEAD | Relation to `main` (`772ee41b0`) | Payload Summary |
|---|---|---|---|
| `/Users/ren/tmp/universal-kernel-20261127` | `feat/universal-kernel-unification-20261127` (`576f71f4c`) | `6` ahead, `7` behind `main` | `Tier 0a` `Becoming.Frame` quotient kernel + `L0` `13→11`; `Tier 0b` `UniversalKernel` (`#20`, `5` mods, `34` thms); `4`-Tier Periodic Table; `Repo Health Contract` freeze reframing; `2026-11-27-governance-reset-and-universal-kernel-goals.md`. |
| `/Users/ren/theories` *(main checkout, GV active)* | `feat/generative-viability-core-20261127` (`772ee41b0` + uncommitted payload) | `0` commits ahead (uncommitted new dirs + 2 modified files) | `generative-viability/` (`4` mods, `124` thms, `244` decls across `L1/L2/L3`); `generative-viability-lab/` (`840` episodes, `FREEZE-SPEC.json`); `2026-11-27-generative-viability-core.md`; `M _process/BECOMING-WORKBOARD.md`, `M sources/SOURCES.md`. |
| `/Users/ren/theories/.claude/worktrees/synergy-front-20261127` | `feat/synergy-front-20261127` (`772ee41b0` + verified payload) | `0` commits ahead (ready to commit cleanly) | `convergence-and-exposition-2026-11-27/` (docs); `experiments/real-pipeline-audit/` (`7/7` `-O` tests, `54,979` B deterministic JSON); `flagship-spine-compression-2026-11-27/` (`8/8` `-O` tests, `26`+`2` Flagship Spine & `1,433`-hypothesis blueprint). |
| `/Users/ren/tmp/uk-integrate-20261127` | detached HEAD (`772ee41b0`) | `0` ahead | Staging worktree for Train 1 (`UK` integration; `lake build Becoming` active). |
| `/Users/ren/tmp/not-entails-universal-20261127` | `feat/not-entails-universal-20261127` (`772ee41b0` + untracked `Becoming/EvaluativeIndependence.lean`) | `0` ahead | Independent peer worktree (do not disturb; integrate separately after `UK`/`GV`/`Synergy` or slot cleanly post-Train 2). |

**Important Pre-Flight Check on `UK` vs. `main`:**
`feat/universal-kernel-unification-20261127` branched *before* `FP` (`3585fa8ee`, `18bff2c10`, `73f019833`, `38bd9d77b`) and *before* `True-Objectives` (`bf1ce2160`, `772ee41b0`). **Do NOT blindly accept `UK`'s versions of `AGENTS.md`, `DIRECTION.md`, `README*.md`, `CANONICAL-MAP*.md`, or `periphery-manifest.json`**, or you will overwrite `True-Objectives` and `FP`'s `6` promoted modules! Follow the exact file-by-file merge rules below.

---

## 2. Three-Train Landing Sequence (`UK → GV → Synergy`)

### Train 1 — `UK` (`feat/universal-kernel-unification-20261127`)
*Goal: Land `Becoming.Frame` (`Tier 0a`), `L0` `13→11`, `UniversalKernel` (`#20`, `Tier 0b`), Periodic Table, and Repo Health Contract while preserving `main`'s `True-Objectives` fronts and `FP`'s `6` core modules.*

1. **Stage in `/Users/ren/tmp/uk-integrate-20261127`** (reset/checkout from `main` `772ee41b0` onto a clean integration branch, e.g. `git checkout -b train1/uk-on-main main`).
2. **Merge `feat/universal-kernel-unification-20261127` with conflict resolution rules:**
   - **Lean & Periphery (`take UK + keep main's FP`):**
     - Take `UK`'s `Becoming/Frame.lean`, `Becoming/Viability.lean`, `Becoming/Witnesses.lean`, `Becoming/SeamLoop.lean` (`Tier 0a` quotient kernel & `singleProcess` detaching `World`/`Witnesses` so `L0-kernel` shrinks `13 → 11`).
     - Keep `main`'s `6` `FP` modules in `Becoming.lean` and `Becoming/check_becoming.py` (`450` closure / `429` core).
     - Take `UK`'s `experiments/.../lean/universal-kernel/` (`5` modules, `34` thms).
     - Take `UK`'s `tools/research/tests/test_universal_kernel_tampers.py` and `test_foundation_freeze.py` updates.
   - **Architecture & Freeze Contracts (`merge both`):**
     - `periphery-manifest.json`: Keep `main`'s `#1–#19`, append `UK`'s `#20` (`UniversalKernel`, `layer: "L0-universal"`, `package: "BecomingUniversal"`).
     - `lean-architecture.json`: Keep `main`'s `FP` `L1-discrete` closure/core counts (`450`/`429` or refreshed post-check counts), take `UK`'s `11`-module `L0-kernel` (`World`/`Witnesses` detached), `L0-universal` (`UniversalKernel`), and `freeze_policy` metadata.
     - `FOUNDATION-FREEZE-v1.{json,md}`: Take `UK`'s `Repo Health Contract` reframing (`status: "repo-health-contract-active"`, `review-gated-revisable`), keep `FP`'s `6` modules in the `freeze_bar`/inventory, and set `periphery` total to `20`.
   - **Fronts, Direction & Governance (`KEEP main` + layer minimal `UK` deltas):**
     - **`AGENTS.md`, `_process/DIRECTION.md`, `_process/navigation/README-FIRST-SCREEN.md`, `README(.zh).md`, `MAP.md`:** **Keep `main` (`772ee41b0`)** as base (do NOT overwrite True Objectives!); patch only `L0-kernel` `13→11`, `#20 UniversalKernel`, and `4`-Tier Periodic Table references where static text mentions `19` or `13`.
     - `CANONICAL-MAP(.zh).md`: **Keep `main` (`772ee41b0`)** for now—Train 3 + Ren sign-off will promote `CANONICAL-MAP-V3-DRAFT.md` in one clean edition.
   - **Ledger, Board & Sources (`union`):**
     - `theories/becoming/results/records/universal-process-kernel-and-periodic-table.{json,md}`, `dynamics.json`, `THEOREM-CONNECTIVITY*.json`: Take `UK`'s new `UniversalKernel` record/Atlas additions while preserving `main`'s `6` `FP` records (`614 + 1 = 615` records, `246 + 1 = 247` dynamics).
     - `_process/BECOMING-WORKBOARD.md` & `sources/SOURCES.md`: Keep `main`'s `FP` + `True-Objectives` rows/entries and append `UK`'s landed row + `2026-11-27-governance-reset-and-universal-kernel-goals.md`.
     - `tools/research/{live_metrics,architecture_map}.py`: Merge `UK`'s `11` kernel / `L0-universal` / `#20` logic onto `main`'s `True-Objectives` strings.
3. **Train 1 Verification Gate (skip `make research-render` until post-Train 3, or run minimal targeted checks):**
   - Re-verify `Becoming` core receipt (`python3 -B -O .../becoming/check_becoming.py`) so `20261127T021500.926859Z` (`FP`) and `Tier 0a` (`Frame` + `11`-mod `L0`) produce one unified `0`-axiom receipt.
   - Re-verify `UniversalKernel` (`check_universal_kernel.py` + `test_universal_kernel_tampers.py` under `-B -O`).
   - Run `python3 -B -O -m unittest tools/research/tests/test_foundation_freeze.py` (with `--strict-post-surgery` check).
   - Fast-forward `main` to `train1/uk-on-main`.

---

### Train 2 — `GV` (`feat/generative-viability-core-20261127`)
*Goal: Land `GenerativeViability` (`#21`, `4` modules, `124` thms, `244` decls across `L1/L2/L3`), `generative-viability-lab` (`840` episodes), and Ren's GV source note atop Train 1 `main`.*

1. **Wait for GV session (`ec4489d9`) to commit its clean payload** on `feat/generative-viability-core-20261127` in `/Users/ren/theories` (or stage from its committed branch tip once GV reports ready).
2. **Rebase/merge `feat/generative-viability-core-20261127` onto Train 1 `main`:**
   - **Additive payloads (zero conflict):**
     - `experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/` (`GenerativeViability.Core` `75` thms `0`-axiom `L1`, `ContinuousFEPBridge` `20` thms `L2`, `DynamicSubalgebraBoundary` `29` thms `L3`, root `GenerativeViability.lean`).
     - `experiments/generative-viability-lab/` (`FREEZE-SPEC.json`, `run_benchmark.py`, `test_generative_viability_lab.py`, `RESULTS.md`).
     - `sources/15-codex-theory-conversations/2026-11-27-generative-viability-core.md`.
   - **Hot shared files to reconcile on top of Train 1 `main`:**
     - `periphery-manifest.json`: Append `GenerativeViability` as **`#21`** (`toolchain: "leanprover/lean4:v4.30.0-rc2"`, `mathlib: true`, `source: "generative-viability/GenerativeViability.lean"`, `receipt: "generative-viability/generative-viability-verification.json"`, `checker: "generative-viability/check_generative_viability.py"`). *(Note: `GenerativeViability.Core` is `0`-axiom `L1` while `ContinuousFEPBridge`/`DynamicSubalgebraBoundary` use Mathlib; register `#21` cleanly under `bridges-domain` or a dedicated `constructive-core` layer entry recognized by `lean-architecture.json`, `live_metrics.py`, and `module_checker.py`.)*
     - `lean-architecture.json` & `lakefile.toml`: Add `GenerativeViability` (`BecomingGenerative` / `GenerativeViability`) to `lakefile.toml` and `lean-architecture.json` layers so unified Lake builds and `check_foundation_freeze.py` stay `stale_count: 0`.
     - `FOUNDATION-FREEZE-v1.{json,md}`: Bump registered extensions `20 → 21` and update `core_receipt_utc` to Train 1's combined receipt.
     - `_process/BECOMING-WORKBOARD.md` & `sources/SOURCES.md`: Append `GV` landed row & `2026-11-27-generative-viability-core.md` line atop Train 1's edits (do NOT overwrite Train 1's `UK` entries).
     - `theories/becoming/results/records/` + `dynamics.json`: Add Schema-2 record & Atlas dynamic for `Open Viability–Refinement` (`GenerativeViability`) if not already included in `GV`'s commit.
3. **Train 2 Verification Gate:**
   - `python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/check_generative_viability.py`
   - `python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/test_generative_viability_tampers.py`
   - `python3 -B -O -m unittest experiments/generative-viability-lab/test_generative_viability_lab.py -v`
   - Fast-forward `main` to Train 2 tip.

---

### Train 3 — `Synergy` (`feat/synergy-front-20261127`) + Single Post-Convergence Render
*Goal: Land Synergy's real-pipeline audit, Flagship Spine compression blueprint, and exposition/governance package, then execute **one** unified `make research-render` + front edition + Wave 2 handoff.*

1. **Collect Synergy payload onto `feat/synergy-front-20261127`** (rebased atop Train 2 `main`):
   - `convergence-and-exposition-2026-11-27/` (`GOALS-TRIAGE-DECISION-SHEET.md`, `CANONICAL-MAP-V3-DRAFT.md`, `SYNERGY-CONVERGENCE-PLAYBOOK.md`).
   - `experiments/real-pipeline-audit/` (`FREEZE-SPEC.json`, `audit_results.json`, `7/7` `-O` tests).
   - `flagship-spine-compression-2026-11-27/` (`FLAGSHIP-SPINE-SPEC.json`, `hypothesis_clusters.json`, `8/8` `-O` tests).
2. **Apply Human-Approved Governance & Front Edition (Single Render Pass):**
   - **If Ren approves `GOALS-TRIAGE-DECISION-SHEET.md`:** Update the `15` `unmarked` `_process/goals/*.json` files (`2` `active`, `4` `completed`, `9` `closed` as `superseded-by-direction`) and sync `_process/research-config.json` (`readme_research_goals`).
   - **If Ren approves `CANONICAL-MAP-V3-DRAFT.md`:** Promote it to `theories/becoming/topics/CANONICAL-MAP.md` (switching `[On UK branch]` / `[On GV branch]` / `[On Synergy branch]` tags to `[Landed on main]` once Trains 1–3 land, and interpolating live counts via `live_metrics.py` — noting Train 1 `UK` + Train 2 `GV` increment `614 → 615 → 616` records and `246 → 247 → 248` dynamics), sync Chinese parity (`CANONICAL-MAP.zh.md` + `_process/navigation/zh-editions.json`), and update `architecture_map.py` (`21` extensions).
3. **Single Unified Verification & Render Pass:**
   - `make research-render` (regenerates `GOALS.md`, `RESULTS.md`, `MAP.md`, `README(.zh).md`, `ATLAS.md`, `THEOREM-CONNECTIVITY*.json`, SVGs).
   - `python3 -B -O -m unittest discover -s tools/research/tests -v` (front consistency, freeze verifier, universal kernel tampers).
   - `python3 -B -O -m unittest discover -s experiments/guarded-alignment-runtime -v` (plus `real-pipeline-audit` tests once landed).
   - `FULL=1 make gate` — single clean gate pass across the converged `main`!
4. **Wave 2 Core Compression Handoff:**
   - Once converged `main` is green, execute Track 2's Rule 9 subtraction blueprint (`flagship-spine-compression-2026-11-27/`): collapse redundant `115/447` leaf modules, standardize `1,353` hypothesis wordings under `Becoming.CoreHelpers` / `Becoming.Frame`, and resolve the `3` extension `K3` findings (`UnifiedDrawdown`, `EndogenousOrder`, `EvolutionaryDrawdown`).

---

## 3. Hot Shared Files Reconciliation Matrix

| Shared File | Train 1 (`UK`) Action | Train 2 (`GV`) Action | Train 3 (`Synergy`) Action |
|---|---|---|---|
| `AGENTS.md` | **Keep `main` (`True Objectives`)**; zero revert | Unchanged | Unchanged |
| `_process/DIRECTION.md` | **Keep `main`** + note `13→11` `L0` & `UniversalKernel` `#20` | Note `GenerativeViability` `#21` landed | Update post-convergence metrics & Wave 2 target |
| `periphery-manifest.json` | Keep `#1–#19`, add `#20 UniversalKernel` | Add `#21 GenerativeViability` | Unchanged |
| `lean-architecture.json` | Merge `11`-mod `L0-kernel` + `L0-universal` + `FP` counts | Register `GenerativeViability` (`#21`) | Unchanged |
| `FOUNDATION-FREEZE-v1.{json,md}` | Take `UK` `Repo Health Contract` + keep `FP` `6` mods (`20`) | Bump extensions `20 → 21`, refresh receipt | Update `--strict-post-surgery` check |
| `_process/BECOMING-WORKBOARD.md` | Keep `FP` + `True-Objectives`, add `UK` landed row | Add `GV` landed row | Add `Synergy` landed row |
| `sources/SOURCES.md` | Add `UK` source note (`2026-11-27-governance-reset...`) | Add `GV` source note (`2026-11-27-generative-viability-core.md`) | Add any Synergy source note if Ren speaks |
| `_process/research-config.json` & `_process/goals/*.json` | Untouched | Untouched | Apply approved `GOALS-TRIAGE-DECISION-SHEET.md` + `readme_research_goals` |
| `theories/becoming/CANONICAL-MAP(.zh).md` | **Keep `main`** (`772ee41b0`) | Untouched | Promote `CANONICAL-MAP-V3-DRAFT.md` (+ ZH parity) if approved |
| `tools/research/{live_metrics,architecture_map}.py` | Merge `UK` (`11` `L0`, `#20`) onto `main` | Update `#21` extension count | Single `make research-render` |

---

## 4. Safe Worktree & Merged-Branch Cleanup (Rule 5 Compliant)

> **Rule 5 Guard:** NEVER run `git prune`, `git gc --prune`, or `git clean`. Preserve history via `refs/salvage/` before deleting any old branch.

1. **Current Worktree Reality:**
   - `git worktree list` currently shows **`5`** active worktrees: `/Users/ren/theories`, `/Users/ren/theories/.claude/worktrees/synergy-front-20261127`, `/Users/ren/tmp/not-entails-universal-20261127`, `/Users/ren/tmp/uk-integrate-20261127`, and `/Users/ren/tmp/universal-kernel-20261127`. Earlier notes mentioning `6` stale worktrees (`DIRECTION.md`) reflect worktrees already removed from disk or pruned earlier; there are currently **`0` prunable missing-path worktrees**. Do **not** touch `/Users/ren/tmp/not-entails-universal-20261127` until that peer session finishes its `Becoming.EvaluativeIndependence` work.
2. **Post-Train-3 Safe Worktree Teardown (only AFTER `main` passes `FULL=1 make gate`):**
   ```bash
   # 1. Verify all 3 session branches are fully merged into main:
   git branch --merged main | grep -E 'universal-kernel|generative-viability|synergy-front'

   # 2. Switch /Users/ren/theories back to fast-forwarded main:
   git -C /Users/ren/theories checkout main

   # 3. Safely remove temporary session worktrees (never --force while dirty!):
   git -C /Users/ren/theories worktree remove /Users/ren/tmp/uk-integrate-20261127
   git -C /Users/ren/theories worktree remove /Users/ren/tmp/universal-kernel-20261127
   git -C /Users/ren/theories worktree remove /Users/ren/theories/.claude/worktrees/synergy-front-20261127

   # 4. Clean stale administrative worktree metadata without touching objects:
   git -C /Users/ren/theories worktree prune -v
   ```
3. **Optional Historical Merged-Branch Cleanup (already `0` ahead of `main`, e.g. `aa-errata`, `ag-*`, `claude/*`, `codex/*`):**
   ```bash
   # Archive each merged branch tip under refs/salvage/merged-2026-11-27/<branch> first, then git branch -d (lowercase -d only!)
   for b in $(git -C /Users/ren/theories branch --merged main | sed 's/^[* ]*//' | grep -v '^main$'); do
     git -C /Users/ren/theories update-ref "refs/salvage/merged-2026-11-27/$b" "$b"
     git -C /Users/ren/theories branch -d "$b"
   done
   ```
