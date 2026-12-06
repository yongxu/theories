# Codebase Restructuring Plan — Getting the Shape Right

> **历史阶段计划/快照（非现行指令，2026-12-06 标注）：** 本文件保留作过程溯源与历史链接锚点，不代表当前方向或活跃约束。现行原则、方向与实时任务请看 [`AGENTS.md`](../AGENTS.md)、[`DIRECTION.md`](DIRECTION.md) 与 [协同看板](BECOMING-WORKBOARD.md)。

*AI-written, 3 December 2026. Authorized by Ren ([3 December 2026](../sources/15-codex-theory-conversations/2026-12-03-codebase-restructuring-plan-and-window-a.md)). Row `SH1`.*

## Why this plan exists

The repository holds strong formal and empirical architecture (**Three Registers · Two Proved Non-Entailments (`⊭`) · One Common Ground (`⇄`)** — formerly *3 Strata + 2 Firewalls + 1 Orthogonal Plane*, one-writer-per-file stores, APFS CoW worktrees, path-selected gating, and `9` verified papers), but two months of append-only, hash-pinned iteration left six concrete structural fault lines:

1. **Lean registry drift & dual build worlds:** The Lean workspace sits five directories deep at `experiments/integrated-correction/general-framework/generative-basis/lean/` with `597` flat files under `becoming/Becoming/`, `388` bespoke `check*.py` scripts, a `5,428`-line `check_becoming.py`, and recently landed packages drifting out of sync across `lakefile.toml`, `lean-architecture.json`, and `periphery-manifest.json`.
2. **Front-door sprawl & four overlapping wisdom stores:** `theories/becoming/` grew to `42` top-level `.md` files (only `3` of which are referenced by `records/*.json`), root holds `15` `.md` files (including `250–330 KB` generated dumps), and four overlapping structured stores (`records/`, `atlas/`, `wisdom-ir.json`, `results/wisdom/`) cover the same map/translation plane.
3. **`_process/` weight:** Nearly half of all git-tracked files (`19,273` of `43,457`) live inside `_process/`, dominated by `12,868` files across `360` subdirectories in `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/`.
4. **Tooling monolith:** `tools/research/` grew to ~`43,200` lines of overlapping renderers and hardcoded pins, while the user-facing runtime CLI (`tools/daoli.py`) imports from `experiments/guarded-alignment-runtime/` via `sys.path`.
5. **Mixed `experiments/` surface:** `71` flat folders mix the flagship runtime, the entire Lean tree, active pre-registered stress labs, and retired October prototypes.
6. **Local disk/git/queue drag:** `600+` merged local branches, multi-GB compiled Lean scratch caches in `tmp/`, stray `.venv` folders, and `84` landed queue clauses inflating `_process/BECOMING-WORKBOARD.md` to ~`200 KB`.

## Timing — Three Milestone-Gated Windows

Restructuring is sequenced by live dependency gates so it never collides with active feature work (`PRC1` on `HC-TRAIN-6` and `FB1–FB4` on `HC-TRAIN-7`):

### Window A — Hygiene, Registry Sync & Guardrails (Row `SH1`, Immediate)
*Trigger:* Immediate, running in parallel with `PRC1` and `FB1–FB4` with zero path collisions and zero moves of hash-pinned Lean or record paths.
- **A1 (Local hygiene & queue archiving):** Reclaim regenerable build caches in `tmp/` and `~/.cache/becoming-lean` (preserving every note, script, and salvage artifact per Rule 5), delete regenerable `.venv`s in `experiments/circular-construction/` and empty `scratchpad/`, safely delete strictly merged local branch pointers (`git branch -d`, never `git prune` or `gc --prune`), move accidentally tracked `tmp/wisdom-domains-2026-11-29/wdl/INSTALL.md` into `_process/history/`, and archive older landed/left queue clauses from `_process/board/queue/` into `_process/board/queue/archive/`.
- **A2 (Close Lean 4-way registry drift):** Register the three remaining active packages (`AffectiveAttractors`, `ImmanentChain`, `DaoliL2`) in `lakefile.toml`, coordinate periphery manifest/record sync of all seven recently landed packages with the concurrent `p7-periphery-sync` worktree (zero file overlap), and add a gate unit test (`tools/research/tests/test_lean_manifest_sync.py`) enforcing `lakefile.toml` coverage immediately and blocking any new package outside `p7-periphery-sync` from ever drifting out of `lean-architecture.json` or `periphery-manifest.json`.
- **A3 (`papers/` registration & sprawl guardrails):** Register `papers/**` in `tools/research/gate.py` `AREAS`, `_process/research-config.json`, and `_process/REPOSITORY-LAYOUT.md`; publish the active layout contract below.

### Window B — Structural Consolidation Pause (Rows `RS-B1`–`RS-B4`)
*Trigger:* Both **`HC-TRAIN-6` (`PRC1` + `PRC2`)** and **`HC-TRAIN-7` (`FB1–FB4`)** are merged onto `main`.
*Protocol:* Hold new frontier feature claims for a short consolidation pause (~1–2 days) and land four sequential, gate-verified sub-trains:
1. **`RS-B1` — Promote the Executable Runtime (`daoli/`):** Promote `experiments/guarded-alignment-runtime/guarded_alignment/` + `tools/daoli.py` + `PRC1`'s compiler/DSL + `PRC2`'s Chinese-native combinatorial grammar (`zh_grammar.py` + `zh_grammar_golden_v1.json`) into a first-class top-level `daoli/` Python package (`pyproject.toml`, `0` record references affected), keeping `tools/daoli.py` as a thin compatibility shim and reserving a clean sibling layout for a future Phase 4A Rust→`wasm32` browser-native compiler (`daoli-wasm/` or `compiler/`) to avoid a second migration.
2. **`RS-B2` — Re-tier Human Fronts & Slim Root (absorbs row `FD`, staged under Row `SK1`):** Partition top-level `.md` files in `theories/becoming/` into `<= 4` core entrypoints (`ONE-PAGE`, `KERNEL`, `ALIGNMENT-FOUNDATION`, plus root `THEWAY.md` and generated `README.md` stub), `theories/becoming/topics/`, and `theories/becoming/daoli/` (migrating record-pinned files via `research.py move`); slim root `README.md` and `README.zh.md` to concise 1-screen doors built around the 2D skeleton and 18-term `TERMINOLOGY.md`; consolidate `results/wisdom/` under `RS-B3`; move `250–330 KB` generated ledger dumps out of root; retire dated root `_process/` snapshots to `_process/history/`.
3. **`RS-B3` — Collapse the Four Overlapping Wisdom Stores (absorbs rows `WS` + `WT`, staged under Row `SK1`):** Consolidate `atlas/crosswalk`, `wisdom-ir.json`, `results/wisdom/`, and `DAOLI-GLYPH-ATLAS` onto the unified `results/wisdom/` canonical store with generated views (explicitly preserving `PRC2`'s 5-combinator / directional role-slot metadata and Check 20 invariants in `daoli-glyph-dag.json`) and retire duplicate renderers in `tools/research/`.
4. **`RS-B4` — Unify Lean Verification & Trim `experiments/`:** Replace bespoke per-package `check_*.py` scripts for active packages with a single generic Lake-backed verifier, derive `check_becoming.py`'s module graph from `lakefile.toml` + `Becoming.lean` imports instead of hardcoded lists, and move retired October prototypes in `experiments/` to `experiments/history/`. Exit bar: `make gate FULL=1 FRESH=1`.

### Window C — External-Release Shape (Pre-Publication, Rule 7 Lift)
*Trigger:* Only when Ren authorizes pushing or opening the repository externally.
1. Extract `worldbuilding/` into its own repository.
2. Separate `_process/research/2026-10-05-generative-foundation-review/` (`18k+` files), `drafts/` (`1.5 GB`), `output/` (`75 MB` PDFs), and heavy raw `sources/` (`1.95 GB`) into a companion archive repository or Git LFS so external clones stay lightweight.
3. Optionally hoist `experiments/integrated-correction/general-framework/generative-basis/lean/` to top-level `lean/` in one atomic `research.py move` cutover (re-pointing the `724` records and `FOUNDATION-FREEZE-v1.json` once before v1.0).

## Layout Contract for Active Sessions (Effective Immediately)

Until Window B completes, every active session (`PRC1`, `PRC2`, `FB1–FB4`, and subsequent rows) follows four lightweight rules:
1. **No new top-level `.md` files in `theories/becoming/`:** Place new domain/frontier essays under `theories/becoming/topics/` or `papers/`, and new bilingual/Classical-Chinese lexicon specs under `theories/becoming/daoli/`.
2. **No unregistered Lean packages:** Any new Lean package under `lean/` registers in `lakefile.toml`, `lean-architecture.json`, and `periphery-manifest.json` in the same landing (enforced by `test_lean_manifest_sync.py`).
3. **Standard receipt fields:** Every new Lean verifier emits `status`, `toolchain`, `utc`, `source_paths`, and `source_sha256` so `check_periphery.py --check-stale` audits it natively (or uses a shared generic checker once Window B lands).
4. **Keep local workspaces clean:** Never commit files under `tmp/` or create `.venv` inside `experiments/`; use `tools/machine/worktree.py new --lake` for worktrees and remove merged worktrees promptly after landing.
