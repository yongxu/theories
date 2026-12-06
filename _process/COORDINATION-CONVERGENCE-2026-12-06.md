# Cross-Session Convergence, Deduplication & Health Protocol (`CC2`, 6 December 2026)

> **历史阶段计划/快照（非现行指令，2026-12-06 标注）：** 本文件保留作过程溯源与历史链接锚点，不代表当前方向或活跃约束。现行原则、方向与实时任务请看 [`AGENTS.md`](../AGENTS.md)、[`DIRECTION.md`](DIRECTION.md) 与 [协同看板](BECOMING-WORKBOARD.md)。

*Issued by Row `CC2` (`44cfe6c9`, [Ren's 6 Dec coordination directive](../sources/15-codex-theory-conversations/2026-12-06-unified-health-deduplication-and-direction-coordination.md)) on local `main` (`57fb047c6f`). Strictly local per `AGENTS.md` Rule 7; zero pushes, zero paid runs.*

---

## 1. Single-Authority Coordination Split

- **Sole `main` Merge-Train Integrator (`HC1`, `7e9debfc`):** Owns the landing queue (`_process/board/queue/`), batch merge trains (`HC-TRAIN-*`), 4-way Lean manifest/freeze/front lockstep, `papers/render_catalog.py --write`, and `research.py render --indexes`.
- **Unified Health, Deduplication & Direction Coordinator (`CC2`, `44cfe6c9`, succeeding idle `CC1` `f860f925`):** Owns cross-session scope deduplication, machine headroom enforcement (`swap < 24 GiB`), worktree/branch hygiene, serialized `-j 1` Lean queue ordering, and front/ledger synchronization.

---

## 2. Complexity / P-vs-NP / Cross-Scale Deduplication Arbitration

To stop parallel wheel-reinvention across complexity and cross-scale tracks:

| Track / Worktree | Owner / Status | Arbitration & Exact Scope |
|---|---|---|
| **`OGP1` (`ogp1-overlap-gap-gluing`)** | `44496e9b`, claimed on board (`order: 185`) | **Sole authoritative owner** of 2D physical Manhattan light-cone geometry (`dist₁(u, v) ≤ T ⇒ Ω(L)`), `Becoming.Gluing` + `ComplexityBarriers` local-to-global section obstruction, Overlap Gap Property discrete IVT lock, and the `XOR-SAT` `OGP ⊭ P ≠ NP` wall. |
| **`PNP1` (`theories-fork-20261205-2355-64754591`)** | Uncommitted `PNP1.md` (`038ee181`, collides on `order: 189`) | **Drop duplicate `PhysicalLightCone.lean`** (import/reuse `OGP1` once landed, or restrict `PhysicalLightCone` to 3D lattice packing only if non-overlapping). Must claim a valid non-colliding board row (`order ≥ 190`), merge/deduplicate `krw-frontier-lab/cut*.py` with `3bd24e8d`'s `krw2-o1st-lab`, and retain its distinct `WilliamsBridge`, `MetaComplexityKt`, `CatalyticAndConvexityWalls`, and `Six-Wall Charter`. |
| **`GU0` Track C (`swarm-grand-unify-10ac9529`)** | `3bd24e8d`, unclaimed on board | **Elevated to Rule 4/9 net-subtraction convergence slot AFTER `RG2` + `OGP1` land** (`CrossScaleUnification` unifying `KRW1`, `RG1`/`RG2`, `BGK1`, `OGP1` under `WindowOrder` + DV DPI). Must claim a board row before building Lean, and must NOT race `RG2` or `OGP1`. |
| **`GU0` Track B (`swarm-o1st-attack-1a6cada3`)** | `3bd24e8d`, unclaimed on board | **Merge/deduplicate `experiments/krw2-o1st-lab/` with `experiments/krw-frontier-lab/`** before any further expansion; no independent parallel solver track. |
| **`GU0` Track A (`swarm-wkst-quantum-a2afa05e`)** | `3bd24e8d`, unclaimed on board | **Paused / deferred** behind `OGP1` and `GU0` Track C (`BGK1 #112` already covers unconditional shallow quantum advantage on `main`; `WKST` `AC^0` switching waits until headroom and higher-priority tracks clear). |

---

## 3. Serialized Solo `-j 1` Lean Landing Order & Open Extension Policy

- **Open Extension Policy under Serialized `-j 1` Discipline (per [Ren's 6 Dec 02:28 directive](../sources/15-codex-theory-conversations/2026-12-06-lift-horizontal-lean-moratorium.md)):** There is **no blanket moratorium** on opening new Lean extension packages. Any new Lean track is welcome anytime provided it: (1) checks `_process/board/rows/` and claims a non-overlapping row first, (2) authors Phase 1 at `EXACT_LEAN=0` in a non-`--lake` CoW worktree (zero edits to `lakefile.toml` or global manifests), and (3) enters the serialized solo `-j 1` Lean build queue under swap/disk headroom guardrails.
- **Serialized landing order:**
  1. `WF0` Wave 4 (`WH1` `InfiniteDimOperational` — active `-j 1` slot)
  2. `RG2` (`ScaleRenormalization` time-scale boundaries)
  3. `OGP1` (`OverlapGapGluing`)
  4. `GU0` Track C (`CrossScaleUnification` — Rule 4/9 net-subtraction folding across landed `#109`–`#114` + `RG2` + `OGP1`)
  5. Followed (subject to swap/disk headroom) by `HA2` (`AestheticCognitionMirror`, converged into one build worktree), `GU0` Track A (`QuantumAC0Advantage`), reconciled `PNP1`, `PTO1`, and any newly claimed non-overlapping packages, while non-Lean `PRC7 M5.2` + `PRC8` (`daoli/semantic_compiler/`) advance in parallel.

---

## 4. Next-Stage Priority Pivot (Toward Remaining 20% Gaps)

With `Formal Theory (理 ⊢)` already at `612` closure / `590` core / `27,934` `0`-axiom theorems and `114+` Extended Domain modules, effort pivots deliberately toward closing the real remaining gaps (without blocking new Lean ideas):

1. **Rule 4/9 Net-Subtraction & Ledger Folding (`理 ⊢`):** Fold recent standalone Extended Domain leaves under unifying mother-laws (`GU0` `WindowOrder`, `DeadlineCore`, `OperationalSpace`) and bring `theories/becoming/results/records/` (`753` records) up to parity with `#108–#114+`.
2. **Prospective Real-System / LLM Contact (`用 ▷`):** Advance beyond synthetic toys and matched simple-baseline ties (`COORDINATION.md`) to prospective, pre-registered (`FREEZE-SPEC.json`) tests on live/non-toy LLM or real operational pipelines with honest `NEVER_CERTIFIED_BY_FINITE_LOGS` failure walls.
3. **Unified Common Ground & Human Cold Read (`公 ⇄`):** Execute `WS` Stage 4B (cutover from legacy JSON stores to the unified `results/wisdom/` schema), close the single open Lean-oracle compatibility finding in `FIVE-PLANE-INVARIANT-MATRIX.md`, and prepare for real non-AI human `初读` cold reads once Ren authorizes external contact.

---

<a id="5-hc-train-4252-convergence-completion--wave-1-transition"></a>
## 5. `HC-TRAIN-42..52` Convergence Completion & Wave 1 Transition

All queued Lean and non-Lean convergence tracks from §3 have now landed cleanly on local `main` via [`HC1`](BECOMING-WORKBOARD.md) with **`0` rollbacks** across **`59` consecutive clean trains** (`HC-TRAIN-1..52` including batched/sub-trains):

| Train | Track / Row | Landed Scope & Verified State on Local `main` |
|---|---|---|
| **`HC-TRAIN-42`** | `WF0` Wave 4 (`WH1`, `#115`) | `InfiniteDimOperational` (`bridges-domain`, `6723496665`, `128` thms, `14/14` tampers) → `115/115` periphery (`102` Mathlib + `13` non-Mathlib); closes `WF0`. |
| **`HC-TRAIN-43`** | `RG2` (`#109` ext.) | `ScaleRenormalization` time-scale & continuous-time boundary extension (`6ab9c0fe3c`, `#109` to `160` thms, `14/14` tampers); closes `RG2`. |
| **`HC-TRAIN-44`** | `OGP1` (`#116`) | `OverlapGapGluing` (`L1-L3-constructive`, `9804c19dfb`, `150` thms, `22/22` tampers, `16/16` `test_ogp_lab.py`) → `116/116` periphery (`103` Mathlib + `13` non-Mathlib); closes `OGP1`. |
| **`HC-TRAIN-45`** | `GU0` Track C (`#117`) + `PRC8 v3` | `CrossScaleUnification` (`bridges-domain`, `316d76a8b0`, `35` thms, `20/20` tampers) + audited `PRC8 v3` (`9dd4eea06e`, `4d71e334` PASS: zero-config `SituationBinding` lexicon, `bridge_zh_grammar.py`, `tools/daoli.py` `zh-compile`/`zh-judge`/`zh-target-b`, `daoli-cgg` 23 distinct μCIC combinators) → `117/117` periphery (`104` Mathlib + `13` non-Mathlib). |
| **`HC-TRAIN-46`** | `HA2` (`#118`) + `Paper 21` | `AestheticCognitionMirror` (`L1-L3-constructive`, `89deea6f37`, `177` explicit / `189` receipt-classified thms, `10/10` tampers, `99/99` lab tests) + [`Paper 21`](../papers/CATALOG.json) (`21/21` papers `on_main`) + `754` verification records (`723` `recorded-checked`) → `118/118` periphery (`105` Mathlib + `13` non-Mathlib); closes `HA2`. |
| **`HC-TRAIN-47`** | `GU0` Track A (`#119`) | `QuantumAC0Advantage` (`L1-L3-constructive`, `5dc386ccb9`, `88` thms, `24/24` tampers, `17/17` `test_wkst_lab.py`) → `119/119` periphery (`106` Mathlib + `13` non-Mathlib). |
| **`HC-TRAIN-48`** | `PRC8 v4` | Audited `PRC8 v4` (`b4257dd64b`, `4d71e334` PASS: `daoli-cgg` Op `12` → `daoli-kernel` `DCERT\x01` roundtrip, `daoli lsp` JSON-RPC 2.0, `劫` `$recipient`, `彼以为不真`, `22/22` Cargo + `62/62` + `24/24` Python tests). |
| **`HC-TRAIN-49`** | `GU0` Track B + `PNP1` (`#120`) | `KRW2` `O1-ST` non-Lean lab (`a26924179a`, `47/47` `-B -O` tests, closing `GU0`) + `PnPFrontierBridge` (`L1-L3-constructive`, `1ca80b27f6`, `88` thms) → `120/120` periphery (`107` Mathlib + `13` non-Mathlib); closes `GU0` & `PNP1`. |
| **`HC-TRAIN-50`** | `PTO1` (`#121`) | `PolyTimeOversight` (`L1-L3-constructive`, `5e17757e79`, `153` thms, `23/23` tampers, `20/20` `test_pto_lab.py`) → **`121/121` periphery (`108` Mathlib + `13` non-Mathlib, `0` stale)**; closes `PTO1`. |
| **`HC-TRAIN-51`** | `PRC8 v5` | Audited `PRC8 v5` (`8e57c04446`, `4d71e334` PASS: `M5.3` `daoli-elab` multi-module `引` DAG + `.dcert` cache + `构`/`类`/`例`/`算`/`化`/`得`/`链` + `daoli-cgg` Op `13` `VerbSchema` verification, `101/101` Cargo + `69/69` + `24/24` Python tests). |
| **`HC-TRAIN-52`** | Final `PRC8 v6` (`M5.4` + `M5.5`) | Audited final `PRC8 v6` (`82e6339aac`, `4d71e334` PASS: `M5.4` bit-exact `wen-stage2.wasm == wen-stage3.wasm` `92,012 B` + `M5.5` zero-dep VS Code extension [`tools/vscode-daoli/`](../tools/vscode-daoli/README.md) & Offline `见道` IDE v2 [`daoli-wasm/web/`](../daoli-wasm/web/README.md), `8/8` `run_all.mjs` stages + `101/101` Cargo + `69/69` + `24/24` Python tests); closes `PRC8` (`_process/board/closed/PRC8.md`). |

### Wave 1 Post-Convergence Transition

With all `23` convergence queue cards + `4` `PRC8 v5/v6` cards archived (`0` pending queue clauses, `ZERO_LEAN_PROCS`), coordination ([`CC2`](BECOMING-WORKBOARD.md)) transitions compute cleanly to Wave 1 priorities under the standing serialized `-j 1` and `EXACT_LEAN=0` rules:

1. **Rule 4/9 Net-Subtraction Folding & Record Parity (`理 ⊢`):** Fold Extended Domain leaves `#107`–`#121` under shared mother-laws (`WindowOrder`, `DeadlineCore`, `OperationalSpace`) and maintain full parity in `theories/becoming/results/records/` (`767` records / `736` `recorded-checked`, closing `#107`–`#121` record parity via `HC-TRAIN-53`).
2. **Prospective Non-Toy Empirical Contact (`用 ▷`):** Advance `AD4` / `experiments/real-pipeline-audit/` onto prospective, pre-registered (`FREEZE-SPEC.json`) non-toy ML oversight/training runs with explicit `NEVER_CERTIFIED_BY_FINITE_LOGS` failure walls.
3. **Unified Common Ground & Oracle Parity (`公 ⇄`):** Complete [`WS`](BECOMING-WORKBOARD.md) Stage 4B cutover onto the unified `results/wisdom/` store and resolve the single open Lean-oracle compatibility finding in [`FIVE-PLANE-INVARIANT-MATRIX.md`](../experiments/daoli-kernel-verification/FIVE-PLANE-INVARIANT-MATRIX.md).
4. **Front Sync & Human Cold Read (`初读`, `awaiting_human_run`):** Keep front-door ledger counts synced (`121/121` periphery, `21/21` papers, `767` records / `736` `recorded-checked`, `PRC8 v6` closed) and provide the structured 15-minute self-run guide ([`HUMAN-COLD-READ-GUIDE.md`](../theories/becoming/review/HUMAN-COLD-READ-GUIDE.md) · [`中文`](../theories/becoming/review/HUMAN-COLD-READ-GUIDE.zh.md)) for Ren locally on this Mac (and external human readers once Rule 7 permits), leaving human timing and transfer fields explicitly blank until run.

---

### `BO6` Infrastructure Addendum — Headroom-Gated Dual-Slot Lean & Centralized Hotspots

Per [`BO6`](BECOMING-WORKBOARD.md) ([6 December 2026](../sources/15-codex-theory-conversations/2026-12-06-bo6-memory-git-lean-and-green-main.md)):

- **Headroom-Gated Dual-Slot Lean Concurrency:** Check `python3 -B -O tools/research/merge_train.py status` (`lean_slots_recommended`). When `lean_slots_recommended == 2` (`swap_used_gb < 14.0` and `free_disk_gb >= 30.0`), up to `2` independent disjoint leaf Lean `-j 1` builds may run concurrently (never shared core/`OperationalSpace` hubs). Under tighter memory/disk (`lean_slots_recommended == 1`), remain on serialized `Solo -j 1`.
- **Centralized Global Index Generation:** Feature branches leave `sources/README.md`, `_process/DIRECTIVE-INDEX.md`, and `_process/architecture/generated-manifest.json` unedited; `merge_train.py` automatically resolves `HOTSPOT_GENERATED`-only collisions and regenerates indexes once per train.
